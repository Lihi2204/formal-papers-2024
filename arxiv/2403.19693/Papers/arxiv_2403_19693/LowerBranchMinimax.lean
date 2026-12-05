module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v1),
   https://arxiv.org/abs/2403.19693v1, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19693.Defs
public import Papers.arxiv_2403_19693.StatementB

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minimax Approximant of the Lower-Branch Jordan-Type Family

This module formalizes the equioscillation equation, unique minimax approximant over `(0, ∞)`,
and certified decimal enclosures for `q₀`, the minimax error `d₀`, and `coeffB q₀` in the
lower-branch Jordan-type family `jordanPhiB` on `(0, π / 2)` from Miloš Mićović and Branko
Malešević, *"Jordan-Type Inequalities and Stratification"* (`arXiv:2403.19693v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.existsUnique_equioscillation_jordanPhiB`: unique exponent
  `q₀ ∈ (q1B, q2B)` solving the equioscillation equation `|jordanPhiB q₀ 0| = |jordanPhiB q₀ m|`.
* `Papers.arxiv_2403_19693.existsUnique_minimax_jordanPhiB`: unique minimax approximant of
  `jordanPhiB` over `(0, ∞)` on `(0, π / 2)`.
* `Papers.arxiv_2403_19693.statementB_part_v`: combined equioscillation, minimax optimality,
  and certified decimal enclosures `1.72287 < q₀ < 1.72288`, `0.0061296 < d₀ < 0.0061297`, and
  `0.051415 < coeffB q₀ < 0.051416`.

## Source correspondence

* `arXiv.TeX`:
  - Statement 2(v) (`\label{Statement_B}`, lines 873–909; proof
    `\label{system_B}`, lines 1037–1053): `statementB_part_v`,
    `existsUnique_equioscillation_jordanPhiB`, `existsUnique_minimax_jordanPhiB`.
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Equioscillation, Minimax Optimality, and Certified Decimal Bounds -/

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

private noncomputable def expPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k ! : ℝ)

private lemma expPoly_succ (n : ℕ) (x : ℝ) :
    expPoly (n + 1) x = expPoly n x + x ^ n / (n ! : ℝ) := Finset.sum_range_succ _ n

private lemma expPoly_eval_zero {n : ℕ} (hn : 1 ≤ n) : expPoly n 0 = 1 := by
  rw [expPoly, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h0; exact absurd (Finset.mem_range.mpr hn) h0

private lemma hasDerivAt_expPoly_neg (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ expPoly (n + 1) (-t)) (-expPoly n (-x)) x := by
  induction n with
  | zero =>
    have hfun : (fun t ↦ expPoly 1 (-t)) = fun _ ↦ (1 : ℝ) := by ext t; simp [expPoly]
    rw [hfun]; simpa [expPoly] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hterm : HasDerivAt (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n + 1)! : ℝ))
        (-((-x) ^ n / (n ! : ℝ))) x := by
      refine (((hasDerivAt_neg x).pow (n + 1)).div_const ((n + 1)! : ℝ)).congr_deriv ?_
      have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, hfac]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hne, hne1]
    have hfun : (fun t ↦ expPoly (n + 2) (-t)) =
        fun t ↦ expPoly (n + 1) (-t) + (-t) ^ (n + 1) / ((n + 1)! : ℝ) := by
      ext t; exact expPoly_succ (n + 1) (-t)
    rw [hfun, expPoly_succ]; convert ih.add hterm using 1; ring

private lemma expPoly_neg_bounds (k : ℕ) :
    (∀ t : ℝ, 0 < t → expPoly (2 * k + 2) (-t) < Real.exp (-t)) ∧
    (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly (2 * k + 1) (-t)) := by
  have step_up : ∀ m : ℕ, 1 ≤ m →
      (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly m (-t)) →
      (∀ t : ℝ, 0 < t → expPoly (m + 1) (-t) < Real.exp (-t)) := fun m _ hup t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) - expPoly (m + 1) (-s)
    have hmono : StrictMonoOn ψ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ ↦
        (((hasDerivAt_neg s).exp).continuousAt.sub
          (hasDerivAt_expPoly_neg m s).continuousAt).continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hd : HasDerivAt ψ (-Real.exp (-s) - -expPoly m (-s)) s :=
        ((hasDerivAt_neg s).exp.congr_deriv (by simp)).sub (hasDerivAt_expPoly_neg m s)
      rw [hd.deriv]; linarith [hup s hs]
    simpa [ψ, expPoly_eval_zero (Nat.succ_pos m)] using hmono self_mem_Ici ht.le ht
  have step_lo : ∀ m : ℕ, 1 ≤ m →
      (∀ t : ℝ, 0 < t → expPoly m (-t) < Real.exp (-t)) →
      (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly (m + 1) (-t)) := fun m _ hlo t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ expPoly (m + 1) (-s) - Real.exp (-s)
    have hmono : StrictMonoOn ψ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ ↦
        ((hasDerivAt_expPoly_neg m s).continuousAt.sub
          ((hasDerivAt_neg s).exp).continuousAt).continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hd : HasDerivAt ψ (-expPoly m (-s) - -Real.exp (-s)) s :=
        (hasDerivAt_expPoly_neg m s).sub ((hasDerivAt_neg s).exp.congr_deriv (by simp))
      rw [hd.deriv]; linarith [hlo s hs]
    simpa [ψ, expPoly_eval_zero (Nat.succ_pos m)] using hmono self_mem_Ici ht.le ht
  induction k with
  | zero =>
    have h1 : ∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly 1 (-t) := fun t ht ↦ by
      simpa [expPoly] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact ⟨step_up 1 le_rfl h1, h1⟩
  | succ k ih =>
    have h2k3 := step_lo (2 * k + 2) (by omega) ih.1
    exact ⟨step_up (2 * k + 3) (by omega) h2k3, h2k3⟩

private lemma expPoly_seven_eq (x : ℝ) :
    expPoly 7 x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

private lemma expPoly_eight_eq (x : ℝ) :
    expPoly 8 x = expPoly 7 x + x ^ 7 / 5040 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, expPoly_succ]; norm_num [Nat.factorial]

private lemma sinPoly_six_eq (x : ℝ) :
    sinPoly 6 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_seven_eq (x : ℝ) :
    sinPoly 7 x = sinPoly 6 x + x ^ 13 / 6227020800 := by
  rw [sinPoly_succ 6 x]; norm_num [Nat.factorial]

private lemma cosPoly_five_eq (x : ℝ) :
    cosPoly 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_six_eq (x : ℝ) :
    cosPoly 6 x = cosPoly 5 x - x ^ 10 / 3628800 := by
  rw [cosPoly_succ 5 x]; norm_num [Nat.factorial]; ring

private lemma exp_eq_pow_sixteen (y : ℝ) : Real.exp y = Real.exp (y / 16) ^ 16 := by
  have sq_exp : ∀ z : ℝ, Real.exp (2 * z) = Real.exp z ^ 2 := fun z ↦ by
    rw [two_mul, Real.exp_add, sq]
  conv_lhs => rw [show y = 2 * (2 * (2 * (2 * (y / 16)))) by ring]
  rw [sq_exp, sq_exp, sq_exp, sq_exp]; ring

private lemma rpow_ge_of_expPoly {a a_lo q t1 r1 t3 r3 : ℝ}
    (ha_lo_pos : 0 < a_lo) (ha_lo : a_lo ≤ a) (hq : 0 < q)
    (ht1 : t1 < 0) (ht3 : t3 < 0) (hr3_0 : 0 ≤ r3)
    (h1 : expPoly 7 t1 ≤ r1) (h2 : r1 ^ 16 ≤ a_lo)
    (h3 : t3 ≤ q * t1) (h4 : r3 ≤ expPoly 8 t3) : r3 ^ 16 ≤ a ^ q := by
  have ha_pos : 0 < a := ha_lo_pos.trans_le ha_lo
  have hlt1 : Real.exp t1 < r1 := by
    have := (expPoly_neg_bounds 3).2 (-t1) (neg_pos.mpr ht1); rw [neg_neg] at this
    exact this.trans_le h1
  have hexp_a : Real.exp (16 * t1) < a := by
    rw [exp_eq_pow_sixteen, show 16 * t1 / 16 = t1 by ring]
    exact (pow_lt_pow_left₀ hlt1 (Real.exp_pos _).le (by norm_num)).trans_le (h2.trans ha_lo)
  have hmul : 16 * t3 < q * Real.log a :=
    (show 16 * t3 ≤ q * (16 * t1) by linarith).trans_lt
      (mul_lt_mul_of_pos_left ((Real.lt_log_iff_exp_lt ha_pos).mpr hexp_a) hq)
  have hlt3 : r3 < Real.exp t3 := by
    have := (expPoly_neg_bounds 3).1 (-t3) (neg_pos.mpr ht3); rw [neg_neg] at this
    exact h4.trans_lt this
  have hexp_z : r3 ^ 16 < Real.exp (16 * t3) := by
    rw [exp_eq_pow_sixteen, show 16 * t3 / 16 = t3 by ring]
    exact pow_lt_pow_left₀ hlt3 hr3_0 (by norm_num)
  rw [Real.rpow_def_of_pos ha_pos, mul_comm]
  exact (hexp_z.trans (Real.exp_lt_exp.mpr hmul)).le

private lemma rpow_le_of_expPoly {a a_hi q t2 r2 t4 r4 : ℝ}
    (ha_pos : 0 < a) (ha_hi : a ≤ a_hi) (hq : 0 < q)
    (ht2 : t2 < 0) (ht4 : t4 < 0) (hr2_0 : 0 ≤ r2)
    (h1 : r2 ≤ expPoly 8 t2) (h2 : a_hi ≤ r2 ^ 16)
    (h3 : q * t2 ≤ t4) (h4 : expPoly 7 t4 ≤ r4) : a ^ q ≤ r4 ^ 16 := by
  have hlt2 : r2 < Real.exp t2 := by
    have := (expPoly_neg_bounds 3).1 (-t2) (neg_pos.mpr ht2); rw [neg_neg] at this
    exact h1.trans_lt this
  have hexp_a : a < Real.exp (16 * t2) := by
    rw [exp_eq_pow_sixteen, show 16 * t2 / 16 = t2 by ring]
    exact (ha_hi.trans h2).trans_lt (pow_lt_pow_left₀ hlt2 hr2_0 (by norm_num))
  have hmul : q * Real.log a < 16 * t4 :=
    (mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp ha_pos).mpr hexp_a) hq).trans_le
      (by linarith)
  have hlt4 : Real.exp t4 < r4 := by
    have := (expPoly_neg_bounds 3).2 (-t4) (neg_pos.mpr ht4); rw [neg_neg] at this
    exact this.trans_le h4
  have hexp_z : Real.exp (16 * t4) < r4 ^ 16 := by
    rw [exp_eq_pow_sixteen, show 16 * t4 / 16 = t4 by ring]
    exact pow_lt_pow_left₀ hlt4 (Real.exp_pos _).le (by norm_num)
  rw [Real.rpow_def_of_pos ha_pos, mul_comm]
  exact ((Real.exp_lt_exp.mpr hmul).trans hexp_z).le

private lemma rpow_unit_lipschitz {t q₁ q₂ a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hq1 : a ≤ q₁) (hq2 : a ≤ q₂) :
    |t ^ q₁ - t ^ q₂| ≤ |q₁ - q₂| / a := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [Real.zero_rpow (ha.trans_le hq1).ne', Real.zero_rpow (ha.trans_le hq2).ne',
      sub_self, abs_zero]
    positivity
  · let f : ℝ → ℝ := fun r ↦ t ^ r
    have hdiff : ∀ r ∈ Ici a, DifferentiableAt ℝ f r := fun r _ ↦
      (Real.hasStrictDerivAt_const_rpow ht_pos r).hasDerivAt.differentiableAt
    have hbound : ∀ r ∈ Ici a, ‖deriv f r‖ ≤ 1 / a := fun r hr ↦ by
      rw [Real.norm_eq_abs, (Real.hasStrictDerivAt_const_rpow ht_pos r).hasDerivAt.deriv]
      have hlog_le : Real.log t ≤ 0 := Real.log_nonpos ht0 ht1
      have hpow_le : t ^ r ≤ t ^ a := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr
      have hpow_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
      have ha_bound : a * (t ^ a * (-Real.log t)) ≤ 1 := by
        rw [show a * (t ^ a * (-Real.log t)) = t ^ a * Real.log ((t ^ a)⁻¹) by
          rw [Real.log_inv, Real.log_rpow ht_pos a]; ring]
        have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hpow_pos))
          hpow_pos.le
        have heq : t ^ a * ((t ^ a)⁻¹ - 1) = 1 - t ^ a := by field_simp [hpow_pos.ne']
        linarith
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos r), abs_of_nonpos hlog_le]
      exact (mul_le_mul_of_nonneg_right hpow_le (neg_nonneg.mpr hlog_le)).trans
        ((le_div_iff₀' ha).mpr ha_bound)
    simpa [f, Real.norm_eq_abs, div_eq_inv_mul, mul_comm] using
      (convex_Ici a).norm_image_sub_le_of_norm_deriv_le hdiff hbound hq2 hq1

private noncomputable def maxValB (q : ℝ) : ℝ := jordanPhiB q (maxPointB q)
private noncomputable def negEndB (q : ℝ) : ℝ := -jordanPhiB q 0
private noncomputable def gapB (q : ℝ) : ℝ := negEndB q - maxValB q

private lemma negEndB_eq {q : ℝ} (hq : 0 < q) :
    negEndB q = 2 / (q * Real.pi) + 2 / Real.pi - 1 := by
  rw [negEndB, jordanPhiB_zero hq]; ring

private lemma strictAntiOn_negEndB : StrictAntiOn negEndB (Ioi 0) := fun q₁ hq₁ q₂ hq₂ hq ↦ by
  rw [negEndB_eq hq₁, negEndB_eq hq₂]
  linarith [div_lt_div_of_pos_left two_pos (mul_pos hq₁ Real.pi_pos)
    (mul_lt_mul_of_pos_right hq Real.pi_pos)]

private lemma strictMonoOn_maxValB : StrictMonoOn maxValB (Ioo q1B q2B) := fun q₁ hq₁ q₂ hq₂ hq ↦ by
  have hm₁ := maxPointB_mem_Ioo ⟨hq₁.1, hq₁.2.trans q2B_lt_two⟩
  have hstrat := (increasinglyStratifiedOn_def jordanPhiB (Ioi 0)
    (Ioo 0 (Real.pi / 2))).mp jordanPhiB_increasinglyStratified
  exact (hstrat (maxPointB q₁) hm₁ (q1B_pos.trans hq₁.1) (q1B_pos.trans hq₂.1) hq).trans_le
    (maxPointB_isMaxOn ⟨hq₂.1, hq₂.2.trans q2B_lt_two⟩ hm₁)

private lemma strictAntiOn_gapB : StrictAntiOn gapB (Ioo q1B q2B) := fun q₁ hq₁ q₂ hq₂ hq ↦ by
  rw [gapB, gapB]
  linarith [strictAntiOn_negEndB (q1B_pos.trans hq₁.1) (q1B_pos.trans hq₂.1) hq,
    strictMonoOn_maxValB hq₁ hq₂ hq]

private lemma jordanPhiB_q_lipschitz {q₁ q₂ x : ℝ} (hq₁ : q1B ≤ q₁) (hq₂ : q1B ≤ q₂)
    (hx : x ∈ Icc 0 (Real.pi / 2)) :
    |jordanPhiB q₁ x - jordanPhiB q₂ x| ≤ (6 / (Real.pi * q1B ^ 2)) * |q₁ - q₂| := by
  have hq₁_pos := q1B_pos.trans_le hq₁
  have hq₂_pos := q1B_pos.trans_le hq₂
  have ht0 : 0 ≤ 2 * x / Real.pi := by positivity [hx.1]
  have ht1 : 2 * x / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [hx.2])
  have hdiff_eq :
      jordanPhiB q₁ x - jordanPhiB q₂ x =
        2 / Real.pi * ((q₂⁻¹ - q₁⁻¹) + (q₁⁻¹ - q₂⁻¹) * (2 * x / Real.pi) ^ q₁ +
          q₂⁻¹ * ((2 * x / Real.pi) ^ q₁ - (2 * x / Real.pi) ^ q₂)) := by
    rw [jordanPhiB_eq_div_pi hq₁_pos.ne' hx.1, jordanPhiB_eq_div_pi hq₂_pos.ne' hx.1]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  have hinv_le : |q₁⁻¹ - q₂⁻¹| ≤ |q₁ - q₂| / q1B ^ 2 := by
    rw [show q₁⁻¹ - q₂⁻¹ = (q₂ - q₁) / (q₁ * q₂) by field_simp [hq₁_pos.ne', hq₂_pos.ne'],
      abs_div, abs_sub_comm q₂ q₁, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos q1B_pos) (by nlinarith [q1B_pos])
  have hinv_comm : |q₂⁻¹ - q₁⁻¹| ≤ |q₁ - q₂| / q1B ^ 2 := by rwa [abs_sub_comm]
  have htq1_le : |(2 * x / Real.pi) ^ q₁| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg ht0 q₁)]; exact Real.rpow_le_one ht0 ht1 hq₁_pos.le
  have hterm2 : |(q₁⁻¹ - q₂⁻¹) * (2 * x / Real.pi) ^ q₁| ≤ |q₁ - q₂| / q1B ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hinv_le htq1_le (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm3 : |q₂⁻¹ * ((2 * x / Real.pi) ^ q₁ - (2 * x / Real.pi) ^ q₂)| ≤
      |q₁ - q₂| / q1B ^ 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hq₂_pos)]
    exact (mul_le_mul ((inv_le_inv₀ hq₂_pos q1B_pos).mpr hq₂)
      (rpow_unit_lipschitz ht0 ht1 q1B_pos hq₁ hq₂) (abs_nonneg _)
      (inv_pos.mpr q1B_pos).le).trans_eq (by ring)
  have htri : |(q₂⁻¹ - q₁⁻¹) + (q₁⁻¹ - q₂⁻¹) * (2 * x / Real.pi) ^ q₁ +
      q₂⁻¹ * ((2 * x / Real.pi) ^ q₁ - (2 * x / Real.pi) ^ q₂)| ≤
      3 * (|q₁ - q₂| / q1B ^ 2) := by
    have h1 := abs_add_le ((q₂⁻¹ - q₁⁻¹) + (q₁⁻¹ - q₂⁻¹) * (2 * x / Real.pi) ^ q₁)
      (q₂⁻¹ * ((2 * x / Real.pi) ^ q₁ - (2 * x / Real.pi) ^ q₂))
    have h2 := abs_add_le (q₂⁻¹ - q₁⁻¹) ((q₁⁻¹ - q₂⁻¹) * (2 * x / Real.pi) ^ q₁)
    linarith
  calc 2 / Real.pi * _ ≤ 2 / Real.pi * (3 * (|q₁ - q₂| / q1B ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (div_pos two_pos Real.pi_pos).le
    _ = 6 / (Real.pi * q1B ^ 2) * |q₁ - q₂| := by ring

private lemma continuousOn_gapB : ContinuousOn gapB (Ioo q1B q2B) := by
  have hmax_cont : ContinuousOn maxValB (Ioo q1B q2B) := by
    rw [Metric.continuousOn_iff]
    intro q hq ε hε
    let L : ℝ := 6 / (Real.pi * q1B ^ 2)
    have hL : 0 < L := by positivity [Real.pi_pos, q1B_pos]
    refine ⟨ε / L, div_pos hε hL, fun q' hq' hdist ↦ ?_⟩
    have hq2 : q ∈ Ioo q1B 2 := ⟨hq.1, hq.2.trans q2B_lt_two⟩
    have hq'2 : q' ∈ Ioo q1B 2 := ⟨hq'.1, hq'.2.trans q2B_lt_two⟩
    have hlip1 := jordanPhiB_q_lipschitz hq'.1.le hq.1.le
      ⟨(maxPointB_mem_Ioo hq'2).1.le, (maxPointB_mem_Ioo hq'2).2.le⟩
    have hlip2 := jordanPhiB_q_lipschitz hq'.1.le hq.1.le
      ⟨(maxPointB_mem_Ioo hq2).1.le, (maxPointB_mem_Ioo hq2).2.le⟩
    have hmax1 : jordanPhiB q (maxPointB q') ≤ jordanPhiB q (maxPointB q) :=
      maxPointB_isMaxOn hq2 (maxPointB_mem_Ioo hq'2)
    have hmax2 : jordanPhiB q' (maxPointB q) ≤ jordanPhiB q' (maxPointB q') :=
      maxPointB_isMaxOn hq'2 (maxPointB_mem_Ioo hq2)
    rw [Real.dist_eq] at hdist ⊢
    have hLdist : L * |q' - q| < ε := (lt_div_iff₀' hL).mp hdist
    have h1 : maxValB q' - maxValB q ≤ L * |q' - q| := by
      have hsub : maxValB q' - maxValB q ≤
          jordanPhiB q' (maxPointB q') - jordanPhiB q (maxPointB q') := by
        rw [maxValB, maxValB]; linarith
      exact hsub.trans ((le_abs_self _).trans hlip1)
    have h2 : maxValB q - maxValB q' ≤ L * |q' - q| := by
      have hsub : maxValB q - maxValB q' ≤
          jordanPhiB q (maxPointB q) - jordanPhiB q' (maxPointB q) := by
        rw [maxValB, maxValB]; linarith
      exact hsub.trans ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hlip2))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hneg_cont : ContinuousOn negEndB (Ioo q1B q2B) := fun q hq ↦ by
    have hq_pos := q1B_pos.trans hq.1
    have heq : negEndB =ᶠ[𝓝 q] fun r : ℝ ↦ 2 / (r * Real.pi) + 2 / Real.pi - 1 := by
      filter_upwards [Ioi_mem_nhds hq_pos] with r hr; exact negEndB_eq hr
    have hc : ContinuousAt (fun r : ℝ ↦ 2 / (r * Real.pi) + 2 / Real.pi - 1) q :=
      ((continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero hq_pos.ne' Real.pi_pos.ne')).add continuousAt_const).sub continuousAt_const
    exact (hc.congr heq.symm).continuousWithinAt
  exact hneg_cont.sub hmax_cont

private lemma strictAntiOn_sincNumer₁_Icc : StrictAntiOn sincNumer₁ (Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (fun t _ ↦ (hasDerivAt_sincNumer₁ t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_sincNumer₁ t).deriv]
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_mem_Ioo ⟨ht.1, ht.2.trans (half_lt_self Real.pi_pos)⟩
  nlinarith [ht.1]

private lemma strictAntiOn_coeffB : StrictAntiOn coeffB (Ioi 0) := fun q₁ hq₁ q₂ _ hq ↦ by
  rw [coeffB_apply, coeffB_apply]
  have hpow := Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
    (by linarith : q₁ + 1 < q₂ + 1)
  exact div_lt_div_of_pos_left two_pos (mul_pos hq₁ (Real.rpow_pos_of_pos Real.pi_pos _))
    (mul_lt_mul'' hq hpow hq₁.le (Real.rpow_pos_of_pos Real.pi_pos _).le)

private noncomputable def piLo : ℝ := 833719 / 265381
private noncomputable def piHi : ℝ := 312689 / 99532
private noncomputable def qLoB : ℝ := 4097 / 2378
private noncomputable def qHiB : ℝ := 69935 / 40592

private lemma piLo_lt_pi : piLo < Real.pi :=
  lt_trans (by rw [piLo]; norm_num) Real.pi_gt_d20

private lemma pi_lt_piHi : Real.pi < piHi :=
  lt_trans Real.pi_lt_d20 (by rw [piHi]; norm_num)

private lemma piLo_pos : 0 < piLo := by rw [piLo]; norm_num

private lemma two_div_pi_lb : 2 / piHi ≤ 2 / Real.pi :=
  div_le_div_of_nonneg_left zero_le_two Real.pi_pos pi_lt_piHi.le

private lemma two_div_pi_ub : 2 / Real.pi ≤ 2 / piLo :=
  div_le_div_of_nonneg_left zero_le_two piLo_pos piLo_lt_pi.le

private lemma two_div_mul_pi_lb {q : ℝ} (hq : 0 < q) : 2 / (q * piHi) ≤ 2 / (q * Real.pi) :=
  div_le_div_of_nonneg_left zero_le_two (mul_pos hq Real.pi_pos)
    (mul_le_mul_of_nonneg_left pi_lt_piHi.le hq.le)

private lemma two_div_mul_pi_ub {q : ℝ} (hq : 0 < q) : 2 / (q * Real.pi) ≤ 2 / (q * piLo) :=
  div_le_div_of_nonneg_left zero_le_two (mul_pos hq piLo_pos)
    (mul_le_mul_of_nonneg_left piLo_lt_pi.le hq.le)

private lemma qLoB_mem_Ioo : qLoB ∈ Ioo q1B q2B :=
  ⟨lt_trans (by rw [q1B_def]; exact pi_sq_div_four_sub_one_lt) (by rw [qLoB]; norm_num),
   lt_trans (by rw [qLoB]; norm_num : qLoB < 1.75193)
     (by rw [q2B_def]; exact two_div_pi_sub_two_gt)⟩

private lemma qHiB_mem_Ioo : qHiB ∈ Ioo q1B q2B :=
  ⟨lt_trans (by rw [q1B_def]; exact pi_sq_div_four_sub_one_lt) (by rw [qHiB]; norm_num),
   lt_trans (by rw [qHiB]; norm_num : qHiB < 1.75193)
     (by rw [q2B_def]; exact two_div_pi_sub_two_gt)⟩

private lemma rpow_ma_bounds :
    let ma : ℝ := 319 / 411
    (26297 / 28371 : ℝ) ^ 16 ≤ (2 * ma / Real.pi) ^ qLoB ∧
    (2 * ma / Real.pi) ^ qLoB ≤ (143746 / 155083 : ℝ) ^ 16 := by
  intro ma
  refine ⟨rpow_ge_of_expPoly (a_lo := 2 * ma / piHi)
      (t1 := -647 / 14684) (r1 := 21955 / 22944) (t3 := -2537 / 33420) (r3 := 26297 / 28371)
      (by rw [piHi]; norm_num [ma])
      (div_le_div_of_nonneg_left (by norm_num [ma]) Real.pi_pos pi_lt_piHi.le)
      (by rw [qLoB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [expPoly_seven_eq]; norm_num) (by rw [piHi]; norm_num [ma])
      (by rw [qLoB]; norm_num) (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num),
    rpow_le_of_expPoly (a_hi := 2 * ma / piLo)
      (t2 := -4424 / 100405) (r2 := 49704 / 51943) (t4 := -28334 / 373245) (r4 := 143746 / 155083)
      (div_pos (by norm_num [ma]) Real.pi_pos)
      (div_le_div_of_nonneg_left (by norm_num [ma]) piLo_pos piLo_lt_pi.le)
      (by rw [qLoB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num) (by rw [piLo]; norm_num [ma])
      (by rw [qLoB]; norm_num) (by rw [expPoly_seven_eq]; norm_num)⟩

private lemma rpow_mb_upper :
    let mb : ℝ := 215 / 277
    (2 * mb / Real.pi) ^ qLoB ≤ (22532 / 24309 : ℝ) ^ 16 :=
  rpow_le_of_expPoly (a_hi := 2 * (215 / 277 : ℝ) / piLo)
    (t2 := -214 / 4857) (r2 := 63958 / 66839) (t4 := -4335 / 57107) (r4 := 22532 / 24309)
    (div_pos (by norm_num) Real.pi_pos)
    (div_le_div_of_nonneg_left (by norm_num) piLo_pos piLo_lt_pi.le)
    (by rw [qLoB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num)
    (by rw [piLo]; norm_num) (by rw [qLoB]; norm_num) (by rw [expPoly_seven_eq]; norm_num)

private lemma rpow_mstar_lower :
    let mstar : ℝ := 267 / 344
    (108689 / 117261 : ℝ) ^ 16 ≤ (2 * mstar / Real.pi) ^ qHiB :=
  rpow_ge_of_expPoly (a_lo := 2 * (267 / 344 : ℝ) / piHi)
    (t1 := -34430 / 781417) (r1 := 843181 / 881163) (t3 := -5525 / 72782) (r3 := 108689 / 117261)
    (by rw [piHi]; norm_num)
    (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos pi_lt_piHi.le)
    (by rw [qHiB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_seven_eq]; norm_num) (by rw [piHi]; norm_num)
    (by rw [qHiB]; norm_num) (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num)

private lemma rpow_inv_pi_qLoB_upper : (1 / Real.pi) ^ qLoB ≤ (12837 / 14521 : ℝ) ^ 16 :=
  rpow_le_of_expPoly (a_hi := 1 / piLo)
    (t2 := -2969 / 41498) (r2 := 15519 / 16670) (t4 := -6489 / 52643) (r4 := 12837 / 14521)
    (one_div_pos.mpr Real.pi_pos) (div_le_div_of_nonneg_left zero_le_one piLo_pos piLo_lt_pi.le)
    (by rw [qLoB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num) (by rw [piLo]; norm_num)
    (by rw [qLoB]; norm_num) (by rw [expPoly_seven_eq]; norm_num)

private lemma rpow_inv_pi_qHiB_lower : (14171 / 16030 : ℝ) ^ 16 ≤ (1 / Real.pi) ^ qHiB :=
  rpow_ge_of_expPoly (a_lo := 1 / piHi)
    (t1 := -742 / 10371) (r1 := 1591 / 1709) (t3 := -1447 / 11739) (r3 := 14171 / 16030)
    (by rw [piHi]; norm_num) (div_le_div_of_nonneg_left zero_le_one Real.pi_pos pi_lt_piHi.le)
    (by rw [qHiB]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_seven_eq]; norm_num) (by rw [piHi]; norm_num) (by rw [qHiB]; norm_num)
    (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num)

private lemma rpow_succ_of_pos {a q : ℝ} (ha : 0 < a) : a ^ (q + 1) = a * a ^ q := by
  rw [Real.rpow_add ha q 1, Real.rpow_one, mul_comm]

private lemma gapB_qLoB_pos : 0 < gapB qLoB := by
  let ma : ℝ := 319 / 411
  let mb : ℝ := 215 / 277
  have hq_mem : qLoB ∈ Ioo q1B 2 := ⟨qLoB_mem_Ioo.1, qLoB_mem_Ioo.2.trans q2B_lt_two⟩
  have hq_pos : 0 < qLoB := q1B_pos.trans hq_mem.1
  have hma_oo : ma ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [ma], by linarith [Real.pi_gt_three]⟩
  have hmb_oo : mb ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [mb], by linarith [Real.pi_gt_three]⟩
  obtain ⟨hma_lo, hma_hi⟩ := rpow_ma_bounds
  have hmb_hi := rpow_mb_upper
  have hcos_ma_lo : cosPoly 6 ma < Real.cos ma := cosPoly_even_lt_cos 2 hma_oo.1
  have hcos_ma_hi : Real.cos ma < cosPoly 5 ma :=
    cos_lt_cosPoly_odd (k := 2) (by norm_num) hma_oo.1
  have hsin_ma_lo : sinPoly 6 ma < Real.sin ma := sinPoly_even_lt_sin 2 hma_oo.1
  have hsin_ma_hi : Real.sin ma < sinPoly 7 ma := sin_lt_sinPoly_odd 3 hma_oo.1
  have hcos_mb_hi : Real.cos mb < cosPoly 5 mb :=
    cos_lt_cosPoly_odd (k := 2) (by norm_num) hmb_oo.1
  have hsin_mb_lo : sinPoly 6 mb < Real.sin mb := sinPoly_even_lt_sin 2 hmb_oo.1
  have hder_ma : 0 < deriv (jordanPhiB qLoB) ma := by
    rw [deriv_jordanPhiB_x hq_pos.ne' hma_oo.1, sincNumer₁_eq,
      rpow_succ_of_pos (div_pos (mul_pos two_pos hma_oo.1) Real.pi_pos)]
    have h1 := mul_lt_mul_of_pos_left hcos_ma_lo hma_oo.1
    have h2 := hsin_ma_hi
    have h3 : (2 * ma / piHi) * (26297 / 28371 : ℝ) ^ 16 ≤
        (2 * ma / Real.pi) * (2 * ma / Real.pi) ^ qLoB :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num [ma]) Real.pi_pos pi_lt_piHi.le)
        hma_lo (by norm_num) (div_pos (mul_pos two_pos hma_oo.1) Real.pi_pos).le
    rw [cosPoly_six_eq, cosPoly_five_eq] at h1
    rw [sinPoly_seven_eq, sinPoly_six_eq] at h2
    rw [piHi] at h3
    norm_num [ma] at h1 h2 h3
    exact div_pos (by linarith only [h1, h2, h3]) (sq_pos_of_pos hma_oo.1)
  have hmb_pow_ub : (2 * mb / Real.pi) ^ (qLoB + 1) ≤
      (2 * mb / piLo) * (22532 / 24309 : ℝ) ^ 16 := by
    rw [rpow_succ_of_pos (div_pos (mul_pos two_pos hmb_oo.1) Real.pi_pos)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num [mb]) piLo_pos piLo_lt_pi.le)
      hmb_hi (Real.rpow_nonneg (div_pos (mul_pos two_pos hmb_oo.1) Real.pi_pos).le _)
      (by positivity [piLo_pos])
  have hder_mb : deriv (jordanPhiB qLoB) mb < 0 := by
    rw [deriv_jordanPhiB_x hq_pos.ne' hmb_oo.1, sincNumer₁_eq]
    have h1 := mul_lt_mul_of_pos_left hcos_mb_hi hmb_oo.1
    have h2 := hsin_mb_lo
    have h3 := hmb_pow_ub
    rw [cosPoly_five_eq] at h1
    rw [sinPoly_six_eq] at h2
    rw [piLo] at h3
    norm_num [mb] at h1 h2 h3
    exact div_neg_of_neg_of_pos (by linarith only [h1, h2, h3]) (sq_pos_of_pos hmb_oo.1)
  have hm_gt : ma < maxPointB qLoB := by
    have hg := (deriv_jordanPhiB_pos_iff hq_pos hma_oo).mp hder_ma
    rw [← gB_maxPointB hq_mem] at hg
    by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with heq | hlt
    · rw [heq] at hg; exact lt_irrefl _ hg
    · exact (strictAntiOn_gB (maxPointB_mem_Ioo hq_mem) hma_oo hlt).asymm hg
  have hm_lt : maxPointB qLoB < mb := by
    have hg := (deriv_jordanPhiB_neg_iff hq_pos hmb_oo).mp hder_mb
    rw [← gB_maxPointB hq_mem] at hg
    by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with heq | hlt
    · rw [heq] at hg; exact lt_irrefl _ hg
    · exact (strictAntiOn_gB hmb_oo (maxPointB_mem_Ioo hq_mem) hlt).asymm hg
  obtain ⟨c, hc_oo, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiB qLoB)
    (fun t ↦ (sincNumer₁ t + (2 * t / Real.pi) ^ (qLoB + 1)) / t ^ 2) hm_gt
    ((continuousOn_jordanPhiB hq_pos).mono fun t ht ↦ hma_oo.1.le.trans ht.1)
    fun t ht ↦ hasDerivAt_jordanPhiB_x hq_pos.ne' (hma_oo.1.trans ht.1)
  have hslope_eq : jordanPhiB qLoB (maxPointB qLoB) - jordanPhiB qLoB ma =
      ((sincNumer₁ c + (2 * c / Real.pi) ^ (qLoB + 1)) / c ^ 2) * (maxPointB qLoB - ma) := by
    rw [hslope]; field_simp [(sub_pos.mpr hm_gt).ne']
  have hsn_c : sincNumer₁ c ≤ sincNumer₁ ma :=
    (strictAntiOn_sincNumer₁_Icc ⟨hma_oo.1.le, hma_oo.2.le⟩
      ⟨(hma_oo.1.trans hc_oo.1).le, (hc_oo.2.trans (maxPointB_mem_Ioo hq_mem).2).le⟩ hc_oo.1).le
  have hpow_c : (2 * c / Real.pi) ^ (qLoB + 1) ≤ (2 * mb / Real.pi) ^ (qLoB + 1) :=
    Real.rpow_le_rpow (div_pos (mul_pos two_pos (hma_oo.1.trans hc_oo.1)) Real.pi_pos).le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc_oo.2.trans hm_lt).le zero_le_two)
        Real.pi_pos.le) (by linarith)
  have hnum_pos : 0 ≤ sincNumer₁ ma + (2 * mb / Real.pi) ^ (qLoB + 1) := by
    rw [deriv_jordanPhiB_x hq_pos.ne' hma_oo.1] at hder_ma
    have hma_num := (div_pos_iff_of_pos_right (sq_pos_of_pos hma_oo.1)).mp hder_ma
    have hpow_m : (2 * ma / Real.pi) ^ (qLoB + 1) ≤ (2 * mb / Real.pi) ^ (qLoB + 1) :=
      Real.rpow_le_rpow (div_pos (mul_pos two_pos hma_oo.1) Real.pi_pos).le
        (div_le_div_of_nonneg_right (by norm_num [ma, mb]) Real.pi_pos.le) (by linarith)
    linarith
  have hder_c_le :
      (sincNumer₁ c + (2 * c / Real.pi) ^ (qLoB + 1)) / c ^ 2 ≤
        (sincNumer₁ ma + (2 * mb / Real.pi) ^ (qLoB + 1)) / ma ^ 2 := by
    have hc_pos := hma_oo.1.trans hc_oo.1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (add_le_add hsn_c hpow_c)
      ((inv_le_inv₀ (sq_pos_of_pos hc_pos) (sq_pos_of_pos hma_oo.1)).mpr
        (pow_le_pow_left₀ hma_oo.1.le hc_oo.1.le 2))
      (inv_nonneg.mpr (sq_pos_of_pos hc_pos).le) hnum_pos
  have hmax_le : jordanPhiB qLoB (maxPointB qLoB) ≤
      jordanPhiB qLoB ma +
        ((sincNumer₁ ma + (2 * mb / Real.pi) ^ (qLoB + 1)) / ma ^ 2) * (mb - ma) := by
    have hmul := mul_le_mul hder_c_le (by linarith : maxPointB qLoB - ma ≤ mb - ma)
      (sub_nonneg.mpr hm_gt.le) (div_nonneg hnum_pos (sq_nonneg ma))
    linarith [hslope_eq]
  have hphi_ub : jordanPhiB qLoB ma ≤ 612959717 / 100000000000 := by
    refine (show jordanPhiB qLoB ma ≤ sinPoly 7 ma / ma - 2 / piHi - 2 / (qLoB * piHi) +
        2 / piLo * (143746 / 155083 : ℝ) ^ 16 / qLoB by
      rw [jordanPhiB_eq_div_pi hq_pos.ne' hma_oo.1.le, Real.sinc_of_ne_zero hma_oo.1.ne']
      have hs1 := div_le_div_of_nonneg_right hsin_ma_hi.le hma_oo.1.le
      have hp := div_le_div_of_nonneg_right (mul_le_mul two_div_pi_ub hma_hi
        (Real.rpow_nonneg (div_pos (mul_pos two_pos hma_oo.1) Real.pi_pos).le _)
        (div_pos two_pos piLo_pos).le) hq_pos.le
      linarith only [hs1, two_div_pi_lb, two_div_mul_pi_lb hq_pos, hp]).trans ?_
    rw [sinPoly_seven_eq, sinPoly_six_eq, qLoB, piLo, piHi]; norm_num [ma]
  have hgrad_ub :
      (sincNumer₁ ma + (2 * mb / Real.pi) ^ (qLoB + 1)) / ma ^ 2 * (mb - ma) ≤
        7 / 25000000000 := by
    refine (show _ ≤ (ma * cosPoly 5 ma - sinPoly 6 ma +
        (2 * mb / piLo) * (22532 / 24309 : ℝ) ^ 16) / ma ^ 2 * (mb - ma) by
      rw [sincNumer₁_eq]
      have hnum_le : ma * Real.cos ma - Real.sin ma + (2 * mb / Real.pi) ^ (qLoB + 1) ≤
          ma * cosPoly 5 ma - sinPoly 6 ma + (2 * mb / piLo) * (22532 / 24309 : ℝ) ^ 16 := by
        linarith [mul_lt_mul_of_pos_left hcos_ma_hi hma_oo.1, hsin_ma_lo, hmb_pow_ub]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le (sq_nonneg ma))
        (by norm_num [ma, mb])).trans ?_
    rw [cosPoly_five_eq, sinPoly_six_eq, piLo]; norm_num [ma, mb]
  have hneg_lb : (306480669 / 50000000000 : ℝ) ≤ negEndB qLoB := by
    refine (show (306480669 / 50000000000 : ℝ) ≤ 2 / (qLoB * piHi) + 2 / piHi - 1 by
      rw [qLoB, piHi]; norm_num).trans ?_
    rw [negEndB_eq hq_pos]; linarith only [two_div_pi_lb, two_div_mul_pi_lb hq_pos]
  rw [gapB, maxValB]
  linarith only [hmax_le, hphi_ub, hgrad_ub, hneg_lb]

private lemma gapB_qHiB_neg : gapB qHiB < 0 := by
  let mstar : ℝ := 267 / 344
  have hq_mem : qHiB ∈ Ioo q1B 2 := ⟨qHiB_mem_Ioo.1, qHiB_mem_Ioo.2.trans q2B_lt_two⟩
  have hq_pos : 0 < qHiB := q1B_pos.trans hq_mem.1
  have hm_oo : mstar ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by norm_num [mstar], by linarith [Real.pi_gt_three]⟩
  have hsin_lo : sinPoly 6 mstar < Real.sin mstar := sinPoly_even_lt_sin 2 hm_oo.1
  have hphi_lb : (6129600387 / 1000000000000 : ℝ) ≤ jordanPhiB qHiB mstar := by
    refine (show (6129600387 / 1000000000000 : ℝ) ≤
        sinPoly 6 mstar / mstar - 2 / piLo - 2 / (qHiB * piLo) +
          2 / piHi * (108689 / 117261 : ℝ) ^ 16 / qHiB by
      rw [sinPoly_six_eq, qHiB, piLo, piHi]; norm_num [mstar]).trans ?_
    rw [jordanPhiB_eq_div_pi hq_pos.ne' hm_oo.1.le, Real.sinc_of_ne_zero hm_oo.1.ne']
    have hs1 := div_le_div_of_nonneg_right hsin_lo.le hm_oo.1.le
    have hp := div_le_div_of_nonneg_right (mul_le_mul two_div_pi_lb rpow_mstar_lower
      (by norm_num) (by positivity [Real.pi_pos])) hq_pos.le
    linarith only [hs1, two_div_pi_ub, two_div_mul_pi_ub hq_pos, hp]
  have hneg_ub : negEndB qHiB ≤ 6129600067 / 1000000000000 := by
    refine (show negEndB qHiB ≤ 2 / (qHiB * piLo) + 2 / piLo - 1 by
      rw [negEndB_eq hq_pos]; linarith only [two_div_pi_ub, two_div_mul_pi_ub hq_pos]).trans ?_
    rw [qHiB, piLo]; norm_num
  have hmax_ge : jordanPhiB qHiB mstar ≤ jordanPhiB qHiB (maxPointB qHiB) :=
    maxPointB_isMaxOn hq_mem hm_oo
  rw [gapB, maxValB]
  linarith only [hphi_lb, hmax_ge, hneg_ub]

private lemma negEndB_qHiB_gt : (0.0061296 : ℝ) < negEndB qHiB := by
  have hq_pos : 0 < qHiB := by rw [qHiB]; norm_num
  rw [negEndB_eq hq_pos]
  linarith only [two_div_pi_lb, two_div_mul_pi_lb hq_pos,
    (show (0.0061296 : ℝ) < 2 / (qHiB * piHi) + 2 / piHi - 1 by rw [qHiB, piHi]; norm_num)]

private lemma negEndB_qLoB_lt : negEndB qLoB < (0.0061297 : ℝ) := by
  have hq_pos : 0 < qLoB := by rw [qLoB]; norm_num
  rw [negEndB_eq hq_pos]
  linarith only [two_div_pi_ub, two_div_mul_pi_ub hq_pos,
    (show 2 / (qLoB * piLo) + 2 / piLo - 1 < (0.0061297 : ℝ) by rw [qLoB, piLo]; norm_num)]

private lemma coeffB_eq_inv_pi_rpow {q : ℝ} :
    coeffB q = 2 / (q * Real.pi) * (1 / Real.pi) ^ q := by
  rw [coeffB_apply, one_div, Real.inv_rpow Real.pi_pos.le,
    Real.rpow_add Real.pi_pos q 1, Real.rpow_one]; ring

private lemma coeffB_qLoB_lt : coeffB qLoB < (0.051416 : ℝ) := by
  have hq_pos : 0 < qLoB := by rw [qLoB]; norm_num
  have hmul := mul_le_mul (two_div_mul_pi_ub hq_pos) rpow_inv_pi_qLoB_upper
    (Real.rpow_nonneg (one_div_pos.mpr Real.pi_pos).le _) (by rw [qLoB, piLo]; norm_num)
  rw [← coeffB_eq_inv_pi_rpow] at hmul
  exact hmul.trans_lt (by rw [qLoB, piLo]; norm_num)

private lemma coeffB_qHiB_gt : (0.051415 : ℝ) < coeffB qHiB := by
  have hq_pos : 0 < qHiB := by rw [qHiB]; norm_num
  have hmul := mul_le_mul (two_div_mul_pi_lb hq_pos) rpow_inv_pi_qHiB_lower (by norm_num)
    (by positivity [hq_pos, Real.pi_pos])
  rw [← coeffB_eq_inv_pi_rpow] at hmul
  exact lt_of_lt_of_le (by rw [qHiB, piHi]; norm_num) hmul

private lemma bddAbove_abs_jordanPhiB {q : ℝ} (hq : 0 < q) :
    BddAbove ((fun x ↦ |jordanPhiB q x|) '' Ioo 0 (Real.pi / 2)) :=
  (isCompact_Icc.image_of_continuousOn
    (((continuousOn_jordanPhiB hq).mono fun (_ : ℝ) (hx : _ ∈ Icc 0 (Real.pi / 2)) ↦
      hx.1).abs)).bddAbove.mono (Set.image_mono Ioo_subset_Icc_self)

private lemma negEndB_le_supAbsError {q : ℝ} (hq : 0 < q) :
    |jordanPhiB q 0| ≤ supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q := by
  refine le_of_tendsto (tendsto_jordanPhiB_zero_right hq).abs ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
  exact abs_le_supAbsError (bddAbove_abs_jordanPhiB hq) hx

private lemma supAbsError_eq_of_gapB_zero {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo q1B q2B)
    (hgap : gapB q₀ = 0) :
    supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ = negEndB q₀ := by
  have hq_pos := q1B_pos.trans hq₀.1
  have hq2 : q₀ ∈ Ioo q1B 2 := ⟨hq₀.1, hq₀.2.trans q2B_lt_two⟩
  have hm := maxPointB_mem_Ioo hq2
  have heq : negEndB q₀ = maxValB q₀ := by rw [gapB] at hgap; linarith
  have hmax_pos : 0 < maxValB q₀ := jordanPhiB_maxPointB_pos hq2
  have hle : supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ ≤ negEndB q₀ := by
    refine supAbsError_le ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩ fun x hx ↦ ?_
    rw [abs_le]
    have hlow : jordanPhiB q₀ 0 ≤ jordanPhiB q₀ x := by
      rcases le_or_gt x (maxPointB q₀) with hxm | hmx
      · exact (strictMonoOn_jordanPhiB_Icc_maxPointB hq2
          (left_mem_Icc.mpr hm.1.le) ⟨hx.1.le, hxm⟩ hx.1).le
      · have hpi := strictAntiOn_jordanPhiB_maxPointB_Icc hq2
          ⟨hmx.le, hx.2.le⟩ (right_mem_Icc.mpr hm.2.le) hx.2
        rw [jordanPhiB_pi_div_two] at hpi
        have h1 : -jordanPhiB q₀ 0 = jordanPhiB q₀ (maxPointB q₀) := heq
        have h2 : 0 < jordanPhiB q₀ (maxPointB q₀) := hmax_pos
        linarith
    have hup : jordanPhiB q₀ x ≤ maxValB q₀ := maxPointB_isMaxOn hq2 hx
    rw [negEndB] at heq ⊢
    exact ⟨by linarith, by linarith⟩
  have hge : negEndB q₀ ≤ supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ := by
    calc negEndB q₀ = maxValB q₀ := heq
      _ = |jordanPhiB q₀ (maxPointB q₀)| := (abs_of_pos hmax_pos).symm
      _ ≤ supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiB hq_pos) hm
  exact le_antisymm hle hge

private lemma minimax_strict_of_gapB_zero {q₀ q : ℝ} (hq₀ : q₀ ∈ Ioo q1B q2B)
    (hgap : gapB q₀ = 0) (hq : q ∈ Ioi 0) (hne : q ≠ q₀) :
    supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ <
      supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q := by
  have hsup0 := supAbsError_eq_of_gapB_zero hq₀ hgap
  have hq2 : q₀ ∈ Ioo q1B 2 := ⟨hq₀.1, hq₀.2.trans q2B_lt_two⟩
  have hm₀ := maxPointB_mem_Ioo hq2
  have heq : negEndB q₀ = maxValB q₀ := by rw [gapB] at hgap; linarith
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · have h0_neg : jordanPhiB q 0 < 0 := jordanPhiB_zero_neg hq (hlt.trans hq₀.2)
    rw [hsup0]
    calc negEndB q₀ < negEndB q := strictAntiOn_negEndB hq (q1B_pos.trans hq₀.1) hlt
      _ = |jordanPhiB q 0| := by rw [negEndB, abs_of_neg h0_neg]
      _ ≤ supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q := negEndB_le_supAbsError hq
  · exact (hne rfl).elim
  · have hstrat := (increasinglyStratifiedOn_def jordanPhiB (Ioi 0)
      (Ioo 0 (Real.pi / 2))).mp jordanPhiB_increasinglyStratified
    rw [hsup0, heq]
    calc maxValB q₀ < jordanPhiB q (maxPointB q₀) :=
          hstrat (maxPointB q₀) hm₀ (q1B_pos.trans hq₀.1) hq hgt
      _ ≤ |jordanPhiB q (maxPointB q₀)| := le_abs_self _
      _ ≤ supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiB hq) hm₀

private lemma Ioo_pi_div_two_nonempty : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma bddBelow_supAbsError_image :
    BddBelow (supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) '' Ioi 0) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩
         exact supAbsError_nonneg Ioo_pi_div_two_nonempty (bddAbove_abs_jordanPhiB hq)⟩

private lemma isMinimaxApproximantOn_of_gapB_zero {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo q1B q2B)
    (hgap : gapB q₀ = 0) :
    IsMinimaxApproximantOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ := by
  have hq₀_pos : 0 < q₀ := q1B_pos.trans hq₀.1
  rw [isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty]
  refine ⟨hq₀_pos, fun q hq ↦ bddAbove_abs_jordanPhiB hq, le_antisymm
    (csInf_le bddBelow_supAbsError_image ⟨q₀, hq₀_pos, rfl⟩)
    (le_csInf ⟨supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀, q₀, hq₀_pos, rfl⟩ ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  by_cases heq : q = q₀
  · rw [heq]
  · exact (minimax_strict_of_gapB_zero hq₀ hgap hq heq).le

private lemma supAbsError_le_of_isMinimax {q q' : ℝ} (hq : 0 < q)
    (hmin : IsMinimaxApproximantOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) q') :
    supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q' ≤
      supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q := by
  rw [← ((isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty).mp hmin).2.2]
  exact csInf_le bddBelow_supAbsError_image ⟨q, hq, rfl⟩

private lemma equioscillation_witness : ∃ q₀ ∈ Ioo qLoB qHiB, gapB q₀ = 0 :=
  intermediate_value_Ioo' (by rw [qLoB, qHiB]; norm_num)
    (continuousOn_gapB.mono fun q hq ↦
      ⟨qLoB_mem_Ioo.1.trans_le hq.1, hq.2.trans_lt qHiB_mem_Ioo.2⟩)
    ⟨gapB_qHiB_neg, gapB_qLoB_pos⟩

private lemma equioscillation_of_gapB_zero {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo q1B q2B)
    (hgap : gapB q₀ = 0) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiB q₀) (Ioo 0 (Real.pi / 2)) m ∧
      |jordanPhiB q₀ 0| = |jordanPhiB q₀ m| := by
  have hq₀2 : q₀ ∈ Ioo q1B 2 := ⟨hq₀.1, hq₀.2.trans q2B_lt_two⟩
  refine ⟨maxPointB q₀, maxPointB_mem_Ioo hq₀2, maxPointB_isMaxOn hq₀2, ?_⟩
  rw [abs_of_neg (jordanPhiB_zero_neg (q1B_pos.trans hq₀.1) hq₀.2),
    abs_of_pos (jordanPhiB_maxPointB_pos hq₀2)]
  rw [gapB, negEndB, maxValB] at hgap; linarith

private lemma gapB_eq_zero_of_equioscillation {q : ℝ} (hq : q ∈ Ioo q1B q2B)
    (heq : ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiB q) (Ioo 0 (Real.pi / 2)) m ∧ |jordanPhiB q 0| = |jordanPhiB q m|) :
    gapB q = 0 := by
  obtain ⟨m, hm_oo, hmax, habs⟩ := heq
  have hq2 : q ∈ Ioo q1B 2 := ⟨hq.1, hq.2.trans q2B_lt_two⟩
  have hm_eq : m = maxPointB q := by
    obtain ⟨m'', _, hm''_uniq⟩ := existsUnique_isMaxOn_jordanPhiB ⟨hq.1, hq.2.le⟩
    exact (hm''_uniq m ⟨hm_oo, hmax⟩).trans
      (hm''_uniq (maxPointB q) ⟨maxPointB_mem_Ioo hq2, maxPointB_isMaxOn hq2⟩).symm
  subst hm_eq
  rw [abs_of_neg (jordanPhiB_zero_neg (q1B_pos.trans hq.1) hq.2),
    abs_of_pos (jordanPhiB_maxPointB_pos hq2)] at habs
  rw [gapB, negEndB, maxValB]; linarith

/-- Existence and uniqueness of the equioscillation parameter `q₀ ∈ (q1B, q2B)`. -/
theorem existsUnique_equioscillation_jordanPhiB :
    ∃! q₀ ∈ Ioo q1B q2B,
      ∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMaxOn (jordanPhiB q₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiB q₀ 0| = |jordanPhiB q₀ m| := by
  obtain ⟨q₀, hq₀_lohi, hgap₀⟩ := equioscillation_witness
  have hq₀_oo : q₀ ∈ Ioo q1B q2B :=
    ⟨qLoB_mem_Ioo.1.trans hq₀_lohi.1, hq₀_lohi.2.trans qHiB_mem_Ioo.2⟩
  refine ⟨q₀, ⟨hq₀_oo, equioscillation_of_gapB_zero hq₀_oo hgap₀⟩, ?_⟩
  rintro q' ⟨hq'_oo, heq'⟩
  have hgap' := gapB_eq_zero_of_equioscillation hq'_oo heq'
  rcases lt_trichotomy q' q₀ with hlt | rfl | hgt
  · linarith [strictAntiOn_gapB hq'_oo hq₀_oo hlt]
  · rfl
  · linarith [strictAntiOn_gapB hq₀_oo hq'_oo hgt]

/-- Existence and uniqueness of the minimax approximant of `jordanPhiB` over `(0, ∞)` on
`(0, π / 2)`. -/
theorem existsUnique_minimax_jordanPhiB :
    ∃! q₀ ∈ Ioi 0, IsMinimaxApproximantOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ := by
  obtain ⟨q₀, hq₀_lohi, hgap₀⟩ := equioscillation_witness
  have hq₀_oo : q₀ ∈ Ioo q1B q2B :=
    ⟨qLoB_mem_Ioo.1.trans hq₀_lohi.1, hq₀_lohi.2.trans qHiB_mem_Ioo.2⟩
  have hq₀_pos : 0 < q₀ := q1B_pos.trans hq₀_oo.1
  refine ⟨q₀, ⟨hq₀_pos, isMinimaxApproximantOn_of_gapB_zero hq₀_oo hgap₀⟩, ?_⟩
  rintro q' ⟨hq'_pos, hmin'⟩
  by_contra hne
  linarith [minimax_strict_of_gapB_zero hq₀_oo hgap₀ hq'_pos hne,
    supAbsError_le_of_isMinimax hq₀_pos hmin']

/-- Existence, uniqueness, minimax optimality, and certified decimal enclosures for the
equioscillation exponent `q₀ ∈ (q1B, q2B)`, the minimax error
`supAbsError jordanPhiB (Ioo 0 (π / 2)) q₀`, and the coefficient `coeffB q₀`. -/
theorem statementB_part_v :
    ∃! q₀ ∈ Ioo q1B q2B,
      (∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMaxOn (jordanPhiB q₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiB q₀ 0| = |jordanPhiB q₀ m|) ∧
      IsMinimaxApproximantOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ ∧
      (1.72287 : ℝ) < q₀ ∧ q₀ < 1.72288 ∧
      (0.0061296 : ℝ) < supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ ∧
      supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ < 0.0061297 ∧
      (0.051415 : ℝ) < coeffB q₀ ∧ coeffB q₀ < 0.051416 := by
  obtain ⟨q₀, hq₀_lohi, hgap₀⟩ := equioscillation_witness
  have hq₀_oo : q₀ ∈ Ioo q1B q2B :=
    ⟨qLoB_mem_Ioo.1.trans hq₀_lohi.1, hq₀_lohi.2.trans qHiB_mem_Ioo.2⟩
  have hq₀_pos : 0 < q₀ := q1B_pos.trans hq₀_oo.1
  have hsup0 := supAbsError_eq_of_gapB_zero hq₀_oo hgap₀
  have hd_lo : (0.0061296 : ℝ) < supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ := by
    rw [hsup0]
    exact negEndB_qHiB_gt.trans
      (strictAntiOn_negEndB hq₀_pos (q1B_pos.trans qHiB_mem_Ioo.1) hq₀_lohi.2)
  have hd_hi : supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ < (0.0061297 : ℝ) := by
    rw [hsup0]
    exact (strictAntiOn_negEndB (q1B_pos.trans qLoB_mem_Ioo.1)
      hq₀_pos hq₀_lohi.1).trans negEndB_qLoB_lt
  refine ⟨q₀, ⟨hq₀_oo, equioscillation_of_gapB_zero hq₀_oo hgap₀,
    isMinimaxApproximantOn_of_gapB_zero hq₀_oo hgap₀,
    (by rw [qLoB]; norm_num : (1.72287 : ℝ) < qLoB).trans hq₀_lohi.1,
    hq₀_lohi.2.trans (by rw [qHiB]; norm_num : qHiB < (1.72288 : ℝ)),
    hd_lo, hd_hi,
    coeffB_qHiB_gt.trans (strictAntiOn_coeffB hq₀_pos (q1B_pos.trans qHiB_mem_Ioo.1) hq₀_lohi.2),
    (strictAntiOn_coeffB (q1B_pos.trans qLoB_mem_Ioo.1) hq₀_pos hq₀_lohi.1).trans coeffB_qLoB_lt⟩,
    ?_⟩
  rintro q' ⟨hq'_oo, heq', _⟩
  exact existsUnique_equioscillation_jordanPhiB.unique ⟨hq'_oo, heq'⟩
    ⟨hq₀_oo, equioscillation_of_gapB_zero hq₀_oo hgap₀⟩

end Papers.arxiv_2403_19693
