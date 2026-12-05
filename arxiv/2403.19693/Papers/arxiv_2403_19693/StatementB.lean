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

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lower-Branch Jordan-Type Family

This module formalizes the lower-branch Jordan-type inequalities, critical-point monotonicity,
unique interior maximum, and unique interior zero for `jordanPhiB` on `(0, π / 2)` from Miloš
Mićović and Branko Malešević, *"Jordan-Type Inequalities and Stratification"*
(`arXiv:2403.19693v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.q1B`, `Papers.arxiv_2403_19693.q2B`: sharp exponent thresholds
  `π ^ 2 / 4 - 1` and `2 / (π - 2)`.
* `Papers.arxiv_2403_19693.gB`, `Papers.arxiv_2403_19693.strictAntiOn_gB`,
  `Papers.arxiv_2403_19693.tendsto_gB_pi_div_two_left`,
  `Papers.arxiv_2403_19693.tendsto_gB_zero_right`: critical-point exponent quotient `gB` on
  `(0, π / 2)`, its strict anti-monotonicity via monotone L'Hôpital's rule, and endpoint limits.
* `Papers.arxiv_2403_19693.statementB_part_i`, `Papers.arxiv_2403_19693.statementB_q1_best`:
  upper bounds for `0 < q ≤ q1B` and best-possible witness for `q > q1B`.
* `Papers.arxiv_2403_19693.statementB_part_iv`, `Papers.arxiv_2403_19693.maxPointB`:
  unique interior global and local maximum on `(0, π / 2)` for `q ∈ (q1B, q2B]`.
* `Papers.arxiv_2403_19693.statementB_part_iii`, `Papers.arxiv_2403_19693.statementB_q2_best`:
  lower bounds for `q ≥ q2B` and best-possible witness for `0 < q < q2B`.
* `Papers.arxiv_2403_19693.statementB_part_ii`: unique interior root and sign separation for
  `q ∈ (q1B, q2B)`.

## Source correspondence

* `arXiv.TeX`:
  - Statement 2 (`\label{Statement_B}`, parts (i)–(iv), lines 806–870; proof lines 912–1034).
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Exponent Thresholds -/

/-- Lower critical exponent `π ^ 2 / 4 - 1` for the lower-branch Jordan-type family. -/
noncomputable def q1B : ℝ := Real.pi ^ 2 / 4 - 1

/-- Definitional unfolding of `q1B`. -/
theorem q1B_def : q1B = Real.pi ^ 2 / 4 - 1 := by rw [q1B]

/-- Upper critical exponent `2 / (π - 2)` for the lower-branch Jordan-type family. -/
noncomputable def q2B : ℝ := 2 / (Real.pi - 2)

/-- Definitional unfolding of `q2B`. -/
theorem q2B_def : q2B = 2 / (Real.pi - 2) := by rw [q2B]

/-- `1 < q1B`. -/
theorem one_lt_q1B : 1 < q1B := by rw [q1B_def]; exact one_lt_pi_sq_div_four_sub_one

/-- `0 < q1B`. -/
theorem q1B_pos : 0 < q1B := zero_lt_one.trans one_lt_q1B

/-- `q1B < q2B`. -/
theorem q1B_lt_q2B : q1B < q2B := by
  rw [q1B_def, q2B_def]; exact pi_sq_div_four_sub_one_lt_two_div_pi_sub_two

/-- `0 < q2B`. -/
theorem q2B_pos : 0 < q2B := q1B_pos.trans q1B_lt_q2B

/-- `q2B < 2`. -/
theorem q2B_lt_two : q2B < 2 := by rw [q2B_def]; exact two_div_pi_sub_two_lt_two

/-! ### Sinc Numerator Identity and Critical-Point Quotient -/

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

private lemma sin_sub_mul_cos_pos {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin x - x * Real.cos x := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · simp
  · have hneg := sincNumer₁_neg_of_mem_Ioo ⟨hx.1, hlt⟩
    rw [sincNumer₁_eq] at hneg
    linarith

private lemma hasDerivAt_sin_sub_mul_cos (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
  convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)) using 1
  ring

/-- Normalized expansion of `jordanPhiB q x` in powers of `2 * x / π` for `q ≠ 0` and `0 ≤ x`. -/
theorem jordanPhiB_eq_div_pi {q x : ℝ} (hq : q ≠ 0) (hx : 0 ≤ x) :
    jordanPhiB q x =
      Real.sinc x - 2 / Real.pi - 2 / (q * Real.pi) +
        2 / Real.pi * (2 * x / Real.pi) ^ q / q := by
  have hpi := Real.pi_pos
  have hpiq : Real.pi ^ q ≠ 0 := (Real.rpow_pos_of_pos hpi q).ne'
  have hp1 : Real.pi ^ (q + 1) = Real.pi ^ q * Real.pi :=
    (Real.rpow_add hpi q 1).trans (by rw [Real.rpow_one])
  have hp2 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 :=
    (Real.rpow_add two_pos q 1).trans (by rw [Real.rpow_one])
  have hp3 : (2 * x / Real.pi) ^ q = 2 ^ q * x ^ q / Real.pi ^ q := by
    rw [Real.div_rpow (by positivity) hpi.le q, Real.mul_rpow (z := q) zero_le_two hx]
  rw [jordanPhiB_eq hq hx, hp1, hp2, hp3]
  field_simp [hq, hpi.ne', hpiq]

/-- At `x = 0`, `jordanPhiB q 0 < 0` whenever `0 < q < q2B`. -/
theorem jordanPhiB_zero_neg {q : ℝ} (hq0 : 0 < q) (hq2 : q < q2B) :
    jordanPhiB q 0 < 0 := by
  rw [jordanPhiB_zero hq0]
  have hpi_sub : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hq_mul : q * (Real.pi - 2) < 2 := by
    rw [q2B_def] at hq2
    exact (lt_div_iff₀ hpi_sub).mp hq2
  have heq : 1 - 2 / Real.pi - 2 / (q * Real.pi) = (q * (Real.pi - 2) - 2) / (q * Real.pi) := by
    field_simp [hq0.ne', Real.pi_pos.ne']
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos hq0 Real.pi_pos)

/-- Critical-point exponent quotient
`gB x = log (2 * x / (π * (sin x - x * cos x))) / log (π / (2 * x))`. -/
noncomputable def gB (x : ℝ) : ℝ :=
  Real.log (2 * x / (Real.pi * (Real.sin x - x * Real.cos x))) /
    Real.log (Real.pi / (2 * x))

/-- Definitional unfolding of `gB`. -/
theorem gB_def :
    gB = fun x ↦
      Real.log (2 * x / (Real.pi * (Real.sin x - x * Real.cos x))) /
        Real.log (Real.pi / (2 * x)) := by
  ext x; rw [gB]

/-- Evaluation formula for `gB`. -/
@[simp]
theorem gB_apply (x : ℝ) :
    gB x =
      Real.log (2 * x / (Real.pi * (Real.sin x - x * Real.cos x))) /
        Real.log (Real.pi / (2 * x)) := by
  rw [gB]

private noncomputable def f1B (x : ℝ) : ℝ :=
  Real.log (2 * x / (Real.pi * (Real.sin x - x * Real.cos x)))

private noncomputable def f2B (x : ℝ) : ℝ := Real.log (Real.pi / (2 * x))

private noncomputable def hB (x : ℝ) : ℝ :=
  (x * Real.cos x + x ^ 2 * Real.sin x - Real.sin x) / (Real.sin x - x * Real.cos x)

private noncomputable def h1B (x : ℝ) : ℝ :=
  x * Real.cos x * Real.sin x - 2 * Real.sin x ^ 2 + x ^ 2

private lemma h1B_pos {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : 0 < h1B x := by
  have h2x : 0 < 2 * x := mul_pos two_pos hx.1
  have hcos := maclaurin6_lt_cos h2x
  have hsin := maclaurin7_lt_sin h2x
  have hdouble : h1B x = Real.cos (2 * x) + 1 / 2 * x * Real.sin (2 * x) + x ^ 2 - 1 := by
    rw [h1B, Real.cos_two_mul, Real.sin_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  have hmul := mul_lt_mul_of_pos_left hsin (by positivity [hx.1])
  have hpoly : -(4 / 315 : ℝ) * x ^ 8 + (2 / 45 : ℝ) * x ^ 6 < h1B x := by
    rw [hdouble]; nlinarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hx_lt : x < 1.575 := by linarith [hx.2]
  have hfac : (0 : ℝ) < 7 - 2 * x ^ 2 := by nlinarith [hx.1]
  have hp_pos : 0 < -(4 / 315 : ℝ) * x ^ 8 + (2 / 45 : ℝ) * x ^ 6 := by
    calc (0 : ℝ) < (2 / 315 : ℝ) * x ^ 6 * (7 - 2 * x ^ 2) := by positivity [hx.1]
      _ = -(4 / 315 : ℝ) * x ^ 8 + (2 / 45 : ℝ) * x ^ 6 := by ring
  exact hp_pos.trans hpoly

private lemma hasDerivAt_f1B {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    HasDerivAt f1B
      ((Real.sin x - x * Real.cos x - x ^ 2 * Real.sin x) /
        (x * (Real.sin x - x * Real.cos x))) x := by
  have hx0 := hx.1.ne'
  have hpi := Real.pi_pos.ne'
  have hD := (sin_sub_mul_cos_pos hx).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have hden := (hasDerivAt_sin_sub_mul_cos x).const_mul Real.pi
  have hquot := hnum.fun_div hden (mul_ne_zero hpi hD)
  refine (hquot.log (div_ne_zero (mul_ne_zero two_pos.ne' hx0)
    (mul_ne_zero hpi hD))).congr_deriv ?_
  field_simp [hx0, hpi, hD]

private lemma hasDerivAt_f2B {x : ℝ} (hx : 0 < x) : HasDerivAt f2B (-(1 / x)) x := by
  have hx0 := hx.ne'
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have hquot := (hasDerivAt_const x Real.pi).fun_div hden (mul_ne_zero two_pos.ne' hx0)
  refine (hquot.log (div_ne_zero Real.pi_pos.ne' (mul_ne_zero two_pos.ne' hx0))).congr_deriv ?_
  field_simp [hx0, Real.pi_pos.ne']; ring

private lemma hasDerivAt_hB {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    HasDerivAt hB (-x * h1B x / (Real.sin x - x * Real.cos x) ^ 2) x := by
  have hD := (sin_sub_mul_cos_pos hx).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cos t + t ^ 2 * Real.sin t - Real.sin t)
      (x * Real.sin x + x ^ 2 * Real.cos x) x := by
    have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
    have h2 := (hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sin x)
    convert (h1.add h2).sub (Real.hasDerivAt_sin x) using 1; ring
  refine (hnum.fun_div (hasDerivAt_sin_sub_mul_cos x) hD).congr_deriv ?_
  have hsc : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  rw [h1B]
  congr 1
  calc (x * Real.sin x + x ^ 2 * Real.cos x) * (Real.sin x - x * Real.cos x) -
        (x * Real.cos x + x ^ 2 * Real.sin x - Real.sin x) * (x * Real.sin x)
      = -x * (x * Real.cos x * Real.sin x - 2 * Real.sin x ^ 2 +
          x ^ 2 * (Real.cos x ^ 2 + Real.sin x ^ 2)) := by ring
    _ = -x * (x * Real.cos x * Real.sin x - 2 * Real.sin x ^ 2 + x ^ 2) := by rw [hsc, mul_one]

private lemma strictAntiOn_hB : StrictAntiOn hB (Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hasDerivAt_hB ⟨hx.1, hx.2.le⟩).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_hB ⟨hx.1, hx.2.le⟩).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx.1) (h1B_pos hx))
    (sq_pos_of_pos (sin_sub_mul_cos_pos ⟨hx.1, hx.2.le⟩))

/-- Continuity of `gB` on `(0, π / 2)`. -/
theorem continuousOn_gB : ContinuousOn gB (Ioo 0 (Real.pi / 2)) := fun x hx ↦ by
  have hlog : 0 < Real.log (Real.pi / (2 * x)) :=
    Real.log_pos ((one_lt_div (mul_pos two_pos hx.1)).mpr (by linarith [hx.2]))
  exact ((hasDerivAt_f1B ⟨hx.1, hx.2.le⟩).continuousAt.div (hasDerivAt_f2B hx.1).continuousAt
    hlog.ne').continuousWithinAt

private lemma f1B_tendsto_pi_div_two : Tendsto f1B (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  have h0 : f1B (Real.pi / 2) = 0 := by
    have ha : 2 * (Real.pi / 2) / (Real.pi * (Real.sin (Real.pi / 2) -
        Real.pi / 2 * Real.cos (Real.pi / 2))) = 1 := by
      simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero, mul_one]
      field_simp [Real.pi_pos.ne']
    rw [f1B, ha, Real.log_one]
  rw [← h0]
  exact (hasDerivAt_f1B ⟨Real.pi_div_two_pos, le_rfl⟩).continuousAt.continuousWithinAt

private lemma f2B_tendsto_pi_div_two : Tendsto f2B (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  have h0 : f2B (Real.pi / 2) = 0 := by
    have ha : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_pos.ne']
    rw [f2B, ha, Real.log_one]
  rw [← h0]
  exact (hasDerivAt_f2B Real.pi_div_two_pos).continuousAt.continuousWithinAt

private lemma f1_div_f2_eq_hB {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ((Real.sin x - x * Real.cos x - x ^ 2 * Real.sin x) /
        (x * (Real.sin x - x * Real.cos x))) / (-(1 / x)) = hB x := by
  have hD := (sin_sub_mul_cos_pos ⟨hx.1, hx.2.le⟩).ne'
  rw [hB]; field_simp [hx.1.ne', hD]; ring

/-- Strict anti-monotonicity of `gB` on `(0, π / 2)`. -/
theorem strictAntiOn_gB : StrictAntiOn gB (Ioo 0 (Real.pi / 2)) := by
  have hanti : StrictAntiOn (fun x ↦ f1B x / f2B x) (Ioo 0 (Real.pi / 2)) :=
    strictAntiOn_div_of_tendsto_right
      (fun x hx ↦ (hasDerivAt_f1B ⟨hx.1, hx.2.le⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_f2B hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_f1B ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hasDerivAt_f2B hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hasDerivAt_f2B hx.1).deriv]
        exact neg_ne_zero.mpr (one_div_ne_zero hx.1.ne'))
      f1B_tendsto_pi_div_two f2B_tendsto_pi_div_two fun x hx y hy hxy ↦ by
        dsimp only
        rw [(hasDerivAt_f1B ⟨hx.1, hx.2.le⟩).deriv, (hasDerivAt_f2B hx.1).deriv,
          (hasDerivAt_f1B ⟨hy.1, hy.2.le⟩).deriv, (hasDerivAt_f2B hy.1).deriv,
          f1_div_f2_eq_hB hx, f1_div_f2_eq_hB hy]
        exact strictAntiOn_hB hx hy hxy
  simpa [gB_def, f1B, f2B] using hanti

/-- Left limit of `gB` at `π / 2` equals `q1B = π ^ 2 / 4 - 1`. -/
theorem tendsto_gB_pi_div_two_left : Tendsto gB (𝓝[<] (Real.pi / 2)) (𝓝 q1B) := by
  have hhB_tend : Tendsto hB (𝓝[<] (Real.pi / 2)) (𝓝 q1B) := by
    have hval : hB (Real.pi / 2) = q1B := by
      simp only [hB, Real.cos_pi_div_two, mul_zero, zero_add, Real.sin_pi_div_two, mul_one,
        sub_zero, div_one, q1B_def]
      ring
    rw [← hval]
    exact (hasDerivAt_hB ⟨Real.pi_div_two_pos, le_rfl⟩).continuousAt.continuousWithinAt
  have hlhop := HasDerivAt.lhopital_zero_left_on_Ioo Real.pi_div_two_pos
    (fun x hx ↦ hasDerivAt_f1B ⟨hx.1, hx.2.le⟩) (fun x hx ↦ hasDerivAt_f2B hx.1)
    (fun x hx ↦ neg_ne_zero.mpr (one_div_ne_zero hx.1.ne'))
    f1B_tendsto_pi_div_two f2B_tendsto_pi_div_two
    (hhB_tend.congr' (by filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with x hx
                         exact (f1_div_f2_eq_hB hx).symm))
  simpa [gB_def, f1B, f2B] using hlhop

private lemma sin_sub_mul_cos_lower {x : ℝ} (hx : 0 < x) :
    x ^ 3 / 3 - x ^ 5 / 30 < Real.sin x - x * Real.cos x := by
  let ψ : ℝ → ℝ := fun t ↦ (Real.sin t - t * Real.cos t) - (t ^ 3 / 3 - t ^ 5 / 30)
  have hd : ∀ t : ℝ, HasDerivAt ψ (t * (Real.sin t - (t - t ^ 3 / 6))) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 5 / 30) (t ^ 2 - t ^ 4 / 6) t := by
      convert ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 5 t).div_const 30) using 1
      ring
    convert (hasDerivAt_sin_sub_mul_cos t).sub h2 using 1; ring
  have hmono : StrictMonoOn ψ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have hsin2 := sinPoly_even_lt_sin 0 ht
    rw [Nat.mul_zero, zero_add, sinPoly_succ, sinPoly_succ, sinPoly_zero] at hsin2
    norm_num at hsin2
    exact mul_pos ht (by linarith)
  simpa [ψ] using hmono self_mem_Ici hx.le hx

/-- Right limit of `gB` at `0` equals `2`. -/
theorem tendsto_gB_zero_right : Tendsto gB (𝓝[>] 0) (𝓝 2) := by
  have hpi := Real.pi_pos
  have h_eq : ∀ᶠ x in 𝓝[>] 0,
      gB x = 2 + Real.log (8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x))) /
        Real.log (Real.pi / (2 * x)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
    have hD_pos : 0 < Real.sin x - x * Real.cos x := sin_sub_mul_cos_pos ⟨hx.1, hx.2.le⟩
    have hprod : 2 * x / (Real.pi * (Real.sin x - x * Real.cos x)) =
        (Real.pi / (2 * x)) ^ 2 *
          (8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x))) := by
      field_simp [hx.1.ne', hpi.ne', hD_pos.ne']; ring
    have hlog_pos : 0 < Real.log (Real.pi / (2 * x)) :=
      Real.log_pos ((one_lt_div (mul_pos two_pos hx.1)).mpr (by linarith [hx.2]))
    rw [gB_apply, hprod, Real.log_mul (by positivity [hx.1]) (by positivity [hx.1, hD_pos]),
      Real.log_pow]
    push_cast; field_simp [hlog_pos.ne']
  have h_bound : ∀ᶠ x in 𝓝[>] 0,
      |Real.log (8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x)))| ≤
        |Real.log (24 / Real.pi ^ 3)| + |Real.log (80 / (3 * Real.pi ^ 3))| := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hup : Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
      have h1 := (sincNumer₁_bounds hx.1.le (hx.2.le.trans (by linarith [Real.pi_gt_three]))).1
      rw [sincNumer₁_eq] at h1; linarith
    have hlo : 3 / 10 * x ^ 3 < Real.sin x - x * Real.cos x := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc 3 / 10 * x ^ 3 = x ^ 3 * (1 / 3 - 1 / 30) := by ring
        _ ≤ x ^ 3 * (1 / 3 - x ^ 2 / 30) := by gcongr; exact pow_pos hx.1 3 |>.le
        _ = x ^ 3 / 3 - x ^ 5 / 30 := by ring
        _ < Real.sin x - x * Real.cos x := sin_sub_mul_cos_lower hx.1
    have hD : 0 < Real.sin x - x * Real.cos x := by linarith [pow_pos hx.1 3]
    have hpi3 : 0 < Real.pi ^ 3 := pow_pos hpi 3
    have hq_lo :
        24 / Real.pi ^ 3 ≤ 8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x)) := by
      rw [div_le_div_iff₀ hpi3 (mul_pos hpi3 hD)]; nlinarith
    have hq_hi :
        8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x)) ≤ 80 / (3 * Real.pi ^ 3) := by
      rw [div_le_div_iff₀ (mul_pos hpi3 hD) (by positivity)]; nlinarith
    have hlog1 := Real.log_le_log (by positivity) hq_lo
    have hlog2 := Real.log_le_log (by positivity [hx.1]) hq_hi
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (24 / Real.pi ^ 3)),
        abs_nonneg (Real.log (80 / (3 * Real.pi ^ 3)))],
      by linarith [le_abs_self (Real.log (80 / (3 * Real.pi ^ 3))),
        abs_nonneg (Real.log (24 / Real.pi ^ 3))]⟩
  let C : ℝ := |Real.log (24 / Real.pi ^ 3)| + |Real.log (80 / (3 * Real.pi ^ 3))|
  have htend_log : Tendsto (fun x : ℝ ↦ Real.log (Real.pi / (2 * x))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp ((Tendsto.const_mul_atTop Real.pi_div_two_pos
      tendsto_inv_nhdsGT_zero).congr fun x ↦ by ring)
  have htend_rem :
      Tendsto (fun x : ℝ ↦
        Real.log (8 * x ^ 3 / (Real.pi ^ 3 * (Real.sin x - x * Real.cos x))) /
          Real.log (Real.pi / (2 * x))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ C / Real.log (Real.pi / (2 * x))) ?_
      ((tendsto_const_nhds (x := C)).div_atTop htend_log)
    filter_upwards [h_bound, Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hbx hx
    have hlog_pos : 0 < Real.log (Real.pi / (2 * x)) :=
      Real.log_pos ((one_lt_div (mul_pos two_pos hx.1)).mpr (by linarith [hx.2]))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right hbx hlog_pos.le
  simpa using (tendsto_const_nhds.add htend_rem).congr' (h_eq.mono fun _ hx ↦ hx.symm)

/-- Lower bound `q1B < gB x` for every `x ∈ (0, π / 2)`. -/
theorem q1B_lt_gB_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : q1B < gB x := by
  obtain ⟨y, hxy, hypi⟩ := exists_between hx.2
  have hy : y ∈ Ioo 0 (Real.pi / 2) := ⟨hx.1.trans hxy, hypi⟩
  have hle : q1B ≤ gB y := by
    refine le_of_tendsto tendsto_gB_pi_div_two_left ?_
    filter_upwards [Ioo_mem_nhdsLT hypi] with z hz
    exact (strictAntiOn_gB hy ⟨hx.1.trans (hxy.trans hz.1), hz.2⟩ hz.1).le
  exact hle.trans_lt (strictAntiOn_gB hx hy hxy)

/-- Upper bound `gB x < 2` for every `x ∈ (0, π / 2)`. -/
theorem gB_lt_two_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : gB x < 2 := by
  obtain ⟨y, hy0, hyx⟩ := exists_between hx.1
  have hy : y ∈ Ioo 0 (Real.pi / 2) := ⟨hy0, hyx.trans hx.2⟩
  have hle : gB y ≤ 2 := by
    refine ge_of_tendsto tendsto_gB_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with z hz
    exact (strictAntiOn_gB ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2).le
  exact (strictAntiOn_gB hy hx hyx).trans_le hle

/-- Derivative formula for `jordanPhiB q` on `(0, ∞)` when `q ≠ 0`. -/
theorem deriv_jordanPhiB_x {q x : ℝ} (hq : q ≠ 0) (hx : 0 < x) :
    deriv (jordanPhiB q) x = (sincNumer₁ x + (2 * x / Real.pi) ^ (q + 1)) / x ^ 2 :=
  (hasDerivAt_jordanPhiB_x hq hx).deriv

private lemma deriv_jordanPhiB_sign_iff {q x : ℝ} (hq : 0 < q) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    (0 < deriv (jordanPhiB q) x ↔ q < gB x) ∧
    (deriv (jordanPhiB q) x = 0 ↔ gB x = q) ∧
    (deriv (jordanPhiB q) x < 0 ↔ gB x < q) := by
  have hD := sin_sub_mul_cos_pos ⟨hx.1, hx.2.le⟩
  have hbase : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx.1) Real.pi_pos
  have hlog_pos : 0 < Real.log (Real.pi / (2 * x)) :=
    Real.log_pos ((one_lt_div (mul_pos two_pos hx.1)).mpr (by linarith [hx.2]))
  have hlog_neg : Real.log (2 * x / Real.pi) = -Real.log (Real.pi / (2 * x)) := by
    rw [← inv_div Real.pi (2 * x), Real.log_inv]
  have hsn : sincNumer₁ x = -(Real.sin x - x * Real.cos x) := by rw [sincNumer₁_eq]; ring
  have harg : Real.sin x - x * Real.cos x =
      (2 * x / Real.pi) / (2 * x / (Real.pi * (Real.sin x - x * Real.cos x))) := by
    field_simp [hx.1.ne', Real.pi_pos.ne', hD.ne']
  have hlog_D : Real.log (Real.sin x - x * Real.cos x) =
      -Real.log (Real.pi / (2 * x)) -
        Real.log (2 * x / (Real.pi * (Real.sin x - x * Real.cos x))) := by
    conv_lhs => rw [harg]
    rw [Real.log_div hbase.ne' (by positivity [hx.1]), hlog_neg]
  have hdiff : Real.log ((2 * x / Real.pi) ^ (q + 1)) - Real.log (Real.sin x - x * Real.cos x) =
      (gB x - q) * Real.log (Real.pi / (2 * x)) := by
    rw [Real.log_rpow hbase, hlog_neg, hlog_D, gB_apply]; field_simp [hlog_pos.ne']; ring
  have hpos_pow : 0 < (2 * x / Real.pi) ^ (q + 1) := Real.rpow_pos_of_pos hbase (q + 1)
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have hnum_eq : sincNumer₁ x + (2 * x / Real.pi) ^ (q + 1) =
      (2 * x / Real.pi) ^ (q + 1) - (Real.sin x - x * Real.cos x) := by rw [hsn]; ring
  rw [deriv_jordanPhiB_x hq.ne' hx.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hx2, hnum_eq, sub_pos, ← Real.log_lt_log_iff hD hpos_pow,
      ← sub_pos, hdiff, mul_pos_iff_of_pos_right hlog_pos, sub_pos]
  · rw [div_eq_zero_iff, or_iff_left hx2.ne', hnum_eq, sub_eq_zero,
      ← Real.log_injOn_pos.eq_iff hpos_pow hD, ← sub_eq_zero, hdiff, mul_eq_zero,
      or_iff_left hlog_pos.ne', sub_eq_zero]
  · rw [div_neg_iff, or_iff_right (by rintro ⟨_, h⟩; linarith), and_iff_left hx2,
      hnum_eq, sub_neg, ← Real.log_lt_log_iff hpos_pow hD, ← sub_neg, hdiff,
      mul_neg_iff, or_iff_right (by rintro ⟨_, h⟩; linarith), and_iff_left hlog_pos, sub_neg]

/-- Derivative positivity criterion for `jordanPhiB q` on `(0, π / 2)`. -/
theorem deriv_jordanPhiB_pos_iff {q x : ℝ} (hq : 0 < q) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (jordanPhiB q) x ↔ q < gB x :=
  (deriv_jordanPhiB_sign_iff hq hx).1

/-- Critical-point criterion for `jordanPhiB q` on `(0, π / 2)`. -/
theorem deriv_jordanPhiB_eq_zero_iff {q x : ℝ} (hq : 0 < q) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    deriv (jordanPhiB q) x = 0 ↔ gB x = q :=
  (deriv_jordanPhiB_sign_iff hq hx).2.1

/-- Derivative negativity criterion for `jordanPhiB q` on `(0, π / 2)`. -/
theorem deriv_jordanPhiB_neg_iff {q x : ℝ} (hq : 0 < q) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    deriv (jordanPhiB q) x < 0 ↔ gB x < q :=
  (deriv_jordanPhiB_sign_iff hq hx).2.2

/-! ### Upper Bounds for `0 < q ≤ q1B` and Sharpness of `q1B` -/

/-- At the threshold exponent `q = q1B`, `jordanPhiB q1B` is strictly increasing on
`[0, π / 2]`. -/
theorem strictMonoOn_jordanPhiB_q1 : StrictMonoOn (jordanPhiB q1B) (Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    ((continuousOn_jordanPhiB q1B_pos).mono fun t ht ↦ ht.1) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact (deriv_jordanPhiB_pos_iff q1B_pos ht).mpr (q1B_lt_gB_of_mem_Ioo ht)

/-- For `q = q1B`, `jordanPhiB q1B` is strictly negative on `(0, π / 2)`. -/
theorem jordanPhiB_q1_neg {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    jordanPhiB q1B x < 0 := by
  have hlt := strictMonoOn_jordanPhiB_q1 ⟨hx.1.le, hx.2.le⟩
    (right_mem_Icc.mpr Real.pi_div_two_pos.le) hx.2
  rwa [jordanPhiB_pi_div_two] at hlt

/-- For `q ∈ (0, q1B]` and `x ∈ (0, π / 2)`, `jordanPhiB q x ≤ jordanPhiB q1B x`. -/
theorem jordanPhiB_le_jordanPhiB_q1 {q x : ℝ} (hq : q ∈ Ioc 0 q1B)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) : jordanPhiB q x ≤ jordanPhiB q1B x := by
  rcases hq.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hstrat := (increasinglyStratifiedOn_def jordanPhiB (Ioi 0)
      (Ioo 0 (Real.pi / 2))).mp jordanPhiB_increasinglyStratified
    exact (hstrat x hx hq.1 q1B_pos hlt).le

/-- Lower-branch Jordan-type upper bounds for exponents `q ∈ (0, q1B]` on `(0, π / 2)`. -/
theorem statementB_part_i {q x : ℝ} (hq : q ∈ Ioc 0 q1B) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sinc x < 2 / Real.pi + coeffB q1B * (Real.pi ^ q1B - (2 * x) ^ q1B) ∧
      2 / Real.pi + coeffB q1B * (Real.pi ^ q1B - (2 * x) ^ q1B) ≤
        2 / Real.pi + coeffB q * (Real.pi ^ q - (2 * x) ^ q) := by
  have h1 := jordanPhiB_q1_neg hx
  have h2 := jordanPhiB_le_jordanPhiB_q1 hq hx
  simp only [jordanPhiB_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Sharpness of the threshold `q1B`: for every `q > q1B`, there exists `x ∈ (0, π / 2)`
where `jordanPhiB q x > 0`. -/
theorem statementB_q1_best {q : ℝ} (hq : q1B < q) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), 0 < jordanPhiB q x := by
  have hq_pos : 0 < q := q1B_pos.trans hq
  have hev : ∀ᶠ t in 𝓝[<] (Real.pi / 2), gB t < q :=
    tendsto_gB_pi_div_two_left (Iio_mem_nhds hq)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hga⟩ := hev
  let δ : ℝ := max 0 (Real.pi / 2 - ε)
  have hδ0 : 0 ≤ δ := le_max_left 0 _
  have hδpi : δ < Real.pi / 2 := max_lt Real.pi_div_two_pos (by linarith)
  have hanti : StrictAntiOn (jordanPhiB q) (Icc δ (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc δ (Real.pi / 2))
      ((continuousOn_jordanPhiB hq_pos).mono fun t ht ↦ hδ0.trans ht.1) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hdist : dist t (Real.pi / 2) < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      linarith [(le_max_right 0 (Real.pi / 2 - ε)).trans_lt ht.1]
    exact (deriv_jordanPhiB_neg_iff hq_pos ⟨hδ0.trans_lt ht.1, ht.2⟩).mpr (hga hdist ht.2)
  have hxδ : δ < (δ + Real.pi / 2) / 2 := by linarith
  have hxpi : (δ + Real.pi / 2) / 2 < Real.pi / 2 := by linarith
  refine ⟨(δ + Real.pi / 2) / 2, ⟨hδ0.trans_lt hxδ, hxpi⟩, ?_⟩
  have hgt := hanti ⟨hxδ.le, hxpi.le⟩ (right_mem_Icc.mpr hδpi.le) hxpi
  rwa [jordanPhiB_pi_div_two] at hgt

/-! ### Unique Interior Maximum for `q ∈ (q1B, q2B]` -/

/-- Existence and uniqueness of `m ∈ (0, π / 2)` solving `gB m = q` for `q ∈ (q1B, 2)`. -/
theorem existsUnique_gB_eq {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    ∃! m ∈ Ioo 0 (Real.pi / 2), gB m = q := by
  have hev0 : ∀ᶠ a in 𝓝[>] 0, q < gB a := tendsto_gB_zero_right (Ioi_mem_nhds hq.2)
  have hoo : ∀ᶠ a in 𝓝[>] 0, a ∈ Ioo 0 (Real.pi / 2) := Ioo_mem_nhdsGT Real.pi_div_two_pos
  obtain ⟨a, ha_oo, hga⟩ := (hoo.and hev0).exists
  have hevpi : ∀ᶠ b in 𝓝[<] (Real.pi / 2), gB b < q :=
    tendsto_gB_pi_div_two_left (Iio_mem_nhds hq.1)
  have hIoo_ab : ∀ᶠ b in 𝓝[<] (Real.pi / 2), b ∈ Ioo a (Real.pi / 2) := Ioo_mem_nhdsLT ha_oo.2
  obtain ⟨b, hb_mem, hgb⟩ := (hIoo_ab.and hevpi).exists
  have hsub : Icc a b ⊆ Ioo 0 (Real.pi / 2) := fun t ht ↦
    ⟨ha_oo.1.trans_le ht.1, ht.2.trans_lt hb_mem.2⟩
  obtain ⟨m, hm_ab, hgm⟩ :=
    intermediate_value_Ioo' hb_mem.1.le (continuousOn_gB.mono hsub) ⟨hgb, hga⟩
  have hm_oo : m ∈ Ioo 0 (Real.pi / 2) := hsub ⟨hm_ab.1.le, hm_ab.2.le⟩
  refine ⟨m, ⟨hm_oo, hgm⟩, fun m' ⟨hm'_oo, hgm'⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · linarith [strictAntiOn_gB hm'_oo hm_oo hlt]
  · rfl
  · linarith [strictAntiOn_gB hm_oo hm'_oo hgt]

/-- Unique interior critical point of `jordanPhiB q` on `(0, π / 2)` for `q ∈ (q1B, 2)`. -/
noncomputable def maxPointB (q : ℝ) : ℝ :=
  if hq : q ∈ Ioo q1B 2 then Classical.choose (existsUnique_gB_eq hq).exists else Real.pi / 4

/-- Membership `maxPointB q ∈ (0, π / 2)` for `q ∈ (q1B, 2)`. -/
theorem maxPointB_mem_Ioo {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    maxPointB q ∈ Ioo 0 (Real.pi / 2) := by
  rw [maxPointB]; split_ifs
  · exact (Classical.choose_spec (existsUnique_gB_eq hq).exists).1
  · contradiction

/-- Critical equation `gB (maxPointB q) = q` for `q ∈ (q1B, 2)`. -/
theorem gB_maxPointB {q : ℝ} (hq : q ∈ Ioo q1B 2) : gB (maxPointB q) = q := by
  rw [maxPointB]; split_ifs
  · exact (Classical.choose_spec (existsUnique_gB_eq hq).exists).2
  · contradiction

/-- Uniqueness characterization of `maxPointB q`: if `m ∈ (0, π / 2)` satisfies `gB m = q`,
then `m = maxPointB q`. -/
theorem eq_maxPointB_of_gB_eq {q m : ℝ} (hq : q ∈ Ioo q1B 2)
    (hm : m ∈ Ioo 0 (Real.pi / 2)) (hgm : gB m = q) : m = maxPointB q :=
  (existsUnique_gB_eq hq).unique ⟨hm, hgm⟩ ⟨maxPointB_mem_Ioo hq, gB_maxPointB hq⟩

/-- `jordanPhiB q` is strictly increasing on `[0, maxPointB q]` for `q ∈ (q1B, 2)`. -/
theorem strictMonoOn_jordanPhiB_Icc_maxPointB {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    StrictMonoOn (jordanPhiB q) (Icc 0 (maxPointB q)) := by
  have hq_pos : 0 < q := q1B_pos.trans hq.1
  have hm := maxPointB_mem_Ioo hq
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (maxPointB q))
    ((continuousOn_jordanPhiB hq_pos).mono fun t ht ↦ ht.1) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht_oo : t ∈ Ioo 0 (Real.pi / 2) := ⟨ht.1, ht.2.trans hm.2⟩
  exact (deriv_jordanPhiB_pos_iff hq_pos ht_oo).mpr
    (by rw [← gB_maxPointB hq]; exact strictAntiOn_gB ht_oo hm ht.2)

/-- `jordanPhiB q` is strictly decreasing on `[maxPointB q, π / 2]` for `q ∈ (q1B, 2)`. -/
theorem strictAntiOn_jordanPhiB_maxPointB_Icc {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    StrictAntiOn (jordanPhiB q) (Icc (maxPointB q) (Real.pi / 2)) := by
  have hq_pos : 0 < q := q1B_pos.trans hq.1
  have hm := maxPointB_mem_Ioo hq
  refine strictAntiOn_of_deriv_neg (convex_Icc (maxPointB q) (Real.pi / 2))
    ((continuousOn_jordanPhiB hq_pos).mono fun t ht ↦ hm.1.le.trans ht.1) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht_oo : t ∈ Ioo 0 (Real.pi / 2) := ⟨hm.1.trans ht.1, ht.2⟩
  exact (deriv_jordanPhiB_neg_iff hq_pos ht_oo).mpr
    (by rw [← gB_maxPointB hq]; exact strictAntiOn_gB hm ht_oo ht.1)

/-- For `q ∈ (q1B, 2)` and `x ∈ [0, π / 2]` with `x ≠ maxPointB q`,
`jordanPhiB q x < jordanPhiB q (maxPointB q)`. -/
theorem jordanPhiB_lt_jordanPhiB_maxPointB {q x : ℝ} (hq : q ∈ Ioo q1B 2)
    (hx : x ∈ Icc 0 (Real.pi / 2)) (hne : x ≠ maxPointB q) :
    jordanPhiB q x < jordanPhiB q (maxPointB q) := by
  have hm := maxPointB_mem_Ioo hq
  rcases lt_trichotomy x (maxPointB q) with hlt | rfl | hgt
  · exact strictMonoOn_jordanPhiB_Icc_maxPointB hq ⟨hx.1, hlt.le⟩ (right_mem_Icc.mpr hm.1.le) hlt
  · exact (hne rfl).elim
  · exact strictAntiOn_jordanPhiB_maxPointB_Icc hq (left_mem_Icc.mpr hm.2.le) ⟨hgt.le, hx.2⟩ hgt

/-- Strict positivity `0 < jordanPhiB q (maxPointB q)` for `q ∈ (q1B, 2)`. -/
theorem jordanPhiB_maxPointB_pos {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    0 < jordanPhiB q (maxPointB q) := by
  have hm := maxPointB_mem_Ioo hq
  have hlt := jordanPhiB_lt_jordanPhiB_maxPointB hq
    (right_mem_Icc.mpr Real.pi_div_two_pos.le) hm.2.ne'
  rwa [jordanPhiB_pi_div_two] at hlt

/-- Global maximum property of `maxPointB q` for `jordanPhiB q` on `(0, π / 2)` when
`q ∈ (q1B, 2)`. -/
theorem maxPointB_isMaxOn {q : ℝ} (hq : q ∈ Ioo q1B 2) :
    IsMaxOn (jordanPhiB q) (Ioo 0 (Real.pi / 2)) (maxPointB q) := fun x hx ↦ by
  by_cases hxm : x = maxPointB q
  · subst hxm; exact le_rfl
  · exact (jordanPhiB_lt_jordanPhiB_maxPointB hq ⟨hx.1.le, hx.2.le⟩ hxm).le

/-- Existence and uniqueness of the global maximum of `jordanPhiB q` on `(0, π / 2)` for
`q ∈ (q1B, q2B]`. -/
theorem existsUnique_isMaxOn_jordanPhiB {q : ℝ} (hq : q ∈ Ioc q1B q2B) :
    ∃! m ∈ Ioo 0 (Real.pi / 2), IsMaxOn (jordanPhiB q) (Ioo 0 (Real.pi / 2)) m := by
  have hq2 : q ∈ Ioo q1B 2 := ⟨hq.1, hq.2.trans_lt q2B_lt_two⟩
  refine ⟨maxPointB q, ⟨maxPointB_mem_Ioo hq2, maxPointB_isMaxOn hq2⟩, fun m' ⟨hm', hmax'⟩ ↦ ?_⟩
  by_contra hne
  have hlt := jordanPhiB_lt_jordanPhiB_maxPointB hq2 ⟨hm'.1.le, hm'.2.le⟩ hne
  have hle : jordanPhiB q (maxPointB q) ≤ jordanPhiB q m' := hmax' (maxPointB_mem_Ioo hq2)
  linarith

/-- Existence and uniqueness of the interior global and local maximum of `jordanPhiB q` on
`(0, π / 2)` for `q ∈ (q1B, q2B]`, with absence of interior local minima. -/
theorem statementB_part_iv {q : ℝ} (hq : q ∈ Ioc q1B q2B) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiB q) (Ioo 0 (Real.pi / 2)) m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiB q) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiB q) x) := by
  have hq_pos : 0 < q := q1B_pos.trans hq.1
  have hq2 : q ∈ Ioo q1B 2 := ⟨hq.1, hq.2.trans_lt q2B_lt_two⟩
  have hm := maxPointB_mem_Ioo hq2
  have hmono := strictMonoOn_jordanPhiB_Icc_maxPointB hq2
  have hanti := strictAntiOn_jordanPhiB_maxPointB_Icc hq2
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiB q) x = 0 ↔ x = maxPointB q :=
    fun x hx ↦ ⟨fun hd ↦
        eq_maxPointB_of_gB_eq hq2 hx ((deriv_jordanPhiB_eq_zero_iff hq_pos hx).mp hd),
      fun hxm ↦ by
        subst hxm; exact (deriv_jordanPhiB_eq_zero_iff hq_pos hm).mpr (gB_maxPointB hq2)⟩
  have hlmax : ∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiB q) x ↔ x = maxPointB q :=
    fun x hx ↦ by
      refine ⟨fun h ↦ (hcrit x hx).mp h.deriv_eq_zero, ?_⟩
      rintro rfl
      refine Filter.mem_of_superset (Ioo_mem_nhds hm.1 hm.2) fun y hy ↦ ?_
      rcases le_or_gt y (maxPointB q) with hle | hgt
      · exact hmono.monotoneOn ⟨hy.1.le, hle⟩ (right_mem_Icc.mpr hm.1.le) hle
      · exact hanti.antitoneOn (left_mem_Icc.mpr hm.2.le) ⟨hgt.le, hy.2.le⟩ hgt.le
  have hlmin : ∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiB q) x := fun x hx hmin ↦ by
    rw [(hcrit x hx).mp hmin.deriv_eq_zero] at hmin
    obtain ⟨y, hy, hle⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsGT hm.2) (hmin.filter_mono nhdsWithin_le_nhds))
    simp only [Set.mem_ofPred_eq] at hle
    linarith [hanti (left_mem_Icc.mpr hm.2.le) ⟨hy.1.le, hy.2.le⟩ hy.1]
  refine ⟨maxPointB q, ⟨hm, maxPointB_isMaxOn hq2, hlmax, hlmin⟩,
    fun m' ⟨hm'_oo, hmax', _, _⟩ ↦ ?_⟩
  exact (existsUnique_isMaxOn_jordanPhiB hq).unique ⟨hm'_oo, hmax'⟩ ⟨hm, maxPointB_isMaxOn hq2⟩

/-! ### Lower Bounds for `q ≥ q2B` and Sharpness of `q2B` -/

/-- Endpoint value `jordanPhiB q2B 0 = 0`. -/
theorem jordanPhiB_q2_zero : jordanPhiB q2B 0 = 0 := by
  rw [jordanPhiB_zero q2B_pos, q2B_def]
  have hsub : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
  field_simp [Real.pi_pos.ne', hsub]; ring

/-- For `q = q2B`, `jordanPhiB q2B` is strictly positive on `(0, π / 2)`. -/
theorem jordanPhiB_q2_pos {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < jordanPhiB q2B x := by
  have hq2 : q2B ∈ Ioo q1B 2 := ⟨q1B_lt_q2B, q2B_lt_two⟩
  have hm := maxPointB_mem_Ioo hq2
  rcases le_or_gt x (maxPointB q2B) with hle | hgt
  · have hmono := strictMonoOn_jordanPhiB_Icc_maxPointB hq2
      (left_mem_Icc.mpr hm.1.le) ⟨hx.1.le, hle⟩ hx.1
    rwa [jordanPhiB_q2_zero] at hmono
  · have hanti := strictAntiOn_jordanPhiB_maxPointB_Icc hq2
      ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm.2.le) hx.2
    rwa [jordanPhiB_pi_div_two] at hanti

/-- For `q ≥ q2B` and `x ∈ (0, π / 2)`, `jordanPhiB q2B x ≤ jordanPhiB q x`. -/
theorem jordanPhiB_q2_le_jordanPhiB {q x : ℝ} (hq : q ∈ Ici q2B)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) : jordanPhiB q2B x ≤ jordanPhiB q x := by
  rcases hq.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hstrat := (increasinglyStratifiedOn_def jordanPhiB (Ioi 0)
      (Ioo 0 (Real.pi / 2))).mp jordanPhiB_increasinglyStratified
    exact (hstrat x hx q2B_pos (q2B_pos.trans hlt) hlt).le

/-- Lower-branch Jordan-type lower bounds for exponents `q ∈ [q2B, ∞)` on `(0, π / 2)`. -/
theorem statementB_part_iii {q x : ℝ} (hq : q ∈ Ici q2B) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + coeffB q * (Real.pi ^ q - (2 * x) ^ q) ≤
        2 / Real.pi + coeffB q2B * (Real.pi ^ q2B - (2 * x) ^ q2B) ∧
      2 / Real.pi + coeffB q2B * (Real.pi ^ q2B - (2 * x) ^ q2B) < Real.sinc x := by
  have h1 := jordanPhiB_q2_pos hx
  have h2 := jordanPhiB_q2_le_jordanPhiB hq hx
  simp only [jordanPhiB_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Right limit of `jordanPhiB q` at `0` equals `jordanPhiB q 0` when `0 < q`. -/
theorem tendsto_jordanPhiB_zero_right {q : ℝ} (hq : 0 < q) :
    Tendsto (jordanPhiB q) (𝓝[>] 0) (𝓝 (jordanPhiB q 0)) :=
  ((continuousOn_jordanPhiB hq).continuousWithinAt self_mem_Ici).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ hx.le)

/-- Sharpness of the threshold `q2B`: for every `q ∈ (0, q2B)`, there exists `x ∈ (0, π / 2)`
where `jordanPhiB q x < 0`. -/
theorem statementB_q2_best {q : ℝ} (hq : q ∈ Ioo 0 q2B) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), jordanPhiB q x < 0 := by
  have hev : ∀ᶠ x in 𝓝[>] 0, jordanPhiB q x < 0 :=
    (tendsto_jordanPhiB_zero_right hq.1) (Iio_mem_nhds (jordanPhiB_zero_neg hq.1 hq.2))
  obtain ⟨x, hx_neg, hx_oo⟩ := (hev.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  exact ⟨x, hx_oo, hx_neg⟩

/-! ### Unique Interior Zero and Sign Separation for `q ∈ (q1B, q2B)` -/

/-- Unique interior zero and sign separation of `jordanPhiB q` on `(0, π / 2)` for
`q ∈ (q1B, q2B)`. -/
theorem statementB_part_ii {q : ℝ} (hq : q ∈ Ioo q1B q2B) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiB q x₀ = 0 ∧
      (∀ x ∈ Ioo 0 x₀,
        Real.sinc x < 2 / Real.pi + coeffB q * (Real.pi ^ q - (2 * x) ^ q)) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2),
        2 / Real.pi + coeffB q * (Real.pi ^ q - (2 * x) ^ q) < Real.sinc x) := by
  have hq_pos : 0 < q := q1B_pos.trans hq.1
  have hq2 : q ∈ Ioo q1B 2 := ⟨hq.1, hq.2.trans q2B_lt_two⟩
  have hm := maxPointB_mem_Ioo hq2
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo hm.1.le
    ((continuousOn_jordanPhiB hq_pos).mono fun t ht ↦ ht.1)
    ⟨jordanPhiB_zero_neg hq_pos hq.2, jordanPhiB_maxPointB_pos hq2⟩
  have hlt_zero : ∀ x ∈ Ioo 0 x₀, jordanPhiB q x < 0 := fun x hx ↦ by
    have hmono := strictMonoOn_jordanPhiB_Icc_maxPointB hq2
      ⟨hx.1.le, hx.2.le.trans hx₀_m.2.le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at hmono
  have hgt_zero : ∀ x ∈ Ioo x₀ (Real.pi / 2), 0 < jordanPhiB q x := fun x hx ↦ by
    rcases le_or_gt x (maxPointB q) with hle | hgt
    · have hmono := strictMonoOn_jordanPhiB_Icc_maxPointB hq2
        ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at hmono
    · have hanti := strictAntiOn_jordanPhiB_maxPointB_Icc hq2
        ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm.2.le) hx.2
      rwa [jordanPhiB_pi_div_two] at hanti
  refine ⟨x₀, ⟨⟨hx₀_m.1, hx₀_m.2.trans hm.2⟩, hx₀_zero, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · have h := hlt_zero x hx; rw [jordanPhiB_apply] at h; linarith
  · have h := hgt_zero x hx; rw [jordanPhiB_apply] at h; linarith
  · rintro y ⟨hy_oo, hy_zero, _, _⟩
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · linarith [hlt_zero y ⟨hy_oo.1, hlt⟩]
    · rfl
    · linarith [hgt_zero y ⟨hgt, hy_oo.2⟩]

end Papers.arxiv_2403_19693
