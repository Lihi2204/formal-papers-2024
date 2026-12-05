module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import Papers.arxiv_2409_01720.Lemma1Estimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Taylor Remainder, Lemma 1, and Error Factor $C_1(x)$

Formalizes concrete, zero-`sorry`, standard-Lean-axioms counterexamples to imprecise and false
statements in Victoria Knopova and Yana Mokanu, *On ergodic property of the solution to a
Lévy-driven SDE* (`arXiv:2409.01720`), showing that each counterexample satisfies all standing and
local hypotheses of the respective result:

- `Papers.arxiv_2409_01720.taylor_half_factor_counterexample_sq`,
  `Papers.arxiv_2409_01720.taylor_half_factor_counterexample_radialLyapunov`:
  Failure of the extra $\frac{1}{2}$ factor in the Taylor remainder formula (eq. (35)).
- `Papers.arxiv_2409_01720.lemma1_quarter_ball_counterexample`,
  `Papers.arxiv_2409_01720.lemma1_merged_o1_counterexample`:
  Failure of Lemma 1 (eq. (22)) with $\frac{p}{4}$ and with a single merged $(1 + o(1))$ factor.
- `Papers.arxiv_2409_01720.ballC1_second_denom_sign_gap`:
  Sign typo in the denominator of $C_1(x)$ (eq. (43)) underestimating the true bound.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology ENNReal

section Helpers

private lemma norm_lp2_one (a : ℝ) : ‖(!₂[a] : State 1)‖ = |a| := by
  have hsq : ‖(!₂[a] : State 1)‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [sq_abs]
  nlinarith [norm_nonneg (!₂[a] : State 1), abs_nonneg a]

private lemma norm_lp2_two_sq (a b : ℝ) : ‖(!₂[a, b] : State 2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma ne_zero_of_coord0 {a b : ℝ} (ha : a ≠ 0) : (!₂[a, b] : State 2) ≠ 0 := by
  intro h
  have h0 : (!₂[a, b] : State 2) 0 = (0 : State 2) 0 := congr_arg (fun v : State 2 ↦ v 0) h
  simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0
  exact ha h0

private lemma ne_zero_of_coord1 {a b : ℝ} (hb : b ≠ 0) : (!₂[a, b] : State 2) ≠ 0 := by
  intro h
  have h1 : (!₂[a, b] : State 2) 1 = (0 : State 2) 1 := congr_arg (fun v : State 2 ↦ v 1) h
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h1
  exact hb h1

private noncomputable def orthVec (x : State 2) : State 2 :=
  !₂[-(unitVec x) 1, (unitVec x) 0]

private lemma orthVec_zero : orthVec 0 = 0 := by
  ext i; fin_cases i <;> simp [orthVec, unitVec_zero]

private lemma inner_self_orthVec (x : State 2) : inner ℝ x (orthVec x) = 0 := by
  by_cases hx : x = 0
  · simp [hx, orthVec_zero]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [orthVec, unitVec_of_ne_zero hx, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma norm_orthVec {x : State 2} (hx : x ≠ 0) : ‖orthVec x‖ = 1 := by
  have hsq : ‖orthVec x‖ ^ 2 = 1 := by
    rw [orthVec, norm_lp2_two_sq]
    have hu : ‖unitVec x‖ ^ 2 = 1 := by rw [norm_unitVec_of_ne_zero hx, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu
    linarith [hu, show (-(unitVec x) 1) ^ 2 + ((unitVec x) 0) ^ 2 =
      (unitVec x).ofLp 0 ^ 2 + (unitVec x).ofLp 1 ^ 2 by ring]
  nlinarith [norm_nonneg (orthVec x)]

private lemma angleCos_orthVec (x : State 2) (c : ℝ) : angleCos x (c • orthVec x) = 0 := by
  by_cases hx : x = 0
  · simp [angleCos_def, hx]
  · by_cases hc : c = 0
    · simp [angleCos_def, hc]
    · have ho : c • orthVec x ≠ 0 := by
        rw [ne_eq, smul_eq_zero]
        rintro (rfl | h0)
        · exact hc rfl
        · have := norm_orthVec hx; simp [h0] at this
      rw [angleCos_eq_inner_div hx ho, inner_smul_right, inner_self_orthVec, mul_zero, zero_div]

private lemma angleCos_unitVec_pos {x : State 2} {c : ℝ} (hx : x ≠ 0) (hc : 0 < c) :
    angleCos x (c • unitVec x) = 1 := by
  have hu : c • unitVec x ≠ 0 := by
    intro h0
    have hnorm : ‖c • unitVec x‖ = c := by
      rw [norm_smul, norm_unitVec_of_ne_zero hx, Real.norm_of_nonneg hc.le, mul_one]
    simp [h0] at hnorm; linarith
  rw [angleCos_eq_inner_div hx hu, inner_smul_right, unitVec_of_ne_zero hx, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  field_simp [norm_ne_zero_iff.mpr hx, hc.ne']

private lemma inner_combo {x : State 2} (hx : x ≠ 0) (a b : ℝ) :
    inner ℝ x (a • unitVec x + b • orthVec x) = ‖x‖ * a := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_orthVec, mul_zero, add_zero,
    unitVec_of_ne_zero hx, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx]

private lemma norm_sq_combo {x : State 2} (hx : x ≠ 0) (a b : ℝ) :
    ‖a • unitVec x + b • orthVec x‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 : inner ℝ (unitVec x) (orthVec x) = 0 := by
    rw [unitVec_of_ne_zero hx, inner_smul_left, RCLike.conj_to_real, inner_self_orthVec, mul_zero]
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1,
    norm_smul, norm_smul, norm_unitVec_of_ne_zero hx, norm_orthVec hx,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

private lemma norm_sq_add_combo {x : State 2} (hx : x ≠ 0) (a b : ℝ) :
    ‖x + (a • unitVec x + b • orthVec x)‖ ^ 2 = (‖x‖ + a) ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, inner_combo hx a b, norm_sq_combo hx a b]
  ring

private lemma smoothRadialBase_ge_norm_sq {d : ℕ} {x : State d} (hx : ‖x‖ ≤ 1) :
    ‖x‖ ^ 2 ≤ smoothRadialBase d x := by
  simp only [smoothRadialBase_def, hx, ite_true]
  have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hpoly : 0 ≤ (1 - ‖x‖ ^ 2) * (7 / 8 - 3 / 8 * ‖x‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (by linarith [sq_nonneg ‖x‖])
  nlinarith [sq_nonneg ‖x‖]

private lemma smoothRadialBase_pos_of_ne_zero {d : ℕ} {x : State d} (hx : x ≠ 0) :
    0 < smoothRadialBase d x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases le_or_gt ‖x‖ 1 with hle | hgt
  · exact lt_of_lt_of_le (sq_pos_of_pos hx0) (smoothRadialBase_ge_norm_sq hle)
  · simp only [smoothRadialBase_def, not_le.mpr hgt, ite_false]; exact hx0

private lemma contDiffAt_radialLyapunov_of_one_lt_norm {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {z : State d} (hz : 1 < ‖z‖) :
    ContDiffAt ℝ 2 (radialLyapunov φ p) z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : radialLyapunov φ p =ᶠ[𝓝 z] fun y : State d ↦ 1 + ‖y‖ ^ p := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact radialLyapunov_eq_of_one_lt_norm hφ p hy
  exact (contDiffAt_const.add ((contDiffAt_norm ℝ hz0).rpow_const_of_ne
    (norm_ne_zero_iff.mpr hz0))).congr_of_eventuallyEq heq

private lemma radialLyapunov_half_orth_sub_ge_and_le {x : State 2} (hx : 4 ≤ ‖x‖)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 2 / ((4 + 2 / ‖x‖ ^ 2) * ‖x‖ ^ (3 / 2 : ℝ)) ≤
      radialLyapunov (smoothRadialBase 2) (1 / 2) (x + s • orthVec x) -
        radialLyapunov (smoothRadialBase 2) (1 / 2) x ∧
      radialLyapunov (smoothRadialBase 2) (1 / 2) (x + s • orthVec x) -
        radialLyapunov (smoothRadialBase 2) (1 / 2) x ≤
        s ^ 2 / (4 * ‖x‖ ^ (3 / 2 : ℝ)) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set r := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hsq_eq : ‖x + s • orthVec x‖ ^ 2 = r ^ 2 + s ^ 2 := by
    simpa [r] using norm_sq_add_combo hx0 0 s
  have hnorm_ge : r ≤ ‖x + s • orthVec x‖ := by
    nlinarith [norm_nonneg (x + s • orthVec x), sq_nonneg s]
  have hphi := isSmoothRadialLyapunovBase_smoothRadialBase 2
  rw [radialLyapunov_eq_of_one_lt_norm hphi (1 / 2) (by linarith),
    radialLyapunov_eq_of_one_lt_norm hphi (1 / 2) (by linarith),
    show (1 + ‖x + s • orthVec x‖ ^ (1 / 2 : ℝ)) - (1 + r ^ (1 / 2 : ℝ)) =
      Real.sqrt ‖x + s • orthVec x‖ - Real.sqrt r by
      simp only [← Real.sqrt_eq_rpow]; ring]
  set R := ‖x + s • orthVec x‖
  set a := Real.sqrt R
  set b := Real.sqrt r
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hr_pos
  have ha_ge_b : b ≤ a := Real.sqrt_le_sqrt hnorm_ge
  have hpow32 : r ^ (3 / 2 : ℝ) = b * r := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hdiff_id : a - b = s ^ 2 / ((a + b) * (R + r)) := by
    have hab : (a - b) * (a + b) = R - r := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R), Real.sq_sqrt hr_pos.le]
    have hRr : (R - r) * (R + r) = s ^ 2 := by nlinarith [hsq_eq]
    have hden : 0 < (a + b) * (R + r) := by positivity
    rw [eq_div_iff hden.ne']
    calc (a - b) * ((a + b) * (R + r)) = ((a - b) * (a + b)) * (R + r) := by ring
      _ = (R - r) * (R + r) := by rw [hab]
      _ = s ^ 2 := hRr
  rw [hdiff_id, hpow32]
  have hR_ub : R ≤ r * (1 + 1 / (2 * r ^ 2)) := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hsq : R ^ 2 ≤ (r * (1 + 1 / (2 * r ^ 2))) ^ 2 := by
      have hexp : (r * (1 + 1 / (2 * r ^ 2))) ^ 2 = r ^ 2 + 1 + 1 / (4 * r ^ 2) := by
        field_simp [hr_pos.ne']; ring
      nlinarith [hsq_eq, hs2, show 0 ≤ 1 / (4 * r ^ 2) by positivity]
    nlinarith [show 0 ≤ r * (1 + 1 / (2 * r ^ 2)) by positivity]
  have ha_ub : a ≤ b * (1 + 1 / (4 * r ^ 2)) := by
    have hsq : a ^ 2 ≤ (b * (1 + 1 / (4 * r ^ 2))) ^ 2 := by
      have hexp : (b * (1 + 1 / (4 * r ^ 2))) ^ 2 =
          r * (1 + 1 / (2 * r ^ 2)) + r / (16 * r ^ 4) := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]; ring
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R), hR_ub, show 0 ≤ r / (16 * r ^ 4) by positivity]
    nlinarith [show 0 ≤ b * (1 + 1 / (4 * r ^ 2)) by positivity]
  have hden_ub : (a + b) * (R + r) ≤ (4 + 2 / r ^ 2) * (b * r) := by
    have hmul : (a + b) * (R + r) ≤
        (b * (2 + 1 / (4 * r ^ 2))) * (r * (2 + 1 / (2 * r ^ 2))) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hpoly : (2 + 1 / (4 * r ^ 2)) * (2 + 1 / (2 * r ^ 2)) ≤ 4 + 2 / r ^ 2 := by
      have hinv : 1 / (8 * r ^ 4) ≤ 1 / (2 * r ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 1 ≤ r ^ 2 by nlinarith]
      linarith [show (2 + 1 / (4 * r ^ 2)) * (2 + 1 / (2 * r ^ 2)) =
        4 + 3 / (2 * r ^ 2) + 1 / (8 * r ^ 4) by ring,
        show 3 / (2 * r ^ 2) + 1 / (2 * r ^ 2) = 2 / r ^ 2 by ring]
    calc (a + b) * (R + r)
        ≤ (b * r) * ((2 + 1 / (4 * r ^ 2)) * (2 + 1 / (2 * r ^ 2))) := by linarith
      _ ≤ (b * r) * (4 + 2 / r ^ 2) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (4 + 2 / r ^ 2) * (b * r) := by ring
  have hden_lb : 4 * (b * r) ≤ (a + b) * (R + r) := by
    nlinarith [mul_le_mul (by linarith : 2 * b ≤ a + b) (by linarith : 2 * r ≤ R + r)
      (by positivity) (by positivity)]
  exact ⟨div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hden_ub,
    div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hden_lb⟩

private lemma sqrt_add_sub_sqrt_sub_id {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    Real.sqrt (r + s) - Real.sqrt r - s / (2 * Real.sqrt r) =
      -(s ^ 2 / (2 * Real.sqrt r * (Real.sqrt (r + s) + Real.sqrt r) ^ 2)) := by
  have hden : 2 * Real.sqrt r * (Real.sqrt (r + s) + Real.sqrt r) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  nlinarith [Real.sq_sqrt hr.le, Real.sq_sqrt (by linarith : 0 ≤ r + s)]

private lemma differentiableAt_radialLyapunov_half {x : State 2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x := by
  have hphi := (isSmoothRadialLyapunovBase_def (smoothRadialBase 2)).mp
    (isSmoothRadialLyapunovBase_smoothRadialBase 2)
  have heq : radialLyapunov (smoothRadialBase 2) (1 / 2) =
      fun y ↦ 1 + smoothRadialBase 2 y ^ (1 / 2 : ℝ) := funext (radialLyapunov_def _ _)
  rw [heq]
  exact (differentiableAt_const _).add ((hphi.1.contDiffAt.differentiableAt (by decide)).rpow_const
    (Or.inl (smoothRadialBase_pos_of_ne_zero hx).ne'))

private lemma fderiv_radialLyapunov_half_orth (x : State 2) (c : ℝ) :
    fderiv ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x (c • orthVec x) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [orthVec_zero, smul_zero, map_zero]
  · let g : ℝ → ℝ := fun t ↦
      radialLyapunov (smoothRadialBase 2) (1 / 2) (x + t • (c • orthVec x))
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (c • orthVec x)) (c • orthVec x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • orthVec x)).const_add x
    have hfd : HasFDerivAt (radialLyapunov (smoothRadialBase 2) (1 / 2))
        (fderiv ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x)
        (x + (0 : ℝ) • (c • orthVec x)) := by
      rw [zero_smul, add_zero]; exact (differentiableAt_radialLyapunov_half hx).hasFDerivAt
    have hd1 : HasDerivAt g
        (fderiv ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x (c • orthVec x)) 0 :=
      hfd.comp_hasDerivAt 0 hline
    have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
      have hsq : ‖x + (-t) • (c • orthVec x)‖ ^ 2 = ‖x + t • (c • orthVec x)‖ ^ 2 := by
        rw [smul_smul, smul_smul, ← zero_add ((-t * c) • orthVec x),
          ← zero_add ((t * c) • orthVec x), ← zero_smul ℝ (unitVec x),
          norm_sq_add_combo hx, norm_sq_add_combo hx]; ring
      have hnorm : ‖x + (-t) • (c • orthVec x)‖ = ‖x + t • (c • orthVec x)‖ := by
        nlinarith [norm_nonneg (x + (-t) • (c • orthVec x)), norm_nonneg (x + t • (c • orthVec x))]
      simp only [g, radialLyapunov_def, smoothRadialBase_def, hnorm]
    have hneg0 : (-(0 : ℝ)) = 0 := neg_zero
    have hd1' : HasDerivAt g
        (fderiv ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x (c • orthVec x))
        (-(0 : ℝ)) := by rwa [hneg0]
    have hd2 : HasDerivAt (fun t : ℝ ↦ g (-t))
        (-fderiv ℝ (radialLyapunov (smoothRadialBase 2) (1 / 2)) x (c • orthVec x)) 0 :=
      (hd1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg).congr_deriv (by ring)
    linarith [hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (heven t).symm))]

private lemma setIntegral_dirac_of_mem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∈ s) :
    ∫ x in s, f x ∂Measure.dirac a = f a := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma setIntegral_dirac_of_notMem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∉ s) :
    ∫ x in s, f x ∂Measure.dirac a = 0 := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma integrableOn_dirac {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → E) (a : α) (s : Set α) :
    IntegrableOn f s (Measure.dirac a) :=
  (integrable_dirac (eNorm_lt_top)).mono_measure Measure.restrict_le_self

private lemma dirac_pair_integrableOn {E : Type*} [NormedAddCommGroup E] (a₁ a₂ : State 2)
    (f : State 2 → E) (S : Set (State 2)) :
    IntegrableOn f S ((2 : ℝ≥0∞) • Measure.dirac a₁ + Measure.dirac a₂) := by
  rw [IntegrableOn, Measure.restrict_add, Measure.restrict_smul, integrable_add_measure,
    integrable_smul_measure (by norm_num) (by norm_num)]
  exact ⟨integrableOn_dirac _ _ _, integrableOn_dirac _ _ _⟩

private lemma dirac_pair_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a₁ a₂ : State 2) (f : State 2 → E) (S : Set (State 2)) :
    ∫ u in S, f u ∂((2 : ℝ≥0∞) • Measure.dirac a₁ + Measure.dirac a₂) =
      (2 : ℝ) • ∫ u in S, f u ∂Measure.dirac a₁ + ∫ u in S, f u ∂Measure.dirac a₂ := by
  rw [Measure.restrict_add, Measure.restrict_smul,
    integral_add_measure ((integrableOn_dirac f a₁ S).smul_measure (by norm_num))
      (integrableOn_dirac f a₂ S), integral_smul_measure, ENNReal.toReal_ofNat]

end Helpers

section TaylorAndBallCounterexamples

/-- Counterexample showing that the extra $\frac{1}{2}$ factor before the second-order Taylor
remainder integral in Section 4 (eq. (35)) fails already for $f(y) = \|y\|^2$. -/
theorem taylor_half_factor_counterexample_sq :
    let f : State 1 → ℝ := fun y ↦ ‖y‖ ^ 2
    let x : State 1 := 0
    let h : State 1 := !₂[1]
    f (x + h) - f x - fderiv ℝ f x h ≠
      (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) * iteratedFDeriv ℝ 2 f (x + θ • h) ![h, h] := by
  intro f x h
  have hrem := taylor_integral_remainder_contDiff2
    (fun θ _ ↦ (contDiff_norm_sq ℝ (n := 2)).contDiffAt :
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + θ • h))
  have hlhs : f (x + h) - f x - fderiv ℝ f x h = 1 := by
    have hfd : fderiv ℝ f x = 0 := by rw [show x = 0 from rfl, fderiv_norm_sq_apply 0]; simp
    rw [hfd]; simp [f, x, h, norm_lp2_one]
  intro heq; rw [← hrem, hlhs] at heq; linarith

/-- Counterexample showing that the extra $\frac{1}{2}$ factor before the Taylor remainder
integral fails for the actual radial Lyapunov function $V(x) = 1 + \phi(x)^{1/2}$. -/
theorem taylor_half_factor_counterexample_radialLyapunov :
    let V := radialLyapunov (smoothRadialBase 1) (1 / 2)
    let x : State 1 := !₂[2]
    let h : State 1 := !₂[1]
    V (x + h) - V x - fderiv ℝ V x h ≠
      (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) * iteratedFDeriv ℝ 2 V (x + θ • h) ![h, h] := by
  intro V x h
  have hphi := isSmoothRadialLyapunovBase_smoothRadialBase 1
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖x + θ • h‖ := fun θ hθ ↦ by
    have heq : x + θ • h = !₂[2 + θ] := by ext i; fin_cases i; simp [x, h]
    rw [heq, norm_lp2_one, abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
  have hrem := taylor_integral_remainder_contDiff2
    (fun θ hθ ↦ contDiffAt_radialLyapunov_of_one_lt_norm hphi (1 / 2) (hseg θ hθ))
  have hx1 : 1 < ‖x‖ := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hxh1 : 1 < ‖x + h‖ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hnx : ‖x‖ = 2 := by simp [x, norm_lp2_one]
  have hnxh : ‖x + h‖ = 3 := by
    have heq : x + h = !₂[3] := by ext i; fin_cases i; simp [x, h]; norm_num
    rw [heq, norm_lp2_one]; norm_num
  have hlhs_neg : V (x + h) - V x - fderiv ℝ V x h < 0 := by
    dsimp only [V]
    rw [radialLyapunov_eq_of_one_lt_norm hphi (1 / 2) hxh1,
      radialLyapunov_eq_of_one_lt_norm hphi (1 / 2) hx1,
      fderiv_radialLyapunov_of_one_lt_norm hphi (1 / 2) hx1 h]
    have hin : inner ℝ x h = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [x, h]
    rw [hin, hnx, hnxh, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) - 2) * 2 = 1 / (2 * Real.sqrt 2) := by
      rw [show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hs : 0 < Real.sqrt 2 := by positivity
      field_simp [hs.ne']
    rw [hpow]
    have hcmp : Real.sqrt 3 < Real.sqrt 2 + 1 / (2 * Real.sqrt 2) := by
      have hsq : Real.sqrt 3 ^ 2 < (Real.sqrt 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by
        have hpos2 : 0 < Real.sqrt 2 := by positivity
        have hexp : (Real.sqrt 2 + 1 / (2 * Real.sqrt 2)) ^ 2 =
            Real.sqrt 2 ^ 2 + 1 + 1 / (4 * Real.sqrt 2 ^ 2) := by field_simp [hpos2.ne']; ring
        rw [Real.sq_sqrt (by norm_num), hexp, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  intro heq; rw [← hrem] at heq; linarith

/-- Counterexample showing that Lemma 1 (eq. (22)) fails when $\frac{p}{2}$ is replaced by
the source paper's $\frac{p}{4}$ on unit jumps orthogonal to $x$ in $\mathbb{R}^2$. -/
theorem lemma1_quarter_ball_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let φ := smoothRadialBase 2
    let ℓ : State 2 → State 2 := fun _ ↦ 0
    let ν : Measure (State 2) := Measure.dirac !₂[(1 : ℝ), 0]
    let k : State 2 → State 2 → State 2 :=
      fun x u ↦ u 0 • !₂[-(unitVec x) 1, (unitVec x) 0]
    IsSmoothRadialLyapunovBase φ ∧
      (0 < p ∧ p < 1) ∧
      (0 ≤ lam ∧ lam < 1) ∧
      (∀ x : State 2, Measurable (k x)) ∧
      (∀ x : State 2, 1 < ‖x‖ →
        IntegrableOn (k x) (puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖) ν ∧
        IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
          (puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam)) ν ∧
        IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
          (puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ) ν ∧
        driftGeneratorPart ℓ k ν (radialLyapunov φ p) x = -p * 0 * phiDrift ℓ k ν p x) ∧
      ∀ η : State 2 → ℝ, Tendsto η (cobounded (State 2)) (𝓝 0) →
        ∀ᶠ x in cobounded (State 2),
          -p * 0 * phiDrift ℓ k ν p x +
            (p / 4) * (1 + η x) * (phiBallPlus k ν p lam x +
              (p - 2) * phiBallMinus k ν p lam x) +
            phiBig k ν p lam x + phiLarge k ν p x <
          extendedGenerator ℓ k ν (radialLyapunov φ p) x := by
  intro p lam φ ℓ ν k
  have hk_meas : ∀ x : State 2, Measurable (k x) := fun x ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.smul measurable_const
  have ha0 : !₂[(1 : ℝ), 0] ∈ puncturedState 2 :=
    mem_puncturedState_iff.mpr (ne_zero_of_coord0 one_ne_zero)
  have hnorm_at : ∀ x : State 2, x ≠ 0 → ‖k x !₂[(1 : ℝ), 0]‖ = 1 := fun x hx ↦ by
    change ‖((!₂[(1 : ℝ), 0] : State 2) 0) • orthVec x‖ = 1; simp [norm_orthVec hx]
  refine ⟨isSmoothRadialLyapunovBase_smoothRadialBase 2, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, hk_meas, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    refine ⟨integrableOn_dirac _ _ _, integrableOn_dirac _ _ _, integrableOn_dirac _ _ _, ?_⟩
    have hnot : !₂[(1 : ℝ), 0] ∉ puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖ := by
      rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hnorm_at x hx0] at h1; linarith
    rw [driftGeneratorPart_def, setIntegral_dirac_of_notMem _ hnot]; simp [ℓ]
  · intro η hη
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 4),
      hη.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx4 hηx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hx1 : 1 < ‖x‖ := by linarith
    have hmem : !₂[(1 : ℝ), 0] ∈ puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam) :=
      ⟨ha0, mem_jumpBall_iff.mpr
        (by rw [hnorm_at x hx0]; exact Real.one_le_rpow hx1.le (by norm_num))⟩
    have hbp : phiBallPlus k ν p lam x = ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      rw [phiBallPlus_def, setIntegral_dirac_of_mem _ hmem, hnorm_at x hx0]; norm_num [p]
    have hbm : phiBallMinus k ν p lam x = 0 := by
      have hcos : angleCos x (k x !₂[(1 : ℝ), 0]) = 0 := by
        change angleCos x (((!₂[(1 : ℝ), 0] : State 2) 0) • orthVec x) = 0
        exact angleCos_orthVec x _
      rw [phiBallMinus_def, setIntegral_dirac_of_mem _ hmem, hcos]; simp
    have hbig : phiBig k ν p lam x = 0 := by
      have hnot : !₂[(1 : ℝ), 0] ∉ puncturedState 2 ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖ := by
        rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hnorm_at x hx0] at h1
        have := Real.one_le_rpow hx1.le (by norm_num : (0 : ℝ) ≤ lam); linarith
      rw [phiBig_def, setIntegral_dirac_of_notMem _ hnot]; ring
    have hlarge : phiLarge k ν p x = 0 := by
      have hnot : !₂[(1 : ℝ), 0] ∉ puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ := by
        rintro ⟨_, h1⟩; rw [Set.mem_compl_iff, mem_jumpBall_iff, hnorm_at x hx0] at h1
        exact h1 hx1.le
      rw [phiLarge_def, setIntegral_dirac_of_notMem _ hnot]
    have hexten : 1 / ((4 + 2 / ‖x‖ ^ 2) * ‖x‖ ^ (3 / 2 : ℝ)) ≤
        extendedGenerator ℓ k ν (radialLyapunov φ p) x := by
      rw [extendedGenerator_def, setIntegral_dirac_of_mem _ ha0]
      have hk1 : k x !₂[(1 : ℝ), 0] = (1 : ℝ) • orthVec x := by
        change ((!₂[(1 : ℝ), 0] : State 2) 0) • orthVec x = (1 : ℝ) • orthVec x; simp
      have hnorm1 : ‖k x !₂[(1 : ℝ), 0]‖ ≤ 1 := by rw [hnorm_at x hx0]
      have hf0 : fderiv ℝ (radialLyapunov φ p) x (ℓ x) = 0 := by simp [ℓ]
      have hfk : fderiv ℝ (radialLyapunov φ p) x (k x !₂[(1 : ℝ), 0]) = 0 := by
        rw [hk1]; exact fderiv_radialLyapunov_half_orth x 1
      rw [hf0, zero_add]
      simp only [hnorm1, ite_true]
      rw [hfk, sub_zero, hk1]
      simpa [φ, p] using (radialLyapunov_half_orth_sub_ge_and_le hx4 zero_le_one le_rfl).1
    have hrpow_pos : 0 < ‖x‖ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hden_ub : (4 + 2 / ‖x‖ ^ 2) ≤ 33 / 8 := by
      have hx2 : (16 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) < 16) hx2]
    have h1 : (8 / 33 : ℝ) ≤ 1 / (4 + 2 / ‖x‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hlb : (8 / 33 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) ≤
        extendedGenerator ℓ k ν (radialLyapunov φ p) x := by
      calc (8 / 33 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))
          ≤ (1 / (4 + 2 / ‖x‖ ^ 2)) * ‖x‖ ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hrpow_pos.le
        _ = 1 / ((4 + 2 / ‖x‖ ^ 2) * ‖x‖ ^ (3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith)]; field_simp
        _ ≤ extendedGenerator ℓ k ν (radialLyapunov φ p) x := hexten
    rw [hbp, hbm, hbig, hlarge]
    have hcoef : (p / 4) * (1 + η x) < 8 / 33 := by norm_num [p]; linarith
    have hub : -p * 0 * phiDrift ℓ k ν p x +
        (p / 4) * (1 + η x) * (‖x‖ ^ (-(3 / 2 : ℝ)) + (p - 2) * 0) + 0 + 0 <
        (8 / 33 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      calc -p * 0 * phiDrift ℓ k ν p x +
            (p / 4) * (1 + η x) * (‖x‖ ^ (-(3 / 2 : ℝ)) + (p - 2) * 0) + 0 + 0
          = (p / 4) * (1 + η x) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by ring
        _ < (8 / 33 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := mul_lt_mul_of_pos_right hcoef hrpow_pos
    linarith

/-- Counterexample showing that merging the two error factors $C_1(x), C_2(x) \to 1$ into a
single $(1 + o(1))$ factor in eq. (44) and Lemma 1 (eq. (22)) fails even with $\frac{p}{2}$
when $\phi^{ball}_+(x) + (p - 2)\phi^{ball}_-(x) = 0$. -/
theorem lemma1_merged_o1_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let φ := smoothRadialBase 2
    let ℓ : State 2 → State 2 := fun _ ↦ 0
    let ν : Measure (State 2) :=
      (2 : ℝ≥0∞) • Measure.dirac !₂[(1 : ℝ), 0] + Measure.dirac !₂[(0 : ℝ), 1]
    let k : State 2 → State 2 → State 2 :=
      fun x u ↦ u 0 • unitVec x + u 1 • !₂[-(unitVec x) 1, (unitVec x) 0]
    IsSmoothRadialLyapunovBase φ ∧
      (0 < p ∧ p < 1) ∧
      (0 ≤ lam ∧ lam < 1) ∧
      (∀ x : State 2, Measurable (k x)) ∧
      (∀ x : State 2, 1 < ‖x‖ →
        IntegrableOn (k x) (puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖) ν ∧
        IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
          (puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam)) ν ∧
        IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
          (puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ) ν ∧
        driftGeneratorPart ℓ k ν (radialLyapunov φ p) x = -p * 0 * phiDrift ℓ k ν p x ∧
        phiBallPlus k ν p lam x + (p - 2) * phiBallMinus k ν p lam x = 0) ∧
      (∀ᶠ x in cobounded (State 2),
        0 < extendedGenerator ℓ k ν (radialLyapunov φ p) x) ∧
      ∀ η : State 2 → ℝ, Tendsto η (cobounded (State 2)) (𝓝 0) →
        ∀ᶠ x in cobounded (State 2),
          -p * 0 * phiDrift ℓ k ν p x +
            (p / 2) * (1 + η x) * (phiBallPlus k ν p lam x +
              (p - 2) * phiBallMinus k ν p lam x) +
            phiBig k ν p lam x + phiLarge k ν p x <
          extendedGenerator ℓ k ν (radialLyapunov φ p) x := by
  intro p lam φ ℓ ν k
  let a₁ : State 2 := !₂[(1 : ℝ), 0]
  let a₂ : State 2 := !₂[(0 : ℝ), 1]
  have ha₁ : a₁ ∈ puncturedState 2 := mem_puncturedState_iff.mpr (ne_zero_of_coord0 one_ne_zero)
  have ha₂ : a₂ ∈ puncturedState 2 := mem_puncturedState_iff.mpr (ne_zero_of_coord1 one_ne_zero)
  have hk_meas : ∀ x : State 2, Measurable (k x) := fun x ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.smul measurable_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.smul measurable_const)
  have hk₁ : ∀ x : State 2, k x a₁ = unitVec x := fun x ↦ by simp [k, a₁]
  have hk₂ : ∀ x : State 2, k x a₂ = orthVec x := fun x ↦ by simp [k, a₂, orthVec]
  have hn₁ : ∀ x : State 2, x ≠ 0 → ‖k x a₁‖ = 1 := fun x hx ↦ by
    rw [hk₁, norm_unitVec_of_ne_zero hx]
  have hn₂ : ∀ x : State 2, x ≠ 0 → ‖k x a₂‖ = 1 := fun x hx ↦ by rw [hk₂, norm_orthVec hx]
  have hbp_bm_zero : ∀ x : State 2, 1 < ‖x‖ →
      phiBallPlus k ν p lam x + (p - 2) * phiBallMinus k ν p lam x = 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hlam1 : 1 ≤ ‖x‖ ^ lam := Real.one_le_rpow hx.le (by norm_num)
    have hm₁ : a₁ ∈ puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam) :=
      ⟨ha₁, mem_jumpBall_iff.mpr (by rw [hn₁ x hx0]; exact hlam1)⟩
    have hm₂ : a₂ ∈ puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam) :=
      ⟨ha₂, mem_jumpBall_iff.mpr (by rw [hn₂ x hx0]; exact hlam1)⟩
    have hcos₁ : angleCos x (k x a₁) = 1 := by
      rw [hk₁, ← one_smul ℝ (unitVec x)]; exact angleCos_unitVec_pos hx0 zero_lt_one
    have hcos₂ : angleCos x (k x a₂) = 0 := by
      rw [hk₂, ← one_smul ℝ (orthVec x)]; exact angleCos_orthVec x 1
    rw [phiBallPlus_def, phiBallMinus_def, dirac_pair_setIntegral, dirac_pair_setIntegral,
      setIntegral_dirac_of_mem _ hm₁, setIntegral_dirac_of_mem _ hm₂,
      setIntegral_dirac_of_mem _ hm₁, setIntegral_dirac_of_mem _ hm₂,
      hn₁ x hx0, hn₂ x hx0, hcos₁, hcos₂]
    simp only [smul_eq_mul]; norm_num [p]; ring
  have hev_pos : ∀ᶠ x in cobounded (State 2),
      0 < extendedGenerator ℓ k ν (radialLyapunov φ p) x := by
    refine tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 4) |>.mono fun x hx4 ↦ ?_
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hx1 : 1 < ‖x‖ := by linarith
    set r := ‖x‖
    have hr_pos : 0 < r := by linarith
    rw [extendedGenerator_def, dirac_pair_setIntegral, setIntegral_dirac_of_mem _ ha₁,
      setIntegral_dirac_of_mem _ ha₂, smul_eq_mul]
    have hnorm1_le : ‖k x a₁‖ ≤ 1 := by rw [hn₁ x hx0]
    have hnorm2_le : ‖k x a₂‖ ≤ 1 := by rw [hn₂ x hx0]
    have hf1 : fderiv ℝ (radialLyapunov φ p) x (k x a₁) = 1 / (2 * Real.sqrt r) := by
      rw [hk₁, fderiv_radialLyapunov_of_one_lt_norm (isSmoothRadialLyapunovBase_smoothRadialBase 2)
        p hx1, unitVec_of_ne_zero hx0, inner_smul_right, real_inner_self_eq_norm_sq]
      have hr2 : r ^ (p - 2) * (r⁻¹ * r ^ 2) = (Real.sqrt r)⁻¹ := by
        rw [show p - 2 = -(3 / 2 : ℝ) by norm_num [p],
          show r⁻¹ * r ^ 2 = r ^ (1 : ℝ) by rw [Real.rpow_one]; field_simp [hr_pos.ne'],
          ← Real.rpow_add hr_pos, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
      rw [mul_assoc, hr2, div_eq_mul_inv]; norm_num [p]; ring
    have hx_p1 : ‖x + unitVec x‖ = r + 1 := by
      have hsq := norm_sq_add_combo hx0 1 0
      simp only [one_smul, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hsq
      nlinarith [norm_nonneg (x + unitVec x), hr_pos]
    have hV1 : radialLyapunov φ p (x + k x a₁) - radialLyapunov φ p x =
        Real.sqrt (r + 1) - Real.sqrt r := by
      rw [hk₁, radialLyapunov_eq_of_one_lt_norm (isSmoothRadialLyapunovBase_smoothRadialBase 2) p
        (by linarith : 1 < ‖x + unitVec x‖),
        radialLyapunov_eq_of_one_lt_norm (isSmoothRadialLyapunovBase_smoothRadialBase 2) p hx1,
        hx_p1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring
    have hV2 : radialLyapunov φ p (x + k x a₂) - radialLyapunov φ p x =
        radialLyapunov (smoothRadialBase 2) (1 / 2) (x + (1 : ℝ) • orthVec x) -
          radialLyapunov (smoothRadialBase 2) (1 / 2) x := by
      rw [hk₂, one_smul]
    have hf0 : fderiv ℝ (radialLyapunov φ p) x (ℓ x) = 0 := by simp [ℓ]
    have hf2 : fderiv ℝ (radialLyapunov φ p) x (k x a₂) = 0 := by
      rw [hk₂, ← one_smul ℝ (orthVec x)]; exact fderiv_radialLyapunov_half_orth x 1
    simp only [hf0, zero_add, hnorm1_le, hnorm2_le, ite_true, hf1, hf2, sub_zero, hV1, hV2]
    have hterm1 : 2 * (Real.sqrt (r + 1) - Real.sqrt r - 1 / (2 * Real.sqrt r)) =
        -(1 / (Real.sqrt r * (Real.sqrt (r + 1) + Real.sqrt r) ^ 2)) := by
      have hid := sqrt_add_sub_sqrt_sub_id hr_pos zero_le_one
      rw [one_pow] at hid
      rw [hid]; field_simp
    have hterm2 := (radialLyapunov_half_orth_sub_ge_and_le hx4 zero_le_one le_rfl).1
    simp only [one_pow, one_div] at hterm2
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hr32 : r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hprod_lt : r < Real.sqrt (r + 1) * Real.sqrt r :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hr_pos.le]; nlinarith)
    have hinv_lt : 2 / r < 1 := by rw [div_lt_one hr_pos]; linarith
    have hden_cmp : (4 + 2 / r ^ 2) * r ^ (3 / 2 : ℝ) <
        Real.sqrt r * (Real.sqrt (r + 1) + Real.sqrt r) ^ 2 := by
      rw [hr32]
      have hmid : (4 + 2 / r ^ 2) * (Real.sqrt r * r) = Real.sqrt r * (4 * r + 2 / r) := by
        field_simp [hr_pos.ne']
      rw [hmid]
      refine mul_lt_mul_of_pos_left ?_ hsr_pos
      have h2 : (Real.sqrt (r + 1) + Real.sqrt r) ^ 2 =
          2 * r + 1 + 2 * (Real.sqrt (r + 1) * Real.sqrt r) := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ r + 1), Real.sq_sqrt hr_pos.le]
      linarith
    have hrecip : 1 / (Real.sqrt r * (Real.sqrt (r + 1) + Real.sqrt r) ^ 2) <
        ((4 + 2 / r ^ 2) * r ^ (3 / 2 : ℝ))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (by positivity) hden_cmp
    linarith
  refine ⟨isSmoothRadialLyapunovBase_smoothRadialBase 2, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, hk_meas, ?_, hev_pos, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    refine ⟨dirac_pair_integrableOn _ _ _ _, dirac_pair_integrableOn _ _ _ _,
      dirac_pair_integrableOn _ _ _ _, ?_, hbp_bm_zero x hx⟩
    have hnot₁ : a₁ ∉ puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖ := by
      rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hn₁ x hx0] at h1; linarith
    have hnot₂ : a₂ ∉ puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖ := by
      rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hn₂ x hx0] at h1; linarith
    rw [driftGeneratorPart_def, dirac_pair_setIntegral, setIntegral_dirac_of_notMem _ hnot₁,
      setIntegral_dirac_of_notMem _ hnot₂]
    simp [ℓ]
  · intro η _
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1), hev_pos]
      with x hx1 hgen
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hlam1 : 1 ≤ ‖x‖ ^ lam := Real.one_le_rpow hx1.le (by norm_num)
    have hnot_big₁ : a₁ ∉ puncturedState 2 ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖ := by
      rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hn₁ x hx0] at h1; linarith
    have hnot_big₂ : a₂ ∉ puncturedState 2 ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖ := by
      rintro ⟨_, h1⟩; rw [mem_jumpAnnulus_iff, hn₂ x hx0] at h1; linarith
    have hnot_lg₁ : a₁ ∉ puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ := by
      rintro ⟨_, h1⟩; rw [Set.mem_compl_iff, mem_jumpBall_iff, hn₁ x hx0] at h1; exact h1 hx1.le
    have hnot_lg₂ : a₂ ∉ puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ := by
      rintro ⟨_, h1⟩; rw [Set.mem_compl_iff, mem_jumpBall_iff, hn₂ x hx0] at h1; exact h1 hx1.le
    have hbig : phiBig k ν p lam x = 0 := by
      rw [phiBig_def, dirac_pair_setIntegral, setIntegral_dirac_of_notMem _ hnot_big₁,
        setIntegral_dirac_of_notMem _ hnot_big₂, smul_eq_mul]; ring
    have hlarge : phiLarge k ν p x = 0 := by
      rw [phiLarge_def, dirac_pair_setIntegral, setIntegral_dirac_of_notMem _ hnot_lg₁,
        setIntegral_dirac_of_notMem _ hnot_lg₂, smul_eq_mul]; ring
    rw [hbp_bm_zero x hx1, hbig, hlarge]; simpa using hgen

/-- Strict gap showing that the second denominator in the source paper's formula for $C_1(x)$
(eq. (43)) strictly underestimates the true denominator $(1 - r)^{4 - p}$. -/
theorem ballC1_second_denom_sign_gap {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp : p < 2) :
    1 / ((1 + r) ^ (2 - p) * (1 - r) ^ 2) < 1 / (1 - r) ^ (4 - p) := by
  have h1mr : 0 < 1 - r := by linarith
  have hlt : (1 - r) ^ (2 - p) < (1 + r) ^ (2 - p) :=
    Real.rpow_lt_rpow h1mr.le (by linarith) (by linarith)
  have hmul : (1 - r) ^ (4 - p) < (1 + r) ^ (2 - p) * (1 - r) ^ 2 := by
    calc (1 - r) ^ (4 - p) = (1 - r) ^ ((2 - p) + 2) := by ring_nf
      _ = (1 - r) ^ (2 - p) * (1 - r) ^ (2 : ℝ) := Real.rpow_add h1mr _ _
      _ = (1 - r) ^ (2 - p) * (1 - r) ^ 2 := by norm_cast
      _ < (1 + r) ^ (2 - p) * (1 - r) ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos h1mr)
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos h1mr _) hmul

end TaylorAndBallCounterexamples

end Papers.arxiv_2409_01720
