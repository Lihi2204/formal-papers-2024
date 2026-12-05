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

public import PaperLib.Probability.LevyProcess.SubordinatorFourier
public import Papers.arxiv_2409_01720.ErgodicityTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Theorem 1 (Cases 1 and 2a) with $\frac{p}{4}$

Formalizes concrete, zero-`sorry`, standard-Lean-axioms counterexamples showing that Theorem 1
(Case 1, eq. (29), and Case 2a, eq. (31)) from Victoria Knopova and Yana Mokanu,
*On ergodic property of the solution to a Lévy-driven SDE* (`arXiv:2409.01720`), fails with the
source paper's $\frac{p}{4}$ ball coefficient:
`Papers.arxiv_2409_01720.theorem1_case1_quarter_counterexample` and
`Papers.arxiv_2409_01720.theorem1_case2a_quarter_counterexample`.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology ENNReal

section Helpers

private noncomputable def φ₂ : State 2 → ℝ := smoothFlatRadialBase 2
private noncomputable def V₂ : State 2 → ℝ := radialLyapunov φ₂ (1 / 2)
private noncomputable def e₀ : ℝ → State 2 := fun t ↦ !₂[t, 0]
private noncomputable def e₁ : ℝ → State 2 := fun t ↦ !₂[0, t]
private noncomputable def orthVec (x : State 2) : State 2 := !₂[-(unitVec x) 1, (unitVec x) 0]
private lemma hφ₂ : IsSmoothRadialLyapunovBase φ₂ :=
  isSmoothRadialLyapunovBase_smoothFlatRadialBase 2
private lemma hV₂_cd : ContDiff ℝ 2 V₂ :=
  (contDiff_radialLyapunov_smoothFlatRadialBase 2 (by norm_num)).of_le (by simp)
private lemma coord_meas (i : Fin 2) : Measurable (fun u : State 2 ↦ u i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
private lemma he₀ : Measurable e₀ := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
private lemma he₁ : Measurable e₁ := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
private lemma ne0_0 {a b : ℝ} (ha : a ≠ 0) : (!₂[a, b] : State 2) ≠ 0 :=
  fun h ↦ ha (by simpa using congr_arg (fun v : State 2 ↦ v 0) h)
private lemma ne0_1 {a b : ℝ} (hb : b ≠ 0) : (!₂[a, b] : State 2) ≠ 0 :=
  fun h ↦ hb (by simpa using congr_arg (fun v : State 2 ↦ v 1) h)
private lemma lp2_fst_ne {a b c d : ℝ} (h : a ≠ c) : (!₂[a, b] : State 2) ≠ !₂[c, d] :=
  fun he ↦ h (by simpa using congr_arg (fun v : State 2 ↦ v 0) he)
private lemma orthVec_zero : orthVec 0 = 0 := by
  ext i; fin_cases i <;> simp [orthVec, unitVec_zero]
private lemma inner_self_orthVec (x : State 2) : inner ℝ x (orthVec x) = 0 := by
  by_cases hx : x = 0; · simp [hx, orthVec_zero]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [orthVec, unitVec_of_ne_zero hx, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring
private lemma norm_orthVec {x : State 2} (hx : x ≠ 0) : ‖orthVec x‖ = 1 := by
  have hu : ‖unitVec x‖ ^ 2 = 1 := by rw [norm_unitVec_of_ne_zero hx, one_pow]
  have hsq : ‖orthVec x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu ⊢
    simp only [orthVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hu ⊢
    linarith only [hu, show (-(unitVec x).ofLp 1) ^ 2 + (unitVec x).ofLp 0 ^ 2 =
      (unitVec x).ofLp 0 ^ 2 + (unitVec x).ofLp 1 ^ 2 by ring]
  nlinarith only [hsq, norm_nonneg (orthVec x)]
private lemma norm_orthVec_le (x : State 2) : ‖orthVec x‖ ≤ 1 := by
  by_cases hx : x = 0 <;> [simp [hx, orthVec_zero]; exact (norm_orthVec hx).le]
private lemma norm_unitVec_le (x : State 2) : ‖unitVec x‖ ≤ 1 := by
  by_cases hx : x = 0 <;> [simp [hx, unitVec_zero]; exact (norm_unitVec_of_ne_zero hx).le]
private lemma measurable_angleCos (x : State 2) : Measurable (angleCos x) := by
  have hm : Measurable (unitVec : State 2 → State 2) := by
    rw [funext unitVec_def]; exact Measurable.ite (measurableSet_singleton 0)
      measurable_const (continuous_norm.measurable.inv.smul measurable_id)
  rw [show angleCos x = fun u ↦ inner ℝ (unitVec x) (unitVec u) from funext (angleCos_def x)]
  exact (innerSL ℝ (unitVec x)).continuous.measurable.comp hm
private lemma angleCos_orthVec (x : State 2) (c : ℝ) : angleCos x (c • orthVec x) = 0 := by
  by_cases hx : x = 0; · simp [angleCos_def, hx]
  by_cases hc : c = 0; · simp [angleCos_def, hc]
  have ho : c • orthVec x ≠ 0 :=
    smul_ne_zero hc fun h ↦ by have := norm_orthVec hx; simp [h] at this
  rw [angleCos_eq_inner_div hx ho, inner_smul_right, inner_self_orthVec, mul_zero, zero_div]
private lemma angleCos_unitVec_pos {x : State 2} {c : ℝ} (hx : x ≠ 0) (hc : 0 < c) :
    angleCos x (c • unitVec x) = 1 := by
  have hu : c • unitVec x ≠ 0 := fun h ↦ by
    have hn : ‖c • unitVec x‖ = c := by
      rw [norm_smul, norm_unitVec_of_ne_zero hx, Real.norm_of_nonneg hc.le, mul_one]
    simp [h] at hn; linarith only [hn, hc]
  rw [angleCos_eq_inner_div hx hu, inner_smul_right, unitVec_of_ne_zero hx, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  field_simp [norm_ne_zero_iff.mpr hx, hc.ne']
private lemma angleCos_neg_smul_self {x : State 2} {c : ℝ} (hx : x ≠ 0) (hc : 0 < c) :
    angleCos x (-(c • x)) = -1 := by
  rw [angleCos_eq_inner_div hx (neg_ne_zero.mpr (smul_ne_zero hc.ne' hx)), inner_neg_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
  field_simp [norm_ne_zero_iff.mpr hx, hc.ne']
private lemma norm_sq_add_combo {x : State 2} (hx : x ≠ 0) (a b : ℝ) :
    ‖x + (a • unitVec x + b • orthVec x)‖ ^ 2 = (‖x‖ + a) ^ 2 + b ^ 2 := by
  have h1 : inner ℝ (unitVec x) (orthVec x) = 0 := by
    rw [unitVec_of_ne_zero hx, inner_smul_left, RCLike.conj_to_real, inner_self_orthVec, mul_zero]
  have hin : inner ℝ x (a • unitVec x + b • orthVec x) = ‖x‖ * a := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_orthVec, mul_zero,
      add_zero, unitVec_of_ne_zero hx, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hx]
  have hsq : ‖a • unitVec x + b • orthVec x‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1, norm_smul,
      norm_smul, norm_unitVec_of_ne_zero hx, norm_orthVec hx, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs]; ring
  rw [norm_add_sq_real, hin, hsq]; ring
private lemma norm_min_one_smul_le {a : ℝ} (ha : 0 ≤ a) {v : State 2} (hv : ‖v‖ ≤ 1) :
    ‖min 1 a • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one ha)]
  exact (mul_le_mul (min_le_left _ _) hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
private lemma norm_min_one_rpow_smul_le {x v : State 2} (hv : ‖v‖ ≤ 1) {M α t : ℝ}
    (hxM : ‖x‖ ≤ M) (hα : 0 ≤ α) (ht0 : 0 ≤ t) :
    ‖min 1 (‖x‖ ^ α * max t 0) • v‖ ≤ 1 ∧ ‖min 1 (‖x‖ ^ α * max t 0) • v‖ ≤ M ^ α * t := by
  have hnon : 0 ≤ ‖x‖ ^ α * max t 0 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (le_max_right _ _)
  refine ⟨norm_min_one_smul_le hnon hv, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one hnon), max_eq_left ht0]
  exact (mul_le_mul ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg x) hxM hα) ht0)) hv (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg ((norm_nonneg x).trans hxM) _) ht0)).trans_eq (mul_one _)
private lemma fderiv_V₂_orth {x : State 2} (hx : 1 < ‖x‖) (c : ℝ) :
    fderiv ℝ V₂ x (c • orthVec x) = 0 := by
  rw [V₂, fderiv_radialLyapunov_of_one_lt_norm hφ₂ (1 / 2) hx, inner_smul_right,
    inner_self_orthVec, mul_zero, mul_zero]
private lemma fderiv_V₂_unitVec {x : State 2} (hx : 1 < ‖x‖) (s : ℝ) :
    fderiv ℝ V₂ x (s • unitVec x) = s / (2 * Real.sqrt ‖x‖) := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  rw [V₂, fderiv_radialLyapunov_of_one_lt_norm hφ₂ (1 / 2) hx, unitVec_of_ne_zero hx0,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, Real.sqrt_eq_rpow]
  rw [show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) * (s * (‖x‖⁻¹ * ‖x‖ ^ 2)) =
      (s / 2) * (‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (1 : ℝ)) by
      rw [Real.rpow_one]; field_simp [hr.ne'],
    ← Real.rpow_add hr, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr.le,
    div_eq_mul_inv]; ring
private lemma rpow_three_halves_eq_sqrt_mul {r : ℝ} (hr : 0 < r) :
    r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
private lemma rpow_half_mul_self {r : ℝ} (hr : 0 < r) :
    r ^ ((1 / 2 : ℝ) - 1) * r = r ^ (1 / 2 : ℝ) := by
  conv_lhs => rhs; rw [← Real.rpow_one r]
  rw [← Real.rpow_add hr]; norm_num
private lemma rpow_half_10000 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
  rw [← Real.sqrt_eq_rpow, show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma V₂_orth_sub_ge {x : State 2} (hx : 4 ≤ ‖x‖) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 2 / ((4 + 2 / ‖x‖ ^ 2) * ‖x‖ ^ (3 / 2 : ℝ)) ≤ V₂ (x + s • orthVec x) - V₂ x := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx]); set r := ‖x‖
  have hr : 0 < r := by linarith only [hx]
  have hsq : ‖x + s • orthVec x‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [show s • orthVec x = (0 : ℝ) • unitVec x + s • orthVec x by simp,
      norm_sq_add_combo hx0 0 s]; ring
  set R := ‖x + s • orthVec x‖; set a := Real.sqrt R; set b := Real.sqrt r
  have hge : r ≤ R := by nlinarith only [hsq, hr, norm_nonneg (x + s • orthVec x)]
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith only [hr, hge])
  have hb : 0 < b := Real.sqrt_pos.mpr hr
  have hR_ub : R ≤ r * (1 + 1 / (2 * r ^ 2)) := by
    have he : (r * (1 + 1 / (2 * r ^ 2))) ^ 2 = r ^ 2 + 1 + 1 / (4 * r ^ 2) := by
      field_simp [hr.ne']; ring
    nlinarith only [hsq, he, show s ^ 2 ≤ 1 by nlinarith only [hs0, hs1],
      show 0 ≤ 1 / (4 * r ^ 2) by positivity, show 0 ≤ r * (1 + 1 / (2 * r ^ 2)) by positivity]
  have ha_ub : a ≤ b * (1 + 1 / (4 * r ^ 2)) := by
    have he : (b * (1 + 1 / (4 * r ^ 2))) ^ 2 =
        r * (1 + 1 / (2 * r ^ 2)) + r / (16 * r ^ 4) := by
      rw [mul_pow, Real.sq_sqrt hr.le]; ring
    nlinarith only [Real.sq_sqrt (by linarith only [hr, hge] : 0 ≤ R), hR_ub, he,
      show 0 ≤ r / (16 * r ^ 4) by positivity, show 0 ≤ b * (1 + 1 / (4 * r ^ 2)) by positivity]
  have hden : (a + b) * (R + r) ≤ (4 + 2 / r ^ 2) * (b * r) := by
    have hi : 1 / (8 * r ^ 4) ≤ 1 / (2 * r ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [show 1 ≤ r ^ 2 by nlinarith only [hx], hr]
    have hm := mul_le_mul (by linarith only [ha_ub] : a + b ≤ b * (2 + 1 / (4 * r ^ 2)))
      (by linarith only [hR_ub] : R + r ≤ r * (2 + 1 / (2 * r ^ 2))) (by positivity) (by positivity)
    have hp : (2 + 1 / (4 * r ^ 2)) * (2 + 1 / (2 * r ^ 2)) ≤ 4 + 2 / r ^ 2 := by
      linarith only [hi, show (2 + 1 / (4 * r ^ 2)) * (2 + 1 / (2 * r ^ 2)) =
        4 + 3 / (2 * r ^ 2) + 1 / (8 * r ^ 4) by ring,
        show 3 / (2 * r ^ 2) + 1 / (2 * r ^ 2) = 2 / r ^ 2 by ring]
    nlinarith only [hm, mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ b * r)]
  have hab : (a - b) * ((a + b) * (R + r)) = s ^ 2 := by
    have h1 : (a - b) * (a + b) = R - r := by
      nlinarith only [Real.sq_sqrt (by linarith only [hr, hge] : 0 ≤ R), Real.sq_sqrt hr.le]
    calc (a - b) * ((a + b) * (R + r)) = (a - b) * (a + b) * (R + r) := by ring
      _ = s ^ 2 := by rw [h1]; nlinarith only [hsq]
  rw [V₂, radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by linarith only [hx, hge]),
    radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by linarith only [hx]),
    show (1 + R ^ (1 / 2 : ℝ)) - (1 + r ^ (1 / 2 : ℝ)) = a - b by
      simp only [← Real.sqrt_eq_rpow]; ring,
    (eq_div_iff (by positivity)).mpr hab, rpow_three_halves_eq_sqrt_mul hr]
  exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hden
private lemma V₂_unit_rem_ge {x : State 2} (hx : 4 ≤ ‖x‖) {s : ℝ} (hs0 : 0 ≤ s) :
    -(s ^ 2 / (8 * ‖x‖ ^ (3 / 2 : ℝ))) ≤
      V₂ (x + s • unitVec x) - V₂ x - fderiv ℝ V₂ x (s • unitVec x) := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  have hnorm : ‖x + s • unitVec x‖ = ‖x‖ + s := by
    have hsq := norm_sq_add_combo hx0 s 0
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    nlinarith only [hsq, hr, hs0, norm_nonneg (x + s • unitVec x)]
  set a := Real.sqrt (‖x‖ + s); set b := Real.sqrt ‖x‖
  have hsum : 0 < a + b := by positivity
  have hb0 : b ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have ha2 : a ^ 2 = ‖x‖ + s := Real.sq_sqrt (by linarith only [hr, hs0])
  have hb2 : b ^ 2 = ‖x‖ := Real.sq_sqrt hr.le
  have hsub : a - b = s / (a + b) := (eq_div_iff hsum.ne').mpr (by nlinarith only [ha2, hb2])
  have hid : a - b - s / (2 * b) = -(s ^ 2 / (2 * b * (a + b) ^ 2)) := by
    rw [hsub, div_sub_div _ _ hsum.ne' (mul_ne_zero two_ne_zero hb0),
      show s * (2 * b) - (a + b) * s = -(s * (a - b)) by ring, hsub]
    field_simp [hb0, hsum.ne']
  rw [V₂, radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by linarith only [hx, hs0, hnorm]),
    radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by linarith only [hx]), ← V₂,
    fderiv_V₂_unitVec (by linarith only [hx]) s, hnorm,
    show (1 + (‖x‖ + s) ^ (1 / 2 : ℝ)) - (1 + ‖x‖ ^ (1 / 2 : ℝ)) - s / (2 * b) =
      a - b - s / (2 * b) by simp only [← Real.sqrt_eq_rpow, a, b]; ring,
    hid, neg_le_neg_iff]
  have hsq : 4 * ‖x‖ ≤ (a + b) ^ 2 := by
    calc 4 * ‖x‖ = (2 * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hr.le]; norm_num
      _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.sqrt_le_sqrt (by linarith only [hs0] : ‖x‖ ≤ ‖x‖ + s)]) 2
  exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
    (by rw [rpow_three_halves_eq_sqrt_mul hr]; nlinarith only [hsq, Real.sqrt_nonneg ‖x‖])
private lemma exists_taylor_bounds_on_compact {V : State 2 → ℝ} (hV : ContDiff ℝ 2 V)
    (K : Set (State 2)) (hK : IsCompact K) :
    ∃ M D₁ D₂ : ℝ, 1 ≤ M ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ x ∈ K, ‖x‖ ≤ M) ∧ (∀ x ∈ K, ‖fderiv ℝ V x‖ ≤ D₁) ∧
      (∀ x ∈ K, ∀ h : State 2, ‖h‖ ≤ 1 → |V (x + h) - V x - fderiv ℝ V x h| ≤ D₂ * ‖h‖ ^ 2) := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨M₀, hM₀⟩; set M := max M₀ 1
  have hxM : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx ↦ (mem_closedBall_zero_iff.mp (hM₀ hx)).trans
    (le_max_left _ _)
  rcases ((isCompact_closedBall (0 : State 2) (M + 1)).image
    ((hV.continuous_fderiv (by decide)).norm)).bddAbove with ⟨D₁₀, hD₁₀⟩
  rcases ((isCompact_closedBall (0 : State 2) (M + 1)).image
    ((hV.continuous_iteratedFDeriv (m := 2) (by decide)).norm)).bddAbove with ⟨D₂₀, hD₂₀⟩
  refine ⟨M, max D₁₀ 0, max D₂₀ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _, hxM,
    fun x hx ↦ (hD₁₀ ⟨x, mem_closedBall_zero_iff.mpr (by linarith only [hxM x hx]), rfl⟩).trans
      (le_max_left _ _), fun x hx h hh ↦ ?_⟩
  rw [taylor_integral_remainder_contDiff2 (fun θ _ ↦ hV.contDiffAt :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 V (x + θ • h)), ← Real.norm_eq_abs]
  have hbd : ‖∫ θ in (0 : ℝ)..1, (1 - θ) * iteratedFDeriv ℝ 2 V (x + θ • h) ![h, h]‖ ≤
      (max D₂₀ 0 * ‖h‖ ^ 2) * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have hpt : ‖x + θ • h‖ ≤ M + 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
      nlinarith only [hxM x hx, hh, hθ.1, hθ.2, norm_nonneg h])
    have hev : ‖iteratedFDeriv ℝ 2 V (x + θ • h) ![h, h]‖ ≤ max D₂₀ 0 * ‖h‖ ^ 2 := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← sq]
      exact mul_le_mul_of_nonneg_right ((hD₂₀ ⟨x + θ • h, mem_closedBall_zero_iff.mpr hpt,
        rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (by rw [abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith only [hθ.1])
      hev (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa using hbd
private noncomputable def ρ₀ (t : ℝ) : ℝ := t ^ (-(5 / 2 : ℝ))
private noncomputable def ν₁D : Measure ℝ := ProbabilityTheory.subordinatorDensityMeasure ρ₀
private lemma measurable_ρ₀ : Measurable ρ₀ := by unfold ρ₀; fun_prop
private lemma ρ₀_nonneg {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ ρ₀ t :=
  Real.rpow_nonneg ht.1.le _
private lemma ν₁D_compl_Ioc_eq_zero : ν₁D (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
  rw [ν₁D, ProbabilityTheory.subordinatorDensityMeasure_def,
    withDensity_apply _ measurableSet_Ioc.compl, Measure.restrict_restrict measurableSet_Ioc.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
private lemma ae_mem_Ioc_ν₁D : ∀ᵐ t ∂ν₁D, t ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_iff.mpr ν₁D_compl_Ioc_eq_zero
private lemma map_restrict_eq_self {e : ℝ → State 2} (he : Measurable e) {S : Set (State 2)}
    (hS : MeasurableSet S) (hsub : ∀ t ∈ Set.Ioc (0 : ℝ) 1, e t ∈ S) :
    (Measure.map e ν₁D).restrict S = Measure.map e ν₁D := by
  rw [Measure.restrict_map he hS]
  exact congr_arg _ (Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_ν₁D.mono hsub))
private lemma map_restrict_eq_zero {e : ℝ → State 2} (he : Measurable e) {S : Set (State 2)}
    (hS : MeasurableSet S) (hdisj : ∀ t ∈ Set.Ioc (0 : ℝ) 1, e t ∉ S) :
    (Measure.map e ν₁D).restrict S = 0 := by
  rw [Measure.restrict_eq_zero, Measure.map_apply he hS]
  exact measure_mono_null (fun t ht ↦ by by_contra hn; exact hdisj t (by simpa using hn) ht)
    ν₁D_compl_Ioc_eq_zero
private lemma restrict_dirac_of_mem {a : State 2} {S : Set (State 2)} (hS : MeasurableSet S)
    (ha : a ∈ S) : (Measure.dirac a).restrict S = Measure.dirac a :=
  Measure.restrict_eq_self_of_ae_mem ((MeasureTheory.ae_dirac_iff hS).mpr ha)
private lemma restrict_dirac_of_notMem {a : State 2} {S : Set (State 2)} (hS : MeasurableSet S)
    (ha : a ∉ S) : (Measure.dirac a).restrict S = 0 :=
  Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem ha])
private lemma integrable_dirac_pair {E : Type*} [NormedAddCommGroup E] (f : State 2 → E)
    {c : ENNReal} (hc : c ≠ ⊤) (a b : State 2) :
    Integrable f (c • Measure.dirac a + Measure.dirac b) :=
  ((integrable_dirac (a := a) eNorm_lt_top).smul_measure hc).add_measure
    (integrable_dirac (a := b) eNorm_lt_top)
private lemma integral_dirac_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : State 2 → E) {c : ENNReal} (hc : c ≠ ⊤) (a b : State 2) :
    ∫ u, f u ∂(c • Measure.dirac a + Measure.dirac b) = c.toReal • f a + f b := by
  rw [integral_add_measure ((integrable_dirac (a := a) eNorm_lt_top).smul_measure hc)
      (integrable_dirac (a := b) eNorm_lt_top),
    integral_smul_measure, integral_dirac (f := f) a, integral_dirac (f := f) b]
private lemma integrable_of_bound_sq_ν₁D {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |f t| ≤ C * t ^ 2) : Integrable f ν₁D := by
  rw [ν₁D, ProbabilityTheory.subordinatorDensityMeasure_def, integrable_withDensity_iff
    measurable_ρ₀.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom : Integrable (fun t : ℝ ↦ C * t ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))).const_mul
      C
  refine hdom.mono' (hf.mul measurable_ρ₀.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [ENNReal.toReal_ofReal (ρ₀_nonneg ht), Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ₀_nonneg ht)]
  have hp : t ^ 2 * ρ₀ t = t ^ (-(1 / 2 : ℝ)) := by
    rw [ρ₀, ← Real.rpow_natCast t 2, ← Real.rpow_add ht.1]; norm_num
  linarith only [mul_le_mul_of_nonneg_right (hbd t ht) (ρ₀_nonneg ht),
    show (C * t ^ 2) * ρ₀ t = C * t ^ (-(1 / 2 : ℝ)) by rw [mul_assoc, hp]]
private lemma integral_eq_setIntegral_Ioc_ν₁D (f : ℝ → ℝ) :
    ∫ t, f t ∂ν₁D = ∫ t in Set.Ioc (0 : ℝ) 1, ρ₀ t * f t := by
  rw [ν₁D]; conv_lhs => rw [← ProbabilityTheory.restrict_Ioi_subordinatorDensityMeasure ρ₀]
  exact ProbabilityTheory.integral_subordinatorDensityMeasure
    measurable_ρ₀ (fun _ ht ↦ ρ₀_nonneg ht) f
private lemma integral_sq_ν₁D : ∫ t : ℝ, (max t 0) ^ 2 ∂ν₁D = 2 := by
  rw [integral_eq_setIntegral_Ioc_ν₁D, setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      show ρ₀ t * (max t 0) ^ 2 = t ^ (-(1 / 2 : ℝ)) by
        rw [max_eq_left ht.1.le, ρ₀, ← Real.rpow_natCast t 2, ← Real.rpow_add ht.1]; norm_num,
    Real.setIntegral_Ioc_zero_rpow (by norm_num) zero_le_one]; norm_num
private lemma integral_min_one_mul_sq_ν₁D {A : ℝ} (hA : 1 ≤ A) :
    ∫ t : ℝ, (min 1 (A * max t 0)) ^ 2 ∂ν₁D = (8 / 3 : ℝ) * A ^ (3 / 2 : ℝ) - 2 / 3 := by
  rw [integral_eq_setIntegral_Ioc_ν₁D]; have hAp : 0 < A := by linarith only [hA]
  set c := 1 / A; have hc_pos : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hAp).mpr hA
  have hAt1 : ∀ t ∈ Set.Ioc (0 : ℝ) c,
      ρ₀ t * (min 1 (A * max t 0)) ^ 2 = A ^ 2 * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
    have hAt : A * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht.2 hAp.le).trans_eq (mul_one_div_cancel hAp.ne')
    rw [max_eq_left ht.1.le, min_eq_right hAt, ρ₀, mul_pow, ← mul_assoc,
      mul_comm (t ^ (-(5 / 2 : ℝ))) (A ^ 2), mul_assoc, ← Real.rpow_natCast t 2,
      ← Real.rpow_add ht.1]; norm_num
  have hAt2 : ∀ t ∈ Set.Ioc c 1, ρ₀ t * (min 1 (A * max t 0)) ^ 2 = t ^ (-(5 / 2 : ℝ)) :=
    fun t ht ↦ by
      have hAt : 1 ≤ A * t := (mul_one_div_cancel hAp.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left ht.1.le hAp.le)
      rw [max_eq_left (hc_pos.trans ht.1).le, min_eq_left hAt, one_pow, mul_one, ρ₀]
  have hi1 : IntegrableOn (fun t ↦ ρ₀ t * (min 1 (A * max t 0)) ^ 2) (Set.Ioc 0 c) volume :=
    IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le hc_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))).const_mul (A ^ 2))
      (fun t ht ↦ (hAt1 t ht).symm) measurableSet_Ioc
  have hi2 : IntegrableOn (fun t ↦ ρ₀ t * (min 1 (A * max t 0)) ^ 2) (Set.Ioc c 1) volume :=
    IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc1).mp
      (intervalIntegral.intervalIntegrable_rpow
        (Or.inr (Set.notMem_uIcc_of_lt hc_pos (hc_pos.trans_le hc1)))))
      (fun t ht ↦ (hAt2 t ht).symm) measurableSet_Ioc
  rw [← Set.Ioc_union_Ioc_eq_Ioc hc_pos.le hc1,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2,
    setIntegral_congr_fun measurableSet_Ioc hAt1, setIntegral_congr_fun measurableSet_Ioc hAt2,
    integral_const_mul, Real.setIntegral_Ioc_zero_rpow (by norm_num) hc_pos.le,
    Real.setIntegral_Ioc_rpow (by norm_num) hc_pos hc1, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num, Real.one_rpow, show c = A⁻¹ from one_div A,
    show (A⁻¹ : ℝ) ^ (1 / 2 : ℝ) = A ^ (-(1 / 2 : ℝ)) by
      rw [Real.inv_rpow hAp.le, Real.rpow_neg hAp.le],
    show (A⁻¹ : ℝ) ^ (-(3 / 2 : ℝ)) = A ^ (3 / 2 : ℝ) by
      rw [Real.rpow_neg (inv_nonneg.mpr hAp.le), Real.inv_rpow hAp.le, inv_inv],
    show A ^ 2 * (A ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ)) = 2 * (A ^ 2 * A ^ (-(1 / 2 : ℝ))) by ring,
    show A ^ 2 * A ^ (-(1 / 2 : ℝ)) = A ^ (3 / 2 : ℝ) by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_add hAp]; norm_num]; ring
private lemma integrable_min_one_mul_sq_ν₁D {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun t : ℝ ↦ (min 1 (A * max t 0)) ^ 2) ν₁D :=
  integrable_of_bound_sq_ν₁D ((measurable_const.min (measurable_const.mul
    (measurable_id.max measurable_const))).pow_const 2) (C := A ^ 2) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg _), max_eq_left ht.1.le, ← mul_pow]
      exact pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hA ht.1.le)) (min_le_right _ _) 2
private lemma taylor_map_ν₁D_le {k : State 2 → State 2 → State 2} {x : State 2}
    (hk : Measurable (k x)) {e : ℝ → State 2} (he : Measurable e) {D₂ C : ℝ} (hD₂ : 0 ≤ D₂)
    (hrem : ∀ h : State 2, ‖h‖ ≤ 1 → |V₂ (x + h) - V₂ x - fderiv ℝ V₂ x h| ≤ D₂ * ‖h‖ ^ 2)
    (hke : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖k x (e t)‖ ≤ 1 ∧ ‖k x (e t)‖ ≤ C * t) :
    let g : State 2 → ℝ := fun u ↦ V₂ (x + k x u) - V₂ x -
      if ‖k x u‖ ≤ 1 then fderiv ℝ V₂ x (k x u) else 0
    Integrable g (Measure.map e ν₁D) ∧ ∫ u, g u ∂(Measure.map e ν₁D) ≤ 2 * (D₂ * C ^ 2) := by
  intro g
  have h1 : Measurable (fun u ↦ V₂ (x + k x u) - V₂ x) :=
    ((hV₂_cd.continuous.comp (continuous_const.add continuous_id)).measurable.comp hk).sub
      measurable_const
  have h2 : Measurable (fun u ↦ fderiv ℝ V₂ x (k x u)) :=
    (fderiv ℝ V₂ x).continuous.measurable.comp hk
  have hg_meas : Measurable g :=
    h1.sub (Measurable.ite (measurableSet_le hk.norm measurable_const) h2 measurable_const)
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |g (e t)| ≤ (D₂ * C ^ 2) * t ^ 2 := fun t ht ↦ by
    rcases hke t ht with ⟨hk1, hnorm⟩; simp only [g, hk1, ite_true]
    calc |V₂ (x + k x (e t)) - V₂ x - fderiv ℝ V₂ x (k x (e t))|
        ≤ D₂ * ‖k x (e t)‖ ^ 2 := hrem _ hk1
      _ ≤ D₂ * (C * t) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hD₂
      _ = (D₂ * C ^ 2) * t ^ 2 := by ring
  have hge := integrable_of_bound_sq_ν₁D (hg_meas.comp he) hbd
  have hdom : Integrable (fun t : ℝ ↦ (D₂ * C ^ 2) * (max t 0) ^ 2) ν₁D :=
    (integrable_of_bound_sq_ν₁D ((measurable_id.max measurable_const).pow_const 2) (C := 1)
      fun t ht ↦ by
        change |max t 0 ^ 2| ≤ 1 * t ^ 2
        rw [max_eq_left ht.1.le, abs_of_nonneg (sq_nonneg _), one_mul]).const_mul (D₂ * C ^ 2)
  refine ⟨(integrable_map_measure hg_meas.aestronglyMeasurable he.aemeasurable).mpr hge, ?_⟩
  calc ∫ u, g u ∂(Measure.map e ν₁D) = ∫ t, g (e t) ∂ν₁D :=
        integral_map he.aemeasurable hg_meas.aestronglyMeasurable
    _ ≤ ∫ t, (D₂ * C ^ 2) * (max t 0) ^ 2 ∂ν₁D := integral_mono_ae hge hdom
        (ae_mem_Ioc_ν₁D.mono fun t ht ↦ by
          change g (e t) ≤ (D₂ * C ^ 2) * max t 0 ^ 2; rw [max_eq_left ht.1.le]
          exact (le_abs_self _).trans (hbd t ht))
    _ = 2 * (D₂ * C ^ 2) := by rw [integral_const_mul, integral_sq_ν₁D]; ring
private lemma integral_map_ν₁D_min_one_sq {e : ℝ → State 2} (he : Measurable e)
    {f : State 2 → ℝ} (hf : Measurable f) {A : ℝ} (hA : 1 ≤ A)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f (e t) = (min 1 (A * max t 0)) ^ 2) :
    Integrable f (Measure.map e ν₁D) ∧
      ∫ u, f u ∂(Measure.map e ν₁D) = (8 / 3 : ℝ) * A ^ (3 / 2 : ℝ) - 2 / 3 := by
  have hi : Integrable (f ∘ e) ν₁D := (integrable_min_one_mul_sq_ν₁D (by linarith only [hA])).congr
    (ae_mem_Ioc_ν₁D.mono fun t ht ↦ (heq t ht).symm)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).mpr hi, ?_⟩
  rw [integral_map he.aemeasurable hf.aestronglyMeasurable,
    integral_congr_ae (ae_mem_Ioc_ν₁D.mono heq), integral_min_one_mul_sq_ν₁D hA]
private lemma le_integral_map_ν₁D_min_one_sq {e : ℝ → State 2} (he : Measurable e)
    {f : State 2 → ℝ} (hf : Integrable f (Measure.map e ν₁D)) {c A : ℝ} (hA : 1 ≤ A)
    (hlb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, c * (min 1 (A * max t 0)) ^ 2 ≤ f (e t)) :
    c * ((8 / 3 : ℝ) * A ^ (3 / 2 : ℝ) - 2 / 3) ≤ ∫ u, f u ∂(Measure.map e ν₁D) := by
  have hm := (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).mp hf
  calc c * ((8 / 3 : ℝ) * A ^ (3 / 2 : ℝ) - 2 / 3)
      = ∫ t : ℝ, c * (min 1 (A * max t 0)) ^ 2 ∂ν₁D := by
          rw [integral_const_mul, integral_min_one_mul_sq_ν₁D hA]
    _ ≤ ∫ t : ℝ, f (e t) ∂ν₁D := integral_mono_ae ((integrable_min_one_mul_sq_ν₁D
        (by linarith only [hA])).const_mul c) hm (ae_mem_Ioc_ν₁D.mono hlb)
    _ = ∫ u, f u ∂(Measure.map e ν₁D) :=
        (integral_map he.aemeasurable hf.aestronglyMeasurable).symm
private lemma orth_taylor_map_lb {e : ℝ → State 2} (he : Measurable e) {x : State 2}
    (hx : 4 ≤ ‖x‖) {A C : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (h42 : 4 + 2 / ‖x‖ ^ 2 ≤ C⁻¹)
    {R : State 2 → ℝ} (hR : Integrable R (Measure.map e ν₁D))
    (hRe : ∀ t ∈ Set.Ioc (0 : ℝ) 1, R (e t) = V₂ (x + min 1 (A * max t 0) • orthVec x) - V₂ x -
      fderiv ℝ V₂ x (min 1 (A * max t 0) • orthVec x)) :
    C * ‖x‖ ^ (-(3 / 2 : ℝ)) * ((8 / 3 : ℝ) * A ^ (3 / 2 : ℝ) - 2 / 3) ≤
      ∫ u, R u ∂Measure.map e ν₁D := by
  have hr : 0 < ‖x‖ := by linarith only [hx]
  refine le_integral_map_ν₁D_min_one_sq he hR hA fun t ht ↦ ?_
  set s := min 1 (A * max t 0)
  have hs0 : 0 ≤ s := le_min zero_le_one (mul_nonneg (by linarith only [hA]) (le_max_right _ _))
  have hc_le : C * ‖x‖ ^ (-(3 / 2 : ℝ)) * s ^ 2 ≤
      s ^ 2 / ((4 + 2 / ‖x‖ ^ 2) * ‖x‖ ^ (3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hr.le, show C * (‖x‖ ^ (3 / 2 : ℝ))⁻¹ * s ^ 2 =
      s ^ 2 / (C⁻¹ * ‖x‖ ^ (3 / 2 : ℝ)) by field_simp [hC.ne']]
    exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
      (mul_le_mul_of_nonneg_right h42 (Real.rpow_nonneg hr.le _))
  rw [hRe t ht, fderiv_V₂_orth (by linarith only [hx]) s, sub_zero]
  exact hc_le.trans (V₂_orth_sub_ge hx hs0 (min_le_left _ _))
private lemma rpow_inv_nat_ge {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (hn : n ≠ 0) (hab : a ^ n ≤ b) :
    a ≤ b ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
          Real.rpow_one]
    _ ≤ b ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) hab (by positivity)
private lemma ev_norm_ge (R : ℝ) : ∀ᶠ x : State 2 in cobounded (State 2), R ≤ ‖x‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop R)
private lemma limsup_ereal_eq_of_tendsto {g : State 2 → ℝ} {c : ℝ}
    (hg : Tendsto g (cobounded (State 2)) (𝓝 c)) :
    limsup (fun x : State 2 ↦ ((g x : ℝ) : EReal)) (cobounded (State 2)) = (c : EReal) :=
  ((continuous_coe_real_ereal.continuousAt.tendsto).comp hg).limsup_eq
private lemma liminf_ereal_eq_of_tendsto {g : State 2 → ℝ} {c : ℝ}
    (hg : Tendsto g (cobounded (State 2)) (𝓝 c)) :
    liminf (fun x : State 2 ↦ ((g x : ℝ) : EReal)) (cobounded (State 2)) = (c : EReal) :=
  ((continuous_coe_real_ereal.continuousAt.tendsto).comp hg).liminf_eq
private lemma limsup_const_of_eventually {g : State 2 → ℝ} {c R : ℝ}
    (h : ∀ {x : State 2}, R ≤ ‖x‖ → g x = c) :
    limsup (fun x : State 2 ↦ ((g x : ℝ) : EReal)) (cobounded (State 2)) = (c : EReal) :=
  limsup_ereal_eq_of_tendsto
    (tendsto_const_nhds.congr' ((ev_norm_ge R).mono fun _ hx ↦ (h hx).symm))
private lemma liminf_const_of_eventually {g : State 2 → ℝ} {c R : ℝ}
    (h : ∀ {x : State 2}, R ≤ ‖x‖ → g x = c) :
    liminf (fun x : State 2 ↦ ((g x : ℝ) : EReal)) (cobounded (State 2)) = (c : EReal) :=
  liminf_ereal_eq_of_tendsto
    (tendsto_const_nhds.congr' ((ev_norm_ge R).mono fun _ hx ↦ (h hx).symm))
private lemma tendsto_norm_rpow_neg_cobounded {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : State 2 ↦ ‖x‖ ^ (-α)) (cobounded (State 2)) (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_norm_cobounded_atTop
private lemma not_exists_lyapunov_of_rpow_lb {ℓ : State 2 → State 2}
    {k : State 2 → State 2 → State 2} {ν : Measure (State 2)} {p q c R₀ : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hR₀ : 0 ≤ R₀)
    (hL : ∀ {x : State 2}, R₀ ≤ ‖x‖ → c * ‖x‖ ^ q ≤ extendedGenerator ℓ k ν V₂ x) :
    ¬ ∃ K > 0, ∃ C > 0, ∀ x : State 2,
      extendedGenerator ℓ k ν V₂ x ≤ -K * V₂ x ^ (q / p) + C := by
  rintro ⟨K, hK, C, hC, hle⟩
  set R := max R₀ ((c⁻¹ * (C + 1)) ^ q⁻¹); set x : State 2 := !₂[R, 0]
  have hx_norm : ‖x‖ = R := by
    have hsq : ‖x‖ ^ 2 = R ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith only [hsq, norm_nonneg x, le_trans hR₀ (le_max_left R₀ ((c⁻¹ * (C + 1)) ^ q⁻¹))]
  have hV_nn : 0 ≤ V₂ x ^ (q / p) :=
    Real.rpow_nonneg (by rw [V₂]; linarith only [one_le_radialLyapunov hφ₂ (1 / 2) x]) _
  have hpow : C + 1 ≤ c * ‖x‖ ^ q := by
    rw [hx_norm]
    calc C + 1 = c * (((c⁻¹ * (C + 1)) ^ q⁻¹) ^ q) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq.ne', Real.rpow_one]
          field_simp [hc.ne']
      _ ≤ c * R ^ q := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq.le) hc.le
  linarith only [@hL x (by rw [hx_norm]; exact le_max_left _ _),
    (hle x).trans (show -K * V₂ x ^ (q / p) + C ≤ C by nlinarith only [hK, hV_nn]), hpow]

end Helpers

section Case1

private noncomputable def ν₁ : Measure (State 2) := Measure.map e₀ ν₁D
private noncomputable def k₁ (x u : State 2) : State 2 :=
  min 1 (‖x‖ ^ (7 / 6 : ℝ) * max (u 0) 0) • orthVec x
private noncomputable def ℓ₁ (x : State 2) : State 2 := -(‖x‖ ^ (3 / 4 : ℝ)) • unitVec x
private lemma k₁_meas (x : State 2) : Measurable (k₁ x) :=
  (measurable_const.min (measurable_const.mul ((coord_meas 0).max measurable_const))).smul
    measurable_const
private lemma k₁_e₀_ub (x : State 2) {M : ℝ} (hxM : ‖x‖ ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖k₁ x (e₀ t)‖ ≤ 1 ∧ ‖k₁ x (e₀ t)‖ ≤ M ^ (7 / 6 : ℝ) * t := by
  rw [k₁]; exact norm_min_one_rpow_smul_le (norm_orthVec_le x) hxM (by norm_num) ht.1.le
private lemma k₁_norm_le (x u : State 2) : ‖k₁ x u‖ ≤ 1 := by
  rw [k₁]; exact norm_min_one_smul_le
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (le_max_right _ _)) (norm_orthVec_le x)
private lemma case1_ann_empty {x : State 2} : puncturedState 2 ∩ jumpAnnulus k₁ x 1 ‖x‖ = ∅ :=
  Set.eq_empty_of_forall_notMem fun u hu ↦ by
    linarith only [(mem_jumpAnnulus_iff.mp hu.2).1, k₁_norm_le x u]
private lemma case1_large_empty {x : State 2} (hx : 1 ≤ ‖x‖) :
    puncturedState 2 ∩ (jumpBall k₁ x ‖x‖)ᶜ = ∅ :=
  Set.eq_empty_of_forall_notMem fun u hu ↦ by
    have h1 : ‖x‖ < ‖k₁ x u‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using hu.2
    linarith only [h1, k₁_norm_le x u, hx]
private lemma case1_big_empty {x : State 2} (hx : 1 ≤ ‖x‖) :
    puncturedState 2 ∩ jumpAnnulus k₁ x (‖x‖ ^ (1 / 2 : ℝ)) ‖x‖ = ∅ :=
  Set.eq_empty_of_forall_notMem fun u hu ↦ by
    have hl : 1 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
    linarith only [(mem_jumpAnnulus_iff.mp hu.2).1, k₁_norm_le x u, hl]
private lemma case1_res_ball {x : State 2} (hx : 1 ≤ ‖x‖) :
    ν₁.restrict (puncturedState 2 ∩ jumpBall k₁ x (‖x‖ ^ (1 / 2 : ℝ))) = ν₁ :=
  map_restrict_eq_self he₀
    ((measurableSet_puncturedState 2).inter (measurableSet_jumpBall (k₁_meas x) _))
    fun t ht ↦ ⟨mem_puncturedState_iff.mpr (ne0_0 ht.1.ne'),
      mem_jumpBall_iff.mpr ((k₁_norm_le x _).trans (Real.one_le_rpow hx (by norm_num)))⟩
private lemma case1_ball_plus {x : State 2} (hx : 1 < ‖x‖) :
    phiBallPlus k₁ ν₁ (1 / 2) (1 / 2) x =
      (8 / 3 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) - (2 / 3 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  have hint := (integral_map_ν₁D_min_one_sq he₀ ((k₁_meas x).norm.pow_const 2)
    (A := ‖x‖ ^ (7 / 6 : ℝ)) (Real.one_le_rpow hx.le (by norm_num)) fun t _ ↦ by
      rw [k₁, show (e₀ t) 0 = t from rfl, norm_smul, norm_orthVec hx0, mul_one,
        Real.norm_of_nonneg (le_min zero_le_one
          (mul_nonneg (Real.rpow_nonneg hr.le _) (le_max_right _ _)))]).2
  rw [phiBallPlus_def, case1_res_ball hx.le, ν₁, hint,
    show (‖x‖ ^ (7 / 6 : ℝ)) ^ (3 / 2 : ℝ) = ‖x‖ ^ (7 / 4 : ℝ) by
      rw [← Real.rpow_mul hr.le]; norm_num,
    mul_sub, ← mul_assoc, mul_comm (‖x‖ ^ ((1 / 2 : ℝ) - 2)) (8 / 3 : ℝ), mul_assoc,
    show ‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ (7 / 4 : ℝ) = ‖x‖ ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_add hr]; norm_num,
    show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num]; ring
private lemma case1_drift {x : State 2} (hx : 1 < ‖x‖) :
    phiDrift ℓ₁ k₁ ν₁ (1 / 2) x = ‖x‖ ^ (1 / 4 : ℝ) ∧
      driftGeneratorPart ℓ₁ k₁ ν₁ V₂ x = -(1 / 2 : ℝ) * 1 * phiDrift ℓ₁ k₁ ν₁ (1 / 2) x := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  have hn : ‖ℓ₁ x‖ = ‖x‖ ^ (3 / 4 : ℝ) := by
    rw [ℓ₁, norm_smul, norm_unitVec_of_ne_zero hx0, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hphi : phiDrift ℓ₁ k₁ ν₁ (1 / 2) x = ‖x‖ ^ (1 / 4 : ℝ) := by
    rw [phiDrift_def, case1_ann_empty, setIntegral_empty, hn,
      max_eq_left (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]; norm_num
  have hcos : angleCos x (ℓ₁ x) = -1 := by
    rw [show ℓ₁ x = -((‖x‖ ^ (3 / 4 : ℝ) * ‖x‖⁻¹) • x) by
      rw [ℓ₁, neg_smul, unitVec_of_ne_zero hx0, smul_smul]]
    exact angleCos_neg_smul_self hx0 (mul_pos (Real.rpow_pos_of_pos hr _) (inv_pos.mpr hr))
  refine ⟨hphi, ?_⟩
  rw [V₂, driftGeneratorPart_radialLyapunov_eq ℓ₁ k₁ ν₁ hφ₂ (1 / 2) hx
      (by rw [case1_ann_empty]; exact integrableOn_empty),
    case1_ann_empty, setIntegral_empty, add_zero, hphi, hn, hcos, mul_neg_one,
    show (1 / 2 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 1) * -‖x‖ ^ (3 / 4 : ℝ) =
      -(1 / 2 : ℝ) * 1 * (‖x‖ ^ ((1 / 2 : ℝ) - 1) * ‖x‖ ^ (3 / 4 : ℝ)) by ring,
    ← Real.rpow_add hr]
  norm_num
private lemma case1_bdd (K : Set (State 2)) (hK : IsCompact K) :
    BddAbove (extendedGenerator ℓ₁ k₁ ν₁ V₂ '' K) := by
  rcases exists_taylor_bounds_on_compact hV₂_cd K hK with
    ⟨M, D₁, D₂, hM1, hD₁, hD₂, hxM, hfd_bd, hrem_bd⟩
  refine ⟨D₁ * M ^ (3 / 4 : ℝ) + 2 * (D₂ * (M ^ (7 / 6 : ℝ)) ^ 2), ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  rw [extendedGenerator_def, ν₁, map_restrict_eq_self he₀ (measurableSet_puncturedState 2)
    fun t ht ↦ mem_puncturedState_iff.mpr (ne0_0 ht.1.ne')]
  have hℓ_le : ‖ℓ₁ x‖ ≤ M ^ (3 / 4 : ℝ) := by
    rw [ℓ₁, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg x) (hxM x hxK) (by norm_num))
      (norm_unitVec_le x) (norm_nonneg _)
      (Real.rpow_nonneg (by linarith only [hM1]) _)).trans_eq (mul_one _)
  exact add_le_add ((le_abs_self _).trans (((fderiv ℝ V₂ x).le_opNorm (ℓ₁ x)).trans
      (mul_le_mul (hfd_bd x hxK) hℓ_le (norm_nonneg _) hD₁)))
    (taylor_map_ν₁D_le (k₁_meas x) he₀ hD₂ (hrem_bd x hxK) fun t ht ↦ k₁_e₀_ub x (hxM x hxK) ht).2
private lemma case1_L_lb {x : State 2} (hx4 : 4 ≤ ‖x‖) :
    (1 / 12 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) ≤ extendedGenerator ℓ₁ k₁ ν₁ V₂ x := by
  have hr : 0 < ‖x‖ := by linarith only [hx4]
  have hx1 : 1 < ‖x‖ := by linarith only [hx4]
  rcases exists_taylor_bounds_on_compact hV₂_cd {x} isCompact_singleton with
    ⟨_, _, D₂, _, _, hD₂, hxM, _, hrem_bd⟩
  have hint := (taylor_map_ν₁D_le (k₁_meas x) he₀ hD₂ (hrem_bd x rfl)
    (fun t ht ↦ k₁_e₀_ub x (hxM x rfl) ht)).1
  rw [extendedGenerator_def, ν₁, map_restrict_eq_self he₀ (measurableSet_puncturedState 2)
    fun t ht ↦ mem_puncturedState_iff.mpr (ne0_0 ht.1.ne')]
  have hfd_ℓ : fderiv ℝ V₂ x (ℓ₁ x) = -(1 / 2 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) := by
    rw [ℓ₁, fderiv_V₂_unitVec hx1, Real.sqrt_eq_rpow,
      show -(‖x‖ ^ (3 / 4 : ℝ)) / (2 * ‖x‖ ^ (1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * (‖x‖ ^ (3 / 4 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_neg hr.le]; ring, ← Real.rpow_add hr]; norm_num
  have h42 : 4 + 2 / ‖x‖ ^ 2 ≤ (8 / 33 : ℝ)⁻¹ := by
    have hd : 2 / ‖x‖ ^ 2 ≤ 2 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hx4])
    linarith only [hd, show (8 / 33 : ℝ)⁻¹ = 33 / 8 by norm_num]
  have hball := orth_taylor_map_lb he₀ hx4 (A := ‖x‖ ^ (7 / 6 : ℝ)) (C := 8 / 33)
    (Real.one_le_rpow hx1.le (by norm_num)) (by norm_num) h42 hint fun t _ ↦ by
      have hk1 := k₁_norm_le x (e₀ t)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk1 hn, k₁, show (e₀ t) 0 = t from rfl]
  have hr32 : ‖x‖ ^ (-(3 / 2 : ℝ)) ≤ 1 / 8 :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hx4 (by norm_num)).trans_eq
      (by rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num)
  rw [show (‖x‖ ^ (7 / 6 : ℝ)) ^ (3 / 2 : ℝ) = ‖x‖ ^ (7 / 4 : ℝ) by
      rw [← Real.rpow_mul hr.le]; norm_num,
    show (8 / 33 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) * ((8 / 3 : ℝ) * ‖x‖ ^ (7 / 4 : ℝ) - 2 / 3) =
      (64 / 99 : ℝ) * (‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (7 / 4 : ℝ)) -
        (16 / 99 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) by ring,
    show ‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (7 / 4 : ℝ) = ‖x‖ ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_add hr]; norm_num] at hball
  linarith only [hfd_ℓ, hball, hr32, Real.one_le_rpow hx1.le (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Counterexample showing that Theorem 1, Case 1 ("Drift-induced" ergodicity, eq. (29)) fails
when the small-jump ball coefficient is $\frac{p}{4}$ instead of $\frac{p}{2}$: all Case 1
hypotheses hold (with $\zeta = 1$, $\tilde{C}^{drift}_+ = \frac{8}{3}$,
$\tilde{C}^{drift}_- = C^{big} = C^{large} = 0$, $K^{drift} = 1$, $\gamma^{drift} = \frac{1}{4}$,
and source inequality $-\frac{1}{6} < 0$), yet $\mathcal{L}V(x) \ge \frac{1}{12}\|x\|^{1/4}$ for
large $\|x\|$. -/
theorem theorem1_case1_quarter_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let ζ : ℝ := 1
    let φ := smoothFlatRadialBase 2
    let ν_1D : Measure ℝ :=
      ProbabilityTheory.subordinatorDensityMeasure (fun t : ℝ ↦ t ^ (-(5 / 2 : ℝ)))
    let ν : Measure (State 2) := Measure.map (fun t : ℝ ↦ !₂[t, 0]) ν_1D
    let k : State 2 → State 2 → State 2 :=
      fun x u ↦
        min 1 (‖x‖ ^ (7 / 6 : ℝ) * max (u 0) 0) • !₂[-(unitVec x) 1, (unitVec x) 0]
    let ℓ : State 2 → State 2 := fun x ↦ -(‖x‖ ^ (3 / 4 : ℝ)) • unitVec x
    IsSmoothRadialLyapunovBase φ ∧ (0 < p ∧ p < 1) ∧ (0 ≤ lam ∧ lam < 1) ∧ (0 < ζ ∧ ζ ≤ 2) ∧
      (∀ x : State 2, Measurable (k x)) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (k x) (puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam)) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x) ∧
      constBig ℓ k ν p lam = (0 : EReal) ∧
      constLarge ℓ k ν p = (0 : EReal) ∧
      constTildeDriftPlus ℓ k ν p lam = ((8 / 3 : ℝ) : EReal) ∧
      constTildeDriftMinus ℓ k ν p lam = (0 : EReal) ∧
      HasDriftPowerLowerBound ℓ k ν p 1 (1 / 4) ∧
      (∀ K : Set (State 2), IsCompact K →
        BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K)) ∧
      -p * ζ + (p / 4) * ((8 / 3 : ℝ) + (p - 2) * 0) + 0 + 0 < 0 ∧
      ¬ ∃ K > 0, ∃ C > 0, ∀ x : State 2,
        extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
          -K * radialLyapunov φ p x ^ ((1 / 4 : ℝ) / p) + C := by
  intro p lam ζ φ ν_1D ν k ℓ
  rw [show p = 1 / 2 from rfl, show lam = 1 / 2 from rfl, show ζ = 1 from rfl,
    show φ = φ₂ from rfl, show ν = ν₁ from rfl, show k = k₁ from rfl, show ℓ = ℓ₁ from rfl,
    show radialLyapunov φ₂ (1 / 2 : ℝ) = V₂ from rfl]
  refine ⟨hφ₂, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    k₁_meas, (ev_norm_ge 2).mono fun _ _ ↦ by rw [case1_ann_empty]; exact integrableOn_empty,
    Eventually.of_forall fun x ↦ ?_, (ev_norm_ge 2).mono fun x hx ↦ by
      rw [case1_large_empty (by linarith only [hx])]; exact integrableOn_empty,
    (ev_norm_ge 2).mono fun x hx ↦ (case1_drift (by linarith only [hx])).2.le, ?_, ?_, ?_, ?_, ?_,
    case1_bdd, by norm_num, not_exists_lyapunov_of_rpow_lb (by norm_num) (by norm_num) (by norm_num)
      case1_L_lb⟩
  · refine ((integrable_map_measure ((k₁_meas x).norm.pow_const 2).aestronglyMeasurable
      he₀.aemeasurable).mpr (integrable_of_bound_sq_ν₁D (((k₁_meas x).norm.pow_const 2).comp he₀)
        (C := ‖x‖ ^ (7 / 3 : ℝ)) fun t ht ↦ ?_)).mono_measure Measure.restrict_le_self
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _)]
    calc ‖k₁ x (e₀ t)‖ ^ 2 ≤ (‖x‖ ^ (7 / 6 : ℝ) * t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (k₁_e₀_ub x le_rfl ht).2 2
      _ = ‖x‖ ^ (7 / 3 : ℝ) * t ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num
  · rw [constBig_def]; exact limsup_const_of_eventually (R := 2) fun {x} hx ↦ by
      rw [phiBig_def, case1_big_empty (by linarith only [hx]), setIntegral_empty, mul_zero,
        zero_div]
  · rw [constLarge_def]; exact limsup_const_of_eventually (R := 2) fun {x} hx ↦ by
      rw [phiLarge_def, case1_large_empty (by linarith only [hx]), setIntegral_empty, zero_div]
  · rw [constTildeDriftPlus_def]
    have h0 : (8 / 3 : ℝ) - 2 / 3 * (0 : ℝ) = 8 / 3 := by norm_num
    refine limsup_ereal_eq_of_tendsto ((h0 ▸ ((tendsto_const_nhds (x := (8 / 3 : ℝ))).sub
      ((tendsto_norm_rpow_neg_cobounded (by norm_num : (0 : ℝ) < 7 / 4)).const_mul
        (2 / 3 : ℝ)))).congr' ((ev_norm_ge 2).mono fun x hx ↦ ?_))
    have hr : 0 < ‖x‖ := by linarith only [hx]
    dsimp only
    rw [case1_ball_plus (by linarith only [hx]), (case1_drift (by linarith only [hx])).1,
      sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne', mul_div_assoc,
      show ‖x‖ ^ (-(3 / 2 : ℝ)) / ‖x‖ ^ (1 / 4 : ℝ) = ‖x‖ ^ (-(7 / 4 : ℝ)) by
        rw [← Real.rpow_sub hr]; norm_num]
  · rw [constTildeDriftMinus_def]; exact liminf_const_of_eventually (R := 2) fun {x} _ ↦ by
      rw [phiBallMinus_def, setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by
        rw [show k₁ x u = min 1 (‖x‖ ^ (7 / 6 : ℝ) * max (u 0) 0) • orthVec x from rfl,
          angleCos_orthVec]; simp, mul_zero, zero_div]
  · rw [hasDriftPowerLowerBound_def]; exact ⟨zero_lt_one, 2, by norm_num, fun x hx ↦ by
      rw [one_mul]; exact (case1_drift (by linarith only [hx])).1.ge⟩

end Case1

section Case2a

private noncomputable def a₂ : State 2 := !₂[2, 0]
private noncomputable def a₃ : State 2 := !₂[3, 0]
private noncomputable def a₄ : State 2 := !₂[4, 0]
private noncomputable def c₂ : ℝ≥0∞ := 47 / 40
private noncomputable def cₐ : ℝ≥0∞ := 1 / 2
private noncomputable def c₄ : ℝ≥0∞ := 13 / 5000
private noncomputable def ν₂ : Measure (State 2) :=
  Measure.map e₀ ν₁D + c₂ • Measure.map e₁ ν₁D + cₐ • Measure.dirac a₂ +
    Measure.dirac a₃ + c₄ • Measure.dirac a₄
private noncomputable def k₂ (x u : State 2) : State 2 :=
  if u 1 = 0 ∧ u 0 ≤ 1 then min 1 (‖x‖ ^ (4 / 3 : ℝ) * max (u 0) 0) • unitVec x
  else if u 0 = 0 ∧ u 1 ≤ 1 then min 1 (‖x‖ ^ (4 / 3 : ℝ) * max (u 1) 0) • orthVec x
  else if u = a₂ then ‖x‖ • orthVec x else if u = a₃ then -(1 / 2 : ℝ) • x
  else if u = a₄ then (10000 * ‖x‖) • orthVec x else 0
private noncomputable def ℓ₂ (x : State 2) : State 2 := -x
private lemma hc₂ : c₂ ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
private lemma hcₐ : cₐ ≠ ⊤ := by simp [cₐ]
private lemma hc₄ : c₄ ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
private lemma hc₂r : c₂.toReal = 47 / 40 := by simp [c₂, ENNReal.toReal_div]
private lemma hcₐr : cₐ.toReal = 1 / 2 := by simp [cₐ]
private lemma hc₄r : c₄.toReal = 13 / 5000 := by simp [c₄, ENNReal.toReal_div]
private lemma k₂_meas (x : State 2) : Measurable (k₂ x) := by
  have hS : ∀ i j : Fin 2, MeasurableSet {u : State 2 | u i = 0 ∧ u j ≤ 1} := fun i j ↦
    ((isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i) continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j) continuous_const)).measurableSet
  refine Measurable.ite (hS 1 0) ((measurable_const.min (measurable_const.mul
      ((coord_meas 0).max measurable_const))).smul measurable_const)
    (Measurable.ite (hS 0 1) ((measurable_const.min (measurable_const.mul
        ((coord_meas 1).max measurable_const))).smul measurable_const)
      (Measurable.ite (measurableSet_singleton _) measurable_const
        (Measurable.ite (measurableSet_singleton _) measurable_const
          (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const))))
private lemma k₂_e₀ (x : State 2) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    k₂ x (e₀ t) = min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) • unitVec x := by
  rw [k₂, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by simp [e₀], by simpa [e₀] using ht.2⟩ h]; rfl
private lemma k₂_e₁ (x : State 2) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    k₂ x (e₁ t) = min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) • orthVec x := by
  rw [k₂, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp [e₁, ht.1.ne']),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by simp [e₁], by simpa [e₁] using ht.2⟩ h]; rfl
private lemma k₂_a₂ (x : State 2) : k₂ x a₂ = ‖x‖ • orthVec x := by
  rw [k₂, ite_eq_right_iff.mpr fun h ↦ by simp [a₂] at h,
    ite_eq_right_iff.mpr fun h ↦ by simp [a₂] at h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
private lemma k₂_a₃ (x : State 2) : k₂ x a₃ = -(1 / 2 : ℝ) • x := by
  have h32 : a₃ ≠ a₂ := lp2_fst_ne (by norm_num)
  rw [k₂, ite_eq_right_iff.mpr fun h ↦ by simp [a₃] at h,
    ite_eq_right_iff.mpr fun h ↦ by simp [a₃] at h,
    ite_eq_right_iff.mpr fun h ↦ absurd h h32,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
private lemma k₂_a₄ (x : State 2) : k₂ x a₄ = (10000 * ‖x‖) • orthVec x := by
  have h42 : a₄ ≠ a₂ := lp2_fst_ne (by norm_num)
  have h43 : a₄ ≠ a₃ := lp2_fst_ne (by norm_num)
  rw [k₂, ite_eq_right_iff.mpr fun h ↦ by simp [a₄] at h,
    ite_eq_right_iff.mpr fun h ↦ by simp [a₄] at h,
    ite_eq_right_iff.mpr fun h ↦ absurd h h42,
    ite_eq_right_iff.mpr fun h ↦ absurd h h43, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
private lemma k₂_e₀_le (x : State 2) {M : ℝ} (hxM : ‖x‖ ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖k₂ x (e₀ t)‖ ≤ 1 ∧ ‖k₂ x (e₀ t)‖ ≤ M ^ (4 / 3 : ℝ) * t := by
  rw [k₂_e₀ x ht]; exact norm_min_one_rpow_smul_le (norm_unitVec_le x) hxM (by norm_num) ht.1.le
private lemma k₂_e₁_le (x : State 2) {M : ℝ} (hxM : ‖x‖ ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖k₂ x (e₁ t)‖ ≤ 1 ∧ ‖k₂ x (e₁ t)‖ ≤ M ^ (4 / 3 : ℝ) * t := by
  rw [k₂_e₁ x ht]; exact norm_min_one_rpow_smul_le (norm_orthVec_le x) hxM (by norm_num) ht.1.le
private lemma case2a_geom {x : State 2} (hx : 5 ≤ ‖x‖) :
    x ≠ 0 ∧ 1 < ‖x‖ ^ (1 / 2 : ℝ) ∧ ‖x‖ ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) * ‖x‖ ∧
      ‖x‖ ^ (1 / 2 : ℝ) < ‖x‖ := by
  have hsqrt : Real.sqrt ‖x‖ < (1 / 2 : ℝ) * ‖x‖ := by
    nlinarith only [Real.sq_sqrt (by linarith only [hx] : 0 ≤ ‖x‖), Real.sqrt_nonneg ‖x‖, hx]
  have h1 : 1 < ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; linarith only [hx]
  have h2 : ‖x‖ ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) * ‖x‖ := by rw [← Real.sqrt_eq_rpow]; exact hsqrt
  exact ⟨norm_ne_zero_iff.mp (by linarith only [hx]), h1, h2, by linarith only [h2, hx]⟩
private lemma norm_k₂_a₂ {x : State 2} (hx0 : x ≠ 0) : ‖k₂ x a₂‖ = ‖x‖ := by
  rw [k₂_a₂, norm_smul, norm_orthVec hx0, Real.norm_of_nonneg (norm_nonneg _), mul_one]
private lemma norm_k₂_a₃ (x : State 2) : ‖k₂ x a₃‖ = (1 / 2 : ℝ) * ‖x‖ := by
  rw [k₂_a₃, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
private lemma norm_k₂_a₄ {x : State 2} (hx0 : x ≠ 0) : ‖k₂ x a₄‖ = 10000 * ‖x‖ := by
  rw [k₂_a₄, norm_smul, norm_orthVec hx0, Real.norm_of_nonneg (by positivity), mul_one]
private lemma restrict_ν₂ {S : Set (State 2)} {m₀ m₁ m₂ m₃ m₄ : Measure (State 2)}
    (h₀ : (Measure.map e₀ ν₁D).restrict S = m₀) (h₁ : (Measure.map e₁ ν₁D).restrict S = m₁)
    (h₂ : (Measure.dirac a₂).restrict S = m₂) (h₃ : (Measure.dirac a₃).restrict S = m₃)
    (h₄ : (Measure.dirac a₄).restrict S = m₄) :
    ν₂.restrict S = m₀ + c₂ • m₁ + cₐ • m₂ + m₃ + c₄ • m₄ := by
  rw [ν₂, Measure.restrict_add, Measure.restrict_add, Measure.restrict_add, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_smul, h₀, h₁, h₂, h₃, h₄]
private lemma res_ν₂_punctured : ν₂.restrict (puncturedState 2) = ν₂ :=
  have hS := measurableSet_puncturedState 2
  restrict_ν₂ (map_restrict_eq_self he₀ hS fun _ ht ↦ mem_puncturedState_iff.mpr (ne0_0 ht.1.ne'))
    (map_restrict_eq_self he₁ hS fun _ ht ↦ mem_puncturedState_iff.mpr (ne0_1 ht.1.ne'))
    (restrict_dirac_of_mem hS (mem_puncturedState_iff.mpr (ne0_0 (by norm_num))))
    (restrict_dirac_of_mem hS (mem_puncturedState_iff.mpr (ne0_0 (by norm_num))))
    (restrict_dirac_of_mem hS (mem_puncturedState_iff.mpr (ne0_0 (by norm_num))))
private lemma integral_ν₂_eq {g : State 2 → ℝ}
    (h0 : Integrable g (Measure.map e₀ ν₁D)) (h1 : Integrable g (Measure.map e₁ ν₁D)) :
    ∫ u, g u ∂ν₂ = ∫ u, g u ∂Measure.map e₀ ν₁D +
      (47 / 40 : ℝ) * ∫ u, g u ∂Measure.map e₁ ν₁D +
      (1 / 2 : ℝ) * g a₂ + g a₃ + (13 / 5000 : ℝ) * g a₄ := by
  have hi01 := h0.add_measure (h1.smul_measure hc₂)
  have hi01a := hi01.add_measure ((integrable_dirac (a := a₂) eNorm_lt_top).smul_measure hcₐ)
  have hi3 := hi01a.add_measure (integrable_dirac (a := a₃) eNorm_lt_top)
  rw [ν₂, integral_add_measure hi3 ((integrable_dirac (a := a₄) eNorm_lt_top).smul_measure hc₄),
    integral_add_measure hi01a (integrable_dirac (a := a₃) eNorm_lt_top),
    integral_add_measure hi01 ((integrable_dirac (a := a₂) eNorm_lt_top).smul_measure hcₐ),
    integral_add_measure h0 (h1.smul_measure hc₂)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, hc₂r, hcₐr, hc₄r]
private lemma res_ν₂_ball {x : State 2} (hx : 5 ≤ ‖x‖) :
    ν₂.restrict (puncturedState 2 ∩ jumpBall k₂ x (‖x‖ ^ (1 / 2 : ℝ))) =
      Measure.map e₀ ν₁D + c₂ • Measure.map e₁ ν₁D := by
  rcases case2a_geom hx with ⟨hx0, h1l, hlr, hln⟩
  have hS : MeasurableSet (puncturedState 2 ∩ jumpBall k₂ x (‖x‖ ^ (1 / 2 : ℝ))) :=
    (measurableSet_puncturedState 2).inter (measurableSet_jumpBall (k₂_meas x) _)
  refine (restrict_ν₂
    (map_restrict_eq_self he₀ hS fun t ht ↦ ⟨mem_puncturedState_iff.mpr (ne0_0 ht.1.ne'),
      mem_jumpBall_iff.mpr ((k₂_e₀_le x le_rfl ht).1.trans h1l.le)⟩)
    (map_restrict_eq_self he₁ hS fun t ht ↦ ⟨mem_puncturedState_iff.mpr (ne0_1 ht.1.ne'),
      mem_jumpBall_iff.mpr ((k₂_e₁_le x le_rfl ht).1.trans h1l.le)⟩)
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hm := mem_jumpBall_iff.mp h.2; rw [norm_k₂_a₂ hx0] at hm; linarith only [hm, hln])
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hm := mem_jumpBall_iff.mp h.2; rw [norm_k₂_a₃] at hm; linarith only [hm, hlr])
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hm := mem_jumpBall_iff.mp h.2
      rw [norm_k₂_a₄ hx0] at hm; linarith only [hm, hln, hx])).trans (by simp)
private lemma res_ν₂_ann {x : State 2} {r₁ : ℝ} (hx : 5 ≤ ‖x‖) (hr1 : 1 ≤ r₁)
    (hrh : r₁ < (1 / 2 : ℝ) * ‖x‖) :
    ν₂.restrict (puncturedState 2 ∩ jumpAnnulus k₂ x r₁ ‖x‖) =
      cₐ • Measure.dirac a₂ + Measure.dirac a₃ := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hS : MeasurableSet (puncturedState 2 ∩ jumpAnnulus k₂ x r₁ ‖x‖) :=
    (measurableSet_puncturedState 2).inter (measurableSet_jumpAnnulus (k₂_meas x) _ _)
  refine (restrict_ν₂
    (map_restrict_eq_zero he₀ hS fun _ ht h ↦ by
      linarith only [(mem_jumpAnnulus_iff.mp h.2).1, (k₂_e₀_le x le_rfl ht).1, hr1])
    (map_restrict_eq_zero he₁ hS fun _ ht h ↦ by
      linarith only [(mem_jumpAnnulus_iff.mp h.2).1, (k₂_e₁_le x le_rfl ht).1, hr1])
    (restrict_dirac_of_mem hS ⟨mem_puncturedState_iff.mpr (ne0_0 (by norm_num)),
      mem_jumpAnnulus_iff.mpr ⟨by rw [norm_k₂_a₂ hx0]; linarith only [hrh, hx],
        by rw [norm_k₂_a₂ hx0]⟩⟩)
    (restrict_dirac_of_mem hS ⟨mem_puncturedState_iff.mpr (ne0_0 (by norm_num)),
      mem_jumpAnnulus_iff.mpr ⟨by rw [norm_k₂_a₃]; exact hrh,
        by rw [norm_k₂_a₃]; linarith only [hx]⟩⟩)
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hm := (mem_jumpAnnulus_iff.mp h.2).2
      rw [norm_k₂_a₄ hx0] at hm; linarith only [hm, hx])).trans (by simp)
private lemma res_ν₂_large {x : State 2} (hx : 5 ≤ ‖x‖) :
    ν₂.restrict (puncturedState 2 ∩ (jumpBall k₂ x ‖x‖)ᶜ) = c₄ • Measure.dirac a₄ := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hS : MeasurableSet (puncturedState 2 ∩ (jumpBall k₂ x ‖x‖)ᶜ) :=
    (measurableSet_puncturedState 2).inter (measurableSet_jumpBall (k₂_meas x) _).compl
  refine (restrict_ν₂
    (map_restrict_eq_zero he₀ hS fun t ht h ↦ by
      have hg : ‖x‖ < ‖k₂ x (e₀ t)‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using h.2
      linarith only [hg, (k₂_e₀_le x le_rfl ht).1, hx])
    (map_restrict_eq_zero he₁ hS fun t ht h ↦ by
      have hg : ‖x‖ < ‖k₂ x (e₁ t)‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using h.2
      linarith only [hg, (k₂_e₁_le x le_rfl ht).1, hx])
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hg : ‖x‖ < ‖k₂ x a₂‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using h.2
      rw [norm_k₂_a₂ hx0] at hg; linarith only [hg])
    (restrict_dirac_of_notMem hS fun h ↦ by
      have hg : ‖x‖ < ‖k₂ x a₃‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using h.2
      rw [norm_k₂_a₃] at hg; linarith only [hg, hx])
    (restrict_dirac_of_mem hS ⟨mem_puncturedState_iff.mpr (ne0_0 (by norm_num)), by
      simp only [Set.mem_compl_iff, mem_jumpBall_iff, norm_k₂_a₄ hx0]
      linarith only [hx]⟩)).trans (by simp)
private lemma case2a_ball_sq {x : State 2} (hx : 5 ≤ ‖x‖) :
    (Integrable (fun u ↦ ‖k₂ x u‖ ^ 2) (Measure.map e₀ ν₁D) ∧
      ∫ u, ‖k₂ x u‖ ^ 2 ∂Measure.map e₀ ν₁D = (8 / 3 : ℝ) * ‖x‖ ^ (2 : ℝ) - 2 / 3) ∧
    (Integrable (fun u ↦ ‖k₂ x u‖ ^ 2) (Measure.map e₁ ν₁D) ∧
      ∫ u, ‖k₂ x u‖ ^ 2 ∂Measure.map e₁ ν₁D = (8 / 3 : ℝ) * ‖x‖ ^ (2 : ℝ) - 2 / 3) := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  have hfm : Measurable (fun u ↦ ‖k₂ x u‖ ^ 2) := (k₂_meas x).norm.pow_const 2
  have hp2 : (‖x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hr.le]; norm_num
  have hnn : ∀ t : ℝ, 0 ≤ min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) := fun _ ↦
    le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hr.le _) (le_max_right _ _))
  have hf1 := integral_map_ν₁D_min_one_sq he₀ hfm (A := ‖x‖ ^ (4 / 3 : ℝ))
    (Real.one_le_rpow (by linarith only [hx]) (by norm_num)) fun t ht ↦ by
      rw [k₂_e₀ x ht, norm_smul, norm_unitVec_of_ne_zero hx0, mul_one, Real.norm_of_nonneg (hnn t)]
  have hf2 := integral_map_ν₁D_min_one_sq he₁ hfm (A := ‖x‖ ^ (4 / 3 : ℝ))
    (Real.one_le_rpow (by linarith only [hx]) (by norm_num)) fun t ht ↦ by
      rw [k₂_e₁ x ht, norm_smul, norm_orthVec hx0, mul_one, Real.norm_of_nonneg (hnn t)]
  rw [hp2] at hf1 hf2; exact ⟨hf1, hf2⟩
private lemma case2a_ball_minus {x : State 2} (hx : 5 ≤ ‖x‖) :
    phiBallMinus k₂ ν₂ (1 / 2) (1 / 2) x =
      (8 / 3 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) - (2 / 3 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  have hx0 := norm_ne_zero_iff.mp (by linarith only [hx])
  have hr : 0 < ‖x‖ := by linarith only [hx]
  let f : State 2 → ℝ := fun u ↦ ‖k₂ x u‖ ^ 2 * angleCos x (k₂ x u) ^ 2
  have hfm : Measurable f :=
    ((k₂_meas x).norm.pow_const 2).mul (((measurable_angleCos x).comp (k₂_meas x)).pow_const 2)
  have hf1 := integral_map_ν₁D_min_one_sq he₀ hfm (A := ‖x‖ ^ (4 / 3 : ℝ))
    (Real.one_le_rpow (by linarith only [hx]) (by norm_num)) fun t ht ↦ by
      set s := min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0)
      have hs : 0 < s := lt_min zero_lt_one (mul_pos (Real.rpow_pos_of_pos hr _)
        (by rw [max_eq_left ht.1.le]; exact ht.1))
      rw [show f (e₀ t) = ‖k₂ x (e₀ t)‖ ^ 2 * angleCos x (k₂ x (e₀ t)) ^ 2 from rfl, k₂_e₀ x ht,
        show min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) = s from rfl, angleCos_unitVec_pos hx0 hs,
        one_pow, mul_one, norm_smul, norm_unitVec_of_ne_zero hx0, mul_one,
        Real.norm_of_nonneg hs.le]
  have hf2_0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f (e₁ t) = 0 := fun t ht ↦ by
    rw [show f (e₁ t) = ‖k₂ x (e₁ t)‖ ^ 2 * angleCos x (k₂ x (e₁ t)) ^ 2 from rfl,
      k₂_e₁ x ht, angleCos_orthVec]; simp
  have hi2 : Integrable f (Measure.map e₁ ν₁D) :=
    (integrable_map_measure hfm.aestronglyMeasurable he₁.aemeasurable).mpr
      (integrable_of_bound_sq_ν₁D (hfm.comp he₁) (C := 0) fun t ht ↦ by
        rw [Function.comp_apply, hf2_0 t ht, abs_zero, zero_mul])
  rw [phiBallMinus_def, res_ν₂_ball hx, integral_add_measure hf1.1 (hi2.smul_measure hc₂),
    integral_smul_measure, hf1.2, integral_map he₁.aemeasurable hfm.aestronglyMeasurable,
    integral_eq_zero_of_ae (ae_mem_Ioc_ν₁D.mono hf2_0), smul_zero, add_zero,
    show (‖x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖x‖ ^ (2 : ℝ) by
      rw [← Real.rpow_mul hr.le]; norm_num,
    mul_sub, ← mul_assoc, mul_comm (‖x‖ ^ ((1 / 2 : ℝ) - 2)) (8 / 3 : ℝ), mul_assoc,
    show ‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add hr]; norm_num,
    show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num]; ring
private lemma case2a_ball_plus {x : State 2} (hx : 5 ≤ ‖x‖) :
    phiBallPlus k₂ ν₂ (1 / 2) (1 / 2) x = (87 / 40 : ℝ) * phiBallMinus k₂ ν₂ (1 / 2) (1 / 2) x := by
  have hr : 0 < ‖x‖ := by linarith only [hx]
  rcases case2a_ball_sq hx with ⟨hf1, hf2⟩
  rw [phiBallPlus_def, res_ν₂_ball hx, integral_add_measure hf1.1 (hf2.1.smul_measure hc₂),
    integral_smul_measure, hf1.2, hf2.2, smul_eq_mul, hc₂r, case2a_ball_minus hx,
    show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
    show ‖x‖ ^ (-(3 / 2 : ℝ)) * (8 / 3 * ‖x‖ ^ (2 : ℝ) - 2 / 3 +
        47 / 40 * (8 / 3 * ‖x‖ ^ (2 : ℝ) - 2 / 3)) =
      (87 / 40 : ℝ) * ((8 / 3 : ℝ) * (‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ)) -
        (2 / 3 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) by ring,
    show ‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add hr]; norm_num]
private lemma case2a_phis {x : State 2} (hx : 5 ≤ ‖x‖) :
    phiDrift ℓ₂ k₂ ν₂ (1 / 2) x = ‖x‖ ^ (1 / 2 : ℝ) ∧
      driftGeneratorPart ℓ₂ k₂ ν₂ V₂ x =
        -(1 / 2 : ℝ) * (3 / 2 : ℝ) * phiDrift ℓ₂ k₂ ν₂ (1 / 2) x ∧
      phiBig k₂ ν₂ (1 / 2) (1 / 2) x = (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ∧
      phiLarge k₂ ν₂ (1 / 2) x = (13 / 50 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
  rcases case2a_geom hx with ⟨hx0, h1l, hlr, _⟩; have hr : 0 < ‖x‖ := by linarith only [hx]
  have hres₁ := res_ν₂_ann (r₁ := 1) hx le_rfl (by linarith only [hx])
  have hdrift : phiDrift ℓ₂ k₂ ν₂ (1 / 2) x = ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [phiDrift_def, hres₁, integral_dirac_pair (fun u ↦ ‖k₂ x u‖) hcₐ a₂ a₃, smul_eq_mul,
      hcₐr, norm_k₂_a₂ hx0, norm_k₂_a₃, show ℓ₂ x = -x from rfl, norm_neg,
      show (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ = ‖x‖ by ring, max_self, rpow_half_mul_self hr]
  have hpart : driftGeneratorPart ℓ₂ k₂ ν₂ V₂ x =
      -(1 / 2 : ℝ) * (3 / 2 : ℝ) * phiDrift ℓ₂ k₂ ν₂ (1 / 2) x := by
    have hcos_l : angleCos x (ℓ₂ x) = -1 := by
      rw [show ℓ₂ x = -((1 : ℝ) • x) by rw [ℓ₂, one_smul]]
      exact angleCos_neg_smul_self hx0 zero_lt_one
    rw [V₂, driftGeneratorPart_radialLyapunov_eq ℓ₂ k₂ ν₂ hφ₂ (1 / 2) (by linarith only [hx])
        (by rw [IntegrableOn, hres₁]; exact integrable_dirac_pair (k₂ x) hcₐ a₂ a₃),
      show ‖ℓ₂ x‖ = ‖x‖ by rw [ℓ₂, norm_neg], hcos_l, hres₁,
      integral_dirac_pair (fun u ↦ ‖k₂ x u‖ * angleCos x (k₂ x u)) hcₐ a₂ a₃, smul_eq_mul, hcₐr,
      norm_k₂_a₂ hx0, k₂_a₂, angleCos_orthVec, mul_zero, mul_zero, zero_add, norm_k₂_a₃, k₂_a₃,
      show -(1 / 2 : ℝ) • x = -((1 / 2 : ℝ) • x) by rw [neg_smul],
      angleCos_neg_smul_self hx0 (by norm_num), hdrift,
      show (1 / 2 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ * -1 + 1 / 2 * ‖x‖ * -1) =
        -(1 / 2 : ℝ) * (3 / 2 : ℝ) * (‖x‖ ^ ((1 / 2 : ℝ) - 1) * ‖x‖) by ring,
      rpow_half_mul_self hr]
  have hbig : phiBig k₂ ν₂ (1 / 2) (1 / 2) x = (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [phiBig_def, res_ν₂_ann hx h1l.le hlr, integral_dirac_pair (fun u ↦ ‖k₂ x u‖) hcₐ a₂ a₃,
      smul_eq_mul, hcₐr, norm_k₂_a₂ hx0, norm_k₂_a₃,
      show (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ = ‖x‖ by ring, mul_assoc,
      rpow_half_mul_self hr]; norm_num
  have hlarge : phiLarge k₂ ν₂ (1 / 2) x = (13 / 50 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [phiLarge_def, res_ν₂_large hx, integral_smul_measure,
      integral_dirac (f := fun u ↦ ‖k₂ x u‖ ^ (1 / 2 : ℝ)) a₄, smul_eq_mul, hc₄r, norm_k₂_a₄ hx0,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10000) (norm_nonneg x), rpow_half_10000]; ring
  exact ⟨hdrift, hpart, hbig, hlarge⟩
private lemma case2a_bdd (K : Set (State 2)) (hK : IsCompact K) :
    BddAbove (extendedGenerator ℓ₂ k₂ ν₂ V₂ '' K) := by
  rcases exists_taylor_bounds_on_compact hV₂_cd K hK with
    ⟨M, D₁, D₂, hM1, hD₁, hD₂, hxM, hfd_bd, hrem_bd⟩
  rcases ((isCompact_closedBall (0 : State 2) (10001 * M)).image
    hV₂_cd.continuous.abs).bddAbove with ⟨B₀, hB₀⟩
  refine ⟨D₁ * M + (1 + 47 / 40 : ℝ) * (2 * (D₂ * (M ^ (4 / 3 : ℝ)) ^ 2)) +
    (1 / 2 + 1 + 13 / 5000 : ℝ) * (2 * B₀ + D₁), ?_⟩
  rintro _ ⟨x, hxK, rfl⟩; rw [extendedGenerator_def, res_ν₂_punctured]
  have h1 := taylor_map_ν₁D_le (k₂_meas x) he₀ hD₂ (hrem_bd x hxK)
    fun t ht ↦ k₂_e₀_le x (hxM x hxK) ht
  have h2 := taylor_map_ν₁D_le (k₂_meas x) he₁ hD₂ (hrem_bd x hxK)
    fun t ht ↦ k₂_e₁_le x (hxM x hxK) ht
  have hg_pt : ∀ {u : State 2}, ‖k₂ x u‖ ≤ 10000 * M → V₂ (x + k₂ x u) - V₂ x -
      (if ‖k₂ x u‖ ≤ 1 then fderiv ℝ V₂ x (k₂ x u) else 0) ≤ 2 * B₀ + D₁ := by
    intro u hku
    have hVx : |V₂ x| ≤ B₀ :=
      hB₀ ⟨x, mem_closedBall_zero_iff.mpr (by linarith only [hxM x hxK, hM1]), rfl⟩
    have hVxu : |V₂ (x + k₂ x u)| ≤ B₀ := hB₀ ⟨x + k₂ x u,
      mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by linarith only [hxM x hxK, hku])),
      rfl⟩
    have hfd : |if ‖k₂ x u‖ ≤ 1 then fderiv ℝ V₂ x (k₂ x u) else 0| ≤ D₁ := by
      split_ifs with hk1
      · exact ((fderiv ℝ V₂ x).le_opNorm (k₂ x u)).trans
          ((mul_le_mul (hfd_bd x hxK) hk1 (norm_nonneg _) hD₁).trans_eq (mul_one _))
      · simpa using hD₁
    linarith only [(abs_le.mp hVx).1, (abs_le.mp hVxu).2, (abs_le.mp hfd).1]
  have ha₂ := hg_pt (by
    rw [k₂_a₂, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith only [hxM x hxK, norm_orthVec_le x, norm_nonneg x, norm_nonneg (orthVec x), hM1])
  have ha₃ := hg_pt (by rw [norm_k₂_a₃]; linarith only [hxM x hxK, hM1])
  have ha₄ := hg_pt (by
    rw [k₂_a₄, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith only [hxM x hxK, norm_orthVec_le x, norm_nonneg x, norm_nonneg (orthVec x), hM1])
  have hfd_ℓ : fderiv ℝ V₂ x (ℓ₂ x) ≤ D₁ * M := (le_abs_self _).trans
    (((fderiv ℝ V₂ x).le_opNorm (ℓ₂ x)).trans
      (mul_le_mul (hfd_bd x hxK) (by simp only [ℓ₂, norm_neg]; exact hxM x hxK)
        (norm_nonneg _) hD₁))
  rw [integral_ν₂_eq h1.1 h2.1]
  linarith only [hfd_ℓ, h1.2, h2.2, ha₂, ha₃, ha₄]
private lemma case2a_L_lb {x : State 2} (hx100 : 100 ≤ ‖x‖) :
    (1 / 200 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ extendedGenerator ℓ₂ k₂ ν₂ V₂ x := by
  have hx5 : 5 ≤ ‖x‖ := by linarith only [hx100]
  have hx4 : 4 ≤ ‖x‖ := by linarith only [hx100]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hx100])
  have hr : 0 < ‖x‖ := by linarith only [hx100]
  have hx1 : 1 < ‖x‖ := by linarith only [hx100]
  rcases exists_taylor_bounds_on_compact hV₂_cd {x} isCompact_singleton with
    ⟨_, _, D₂, _, _, hD₂, hxM, _, hrem_bd⟩
  let g : State 2 → ℝ := fun u ↦ V₂ (x + k₂ x u) - V₂ x -
    if ‖k₂ x u‖ ≤ 1 then fderiv ℝ V₂ x (k₂ x u) else 0
  have hg1 := (taylor_map_ν₁D_le (k₂_meas x) he₀ hD₂ (hrem_bd x rfl)
    fun t ht ↦ k₂_e₀_le x (hxM x rfl) ht).1
  have hg2 := (taylor_map_ν₁D_le (k₂_meas x) he₁ hD₂ (hrem_bd x rfl)
    fun t ht ↦ k₂_e₁_le x (hxM x rfl) ht).1
  rw [extendedGenerator_def, res_ν₂_punctured, integral_ν₂_eq hg1 hg2]
  have hfd_ℓ : fderiv ℝ V₂ x (ℓ₂ x) = -(1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [ℓ₂, show -x = (-‖x‖) • unitVec x by
        rw [unitVec_of_ne_zero hx0, smul_smul, neg_mul, mul_inv_cancel₀ hr.ne', neg_one_smul],
      fderiv_V₂_unitVec hx1, Real.sqrt_eq_rpow,
      show -‖x‖ / (2 * ‖x‖ ^ (1 / 2 : ℝ)) = -(1 / 2 : ℝ) * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖) by
        rw [Real.rpow_neg hr.le]; ring,
      show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, rpow_half_mul_self hr]
  have hp2 : (‖x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hr.le]; norm_num
  have hp12 : ‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have hg1_lb : -(1 / 3 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ ∫ u, g u ∂Measure.map e₀ ν₁D := by
    have hlb := le_integral_map_ν₁D_min_one_sq he₀ hg1 (A := ‖x‖ ^ (4 / 3 : ℝ))
      (c := -(1 / (8 * ‖x‖ ^ (3 / 2 : ℝ)))) (Real.one_le_rpow hx1.le (by norm_num)) fun t ht ↦ by
        have hs0 : 0 ≤ min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) :=
          le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hr.le _) (le_max_right _ _))
        have hk1 : ‖k₂ x (e₀ t)‖ ≤ 1 := (k₂_e₀_le x le_rfl ht).1
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk1 hn, k₂_e₀ x ht]
        linarith only [V₂_unit_rem_ge hx4 hs0, show -(min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) ^ 2 /
          (8 * ‖x‖ ^ (3 / 2 : ℝ))) = -(1 / (8 * ‖x‖ ^ (3 / 2 : ℝ))) *
          min 1 (‖x‖ ^ (4 / 3 : ℝ) * max t 0) ^ 2 by ring]
    rw [hp2, show -(1 / (8 * ‖x‖ ^ (3 / 2 : ℝ))) * ((8 / 3 : ℝ) * ‖x‖ ^ (2 : ℝ) - 2 / 3) =
      -(1 / 3 : ℝ) * (‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ)) +
        (1 / 12 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_neg hr.le]; ring, hp12] at hlb
    linarith only [hlb, show 0 ≤ (1 / 12 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) by positivity]
  have hg2_lb : (13333 / 20001 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ ∫ u, g u ∂Measure.map e₁ ν₁D := by
    have h42 : 4 + 2 / ‖x‖ ^ 2 ≤ (5000 / 20001 : ℝ)⁻¹ := by
      have hd : 2 / ‖x‖ ^ 2 ≤ 2 / 10000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hx100])
      linarith only [hd, show (5000 / 20001 : ℝ)⁻¹ = 20001 / 5000 by norm_num]
    have hlb := orth_taylor_map_lb he₁ hx4 (A := ‖x‖ ^ (4 / 3 : ℝ)) (C := 5000 / 20001)
      (Real.one_le_rpow hx1.le (by norm_num)) (by norm_num) h42 hg2 fun t ht ↦ by
        have hk1 := (k₂_e₁_le x le_rfl ht).1
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk1 hn, k₂_e₁ x ht]
    have hr32 : ‖x‖ ^ (-(3 / 2 : ℝ)) ≤ (1 / 10000 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
      have hi2 : ‖x‖ ^ (-2 : ℝ) ≤ 1 / 10000 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hx100 (by norm_num)).trans_eq
          (by rw [Real.rpow_neg (by norm_num)]; norm_num)
      calc ‖x‖ ^ (-(3 / 2 : ℝ)) = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hr]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hi2 (Real.rpow_nonneg hr.le _)
    rw [hp2, show 5000 / 20001 * ‖x‖ ^ (-(3 / 2 : ℝ)) * ((8 / 3 : ℝ) * ‖x‖ ^ (2 : ℝ) - 2 / 3) =
      (40000 / 60003 : ℝ) * (‖x‖ ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ)) -
      (10000 / 60003 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) by ring, hp12] at hlb
    linarith only [hlb, mul_le_mul_of_nonneg_left hr32 (by norm_num : (0 : ℝ) ≤ 10000 / 60003)]
  have ha₂_lb : (189 / 1000 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ g a₂ := by
    have hgt : ¬ ‖k₂ x a₂‖ ≤ 1 := by rw [norm_k₂_a₂ hx0]; linarith only [hx100]
    have hsq2 : ‖x + k₂ x a₂‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
      rw [k₂_a₂, show ‖x‖ • orthVec x = (0 : ℝ) • unitVec x + ‖x‖ • orthVec x by simp,
        norm_sq_add_combo hx0 0 ‖x‖]; ring
    have hn2p : ‖x + k₂ x a₂‖ ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
      rw [show ‖x + k₂ x a₂‖ ^ (1 / 2 : ℝ) = (‖x + k₂ x a₂‖ ^ 2) ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num, hsq2,
        Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul hr.le]; norm_num
    have h2_14 : (1189 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge 4 (by positivity) (by decide) (by norm_num)
    simp only [g, hgt, ite_false, sub_zero]
    rw [V₂, radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2)
        (by nlinarith only [hsq2, hx100, norm_nonneg (x + k₂ x a₂)]),
      radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) hx1, hn2p]
    nlinarith only [h2_14, Real.rpow_nonneg hr.le (1 / 2 : ℝ)]
  have ha₃_lb : -(293 / 1000 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ g a₃ := by
    have hgt : ¬ ‖k₂ x a₃‖ ≤ 1 := by rw [norm_k₂_a₃]; linarith only [hx100]
    have hn3 : ‖x + k₂ x a₃‖ = (1 / 2 : ℝ) * ‖x‖ := by
      rw [k₂_a₃, show x + -(1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h12_12 : (707 / 1000 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge 2 (by positivity) (by decide) (by norm_num)
    simp only [g, hgt, ite_false, sub_zero]
    rw [V₂, radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by rw [hn3]; linarith only [hx100]),
      radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) hx1, hn3, Real.mul_rpow (by norm_num) hr.le]
    nlinarith only [h12_12, Real.rpow_nonneg hr.le (1 / 2 : ℝ)]
  have ha₄_lb : (99 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ g a₄ := by
    have hgt : ¬ ‖k₂ x a₄‖ ≤ 1 := by rw [norm_k₂_a₄ hx0]; linarith only [hx100]
    have hn4 : 10000 * ‖x‖ ≤ ‖x + k₂ x a₄‖ := by
      have hsq : (10000 * ‖x‖) ^ 2 ≤ ‖x + k₂ x a₄‖ ^ 2 := by
        rw [k₂_a₄, show (10000 * ‖x‖) • orthVec x =
          (0 : ℝ) • unitVec x + (10000 * ‖x‖) • orthVec x by simp, norm_sq_add_combo hx0]
        nlinarith only [sq_nonneg ‖x‖]
      nlinarith only [hsq, norm_nonneg (x + k₂ x a₄), hr]
    have hrp : 100 * ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x + k₂ x a₄‖ ^ (1 / 2 : ℝ) :=
      calc 100 * ‖x‖ ^ (1 / 2 : ℝ) = (10000 * ‖x‖) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hr.le, rpow_half_10000]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hn4 (by norm_num)
    simp only [g, hgt, ite_false, sub_zero]
    rw [V₂, radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) (by linarith only [hx100, hn4]),
      radialLyapunov_eq_of_one_lt_norm hφ₂ (1 / 2) hx1]
    linarith only [hrp]
  linarith only [hfd_ℓ, hg1_lb, hg2_lb, ha₂_lb, ha₃_lb, ha₄_lb,
    Real.rpow_nonneg hr.le (1 / 2 : ℝ)]

/-- Counterexample showing that Theorem 1, Case 2a ("Ball-induced" ergodicity with $\zeta > 0$,
eq. (31)) fails when the small-jump ball coefficient is $\frac{p}{4}$ instead of $\frac{p}{2}$:
all Case 2a hypotheses hold (with $\zeta = \frac{3}{2}$, $C^{ball} = \frac{87}{40}$,
$C^{big} = \frac{1}{4}$, $C^{large} = \frac{13}{50}$, $p < C^{big} + C^{large}$,
$\tilde{C}^{ball} = \frac{39}{400}$, $\tilde{C}^{ball}_+ = \frac{3}{8}$, $K^{ball} = 2$,
$\gamma^{ball} = \frac{1}{2}$, and source inequality $-\frac{3}{1600} < 0$), yet
$\mathcal{L}V(x) \ge \frac{1}{200}\|x\|^{1/2}$ for large $\|x\|$. -/
theorem theorem1_case2a_quarter_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let ζ : ℝ := 3 / 2
    let φ := smoothFlatRadialBase 2
    let ν_1D : Measure ℝ :=
      ProbabilityTheory.subordinatorDensityMeasure (fun t : ℝ ↦ t ^ (-(5 / 2 : ℝ)))
    let ν : Measure (State 2) :=
      Measure.map (fun t : ℝ ↦ !₂[t, 0]) ν_1D +
        (47 / 40 : ℝ≥0∞) • Measure.map (fun t : ℝ ↦ !₂[0, t]) ν_1D +
        (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[2, 0] +
        Measure.dirac !₂[3, 0] +
        (13 / 5000 : ℝ≥0∞) • Measure.dirac !₂[4, 0]
    let k : State 2 → State 2 → State 2 := fun x u ↦
      if u 1 = 0 ∧ u 0 ≤ 1 then
        min 1 (‖x‖ ^ (4 / 3 : ℝ) * max (u 0) 0) • unitVec x
      else if u 0 = 0 ∧ u 1 ≤ 1 then
        min 1 (‖x‖ ^ (4 / 3 : ℝ) * max (u 1) 0) • !₂[-(unitVec x) 1, (unitVec x) 0]
      else if u = !₂[2, 0] then ‖x‖ • !₂[-(unitVec x) 1, (unitVec x) 0]
      else if u = !₂[3, 0] then -(1 / 2 : ℝ) • x
      else if u = !₂[4, 0] then (10000 * ‖x‖) • !₂[-(unitVec x) 1, (unitVec x) 0]
      else 0
    let ℓ : State 2 → State 2 := fun x ↦ -x
    IsSmoothRadialLyapunovBase φ ∧ (0 < p ∧ p < 1) ∧ (0 ≤ lam ∧ lam < 1) ∧ 0 < ζ ∧
      (∀ x : State 2, Measurable (k x)) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (k x) (puncturedState 2 ∩ jumpAnnulus k x 1 ‖x‖) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState 2 ∩ jumpBall k x (‖x‖ ^ lam)) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState 2 ∩ (jumpBall k x ‖x‖)ᶜ) ν) ∧
      (∀ᶠ x in cobounded (State 2),
        driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x) ∧
      constBig ℓ k ν p lam = ((1 / 4 : ℝ) : EReal) ∧
      constLarge ℓ k ν p = ((13 / 50 : ℝ) : EReal) ∧
      p < (1 / 4 : ℝ) + (13 / 50 : ℝ) ∧
      constBall k ν p lam = ((87 / 40 : ℝ) : EReal) ∧
      constTildeBall k ν p lam = ((39 / 400 : ℝ) : EReal) ∧
      constTildeBallPlus ℓ k ν p lam = ((3 / 8 : ℝ) : EReal) ∧
      HasBallPowerLowerBound k ν p lam 2 (1 / 2) ∧
      (∀ K : Set (State 2), IsCompact K →
        BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K)) ∧
      -p * ζ * (3 / 8 : ℝ) + (p / 4) * ((87 / 40 : ℝ) + p - 2) + 2 * (39 / 400 : ℝ) < 0 ∧
      ¬ ∃ K > 0, ∃ C > 0, ∀ x : State 2,
        extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
          -K * radialLyapunov φ p x ^ ((1 / 2 : ℝ) / p) + C := by
  intro p lam ζ φ ν_1D ν k ℓ
  rw [show p = 1 / 2 from rfl, show lam = 1 / 2 from rfl, show ζ = 3 / 2 from rfl,
    show φ = φ₂ from rfl, show ν = ν₂ from rfl, show k = k₂ from rfl, show ℓ = ℓ₂ from rfl,
    show radialLyapunov φ₂ (1 / 2 : ℝ) = V₂ from rfl]
  have hbm_lb : ∀ {x : State 2}, 5 ≤ ‖x‖ →
      (2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ≤ phiBallMinus k₂ ν₂ (1 / 2) (1 / 2) x := fun {x} hx ↦ by
    rw [case2a_ball_minus hx]
    linarith only [Real.one_le_rpow (by linarith only [hx]) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx])
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)]
  have hbm_factor : ∀ {x : State 2}, 5 ≤ ‖x‖ → phiBallMinus k₂ ν₂ (1 / 2) (1 / 2) x =
      ‖x‖ ^ (1 / 2 : ℝ) * (8 / 3 - (2 / 3 : ℝ) * ‖x‖ ^ (-2 : ℝ)) := fun {x} hx ↦ by
    rw [case2a_ball_minus hx, mul_sub, mul_comm (‖x‖ ^ (1 / 2 : ℝ)) (8 / 3 : ℝ), ← mul_assoc,
      mul_comm (‖x‖ ^ (1 / 2 : ℝ)) (2 / 3 : ℝ), mul_assoc,
      ← Real.rpow_add (by linarith only [hx])]; norm_num
  have hden := (tendsto_const_nhds (x := (8 / 3 : ℝ))).sub
    ((tendsto_norm_rpow_neg_cobounded (by norm_num : (0 : ℝ) < 2)).const_mul (2 / 3 : ℝ))
  refine ⟨hφ₂, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, k₂_meas,
    (ev_norm_ge 5).mono fun x hx ↦ by
      rw [IntegrableOn, res_ν₂_ann (r₁ := 1) hx le_rfl (by linarith only [hx])]
      exact integrable_dirac_pair _ hcₐ a₂ a₃,
    (ev_norm_ge 5).mono fun x hx ↦ by
      rw [IntegrableOn, res_ν₂_ball hx]; rcases case2a_ball_sq hx with ⟨hf1, hf2⟩
      exact hf1.1.add_measure (hf2.1.smul_measure hc₂),
    (ev_norm_ge 5).mono fun x hx ↦ by
      rw [IntegrableOn, res_ν₂_large hx]
      exact (integrable_dirac (a := a₄) eNorm_lt_top).smul_measure hc₄,
    (ev_norm_ge 5).mono fun x hx ↦ (case2a_phis hx).2.1.le, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_,
    case2a_bdd, by norm_num,
    not_exists_lyapunov_of_rpow_lb (by norm_num) (by norm_num) (by norm_num) case2a_L_lb⟩
  · rw [constBig_def]; exact limsup_const_of_eventually (R := 5) fun {x} hx ↦ by
      rw [(case2a_phis hx).2.2.1, (case2a_phis hx).1]
      field_simp [(Real.rpow_pos_of_pos (by linarith only [hx]) _).ne']
  · rw [constLarge_def]; exact limsup_const_of_eventually (R := 5) fun {x} hx ↦ by
      rw [(case2a_phis hx).2.2.2, (case2a_phis hx).1]
      field_simp [(Real.rpow_pos_of_pos (by linarith only [hx]) _).ne']
  · rw [constBall_def]; exact limsup_const_of_eventually (R := 5) fun {x} hx ↦ by
      have hbm : phiBallMinus k₂ ν₂ (1 / 2) (1 / 2) x ≠ 0 := by
        have : 0 < ‖x‖ := by linarith only [hx]
        linarith only [show 0 < (2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) by positivity, hbm_lb hx]
      rw [case2a_ball_plus hx, mul_div_cancel_right₀ _ hbm]
  · rw [constTildeBall_def]
    have h0 : (13 / 50 : ℝ) / (8 / 3 - 2 / 3 * (0 : ℝ)) = 39 / 400 := by norm_num
    refine limsup_ereal_eq_of_tendsto ((h0 ▸ (tendsto_const_nhds (x := (13 / 50 : ℝ))).div hden
      (by norm_num)).congr' ((ev_norm_ge 5).mono fun x hx ↦ ?_))
    have hr0 := (Real.rpow_pos_of_pos (by linarith only [hx]) (1 / 2 : ℝ)).ne'
    dsimp only [Pi.div_apply]
    rw [(case2a_phis hx).2.2.1, (case2a_phis hx).2.2.2, hbm_factor hx,
      max_eq_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Real.rpow_nonneg (by linarith only [hx]) _)),
      show (13 / 50 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) /
          (‖x‖ ^ (1 / 2 : ℝ) * (8 / 3 - 2 / 3 * ‖x‖ ^ (-2 : ℝ))) =
        (13 / 50 : ℝ) / (8 / 3 - 2 / 3 * ‖x‖ ^ (-2 : ℝ)) by field_simp [hr0]]
  · rw [constTildeBallPlus_def]
    have h0 : (8 / 3 - 2 / 3 * (0 : ℝ))⁻¹ = 3 / 8 := by norm_num
    refine liminf_ereal_eq_of_tendsto ((h0 ▸ hden.inv₀ (by norm_num)).congr'
      ((ev_norm_ge 5).mono fun x hx ↦ ?_))
    have hr0 := (Real.rpow_pos_of_pos (by linarith only [hx]) (1 / 2 : ℝ)).ne'
    dsimp only; rw [(case2a_phis hx).1, hbm_factor hx,
      show ‖x‖ ^ (1 / 2 : ℝ) / (‖x‖ ^ (1 / 2 : ℝ) * (8 / 3 - 2 / 3 * ‖x‖ ^ (-2 : ℝ))) =
        (8 / 3 - 2 / 3 * ‖x‖ ^ (-2 : ℝ))⁻¹ by field_simp [hr0]]
  · rw [hasBallPowerLowerBound_def]; exact ⟨by norm_num, 5, by norm_num, fun _ hx ↦ hbm_lb hx⟩

end Case2a

end Papers.arxiv_2409_01720
