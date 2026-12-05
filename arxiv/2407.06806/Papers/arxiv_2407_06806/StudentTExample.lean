module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2407_06806.InverseGammaExample

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Student `t_τ` Lévy Measure and Moment Integrability

Formalization of the Student `t_τ` (`1 < τ ≤ 2`) Lévy measure example (`Example (3b)`) in Evgeny
Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely divisible moving
averages* (`arXiv:2407.06806`, Section 3, lines 272–278):

1. **Half-integer modified Bessel evaluation**: `Real.besselK (1 / 2) w = √(π / (2 w)) exp (-w)`.
2. **Student `t_τ` Lévy density and measure**: `studentTLevyDensity`, `studentTLevyMeasure`,
   nonnegativity, Borel measurability, and `σ`-finiteness.
3. **Lévy measure validity and moment properties**: `isLevyMeasureReal_studentTLevyMeasure`
   (`1 < τ`), finite large-jump first moment `integrableOn_abs_studentTLevyMeasure_Ioi` (`1 < τ`),
   infinite second moment `not_integrable_sq_studentTLevyMeasure` (`1 < τ ≤ 2`), and infinite
   small-jump first moment `not_integrableOn_abs_studentTLevyMeasure_Icc` (`1 < τ`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2407_06806

private lemma besselK_one_half {w : ℝ} (hw : 0 < w) :
    Real.besselK (1 / 2) w = Real.sqrt (Real.pi / (2 * w)) * Real.exp (-w) := by
  rw [Real.besselK_eq_basset_integral (1 / 2) hw]
  have himg_sq : (fun t : ℝ ↦ t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ sq_pos_of_pos ht,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hderiv_sq : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * t) (Set.Ioi 0) t :=
    fun t _ ↦ ((hasDerivAt_pow 2 t).congr_deriv (by norm_num)).hasDerivWithinAt
  have hinj_sq : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun s (hs : 0 < s) t (ht : 0 < t) hst ↦ (sq_eq_sq₀ hs.le ht.le).mp hst
  have hsq_id (t : ℝ) (ht : 0 < t) :
      |2 * t| • ((t ^ 2) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(w / 2) * (t ^ 2 + (t ^ 2)⁻¹))) =
        (2 * Real.exp (-w)) * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) := by
    rw [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two ht),
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg t),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le,
      show -(w / 2) * (t ^ 2 + (t ^ 2)⁻¹) = -w + -(w / 2) * (t - t⁻¹) ^ 2 by
        rw [← inv_pow]; linear_combination -w * (mul_inv_cancel₀ ht.ne'), Real.exp_add,
      ← mul_assoc, ← mul_assoc, mul_assoc 2 t t⁻¹, mul_inv_cancel₀ ht.ne', mul_one, mul_assoc]
  have hint_J : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w / 2) * (t - t⁻¹) ^ 2)) (Set.Ioi 0) := by
    have hpb := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv_sq hinj_sq _).mp (himg_sq.symm ▸ Real.integrableOn_bassetMacdonald (1 / 2) hw)
    refine IntegrableOn.congr_fun
      ((hpb.congr_fun hsq_id measurableSet_Ioi).const_mul (2 * Real.exp (-w))⁻¹)
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Real.exp_pos _).ne'), one_mul]
  have himg_inv : (fun t : ℝ ↦ t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ inv_pos.mpr ht, fun hu ↦ ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩
  have hinv_subst (t : ℝ) (ht : 0 < t) :
      |-(t ^ 2)⁻¹| • Real.exp (-(w / 2) * (t⁻¹ - t⁻¹⁻¹) ^ 2) =
        (t ^ 2)⁻¹ * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) := by
    rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ht), inv_inv,
      show (t⁻¹ - t) ^ 2 = (t - t⁻¹) ^ 2 by ring]
  have hinv_J : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(w / 2) * (t - t⁻¹) ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), (t ^ 2)⁻¹ * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) := by
    conv_lhs => rw [← himg_inv]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : 0 < t) ↦ (hasDerivAt_inv ht.ne').hasDerivWithinAt) inv_injective.injOn,
      setIntegral_congr_fun measurableSet_Ioi hinv_subst]
  have hint_J_inv : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2)) (Set.Ioi 0) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : 0 < t) ↦ (hasDerivAt_inv ht.ne').hasDerivWithinAt)
      inv_injective.injOn (fun t : ℝ ↦ Real.exp (-(w / 2) * (t - t⁻¹) ^ 2))).mp
      (himg_inv.symm ▸ hint_J)).congr_fun hinv_subst measurableSet_Ioi
  have himg_phi : (fun t : ℝ ↦ t - t⁻¹) '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext v; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    have hsq_lt : |v| < Real.sqrt (v ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
    have ht_inv : ((v + Real.sqrt (v ^ 2 + 4)) / 2)⁻¹ = (v + Real.sqrt (v ^ 2 + 4)) / 2 - v :=
      inv_eq_of_mul_eq_one_right
        (by linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + 4))
    exact ⟨(v + Real.sqrt (v ^ 2 + 4)) / 2, by linarith [neg_abs_le v], by linarith⟩
  have hinj_phi : Set.InjOn (fun t : ℝ ↦ t - t⁻¹) (Set.Ioi (0 : ℝ)) := by
    intro s (hs : 0 < s) t (ht : 0 < t) hst
    have h1 := congrArg (fun z : ℝ ↦ z * s * t) hst
    dsimp only at h1; field_simp [hs.ne', ht.ne'] at h1
    rcases mul_eq_zero.mp (by linear_combination h1 : (s - t) * (s * t + 1) = 0) with h | h
    · linarith
    · exfalso; nlinarith [mul_pos hs ht]
  have h2J : 2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(w / 2) * (t - t⁻¹) ^ 2)) =
      Real.sqrt (Real.pi / (w / 2)) := by
    have hphi_int :
        ∫ x in (fun t : ℝ ↦ t - t⁻¹) '' Set.Ioi (0 : ℝ), Real.exp (-(w / 2) * x ^ 2) =
          ∫ t in Set.Ioi (0 : ℝ), (1 + (t ^ 2)⁻¹) * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) := by
      rw [integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ t - t⁻¹) measurableSet_Ioi
        (fun t (ht : 0 < t) ↦ (((hasDerivAt_id' t).sub (hasDerivAt_inv ht.ne')).congr_deriv
          (sub_neg_eq_add 1 (t ^ 2)⁻¹)).hasDerivWithinAt) hinj_phi]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [smul_eq_mul, abs_of_pos (add_pos zero_lt_one (inv_pos.mpr (sq_pos_of_pos ht)))]
    have hsum_eq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) +
        (t ^ 2)⁻¹ * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ), (1 + (t ^ 2)⁻¹) * Real.exp (-(w / 2) * (t - t⁻¹) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [two_mul]; conv_lhs => arg 2; rw [hinv_J]
    rw [← integral_add hint_J hint_J_inv, hsum_eq, ← hphi_int, himg_phi, setIntegral_univ,
      integral_gaussian (w / 2)]
  have hsqrt_half : Real.sqrt (Real.pi / (w / 2)) / 2 = Real.sqrt (Real.pi / (2 * w)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hw.ne']
  conv_lhs => rw [← himg_sq]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_sq hinj_sq,
    setIntegral_congr_fun measurableSet_Ioi hsq_id, integral_const_mul,
    mul_assoc 2, mul_left_comm 2, h2J, mul_comm (Real.exp (-w)),
    ← mul_assoc, one_div_mul_eq_div, hsqrt_half]

/-- Lévy density of the Student `t_τ` distribution on `ℝ \ {0}`, extended by `0` at `0`. -/
def studentTLevyDensity (τ y : ℝ) : ℝ :=
  if y ≠ 0 then
    (2 ^ (3 / 4 : ℝ) / (Real.pi ^ (5 / 2 : ℝ) * Real.sqrt |y|)) *
      ∫ s in Set.Ioi (0 : ℝ),
        Real.besselK (1 / 2) (Real.sqrt (2 * s) * |y|) /
          (s ^ (3 / 4 : ℝ) *
            (Real.besselJ (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2 +
              Real.besselY (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2))
  else 0

/-- Definitional expansion of `studentTLevyDensity`. -/
theorem studentTLevyDensity_def (τ y : ℝ) :
    studentTLevyDensity τ y =
      if y ≠ 0 then
        (2 ^ (3 / 4 : ℝ) / (Real.pi ^ (5 / 2 : ℝ) * Real.sqrt |y|)) *
          ∫ s in Set.Ioi (0 : ℝ),
            Real.besselK (1 / 2) (Real.sqrt (2 * s) * |y|) /
              (s ^ (3 / 4 : ℝ) *
                (Real.besselJ (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2 +
                  Real.besselY (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2))
      else 0 := (rfl)

/-- Lévy measure of the Student `t_τ` distribution on `ℝ`. -/
def studentTLevyMeasure (τ : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (studentTLevyDensity τ y)

/-- Definitional expansion of `studentTLevyMeasure`. -/
theorem studentTLevyMeasure_def (τ : ℝ) :
    studentTLevyMeasure τ =
      volume.withDensity fun y ↦ ENNReal.ofReal (studentTLevyDensity τ y) := (rfl)

private lemma studentTLevyDensity_eq_besselModulusWeighted {τ y : ℝ} (hy : y ≠ 0) :
    studentTLevyDensity τ y =
      (1 / (Real.pi ^ 2 * |y|)) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-Real.sqrt (2 * s) * |y|) *
            (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹ := by
  have hay : 0 < |y| := abs_pos.mpr hy
  rw [studentTLevyDensity_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy),
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [besselK_one_half (mul_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two hs)) hay)]
  have hden : s ^ (3 / 4 : ℝ) *
      (Real.besselJ (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2 +
        Real.besselY (τ / 2) (Real.sqrt (2 * τ * s)) ^ 2) =
      s ^ (-(1 / 4 : ℝ)) * besselModulusWeighted (τ / 2) (2 * τ) s := by
    rw [besselModulusWeighted_def, show (3 / 4 : ℝ) = -(1 / 4 : ℝ) + 1 by norm_num,
      Real.rpow_add hs, Real.rpow_one]
    ring
  rw [hden]
  have hpref :
      (2 ^ (3 / 4 : ℝ) / (Real.pi ^ (5 / 2 : ℝ) * Real.sqrt |y|)) *
        (Real.sqrt (Real.pi / (2 * (Real.sqrt (2 * s) * |y|))) / s ^ (-(1 / 4 : ℝ))) =
      1 / (Real.pi ^ 2 * |y|) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hay.le, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (2 ^ (3 / 4 : ℝ)), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (Real.pi ^ (5 / 2 : ℝ)), ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast (s ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul hs.le,
      show (3 / 4 : ℝ) * (2 : ℕ) = 1 + (1 / 2 : ℝ) by norm_num,
      show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num,
      show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_natCast,
      Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow 2, Real.sqrt_eq_rpow s]
    have hs_cancel : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    calc (2 * 2 ^ (1 / 2 : ℝ) / (Real.pi ^ 5 * |y|)) *
          (Real.pi / (2 * (2 ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) * |y|)) / s ^ (-(1 / 2 : ℝ)))
        = (Real.pi / Real.pi ^ 5) *
            (1 / (|y| ^ 2 * (s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))))) := by
          field_simp [Real.pi_ne_zero, hay.ne', (Real.rpow_pos_of_pos zero_lt_two _).ne',
            (Real.rpow_pos_of_pos hs _).ne']
      _ = (1 / (Real.pi ^ 2 * |y|)) ^ 2 := by
          rw [hs_cancel, mul_one]; field_simp [Real.pi_ne_zero, hay.ne']
  rw [← hpref, neg_mul]; ring

/-- `studentTLevyDensity τ` is pointwise nonnegative on `ℝ`. -/
theorem studentTLevyDensity_nonneg (τ y : ℝ) : 0 ≤ studentTLevyDensity τ y := by
  rw [studentTLevyDensity_def]; split_ifs with hy
  · refine mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    exact div_nonneg (Real.besselK_pos (1 / 2)
      (mul_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two hs)) (abs_pos.mpr hy))).le (by positivity)
  · exact le_rfl

/-- `studentTLevyDensity τ` is Borel measurable when `0 < τ`. -/
theorem measurable_studentTLevyDensity {τ : ℝ} (hτ : 0 < τ) :
    Measurable (studentTLevyDensity τ) := by
  have hint_meas := measurable_setIntegral_Ioi_bessel (ν := τ / 2) (mul_pos zero_lt_two hτ)
    ((Real.continuous_sqrt.comp ((continuous_const (y := (2 : ℝ))).mul
      continuous_snd)).measurable.mul (continuous_abs.comp continuous_fst).measurable)
  have hpref_meas : Measurable fun y : ℝ ↦ 1 / (Real.pi ^ 2 * |y|) :=
    measurable_const.div (measurable_const.mul continuous_abs.measurable)
  have heq_fn : studentTLevyDensity τ = fun y : ℝ ↦
      if y ≠ 0 then (1 / (Real.pi ^ 2 * |y|)) * ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * s) * |y|)) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹
      else 0 := by
    ext y; by_cases hy : y = 0
    · simp [studentTLevyDensity_def, hy]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy),
        studentTLevyDensity_eq_besselModulusWeighted hy]; simp_rw [neg_mul]
  rw [heq_fn]
  exact (hpref_meas.mul hint_meas).ite (measurableSet_singleton 0).compl measurable_const

/-- `studentTLevyMeasure τ` is `σ`-finite. -/
instance instSigmaFiniteStudentTLevyMeasure {τ : ℝ} :
    SigmaFinite (studentTLevyMeasure τ) := by
  rw [studentTLevyMeasure_def]
  infer_instance

private lemma hasDerivAt_quad_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 * a ^ 2)⁻¹ * x ^ 2) ((a ^ 2)⁻¹ * u) u :=
  ((hasDerivAt_pow 2 u).const_mul (2 * a ^ 2)⁻¹).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ha.ne'])

private lemma quad_injOn {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS_pos : ∀ u ∈ S, 0 < u) :
    Set.InjOn (fun u : ℝ ↦ (2 * a ^ 2)⁻¹ * u ^ 2) S :=
  fun u hu v hv huv ↦ (sq_eq_sq₀ (hS_pos u hu).le (hS_pos v hv).le).mp
    (mul_left_cancel₀ (inv_ne_zero (mul_ne_zero two_ne_zero (sq_pos_of_pos ha).ne')) huv)

private lemma quad_subst_integrand_eq (q a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    |(a ^ 2)⁻¹ * u| •
        (((2 * a ^ 2)⁻¹ * u ^ 2) ^ q *
          Real.exp (-Real.sqrt (2 * ((2 * a ^ 2)⁻¹ * u ^ 2)) * a)) =
      (2 ^ (-q) * a ^ (-2 * q - 2)) * (u ^ (2 * q + 1) * Real.exp (-u)) := by
  have hk : 0 < (2 * a ^ 2)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_pos ha))
  have hsqrt_u : Real.sqrt (2 * ((2 * a ^ 2)⁻¹ * u ^ 2)) * a = u := by
    have harg : 2 * ((2 * a ^ 2)⁻¹ * u ^ 2) = (u / a) ^ 2 := by field_simp [ha.ne']
    rw [harg, Real.sqrt_sq (div_nonneg hu.le ha.le), div_mul_cancel₀ _ ha.ne']
  rw [smul_eq_mul, abs_of_pos (mul_pos (inv_pos.mpr (sq_pos_of_pos ha)) hu), neg_mul, hsqrt_u,
    Real.mul_rpow hk.le (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
    Real.inv_rpow (mul_nonneg zero_le_two (sq_nonneg a)),
    Real.mul_rpow zero_le_two (sq_nonneg a), ← Real.rpow_natCast a 2,
    ← Real.rpow_mul ha.le, mul_inv, ← Real.rpow_neg zero_le_two]
  have ha_pow : (a ^ ((2 : ℕ) : ℝ))⁻¹ * (a ^ ((2 : ℕ) * q))⁻¹ = a ^ (-2 * q - 2) := by
    rw [← Real.rpow_neg ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
    congr 1; push_cast; ring
  have hu_pow : u * u ^ ((2 : ℕ) * q) = u ^ (2 * q + 1) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]; congr 1; push_cast; ring
  calc (a ^ ((2 : ℕ) : ℝ))⁻¹ * u * (2 ^ (-q) * (a ^ ((2 : ℕ) * q))⁻¹ * u ^ ((2 : ℕ) * q) *
        Real.exp (-u))
      = 2 ^ (-q) * ((a ^ ((2 : ℕ) : ℝ))⁻¹ * (a ^ ((2 : ℕ) * q))⁻¹) *
          (u * u ^ ((2 : ℕ) * q)) * Real.exp (-u) := by ring
    _ = (2 ^ (-q) * a ^ (-2 * q - 2)) * (u ^ (2 * q + 1) * Real.exp (-u)) := by
        rw [ha_pow, hu_pow]; ring

private lemma quad_subst_exp_sqrt_setIntegral {q a : ℝ} (ha : 0 < a) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_pos : ∀ u ∈ S, 0 < u) :
    (∫ s in (fun u : ℝ ↦ (2 * a ^ 2)⁻¹ * u ^ 2) '' S,
        s ^ q * Real.exp (-Real.sqrt (2 * s) * a)) =
      (2 ^ (-q) * a ^ (-2 * q - 2)) * ∫ u in S, u ^ (2 * q + 1) * Real.exp (-u) := by
  rw [integral_image_eq_integral_abs_deriv_smul hS_meas
    (fun u _ ↦ (hasDerivAt_quad_mul ha u).hasDerivWithinAt) (quad_injOn ha hS_pos),
    ← integral_const_mul]
  exact setIntegral_congr_fun hS_meas fun u hu ↦ quad_subst_integrand_eq q a u ha (hS_pos u hu)

private lemma quad_subst_exp_sqrt_integrableOn {q a : ℝ} (ha : 0 < a) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_pos : ∀ u ∈ S, 0 < u)
    (hint : IntegrableOn (fun u : ℝ ↦ u ^ (2 * q + 1) * Real.exp (-u)) S) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * Real.exp (-Real.sqrt (2 * s) * a))
      ((fun u : ℝ ↦ (2 * a ^ 2)⁻¹ * u ^ 2) '' S) := by
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hS_meas
    (fun u _ ↦ (hasDerivAt_quad_mul ha u).hasDerivWithinAt) (quad_injOn ha hS_pos)]
  exact IntegrableOn.congr_fun (hint.const_mul (2 ^ (-q) * a ^ (-2 * q - 2)))
    (fun u hu ↦ (quad_subst_integrand_eq q a u ha (hS_pos u hu)).symm) hS_meas

private lemma quad_image_Ioi {a : ℝ} (ha : 0 < a) (u₀ : ℝ) (hu₀ : 0 ≤ u₀) :
    (fun u : ℝ ↦ (2 * a ^ 2)⁻¹ * u ^ 2) '' Set.Ioi u₀ = Set.Ioi ((2 * a ^ 2)⁻¹ * u₀ ^ 2) := by
  have hk : 0 < (2 * a ^ 2)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_pos ha))
  ext s; simp only [Set.mem_image, Set.mem_Ioi]
  refine ⟨fun ⟨u, hu, hus⟩ ↦ hus ▸ mul_lt_mul_of_pos_left
      (sq_lt_sq.mpr (by rw [abs_of_nonneg hu₀, abs_of_pos (hu₀.trans_lt hu)]; exact hu)) hk,
    fun hs ↦ ⟨Real.sqrt (s / (2 * a ^ 2)⁻¹), ?_, by
      rw [Real.sq_sqrt (div_nonneg (le_trans (by positivity) hs.le) hk.le),
        mul_div_cancel₀ _ hk.ne']⟩⟩
  rw [← Real.sqrt_sq hu₀]; exact Real.sqrt_lt_sqrt (sq_nonneg u₀) ((lt_div_iff₀' hk).mpr hs)

private lemma integral_Ioi_rpow_mul_exp_neg_sqrt_two_mul {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * Real.exp (-Real.sqrt (2 * s) * a) =
      (2 ^ (1 - p) * Real.Gamma (2 * p)) * a ^ (-2 * p) := by
  have himg := quad_image_Ioi ha 0 le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at himg
  rw [← himg, quad_subst_exp_sqrt_setIntegral ha measurableSet_Ioi fun _ hu ↦ hu,
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show 2 * (p - 1) + 1 = 2 * p - 1 by ring, mul_comm],
    ← Real.Gamma_eq_integral (by linarith : 0 < 2 * p),
    show -(p - 1) = 1 - p by ring, show -2 * (p - 1) - 2 = -2 * p by ring]; ring

private lemma integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul {p a : ℝ} (hp : 0 < p)
    (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) * Real.exp (-Real.sqrt (2 * s) * a)) (Set.Ioi 0) := by
  have himg := quad_image_Ioi ha 0 le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at himg
  rw [← himg]
  have hgam : IntegrableOn (fun u : ℝ ↦ u ^ (2 * (p - 1) + 1) * Real.exp (-u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (GammaIntegral_convergent (by linarith : 0 < 2 * p))
      (fun u _ ↦ by rw [show 2 * (p - 1) + 1 = 2 * p - 1 by ring, mul_comm]) measurableSet_Ioi
  exact quad_subst_exp_sqrt_integrableOn ha measurableSet_Ioi (fun _ hu ↦ hu) hgam

private lemma integrableOn_abs_rpow_Ioi_one {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p) {y : ℝ | 1 < |y|} volume := by
  have hset : {y : ℝ | 1 < |y|} = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hIoi : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Set.Ioi (1 : ℝ)) volume :=
    ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr hp).congr_fun
      (fun y (hy : 1 < y) ↦ by rw [abs_of_pos (zero_lt_one.trans hy)]) measurableSet_Ioi
  have himg : (fun y : ℝ ↦ -y) '' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, neg_neg y⟩⟩
  have hIio : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Set.Iio (-1 : ℝ)) volume := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ ↦ (hasDerivAt_neg y).hasDerivWithinAt) neg_injective.injOn]
    refine hIoi.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, abs_neg]
  rw [hset]; exact hIio.union hIoi

private lemma exists_upper_bounds_studentT_inner {τ : ℝ} (hτ1 : 1 < τ) :
    ∃ C_sm C_lg : ℝ, 0 < C_sm ∧ 0 < C_lg ∧
      (∀ y : ℝ, y ≠ 0 → IntegrableOn
        (fun s : ℝ ↦
          Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹)
        (Set.Ioi 0)) ∧
      (∀ y : ℝ, 0 < |y| → |y| ≤ 1 → (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤
        C_sm * |y| ^ (-1 : ℝ)) ∧
      (∀ y : ℝ, 1 < |y| → (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤
        C_lg * |y| ^ (-τ)) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1; have h2τ : 0 < 2 * τ := by positivity
  obtain ⟨_, A₁, _, A₂, ha₁, haA₁, ha₂, haA₂, hIoc, hIci⟩ :=
    exists_bounds_inv_besselModulusWeighted (half_pos hτ0) h2τ
  have hA₁ : 0 < A₁ := ha₁.trans_le haA₁
  have hA₂ : 0 < A₂ := ha₂.trans_le haA₂
  let s₀ : ℝ := (2 * τ)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr h2τ
  let u₀ : ℝ := Real.sqrt (2 * s₀)
  have hu₀ : 0 < u₀ := Real.sqrt_pos.mpr (mul_pos zero_lt_two hs₀)
  have hint_s : ∀ y : ℝ, y ≠ 0 → IntegrableOn
      (fun s : ℝ ↦
        Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹)
      (Set.Ioi 0) := by
    intro y hy
    have hay : 0 < |y| := abs_pos.mpr hy
    have hdom : IntegrableOn (fun s : ℝ ↦
        A₁ * (s ^ (τ / 2 - 1) * Real.exp (-Real.sqrt (2 * s) * |y|)) +
          A₂ * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-Real.sqrt (2 * s) * |y|))) (Set.Ioi 0) :=
      ((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (half_pos hτ0) hay).const_mul A₁).add
        ((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (by norm_num : (0 : ℝ) < 1 / 2)
          hay).const_mul A₂)
    refine hdom.mono'
      (((Real.continuous_exp.comp ((Real.continuous_sqrt.comp (continuous_const.mul
        continuous_id)).neg.mul continuous_const)).aestronglyMeasurable).mul
        (((continuousOn_besselModulusWeighted (τ / 2) h2τ).inv₀
          fun s hs ↦ (besselModulusWeighted_pos h2τ hs).ne').aestronglyMeasurable
          measurableSet_Ioi)) ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_)
    rw [norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (besselModulusWeighted_pos h2τ hs)),
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    rcases le_or_gt s s₀ with hle | hgt
    · have h1 := (hIoc s ⟨hs, hle⟩).2
      have h2 :
          0 ≤ A₂ * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.sqrt (2 * s) * |y|)) := by positivity
      nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * |y|)]
    · have h1 := (hIci s hgt.le).2
      have h2 : 0 ≤ A₁ * (s ^ (τ / 2 - 1) * Real.exp (-Real.sqrt (2 * s) * |y|)) := by positivity
      nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * |y|)]
  let I₀ : ℝ := ∫ s in Set.Ioc 0 s₀, A₁ * s ^ (τ / 2 - 1)
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ mul_nonneg hA₁.le (Real.rpow_nonneg hs.1.le _)
  let K₁ : ℝ := A₁ * (2 ^ (1 - τ / 2) * Real.Gamma τ)
  let K₂ : ℝ := A₂ * (2 ^ (1 - (1 / 2 : ℝ)) * Real.Gamma 1)
  let C_exp : ℝ := (τ / (u₀ / 2)) ^ τ
  have hK₂ : 0 < K₂ :=
    mul_pos hA₂ (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos zero_lt_one))
  refine ⟨I₀ + K₂, K₁ + C_exp * (K₂ * 2), add_pos_of_nonneg_of_pos hI₀_nn hK₂,
    by positivity, hint_s, ?_, ?_⟩
  · intro y hay0 hay1
    have hy_ne : y ≠ 0 := abs_pos.mp hay0
    have hi1 : (∫ s in Set.Ioc 0 s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
        (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤ I₀ := by
      refine setIntegral_mono_on ((hint_s y hy_ne).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_Ioc_rpow_mul_const (by linarith) hs₀) measurableSet_Ioc fun s hs ↦ ?_
      have hexp : Real.exp (-Real.sqrt (2 * s) * |y|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (2 * s)])
      have hinv_nn : 0 ≤ (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹ :=
        inv_nonneg.mpr (besselModulusWeighted_pos h2τ hs.1).le
      nlinarith [(hIoc s hs).2]
    have hi2 : (∫ s in Set.Ioi s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
        (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤ K₂ * |y| ^ (-1 : ℝ) := by
      refine (setIntegral_Ioi_tail_le_Ioi_of_le
        ((hint_s y hy_ne).mono_set (Set.Ioi_subset_Ioi hs₀.le))
        ((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (by norm_num : (0 : ℝ) < 1 / 2)
          hay0).const_mul A₂)
        (fun s (hs : 0 < s) ↦ mul_nonneg hA₂.le
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)) hs₀.le
        fun s (hs : s₀ < s) ↦ ?_).trans_eq ?_
      · have h1 := (hIci s hs.le).2; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * |y|)]
      · rw [integral_const_mul,
          integral_Ioi_rpow_mul_exp_neg_sqrt_two_mul (by norm_num : (0 : ℝ) < 1 / 2) hay0]
        dsimp only [K₂]; norm_num [mul_assoc]
    have hy_ge : 1 ≤ |y| ^ (-1 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hay0 hay1 (by norm_num)
    rw [setIntegral_Ioi_split_Ioc hs₀.le (hint_s y hy_ne)]; dsimp only [K₂] at *
    nlinarith [show (I₀ + A₂ * (2 ^ (1 - (1 / 2 : ℝ)) * Real.Gamma 1)) * |y| ^ (-1 : ℝ) =
      I₀ * |y| ^ (-1 : ℝ) + A₂ * (2 ^ (1 - (1 / 2 : ℝ)) * Real.Gamma 1) * |y| ^ (-1 : ℝ) by ring]
  · intro y hay1
    have hay0 : 0 < |y| := zero_lt_one.trans hay1
    have hy_ne : y ≠ 0 := abs_pos.mp hay0
    have hi1 : (∫ s in Set.Ioc 0 s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
        (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤ K₁ * |y| ^ (-τ) := by
      refine (setIntegral_Ioc_le_Ioi_of_le
        ((hint_s y hy_ne).mono_set Set.Ioc_subset_Ioi_self)
        ((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (half_pos hτ0) hay0).const_mul A₁)
        (fun s (hs : 0 < s) ↦ mul_nonneg hA₁.le
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)) fun s hs ↦ ?_).trans_eq ?_
      · have h1 := (hIoc s hs).2; nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * |y|)]
      · rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_sqrt_two_mul (half_pos hτ0) hay0]
        dsimp only [K₁]; rw [show 2 * (τ / 2) = τ by ring, show -2 * (τ / 2) = -τ by ring]; ring
    have hdom2_half : IntegrableOn (fun s : ℝ ↦
        A₂ * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-Real.sqrt (2 * s) * (1 / 2)))) (Set.Ioi 0) :=
      (integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)).const_mul A₂
    have hi2_le1 : (∫ s in Set.Ioi s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
        (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤ Real.exp (-(u₀ / 2) * |y|) * (K₂ * 2) := by
      have hle_const : (∫ s in Set.Ioi s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
            (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤
          ∫ s in Set.Ioi s₀, Real.exp (-(u₀ / 2) * |y|) *
            (A₂ * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-Real.sqrt (2 * s) * (1 / 2)))) := by
        refine setIntegral_mono_on ((hint_s y hy_ne).mono_set (Set.Ioi_subset_Ioi hs₀.le))
          ((hdom2_half.mono_set (Set.Ioi_subset_Ioi hs₀.le)).const_mul _)
          measurableSet_Ioi fun s (hs : s₀ < s) ↦ ?_
        have hu_le : u₀ ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt (by linarith)
        have hexp_split : Real.exp (-Real.sqrt (2 * s) * |y|) ≤
            Real.exp (-(u₀ / 2) * |y|) * Real.exp (-Real.sqrt (2 * s) * (1 / 2)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_right hu_le hay0.le,
            mul_le_mul_of_nonneg_left hay1.le (Real.sqrt_nonneg (2 * s))]
        have h1 := (hIci s hs.le).2; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        have hinv_nn : 0 ≤ (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹ :=
          inv_nonneg.mpr (besselModulusWeighted_pos h2τ (hs₀.trans hs)).le
        exact (mul_le_mul hexp_split h1 hinv_nn (by positivity)).trans_eq (by ring)
      refine hle_const.trans ?_; rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set hdom2_half
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
          mul_nonneg hA₂.le (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))
        (Set.Ioi_subset_Ioi hs₀.le).eventuallySubset).trans_eq ?_) (Real.exp_pos _).le
      rw [integral_const_mul,
        integral_Ioi_rpow_mul_exp_neg_sqrt_two_mul (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
      dsimp only [K₂]; norm_num [mul_assoc]
    have hi2 : (∫ s in Set.Ioi s₀, Real.exp (-Real.sqrt (2 * s) * |y|) *
        (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤ (C_exp * (K₂ * 2)) * |y| ^ (-τ) :=
      (hi2_le1.trans (mul_le_mul_of_nonneg_right
        (exp_neg_mul_le_rpow_neg (half_pos hu₀) hτ0 hay0) (by positivity))).trans_eq (by ring)
    rw [setIntegral_Ioi_split_Ioc hs₀.le (hint_s y hy_ne)]; linarith

private lemma studentT_withDensity_integrableOn_iff {τ : ℝ} (hτ0 : 0 < τ) (f : ℝ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    IntegrableOn f S (studentTLevyMeasure τ) ↔
      IntegrableOn (fun y : ℝ ↦ f y * (ENNReal.ofReal (studentTLevyDensity τ y)).toReal) S := by
  rw [IntegrableOn, studentTLevyMeasure_def, MeasureTheory.restrict_withDensity hS,
    integrable_withDensity_iff (measurable_studentTLevyDensity hτ0).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact Iff.rfl

/-- For `1 < τ`, `studentTLevyMeasure τ` is a valid real Lévy measure
(`∫ min(y^2, 1) ν(dy) < ∞`). -/
theorem isLevyMeasureReal_studentTLevyMeasure {τ : ℝ} (hτ1 : 1 < τ) :
    IsLevyMeasureReal (studentTLevyMeasure τ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1; have h2τ : 0 < 2 * τ := mul_pos zero_lt_two hτ0
  obtain ⟨C_sm, C_lg, _, _, _, hbd_sm, hbd_lg⟩ := exists_upper_bounds_studentT_inner hτ1
  rw [isLevyMeasureReal_iff, ← integrableOn_univ,
    studentT_withDensity_integrableOn_iff hτ0 _ MeasurableSet.univ]
  let g : ℝ → ℝ := fun y ↦ min (y ^ 2) 1 * (ENNReal.ofReal (studentTLevyDensity τ y)).toReal
  have hgm : AEStronglyMeasurable g volume :=
    (((continuous_id.pow 2).min continuous_const).measurable.mul
      ((measurable_studentTLevyDensity hτ0).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable
  have hg_icc : IntegrableOn g (Set.Icc (-1) 1) volume := by
    refine (integrableOn_const (C := C_sm / Real.pi ^ 2) (hs := by simp)).mono' hgm.restrict
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg y) zero_le_one) ENNReal.toReal_nonneg)]
    by_cases hy0 : y = 0
    · simp only [studentTLevyDensity_def, hy0, ne_eq, not_true_eq_false, ↓reduceIte,
        mul_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero]; positivity
    · have hay0 : 0 < |y| := abs_pos.mpr hy0
      have hd_le : studentTLevyDensity τ y ≤ (C_sm / Real.pi ^ 2) * |y| ^ (-2 : ℝ) := by
        rw [studentTLevyDensity_eq_besselModulusWeighted hy0]
        refine (mul_le_mul_of_nonneg_left
          (hbd_sm y hay0 (abs_le.mpr hy)) (by positivity)).trans_eq ?_
        rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hay0, Real.rpow_neg_one]; ring
      rw [ENNReal.toReal_ofReal (studentTLevyDensity_nonneg τ y)]
      refine (mul_le_mul ((min_le_left _ _).trans_eq (sq_abs y).symm) hd_le
        (studentTLevyDensity_nonneg τ y) (sq_nonneg |y|)).trans_eq ?_
      rw [← Real.rpow_natCast |y| 2, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (abs_nonneg y), Real.rpow_natCast]
      field_simp [Real.pi_ne_zero, hay0.ne']
  have hg_tail : IntegrableOn g {y : ℝ | 1 < |y|} volume := by
    let C_t : ℝ := C_lg / Real.pi ^ 2
    refine ((integrableOn_abs_rpow_Ioi_one (by linarith : -1 - τ < -1)).const_mul C_t).mono'
      hgm.restrict ((ae_restrict_mem
        (measurableSet_lt measurable_const continuous_abs.measurable)).mono
        fun y (hy1 : 1 < |y|) ↦ ?_)
    have hay0 : 0 < |y| := zero_lt_one.trans hy1
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg y) zero_le_one) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (studentTLevyDensity_nonneg τ y),
      studentTLevyDensity_eq_besselModulusWeighted (abs_pos.mp hay0)]
    dsimp only [C_t]
    have hmul : min (y ^ 2) 1 * ((1 / (Real.pi ^ 2 * |y|)) *
          ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) ≤
        1 * ((1 / (Real.pi ^ 2 * |y|)) * (C_lg * |y| ^ (-τ))) := by
      gcongr
      · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (besselModulusWeighted_pos h2τ hs).le))
      · exact min_le_right _ _
      · exact hbd_lg y hy1
    refine hmul.trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hay0, Real.rpow_neg_one]; ring
  have huniv : (Set.Icc (-1 : ℝ) 1) ∪ {y : ℝ | 1 < |y|} = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      ← abs_le]; exact le_or_gt |y| 1
  rw [← huniv]; exact hg_icc.union hg_tail

/-- For `1 < τ`, the Student `t_τ` Lévy measure has finite large-jump first moment on
`{y : ℝ | 1 < |y|}`. -/
theorem integrableOn_abs_studentTLevyMeasure_Ioi {τ : ℝ} (hτ1 : 1 < τ) :
    IntegrableOn (fun y : ℝ ↦ |y|) {y : ℝ | 1 < |y|} (studentTLevyMeasure τ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1
  obtain ⟨_, C_lg, _, _, _, _, hbd_lg⟩ := exists_upper_bounds_studentT_inner hτ1
  rw [studentT_withDensity_integrableOn_iff hτ0 _
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  refine (((integrableOn_abs_rpow_Ioi_one (by linarith : -τ < -1)).const_mul
    (C_lg / Real.pi ^ 2)).mono' ((continuous_abs.measurable.mul
      ((measurable_studentTLevyDensity hτ0).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
    ((ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable)).mono
      fun y (hy1 : 1 < |y|) ↦ ?_))
  have hay0 : 0 < |y| := zero_lt_one.trans hy1
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg y) ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (studentTLevyDensity_nonneg τ y),
    studentTLevyDensity_eq_besselModulusWeighted (abs_pos.mp hay0)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hbd_lg y hy1) (by positivity)) (abs_nonneg y)).trans_eq ?_
  field_simp [Real.pi_ne_zero, hay0.ne']

/-- For `1 < τ ≤ 2`, the Student `t_τ` Lévy measure has infinite second moment
(`¬ Integrable (fun y : ℝ ↦ y ^ 2) (studentTLevyMeasure τ)`). -/
theorem not_integrable_sq_studentTLevyMeasure {τ : ℝ} (hτ1 : 1 < τ) (hτ2 : τ ≤ 2) :
    ¬ Integrable (fun y : ℝ ↦ y ^ 2) (studentTLevyMeasure τ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1; have h2τ : 0 < 2 * τ := mul_pos zero_lt_two hτ0
  obtain ⟨a₁, _, _, _, ha₁, _, _, _, hIoc, _⟩ :=
    exists_bounds_inv_besselModulusWeighted (half_pos hτ0) h2τ
  obtain ⟨_, _, _, _, hint_s, _, _⟩ := exists_upper_bounds_studentT_inner hτ1
  let s₀ : ℝ := (2 * τ)⁻¹; have hs₀ : 0 < s₀ := inv_pos.mpr h2τ
  let u₀ : ℝ := Real.sqrt (2 * s₀); have hu₀ : 0 < u₀ := Real.sqrt_pos.mpr (by positivity)
  let c₀ : ℝ := ∫ u in Set.Ioc 0 u₀, u ^ (τ - 1) * Real.exp (-u)
  have hc₀ : 0 < c₀ := setIntegral_Ioc_rpow_mul_exp_neg_pos hτ0 hu₀
  refine not_integrable_sq_of_tail_rpow_lb (measurable_studentTLevyDensity hτ0)
    (studentTLevyDensity_nonneg τ) hτ2
    (by positivity : 0 < a₁ * 2 ^ (1 - τ / 2) * c₀ / Real.pi ^ 2) fun y hy1 ↦ ?_
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have himg : (fun u : ℝ ↦ (2 * y ^ 2)⁻¹ * u ^ 2) '' Set.Ioc 0 (u₀ * y) = Set.Ioc 0 s₀ := by
    ext s; simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨fun ⟨u, ⟨hu0, huy⟩, hus⟩ ↦ ⟨hus ▸ mul_pos (by positivity) (sq_pos_of_pos hu0), ?_⟩,
      fun ⟨hs0, hss⟩ ↦ ⟨Real.sqrt (2 * s) * y,
        ⟨mul_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two hs0)) hy0,
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hy0.le⟩, by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hy0.ne']⟩⟩
    have hsq_le : u ^ 2 ≤ 2 * s₀ * y ^ 2 := by
      have h1 : u ^ 2 ≤ (u₀ * y) ^ 2 := by nlinarith [mul_pos hu₀ hy0]
      linarith [show (u₀ * y) ^ 2 = 2 * s₀ * y ^ 2 by rw [mul_pow, Real.sq_sqrt (by positivity)]]
    rw [← hus]; exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq
      (by field_simp [hy0.ne'])
  have hscale : ∫ s in Set.Ioc 0 s₀, s ^ (τ / 2 - 1) * Real.exp (-Real.sqrt (2 * s) * y) =
      (2 ^ (1 - τ / 2) * y ^ (-τ)) * ∫ u in Set.Ioc 0 (u₀ * y), u ^ (τ - 1) * Real.exp (-u) := by
    rw [← himg, quad_subst_exp_sqrt_setIntegral hy0 measurableSet_Ioc fun _ hu ↦ hu.1,
      show -(τ / 2 - 1) = 1 - τ / 2 by ring, show -2 * (τ / 2 - 1) - 2 = -τ by ring,
      show 2 * (τ / 2 - 1) + 1 = τ - 1 by ring]
  have hI_lo : a₁ * 2 ^ (1 - τ / 2) * c₀ * y ^ (-τ) ≤ ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-Real.sqrt (2 * s) * y) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹ := by
    have hc_le : c₀ ≤ ∫ u in Set.Ioc 0 (u₀ * y), u ^ (τ - 1) * Real.exp (-u) :=
      setIntegral_Ioc_rpow_mul_exp_neg_le_mul hτ0 hu₀.le hy1.le
    have h1 := mul_rpow_Ioc_le (K := 2 ^ (1 - τ / 2)) ha₁.le (Real.rpow_nonneg zero_le_two _)
      hy0.le hc_le
    rw [← hscale, ← integral_const_mul a₁] at h1
    refine h1.trans (setIntegral_Ioc_le_Ioi_of_le
      (((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul (half_pos hτ0) hy0).mono_set
        Set.Ioc_subset_Ioi_self).const_mul a₁)
      ((hint_s y hy0.ne').congr_fun (fun s _ ↦ by rw [abs_of_pos hy0]) measurableSet_Ioi)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le
        (inv_nonneg.mpr (besselModulusWeighted_pos h2τ hs).le)) fun s hs ↦ ?_)
    have h2 := (hIoc s hs).1; nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * y)]
  rw [studentTLevyDensity_eq_besselModulusWeighted hy0.ne', abs_of_pos hy0,
    ← sq_mul_inv_pi_sq_mul_rpow_neg (C := a₁ * 2 ^ (1 - τ / 2) * c₀) (q := τ) hy0]
  gcongr

/-- For `1 < τ`, the Student `t_τ` Lévy measure has infinite small-jump first moment on
`{y : ℝ | |y| ≤ 1}` due to its `|y|^{-2}` singularity at the origin. -/
theorem not_integrableOn_abs_studentTLevyMeasure_Icc {τ : ℝ} (hτ1 : 1 < τ) :
    ¬ IntegrableOn (fun y : ℝ ↦ |y|) {y : ℝ | |y| ≤ 1} (studentTLevyMeasure τ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1; have h2τ : 0 < 2 * τ := mul_pos zero_lt_two hτ0
  obtain ⟨_, _, a₂, _, _, _, ha₂, _, _, hIci⟩ :=
    exists_bounds_inv_besselModulusWeighted (half_pos hτ0) h2τ
  obtain ⟨_, _, _, _, hint_s, _, _⟩ := exists_upper_bounds_studentT_inner hτ1
  let s₀ : ℝ := (2 * τ)⁻¹; have hs₀ : 0 < s₀ := inv_pos.mpr h2τ
  let u₀ : ℝ := Real.sqrt (2 * s₀); let c₀ : ℝ := Real.exp (-u₀)
  let c_lb : ℝ := a₂ * Real.sqrt 2 * c₀ / Real.pi ^ 2
  have hc_lb : 0 < c_lb := by positivity
  intro hint_icc
  have hint :=
    (studentT_withDensity_integrableOn_iff hτ0 (fun y : ℝ ↦ |y|) measurableSet_Ioc).mp
      (hint_icc.mono_set (s := Set.Ioc (0 : ℝ) 1) fun y ⟨hy0, hy1⟩ ↦
        abs_le.mpr ⟨by linarith, hy1⟩)
  apply not_integrableOn_inv_Ioc
  have hinv_meas :
      AEStronglyMeasurable (fun y : ℝ ↦ y⁻¹) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuousOn_id (s := Set.Ioc (0 : ℝ) 1)).inv₀
      (fun _ hy ↦ hy.1.ne')).aestronglyMeasurable measurableSet_Ioc
  refine (hint.const_mul c_lb⁻¹).mono' hinv_meas
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun y ⟨hy0, hy1⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hy0.le)]
  have himg_s₀ : (fun u : ℝ ↦ (2 * y ^ 2)⁻¹ * u ^ 2) '' Set.Ioi (u₀ * y) = Set.Ioi s₀ := by
    rw [quad_image_Ioi hy0 (u₀ * y) (by positivity)]
    congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hy0.ne']
  have hscale : ∫ s in Set.Ioi s₀, s ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.sqrt (2 * s) * y) =
      (Real.sqrt 2 * y⁻¹) * ∫ u in Set.Ioi (u₀ * y), Real.exp (-u) := by
    rw [← himg_s₀, quad_subst_exp_sqrt_setIntegral hy0 measurableSet_Ioi
      fun _ hu ↦ (mul_pos (Real.sqrt_pos.mpr (by positivity)) hy0).trans hu,
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [show 2 * -(1 / 2 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, one_mul],
      show -(-(1 / 2 : ℝ)) = 1 / 2 by norm_num, show -2 * -(1 / 2 : ℝ) - 2 = -1 by norm_num,
      ← Real.sqrt_eq_rpow 2, Real.rpow_neg_one]
  have hc₀_eq : (∫ u in Set.Ioi u₀, Real.exp (-u)) = c₀ := by
    rw [integral_Ioi_shift_add u₀]; simp_rw [show ∀ t : ℝ, -(t + u₀) = -u₀ + -t by intro t; ring,
      Real.exp_add, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]; rfl
  have hdom_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (u₀ * y)) :=
    (integrableOn_Ioi_rpow_mul_exp_neg_mul zero_lt_one zero_lt_one).mono_set
      (Set.Ioi_subset_Ioi (by positivity)) |>.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
  have hdom_s : IntegrableOn
      (fun s : ℝ ↦ a₂ * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.sqrt (2 * s) * y)))
      (Set.Ioi s₀) :=
    IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_mul_exp_neg_sqrt_two_mul
      (by norm_num : (0 : ℝ) < 1 / 2) hy0).mono_set (Set.Ioi_subset_Ioi hs₀.le)).const_mul a₂)
      (fun s _ ↦ by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]) measurableSet_Ioi
  have hI_lo : a₂ * Real.sqrt 2 * c₀ * y⁻¹ ≤ ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-Real.sqrt (2 * s) * |y|) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹ := by
    have hc_le : c₀ ≤ ∫ u in Set.Ioi (u₀ * y), Real.exp (-u) := by
      rw [← hc₀_eq]; exact setIntegral_mono_set hdom_u
        ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ (Real.exp_pos _).le)
        (Set.Ioi_subset_Ioi (mul_le_of_le_one_right (by positivity) hy1)).eventuallySubset
    have h1 : a₂ * Real.sqrt 2 * c₀ * y⁻¹ ≤
        a₂ * ((Real.sqrt 2 * y⁻¹) * ∫ u in Set.Ioi (u₀ * y), Real.exp (-u)) := by
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ Real.sqrt 2 * y⁻¹)) ha₂.le
      linarith [show a₂ * Real.sqrt 2 * c₀ * y⁻¹ = a₂ * (Real.sqrt 2 * y⁻¹ * c₀) by ring]
    rw [← hscale, ← integral_const_mul] at h1
    refine h1.trans (setIntegral_Ioi_tail_le_Ioi_of_le hdom_s (hint_s y hy0.ne')
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le
        (inv_nonneg.mpr (besselModulusWeighted_pos h2τ hs).le)) hs₀.le fun s (hs : s₀ < s) ↦ ?_)
    rw [abs_of_pos hy0]; have h2 := (hIci s hs.le).1
    nlinarith [Real.exp_pos (-Real.sqrt (2 * s) * y)]
  have hdens_lo : c_lb * y⁻¹ ≤ |y| * (ENNReal.ofReal (studentTLevyDensity τ y)).toReal := by
    rw [ENNReal.toReal_ofReal (studentTLevyDensity_nonneg τ y),
      studentTLevyDensity_eq_besselModulusWeighted hy0.ne', abs_of_pos hy0]
    have hmul : y * ((1 / (Real.pi ^ 2 * y)) * (a₂ * Real.sqrt 2 * c₀ * y⁻¹)) ≤
        y * ((1 / (Real.pi ^ 2 * y)) * ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-Real.sqrt (2 * s) * y) * (besselModulusWeighted (τ / 2) (2 * τ) s)⁻¹) := by
      gcongr; simpa [abs_of_pos hy0] using hI_lo
    refine hmul.trans_eq' ?_; dsimp only [c_lb]; field_simp [Real.pi_ne_zero, hy0.ne']
  exact (le_inv_mul_iff₀ hc_lb).mpr hdens_lo

end Papers.arxiv_2407_06806
