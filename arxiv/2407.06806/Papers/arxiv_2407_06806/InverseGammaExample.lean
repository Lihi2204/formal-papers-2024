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

public import PaperLib.Analysis.SpecialFunctions.BesselModulusBounds
public import Papers.arxiv_2407_06806.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Inverse Gamma Subordinator Lévy Measure and Bessel Modulus Helpers

Formalization of the Inverse Gamma `IG(α, β)` Lévy measure example (`Example (3a)`) in Evgeny
Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely divisible moving
averages* (`arXiv:2407.06806`, Section 3, lines 272–275), together with shared Bessel-modulus
bounds and improper-integral substitution helpers used by both the Inverse Gamma and Student `t_τ`
examples:

1. **Weighted Bessel modulus `besselModulusWeighted`** and its positivity, continuity, and
   two-sided small/large-argument reciprocal bounds.
2. **Improper-integral scaling and moment helpers** for power-exponential kernels.
3. **Inverse Gamma `IG(α, β)` Lévy density and measure**: nonnegativity, Borel measurability,
   `σ`-finiteness, finite first absolute moment (`integrable_abs_inverseGammaLevyMeasure`),
   Lévy measure validity (`isLevyMeasureReal_inverseGammaLevyMeasure`), and infinite second moment
   for `1 < α ≤ 2` (`not_integrable_sq_inverseGammaLevyMeasure`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2407_06806

/-! ### Weighted Bessel modulus and shared improper-integral helpers -/

/-- Weighted Bessel modulus `s * (J_ν(√(κ s))^2 + Y_ν(√(κ s))^2)` appearing in the Bondesson
densities of the Inverse Gamma and Student `t_τ` Lévy measures. -/
def besselModulusWeighted (ν κ s : ℝ) : ℝ :=
  s * (Real.besselJ ν (Real.sqrt (κ * s)) ^ 2 +
    Real.besselY ν (Real.sqrt (κ * s)) ^ 2)

/-- Definitional expansion of `besselModulusWeighted`. -/
theorem besselModulusWeighted_def (ν κ s : ℝ) :
    besselModulusWeighted ν κ s =
      s * (Real.besselJ ν (Real.sqrt (κ * s)) ^ 2 +
        Real.besselY ν (Real.sqrt (κ * s)) ^ 2) := (rfl)

/-- Strict positivity of `besselModulusWeighted ν κ s` for `0 < κ` and `0 < s`. -/
theorem besselModulusWeighted_pos {ν κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    0 < besselModulusWeighted ν κ s :=
  mul_pos hs
    (Real.besselJ_sq_add_besselY_sq_pos ν (Real.sqrt_pos.mpr (mul_pos hκ hs)))

/-- Continuity of `s ↦ besselModulusWeighted ν κ s` on `(0, ∞)` when `0 < κ`. -/
theorem continuousOn_besselModulusWeighted (ν : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (besselModulusWeighted ν κ) (Set.Ioi 0) := by
  have harg : ContinuousOn (fun s : ℝ ↦ Real.sqrt (κ * s)) (Set.Ioi 0) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
  have hJ : ContinuousOn (fun s : ℝ ↦ Real.besselJ ν (Real.sqrt (κ * s))) (Set.Ioi 0) :=
    fun s hs ↦ ((Real.hasDerivAt_besselJ ν
      (Real.sqrt_pos.mpr (mul_pos hκ hs))).continuousAt).comp_continuousWithinAt
      (f := fun s : ℝ ↦ Real.sqrt (κ * s)) (harg s hs)
  have hY :
      ContinuousOn (fun s : ℝ ↦ Real.besselY ν (Real.sqrt (κ * s))) (Set.Ioi 0) :=
    (Real.contDiffOn_besselY_Ioi ν).continuousOn.comp harg fun s hs ↦
      Real.sqrt_pos.mpr (mul_pos hκ hs)
  exact continuousOn_id.mul ((hJ.pow 2).add (hY.pow 2))

/-- Two-sided small- and large-argument bounds for `(besselModulusWeighted ν κ s)⁻¹` when
`0 < ν` and `0 < κ`. -/
theorem exists_bounds_inv_besselModulusWeighted {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) :
    ∃ a₁ A₁ a₂ A₂ : ℝ, 0 < a₁ ∧ a₁ ≤ A₁ ∧ 0 < a₂ ∧ a₂ ≤ A₂ ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) κ⁻¹,
        a₁ * s ^ (ν - 1) ≤ (besselModulusWeighted ν κ s)⁻¹ ∧
          (besselModulusWeighted ν κ s)⁻¹ ≤ A₁ * s ^ (ν - 1)) ∧
      (∀ s ∈ Set.Ici κ⁻¹,
        a₂ * s ^ (-(1 / 2 : ℝ)) ≤ (besselModulusWeighted ν κ s)⁻¹ ∧
          (besselModulusWeighted ν κ s)⁻¹ ≤ A₂ * s ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨c₁, C₁, hc₁, hcC₁, hIoc⟩ :=
    Real.exists_bounds_besselJ_sq_add_besselY_sq_Ioc hν
  obtain ⟨c₂, C₂, hc₂, hcC₂, hIci⟩ :=
    Real.exists_bounds_besselJ_sq_add_besselY_sq_Ici ν
  have hk1 : 0 < κ ^ (-ν) := Real.rpow_pos_of_pos hκ _
  have hk2 : 0 < κ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hκ _
  refine ⟨(C₁ * κ ^ (-ν))⁻¹, (c₁ * κ ^ (-ν))⁻¹,
    (C₂ * κ ^ (-(1 / 2 : ℝ)))⁻¹, (c₂ * κ ^ (-(1 / 2 : ℝ)))⁻¹,
    inv_pos.mpr (mul_pos (hc₁.trans_le hcC₁) hk1),
    inv_anti₀ (mul_pos hc₁ hk1) (mul_le_mul_of_nonneg_right hcC₁ hk1.le),
    inv_pos.mpr (mul_pos (hc₂.trans_le hcC₂) hk2),
    inv_anti₀ (mul_pos hc₂ hk2) (mul_le_mul_of_nonneg_right hcC₂ hk2.le), ?_, ?_⟩
  · intro s ⟨hs0, hs1⟩
    have hks_pos : 0 < κ * s := mul_pos hκ hs0
    have hks_le : κ * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs1 hκ.le).trans_eq (mul_inv_cancel₀ hκ.ne')
    obtain ⟨hlo, hhi⟩ := hIoc _ ⟨Real.sqrt_pos.mpr hks_pos, Real.sqrt_le_one.mpr hks_le⟩
    have hrpow : Real.sqrt (κ * s) ^ (-(2 * ν)) = κ ^ (-ν) * s ^ (-ν) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hks_pos.le,
        show (1 / 2 : ℝ) * -(2 * ν) = -ν by ring, Real.mul_rpow hκ.le hs0.le]
    have hsp : (s ^ (1 - ν))⁻¹ = s ^ (ν - 1) := by
      rw [← Real.rpow_neg hs0.le]; congr 1; ring
    have hrel (C : ℝ) : s * (C * (κ ^ (-ν) * s ^ (-ν))) = (C * κ ^ (-ν)) * s ^ (1 - ν) := by
      rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one]; ring
    have hW_lo : (c₁ * κ ^ (-ν)) * s ^ (1 - ν) ≤ besselModulusWeighted ν κ s := by
      rw [besselModulusWeighted_def, ← hrel, ← hrpow]; exact mul_le_mul_of_nonneg_left hlo hs0.le
    have hW_hi : besselModulusWeighted ν κ s ≤ (C₁ * κ ^ (-ν)) * s ^ (1 - ν) := by
      rw [besselModulusWeighted_def, ← hrel, ← hrpow]; exact mul_le_mul_of_nonneg_left hhi hs0.le
    exact ⟨by simpa only [mul_inv, hsp] using inv_anti₀ (besselModulusWeighted_pos hκ hs0) hW_hi,
      by simpa only [mul_inv, hsp] using
        inv_anti₀ (mul_pos (mul_pos hc₁ hk1) (Real.rpow_pos_of_pos hs0 _)) hW_lo⟩
  · intro s hs1
    have hs0 : 0 < s := lt_of_lt_of_le (inv_pos.mpr hκ) hs1
    have hks_ge : 1 ≤ κ * s :=
      (mul_inv_cancel₀ hκ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hs1 hκ.le)
    obtain ⟨hlo, hhi⟩ := hIci _ (Real.one_le_sqrt.mpr hks_ge)
    have hsr : s * (Real.sqrt (κ * s))⁻¹ = κ ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hκ.le hs0.le, mul_inv, ← Real.rpow_neg hκ.le,
        ← Real.rpow_neg hs0.le]
      calc s * (κ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
          = κ ^ (-(1 / 2 : ℝ)) * (s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = κ ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have hW_lo :
        (c₂ * κ ^ (-(1 / 2 : ℝ))) * s ^ (1 / 2 : ℝ) ≤ besselModulusWeighted ν κ s := by
      have h1 := mul_le_mul_of_nonneg_left hlo hs0.le; rw [besselModulusWeighted_def]
      linarith [show s * (c₂ * (Real.sqrt (κ * s))⁻¹) =
        (c₂ * κ ^ (-(1 / 2 : ℝ))) * s ^ (1 / 2 : ℝ) by linear_combination c₂ * hsr]
    have hW_hi :
        besselModulusWeighted ν κ s ≤ (C₂ * κ ^ (-(1 / 2 : ℝ))) * s ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hhi hs0.le; rw [besselModulusWeighted_def]
      linarith [show s * (C₂ * (Real.sqrt (κ * s))⁻¹) =
        (C₂ * κ ^ (-(1 / 2 : ℝ))) * s ^ (1 / 2 : ℝ) by linear_combination C₂ * hsr]
    exact ⟨by simpa only [mul_inv, ← Real.rpow_neg hs0.le] using
        inv_anti₀ (besselModulusWeighted_pos hκ hs0) hW_hi,
      by simpa only [mul_inv, ← Real.rpow_neg hs0.le] using
        inv_anti₀ (mul_pos (mul_pos hc₂ hk2) (Real.rpow_pos_of_pos hs0 _)) hW_lo⟩

private lemma image_inv_Ioi_one :
    (fun u : ℝ ↦ u⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨u, hu1, huy⟩ ↦ huy ▸ ⟨inv_pos.mpr (zero_lt_one.trans hu1),
    inv_lt_one_of_one_lt₀ hu1⟩, fun ⟨hy0, hy1⟩ ↦ ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩⟩

private lemma integrableOn_Ioc_rpow_of_gt {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p) (Set.Ioc 0 1) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← image_inv_Ioi_one,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u (hu : 1 < u) ↦ (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt)
      inv_injective.injOn]
  refine ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
    (by linarith : -p - 2 < -1)).congr_fun (fun u (hu : 1 < u) ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := zero_lt_one.trans hu
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hu0), Real.inv_rpow hu0.le,
    ← Real.rpow_neg hu0.le, show -p - 2 = -p + -((2 : ℕ) : ℝ) by ring, Real.rpow_add hu0,
    Real.rpow_neg hu0.le, Real.rpow_neg hu0.le, Real.rpow_natCast, mul_comm]

private lemma hasDerivWithinAt_const_mul (c : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ c * u) c S t :=
  (((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt

/-- Non-integrability of `y ↦ y⁻¹` on `(0, 1]`. -/
theorem not_integrableOn_inv_Ioc : ¬ IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioc 0 1) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← image_inv_Ioi_one,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u (hu : 1 < u) ↦ (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt)
      inv_injective.injOn]
  intro h_u
  refine (by rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]; norm_num :
    ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioi 1) volume)
    (h_u.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi)
  have hu0 : 0 < u := zero_lt_one.trans hu
  dsimp only; rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hu0), inv_inv,
    Real.rpow_neg_one]; field_simp [hu0.ne']

private lemma image_mul_pos_Ioi {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ c * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ mul_pos hc ht,
    fun hx ↦ ⟨c⁻¹ * x, mul_pos (inv_pos.mpr hc) hx, mul_inv_cancel_left₀ hc.ne' x⟩⟩

private lemma image_mul_pos_Ioc {c b : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ c * t) '' Set.Ioc 0 b = Set.Ioc 0 (c * b) := by
  ext x; simp only [Set.mem_image, Set.mem_Ioc]
  exact ⟨fun ⟨t, ⟨ht0, htb⟩, htx⟩ ↦ htx ▸ ⟨mul_pos hc ht0, mul_le_mul_of_nonneg_left htb hc.le⟩,
    fun ⟨hx0, hxb⟩ ↦ ⟨c⁻¹ * x, ⟨mul_pos (inv_pos.mpr hc) hx0,
      (inv_mul_le_iff₀ hc).mpr hxb⟩, mul_inv_cancel_left₀ hc.ne' x⟩⟩

/-- Translation identity `∫ s in (c, ∞), f s = ∫ t in (0, ∞), f (t + c)`. -/
theorem integral_Ioi_shift_add {f : ℝ → ℝ} (c : ℝ) :
    (∫ s in Set.Ioi c, f s) = ∫ t in Set.Ioi (0 : ℝ), f (t + c) := by
  have himg : (fun t : ℝ ↦ t + c) '' Set.Ioi (0 : ℝ) = Set.Ioi c := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, htu⟩ ↦ by linarith, fun hu ↦ ⟨u - c, by linarith, by ring⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_id' t).add_const c).hasDerivWithinAt) (add_left_injective c).injOn]
  simp_rw [smul_eq_mul, abs_one, one_mul]

private lemma rpow_mul_exp_neg_mul_subst_eq {p c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    |c⁻¹| • ((c⁻¹ * t) ^ (p - 1) * Real.exp (-c * (c⁻¹ * t))) =
      c ^ (-p) * (Real.exp (-t) * t ^ (p - 1)) := by
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hc), Real.mul_rpow (inv_pos.mpr hc).le ht.le,
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
    show -c * (c⁻¹ * t) = -t by field_simp [hc.ne']]
  calc c⁻¹ * (c ^ (-(p - 1)) * t ^ (p - 1) * Real.exp (-t))
      = (c ^ (-1 : ℝ) * c ^ (-(p - 1))) * (Real.exp (-t) * t ^ (p - 1)) := by
        rw [Real.rpow_neg_one]; ring
    _ = c ^ (-p) * (Real.exp (-t) * t ^ (p - 1)) := by
        rw [← Real.rpow_add hc]; congr 2; ring

private lemma integral_Ioi_rpow_mul_exp_neg_mul {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * Real.exp (-c * s) = Real.Gamma p * c ^ (-p) := by
  rw [← image_mul_pos_Ioi (inv_pos.mpr hc),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_const_mul c⁻¹ (Set.Ioi 0) t)
      ((mul_right_injective₀ (inv_ne_zero hc.ne')).injOn),
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ rpow_mul_exp_neg_mul_subst_eq hc ht,
    integral_const_mul, ← Real.Gamma_eq_integral hp, mul_comm]

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s) = c⁻¹ := by
  simpa [Real.rpow_neg_one] using integral_Ioi_rpow_mul_exp_neg_mul (p := 1) zero_lt_one hc

/-- Integrability of `s ↦ s ^ (p - 1) * exp (-c * s)` on `(0, ∞)` for `0 < p` and `0 < c`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_mul {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) * Real.exp (-c * s)) (Set.Ioi 0) := by
  rw [← image_mul_pos_Ioi (inv_pos.mpr hc),
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_const_mul c⁻¹ (Set.Ioi 0) t)
      ((mul_right_injective₀ (inv_ne_zero hc.ne')).injOn)]
  exact IntegrableOn.congr_fun ((GammaIntegral_convergent hp).const_mul (c ^ (-p)))
    (fun t ht ↦ (rpow_mul_exp_neg_mul_subst_eq hc ht).symm) measurableSet_Ioi

/-- Polynomial decay upper bound `exp (-c * x) ≤ (p / c)^p * x^(-p)` for `0 < c, p, x`. -/
theorem exp_neg_mul_le_rpow_neg {c p x : ℝ} (hc : 0 < c) (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-c * x) ≤ (p / c) ^ p * x ^ (-p) := by
  have hlin : c * x / p ≤ Real.exp (c * x / p) := by linarith [add_one_le_exp (c * x / p)]
  have hrpow : (c * x / p) ^ p ≤ Real.exp (c * x) :=
    (Real.rpow_le_rpow (by positivity) hlin hp.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne'])
  rw [show -c * x = -(c * x) by ring, Real.exp_neg, Real.rpow_neg hx.le,
    le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx _), inv_mul_le_iff₀ (Real.exp_pos _)]
  have hbase : c * x / p = (p / c)⁻¹ * x := by field_simp [hc.ne', hp.ne']
  rw [hbase, Real.mul_rpow (inv_nonneg.mpr (by positivity)) hx.le,
    Real.inv_rpow (by positivity)] at hrpow
  calc x ^ p = (((p / c) ^ p)⁻¹ * x ^ p) * (p / c) ^ p := by
        field_simp [(Real.rpow_pos_of_pos (by positivity) _).ne']
    _ ≤ Real.exp (c * x) * (p / c) ^ p :=
        mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (by positivity) _)

/-- Strict positivity of the incomplete Gamma integral `∫_{(0, b]} u^(p - 1) exp (-u) du`. -/
theorem setIntegral_Ioc_rpow_mul_exp_neg_pos {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    0 < ∫ u in Set.Ioc 0 b, u ^ (p - 1) * Real.exp (-u) := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun u (hu : u ∈ Set.Ioc 0 b) ↦
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)
    ((integrableOn_Ioi_rpow_mul_exp_neg_mul hp zero_lt_one).mono_set
      Set.Ioc_subset_Ioi_self |>.congr_fun (fun u _ ↦ by simp) measurableSet_Ioc)).mpr ?_
  have hsupp : Function.support (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-u)) ∩ Set.Ioc 0 b =
      Set.Ioc 0 b := Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc 0 b) ↦
    mul_ne_zero (Real.rpow_pos_of_pos hu.1 _).ne' (Real.exp_pos _).ne'
  rw [hsupp, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.mpr hb

/-- Monotonicity of the incomplete Gamma integral under scaling `(0, b] ⊆ (0, b * y]` when
`1 ≤ y`. -/
theorem setIntegral_Ioc_rpow_mul_exp_neg_le_mul {p b y : ℝ}
    (hp : 0 < p) (hb : 0 ≤ b) (hy : 1 ≤ y) :
    (∫ u in Set.Ioc 0 b, u ^ (p - 1) * Real.exp (-u)) ≤
      ∫ u in Set.Ioc 0 (b * y), u ^ (p - 1) * Real.exp (-u) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-u)) (Set.Ioc 0 (b * y)) :=
    (integrableOn_Ioi_rpow_mul_exp_neg_mul hp zero_lt_one).mono_set
      Set.Ioc_subset_Ioi_self |>.congr_fun (fun u _ ↦ by simp) measurableSet_Ioc
  exact setIntegral_mono_set hdom ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)
    (Set.Ioc_subset_Ioc_right (le_mul_of_one_le_right hb hy)).eventuallySubset

/-- Algebraic helper multiplying a constant lower bound on an incomplete Gamma integral by
`a * K * y^(-p)`. -/
theorem mul_rpow_Ioc_le {a K p b y c₀ : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hy0 : 0 ≤ y)
    (hc_le : c₀ ≤ ∫ u in Set.Ioc 0 (b * y), u ^ (p - 1) * Real.exp (-u)) :
    a * K * c₀ * y ^ (-p) ≤
      a * ((K * y ^ (-p)) * ∫ u in Set.Ioc 0 (b * y), u ^ (p - 1) * Real.exp (-u)) := by
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc_le (mul_nonneg hK (Real.rpow_nonneg hy0 (-p)))) ha
  linarith [show a * K * c₀ * y ^ (-p) = a * (K * y ^ (-p) * c₀) by ring]

/-- Borel measurability of parametric integrals against `(besselModulusWeighted ν κ s)⁻¹`. -/
theorem measurable_setIntegral_Ioi_bessel {ν κ : ℝ} (hκ : 0 < κ) {φ : ℝ × ℝ → ℝ}
    (hφ : Measurable φ) :
    Measurable fun y : ℝ ↦
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-φ (y, s)) * (besselModulusWeighted ν κ s)⁻¹ := by
  let W_inv : ℝ → ℝ :=
    (Set.Ioi (0 : ℝ)).piecewise (fun s : ℝ ↦ (besselModulusWeighted ν κ s)⁻¹) 0
  have hW_meas : Measurable W_inv :=
    ((continuousOn_besselModulusWeighted ν hκ).inv₀
      fun s hs ↦ (besselModulusWeighted_pos hκ hs).ne').measurable_piecewise
      continuousOn_const measurableSet_Ioi
  have hint_meas :
      Measurable fun y : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-φ (y, s)) * W_inv s :=
    ((Real.continuous_exp.measurable.comp hφ.neg).mul
      (hW_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  convert hint_meas using 2 with y
  exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
    dsimp only [W_inv]; rw [Set.piecewise_eq_of_mem _ _ _ hs]

/-- Infinite second moment from a power-law lower bound `c_lb * y^(1 - q) ≤ y^2 * d y` on
`(1, ∞)` with `q ≤ 2`. -/
theorem not_integrable_sq_of_tail_rpow_lb {d : ℝ → ℝ} (hd_meas : Measurable d)
    (hd_nonneg : ∀ y : ℝ, 0 ≤ d y) {q c_lb : ℝ} (hq2 : q ≤ 2) (hc_lb : 0 < c_lb)
    (hlb : ∀ y : ℝ, 1 < y → c_lb * y ^ (1 - q) ≤ y ^ 2 * d y) :
    ¬ Integrable (fun y : ℝ ↦ y ^ 2) (volume.withDensity fun y ↦ ENNReal.ofReal (d y)) := by
  rw [integrable_withDensity_iff hd_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  intro hint
  refine (by rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]; linarith :
    ¬ IntegrableOn (fun y : ℝ ↦ y ^ (1 - q)) (Set.Ioi 1) volume)
    (((hint.integrableOn (s := Set.Ioi (1 : ℝ))).const_mul c_lb⁻¹).mono'
      (((continuousOn_id (s := Set.Ioi (1 : ℝ))).rpow_const
        (fun _ (hy : 1 < _) ↦ Or.inl (zero_lt_one.trans hy).ne')).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy1 : 1 < y) ↦ ?_))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hy1).le _),
    ENNReal.toReal_ofReal (hd_nonneg y)]
  exact (le_inv_mul_iff₀ hc_lb).mpr (hlb y hy1)

/-- Algebraic simplification of `y^2 * ((1 / (π^2 * y)) * (C * y^(-q)))`. -/
theorem sq_mul_inv_pi_sq_mul_rpow_neg {C q y : ℝ} (hy : 0 < y) :
    y ^ 2 * ((1 / (Real.pi ^ 2 * y)) * (C * y ^ (-q))) = (C / Real.pi ^ 2) * y ^ (1 - q) := by
  have h1 : y ^ 2 * (1 / (Real.pi ^ 2 * y)) = y ^ (1 : ℝ) / Real.pi ^ 2 := by
    rw [Real.rpow_one]; field_simp [Real.pi_ne_zero, hy.ne']
  calc y ^ 2 * ((1 / (Real.pi ^ 2 * y)) * (C * y ^ (-q)))
      = (C / Real.pi ^ 2) * (y ^ (1 : ℝ) * y ^ (-q)) := by
        linear_combination (C * y ^ (-q)) * h1
    _ = (C / Real.pi ^ 2) * y ^ (1 - q) := by rw [← Real.rpow_add hy, ← sub_eq_add_neg]

/-- Integrability of `s ↦ A * s^p` on `(0, s₀]` for `-1 < p` and `0 < s₀`. -/
theorem integrableOn_Ioc_rpow_mul_const {A p s₀ : ℝ} (hp : -1 < p) (hs₀ : 0 < s₀) :
    IntegrableOn (fun s : ℝ ↦ A * s ^ p) (Set.Ioc 0 s₀) := by
  have himg : (fun u : ℝ ↦ s₀ * u) '' Set.Ioc 0 1 = Set.Ioc 0 s₀ := by
    rw [image_mul_pos_Ioc hs₀, mul_one]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (fun u _ ↦ hasDerivWithinAt_const_mul s₀ (Set.Ioc 0 1) u)
    ((mul_right_injective₀ hs₀.ne').injOn)]
  refine IntegrableOn.congr_fun
    ((integrableOn_Ioc_rpow_of_gt hp).const_mul (s₀ * (A * s₀ ^ p)))
    (fun u (hu : u ∈ Set.Ioc 0 1) ↦ ?_) measurableSet_Ioc
  rw [smul_eq_mul, abs_of_pos hs₀, Real.mul_rpow hs₀.le hu.1.le]; ring

/-- Splitting `∫_{(0, ∞)} f` into `∫_{(0, s₀]} f + ∫_{(s₀, ∞)} f` for `0 ≤ s₀`. -/
theorem setIntegral_Ioi_split_Ioc {f : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hf : IntegrableOn f (Set.Ioi 0)) :
    (∫ s in Set.Ioi (0 : ℝ), f s) = (∫ s in Set.Ioc 0 s₀, f s) + ∫ s in Set.Ioi s₀, f s := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs₀, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hf.mono_set Set.Ioc_subset_Ioi_self)
    (hf.mono_set (Set.Ioi_subset_Ioi hs₀))]

/-- Comparing `∫_{(0, s₀]} f` against `∫_{(0, ∞)} g` under pointwise domination on `(0, s₀]` and
nonnegativity of `g` on `(0, ∞)`. -/
theorem setIntegral_Ioc_le_Ioi_of_le {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 s₀)) (hg : IntegrableOn g (Set.Ioi 0))
    (hg_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g s) (hle : ∀ s ∈ Set.Ioc 0 s₀, f s ≤ g s) :
    ∫ s in Set.Ioc 0 s₀, f s ≤ ∫ s in Set.Ioi 0, g s :=
  (setIntegral_mono_on hf (hg.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hle).trans
    (setIntegral_mono_set hg ((ae_restrict_mem measurableSet_Ioi).mono hg_nn)
      Set.Ioc_subset_Ioi_self.eventuallySubset)

/-- Comparing `∫_{(s₀, ∞)} f` against `∫_{(0, ∞)} g` under pointwise domination on `(s₀, ∞)` and
nonnegativity of `g` on `(0, ∞)`. -/
theorem setIntegral_Ioi_tail_le_Ioi_of_le {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf : IntegrableOn f (Set.Ioi s₀)) (hg : IntegrableOn g (Set.Ioi 0))
    (hg_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g s) (hs₀ : 0 ≤ s₀)
    (hle : ∀ s ∈ Set.Ioi s₀, f s ≤ g s) :
    ∫ s in Set.Ioi s₀, f s ≤ ∫ s in Set.Ioi 0, g s :=
  (setIntegral_mono_on hf (hg.mono_set (Set.Ioi_subset_Ioi hs₀)) measurableSet_Ioi hle).trans
    (setIntegral_mono_set hg ((ae_restrict_mem measurableSet_Ioi).mono hg_nn)
      (Set.Ioi_subset_Ioi hs₀).eventuallySubset)

/-! ### Inverse Gamma subordinator `IG(α, β)` Lévy measure -/

/-- Lévy density of the Inverse Gamma subordinator `IG(α, β)` for `y > 0`, extended by `0`
for `y ≤ 0`. -/
def inverseGammaLevyDensity (α β y : ℝ) : ℝ :=
  if 0 < y then
    (1 / (Real.pi ^ 2 * y)) *
      ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s * y) /
          (s * (Real.besselJ α (2 * Real.sqrt (β * s)) ^ 2 +
            Real.besselY α (2 * Real.sqrt (β * s)) ^ 2))
  else 0

/-- Definitional expansion of `inverseGammaLevyDensity`. -/
theorem inverseGammaLevyDensity_def (α β y : ℝ) :
    inverseGammaLevyDensity α β y =
      if 0 < y then
        (1 / (Real.pi ^ 2 * y)) *
          ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-s * y) /
              (s * (Real.besselJ α (2 * Real.sqrt (β * s)) ^ 2 +
                Real.besselY α (2 * Real.sqrt (β * s)) ^ 2))
      else 0 := (rfl)

/-- Lévy measure of the Inverse Gamma subordinator `IG(α, β)` on `ℝ`. -/
def inverseGammaLevyMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (inverseGammaLevyDensity α β y)

/-- Definitional expansion of `inverseGammaLevyMeasure`. -/
theorem inverseGammaLevyMeasure_def (α β : ℝ) :
    inverseGammaLevyMeasure α β =
      volume.withDensity fun y ↦ ENNReal.ofReal (inverseGammaLevyDensity α β y) := (rfl)

private lemma inverseGamma_bessel_eq {α β s : ℝ} :
    s * (Real.besselJ α (2 * Real.sqrt (β * s)) ^ 2 +
        Real.besselY α (2 * Real.sqrt (β * s)) ^ 2) =
      besselModulusWeighted α (4 * β) s := by
  have harg : 2 * Real.sqrt (β * s) = Real.sqrt (4 * β * s) := by
    rw [show (4 : ℝ) * β * s = 2 ^ 2 * (β * s) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [besselModulusWeighted_def, harg]

private lemma inverseGammaLevyDensity_eq_besselModulusWeighted {α β y : ℝ} (hy : 0 < y) :
    inverseGammaLevyDensity α β y =
      (1 / (Real.pi ^ 2 * y)) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹ := by
  rw [inverseGammaLevyDensity_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [inverseGamma_bessel_eq, div_eq_mul_inv]

private lemma exists_upper_bound_inv_besselModulusWeighted_IG {α β : ℝ} (hα : 1 < α)
    (hβ : 0 < β) :
    ∃ M A₁ A₂ : ℝ, 0 < M ∧ 0 < A₁ ∧ 0 < A₂ ∧
      (∀ s ∈ Set.Ioi (0 : ℝ), (besselModulusWeighted α (4 * β) s)⁻¹ ≤ M) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) (4 * β)⁻¹,
        (besselModulusWeighted α (4 * β) s)⁻¹ ≤ A₁ * s ^ (α - 1)) ∧
      (∀ s ∈ Set.Ici (4 * β)⁻¹,
        (besselModulusWeighted α (4 * β) s)⁻¹ ≤ A₂ * s ^ (-(1 / 2 : ℝ))) := by
  have h4β : 0 < 4 * β := mul_pos (by norm_num) hβ
  obtain ⟨a₁, A₁, a₂, A₂, ha₁, haA₁, ha₂, haA₂, hIoc, hIci⟩ :=
    exists_bounds_inv_besselModulusWeighted (zero_lt_one.trans hα) h4β
  have hA₁ : 0 < A₁ := ha₁.trans_le haA₁
  have hA₂ : 0 < A₂ := ha₂.trans_le haA₂
  let s₀ : ℝ := (4 * β)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr h4β
  refine ⟨max (A₁ * s₀ ^ (α - 1)) (A₂ * s₀ ^ (-(1 / 2 : ℝ))), A₁, A₂,
    lt_max_of_lt_left (mul_pos hA₁ (Real.rpow_pos_of_pos hs₀ _)), hA₁, hA₂,
    fun s (hs : 0 < s) ↦ ?_, fun s hs ↦ (hIoc s hs).2, fun s hs ↦ (hIci s hs).2⟩
  rcases le_or_gt s s₀ with hle | hgt
  · exact (hIoc s ⟨hs, hle⟩).2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le hle (sub_nonneg.mpr hα.le)) hA₁.le).trans (le_max_left _ _))
  · exact (hIci s hgt.le).2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs₀ hgt.le (by norm_num)) hA₂.le).trans (le_max_right _ _))

private lemma inverseGamma_inner_integrableOn {α β y : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hy : 0 < y) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹)
      (Set.Ioi 0) := by
  have h4β : 0 < 4 * β := mul_pos (by norm_num) hβ
  obtain ⟨M, _, _, _, _, _, hbd, _, _⟩ := exists_upper_bound_inv_besselModulusWeighted_IG hα hβ
  have hdom : IntegrableOn (fun s : ℝ ↦ M * Real.exp (-y * s)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_mul_exp_neg_mul (p := 1) zero_lt_one hy).const_mul M)
      (fun s _ ↦ by simp only [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
  refine hdom.mono'
    (((Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const)).aestronglyMeasurable).mul
      (((continuousOn_besselModulusWeighted α h4β).inv₀
        fun s hs ↦ (besselModulusWeighted_pos h4β hs).ne').aestronglyMeasurable
        measurableSet_Ioi))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_)
  rw [norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (inv_pos.mpr (besselModulusWeighted_pos h4β hs)),
    show -s * y = -y * s by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd s hs) (Real.exp_pos _).le

/-- `inverseGammaLevyDensity α β` is pointwise nonnegative on `ℝ`. -/
theorem inverseGammaLevyDensity_nonneg (α β y : ℝ) : 0 ≤ inverseGammaLevyDensity α β y := by
  rw [inverseGammaLevyDensity_def]; split_ifs with hy
  · refine mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    exact div_nonneg (Real.exp_pos _).le (mul_nonneg hs.le (by positivity))
  · exact le_rfl

/-- `inverseGammaLevyDensity α β` is Borel measurable when `0 < β`. -/
theorem measurable_inverseGammaLevyDensity {α β : ℝ} (hβ : 0 < β) :
    Measurable (inverseGammaLevyDensity α β) := by
  have h4β : 0 < 4 * β := mul_pos (by norm_num) hβ
  have hint_meas :=
    measurable_setIntegral_Ioi_bessel (ν := α) h4β (measurable_snd.mul measurable_fst)
  have hpref_meas : Measurable fun y : ℝ ↦ 1 / (Real.pi ^ 2 * y) :=
    measurable_const.div (measurable_const.mul measurable_id)
  have heq_fn : inverseGammaLevyDensity α β = fun y : ℝ ↦
      if 0 < y then (1 / (Real.pi ^ 2 * y)) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * (besselModulusWeighted α (4 * β) s)⁻¹
      else 0 := by
    ext y; by_cases hy : 0 < y
    · rw [inverseGammaLevyDensity_eq_besselModulusWeighted hy,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]; simp_rw [neg_mul]
    · simp [inverseGammaLevyDensity_def, hy]
  rw [heq_fn]; exact (hpref_meas.mul hint_meas).ite measurableSet_Ioi measurable_const

/-- `inverseGammaLevyMeasure α β` is `σ`-finite. -/
instance instSigmaFiniteInverseGammaLevyMeasure {α β : ℝ} :
    SigmaFinite (inverseGammaLevyMeasure α β) := by
  rw [inverseGammaLevyMeasure_def]
  infer_instance

/-- For `1 < α` and `0 < β`, the Inverse Gamma subordinator has finite mean
(`∫_ℝ |y| ν(dy) < ∞`). -/
theorem integrable_abs_inverseGammaLevyMeasure {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Integrable (fun y : ℝ ↦ |y|) (inverseGammaLevyMeasure α β) := by
  obtain ⟨M, A₁, A₂, hM, hA₁, hA₂, hbd, hbd_small, hbd_large⟩ :=
    exists_upper_bound_inv_besselModulusWeighted_IG hα hβ
  have h4β : 0 < 4 * β := mul_pos (by norm_num) hβ
  let s₀ : ℝ := (4 * β)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr h4β
  rw [inverseGammaLevyMeasure_def,
    integrable_withDensity_iff (measurable_inverseGammaLevyDensity hβ).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : ℝ → ℝ := fun y ↦ |y| * (ENNReal.ofReal (inverseGammaLevyDensity α β y)).toReal
  change Integrable g volume
  have hgm : AEStronglyMeasurable g volume :=
    (continuous_abs.measurable.mul
      (measurable_inverseGammaLevyDensity hβ).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
  have hg_zero : IntegrableOn g (Set.Iic 0) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun
      (fun y (hy : y ≤ 0) ↦ by simp [g, inverseGammaLevyDensity_def, not_lt.mpr hy])
      measurableSet_Iic
  have hgy {y : ℝ} (hy : 0 < y) : g y = (1 / Real.pi ^ 2) *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹ := by
    dsimp only [g]
    rw [ENNReal.toReal_ofReal (inverseGammaLevyDensity_nonneg α β y),
      inverseGammaLevyDensity_eq_besselModulusWeighted hy, abs_of_pos hy]
    field_simp [Real.pi_ne_zero, hy.ne']
  have hgy_nn {y : ℝ} : 0 ≤ (1 / Real.pi ^ 2) *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹ :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (besselModulusWeighted_pos h4β hs).le))
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 1) volume := by
    let C_s : ℝ := (M * s₀ + A₂ * Real.Gamma (1 / 2) * Real.sqrt 2) / Real.pi ^ 2
    refine ((integrableOn_Ioc_rpow_of_gt (p := -(1 / 2 : ℝ)) (by norm_num)).const_mul C_s).mono'
      hgm.restrict ((ae_restrict_mem measurableSet_Ioc).mono fun y ⟨hy0, hy1⟩ ↦ ?_)
    rw [norm_eq_abs, hgy hy0, abs_of_nonneg hgy_nn]
    have hi1 : (∫ s in Set.Ioc 0 s₀, Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹) ≤
        M * s₀ := by
      refine (setIntegral_mono_on
        ((inverseGamma_inner_integrableOn hα hβ hy0).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (C := M) (hs := by simp)) measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
      · have hexp : Real.exp (-s * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hinv_nn : 0 ≤ (besselModulusWeighted α (4 * β) s)⁻¹ :=
          inv_nonneg.mpr (besselModulusWeighted_pos h4β hs.1).le
        nlinarith [hbd s hs.1]
      · rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hs₀.le, mul_comm]
    have hi2 : (∫ s in Set.Ioi s₀, Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹) ≤
        (A₂ * Real.Gamma (1 / 2)) * y ^ (-(1 / 2 : ℝ)) := by
      have hdom2 : IntegrableOn (fun s : ℝ ↦ A₂ * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-y * s)))
          (Set.Ioi 0) :=
        (integrableOn_Ioi_rpow_mul_exp_neg_mul (p := 1 / 2) (by norm_num) hy0).const_mul A₂
      refine (setIntegral_Ioi_tail_le_Ioi_of_le
        ((inverseGamma_inner_integrableOn hα hβ hy0).mono_set (Set.Ioi_subset_Ioi hs₀.le))
        hdom2 (fun s (hs : 0 < s) ↦ mul_nonneg hA₂.le
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)) hs₀.le
        fun s (hs : s₀ < s) ↦ ?_).trans_eq ?_
      · have h1 := hbd_large s hs.le
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, show -s * y = -y * s by ring]
        nlinarith [Real.exp_pos (-y * s)]
      · rw [integral_const_mul,
          integral_Ioi_rpow_mul_exp_neg_mul (p := 1 / 2) (by norm_num) hy0]; ring
    have hy_ge : 1 ≤ y ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1 (by norm_num)
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hG_nn : 0 ≤ Real.Gamma (1 / 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
    rw [setIntegral_Ioi_split_Ioc hs₀.le (inverseGamma_inner_integrableOn hα hβ hy0)]
    dsimp only [C_s]
    have h1' : M * s₀ ≤ M * s₀ * y ^ (-(1 / 2 : ℝ)) := by nlinarith [mul_nonneg hM.le hs₀.le]
    have h2' : A₂ * Real.Gamma (1 / 2) ≤ A₂ * Real.Gamma (1 / 2) * Real.sqrt 2 := by
      nlinarith [mul_nonneg hA₂.le hG_nn]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hi1.trans h1')
      (hi2.trans (mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hy0.le _))))
      (by positivity)).trans_eq (by ring)
  have hg_Ioi : IntegrableOn g (Set.Ioi 1) volume := by
    let C_exp : ℝ := (α / s₀) ^ α
    let C_l : ℝ := (A₁ * Real.Gamma α + M * C_exp) / Real.pi ^ 2
    refine (((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
        (by linarith : -α < -1)).const_mul C_l).mono' hgm.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy1 : 1 < y) ↦ ?_)
    have hy0 : 0 < y := zero_lt_one.trans hy1
    rw [norm_eq_abs, hgy hy0, abs_of_nonneg hgy_nn]
    have hi1 : (∫ s in Set.Ioc 0 s₀, Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹) ≤
        (A₁ * Real.Gamma α) * y ^ (-α) := by
      have hdom1 :
          IntegrableOn (fun s : ℝ ↦ A₁ * (s ^ (α - 1) * Real.exp (-y * s))) (Set.Ioi 0) :=
        (integrableOn_Ioi_rpow_mul_exp_neg_mul (zero_lt_one.trans hα) hy0).const_mul A₁
      refine (setIntegral_Ioc_le_Ioi_of_le
        ((inverseGamma_inner_integrableOn hα hβ hy0).mono_set Set.Ioc_subset_Ioi_self)
        hdom1 (fun s (hs : 0 < s) ↦ mul_nonneg hA₁.le
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))
        fun s hs ↦ ?_).trans_eq ?_
      · have h1 := hbd_small s hs; rw [show -s * y = -y * s by ring]
        nlinarith [Real.exp_pos (-y * s)]
      · rw [integral_const_mul,
          integral_Ioi_rpow_mul_exp_neg_mul (zero_lt_one.trans hα) hy0]; ring
    have hi2 : (∫ s in Set.Ioi s₀, Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹) ≤
        (M * C_exp) * y ^ (-α) := by
      have hdom2 : IntegrableOn (fun s : ℝ ↦ M * Real.exp (-y * s)) (Set.Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_mul_exp_neg_mul (p := 1) zero_lt_one hy0).const_mul M)
          (fun s _ ↦ by simp only [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
      have hle2 : (∫ s in Set.Ioi s₀, Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹) ≤
          M * (Real.exp (-s₀ * y) * y⁻¹) := by
        refine (setIntegral_mono_on
          ((inverseGamma_inner_integrableOn hα hβ hy0).mono_set (Set.Ioi_subset_Ioi hs₀.le))
          (hdom2.mono_set (Set.Ioi_subset_Ioi hs₀.le)) measurableSet_Ioi
          fun s (hs : s₀ < s) ↦ ?_).trans_eq ?_
        · rw [show -s * y = -y * s by ring]
          nlinarith [hbd s (hs₀.trans hs), Real.exp_pos (-y * s)]
        · rw [integral_Ioi_shift_add s₀]
          simp_rw [show ∀ t : ℝ, -y * (t + s₀) = -s₀ * y + -y * t by intro t; ring,
            Real.exp_add, ← mul_assoc, integral_const_mul, integral_Ioi_exp_neg_mul hy0]
      have h1 : Real.exp (-s₀ * y) * y⁻¹ ≤ Real.exp (-s₀ * y) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hy1.le) (Real.exp_pos _).le
      dsimp only [C_exp]; rw [mul_assoc M]
      exact hle2.trans ((mul_le_mul_of_nonneg_left h1 hM.le).trans
        (mul_le_mul_of_nonneg_left
          (exp_neg_mul_le_rpow_neg hs₀ (zero_lt_one.trans hα) hy0) hM.le))
    rw [setIntegral_Ioi_split_Ioc hs₀.le (inverseGamma_inner_integrableOn hα hβ hy0)]
    dsimp only [C_l]
    exact (mul_le_mul_of_nonneg_left (add_le_add hi1 hi2) (by positivity)).trans_eq (by ring)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hg_zero.union (hg_Ioc.union hg_Ioi)

/-- For `1 < α` and `0 < β`, `inverseGammaLevyMeasure α β` is a valid real Lévy measure. -/
theorem isLevyMeasureReal_inverseGammaLevyMeasure {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    IsLevyMeasureReal (inverseGammaLevyMeasure α β) :=
  isLevyMeasureReal_of_integrable_abs (integrable_abs_inverseGammaLevyMeasure hα hβ)

/-- For `1 < α ≤ 2` and `0 < β`, the Inverse Gamma subordinator `IG(α, β)` has infinite second
moment (`¬ Integrable (fun y : ℝ ↦ y ^ 2) (inverseGammaLevyMeasure α β)`). -/
theorem not_integrable_sq_inverseGammaLevyMeasure {α β : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hβ : 0 < β) : ¬ Integrable (fun y : ℝ ↦ y ^ 2) (inverseGammaLevyMeasure α β) := by
  have h4β : 0 < 4 * β := mul_pos (by norm_num) hβ
  obtain ⟨a₁, _, _, _, ha₁, _, _, _, hIoc, _⟩ :=
    exists_bounds_inv_besselModulusWeighted (zero_lt_one.trans hα1) h4β
  let s₀ : ℝ := (4 * β)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr h4β
  let c₀ : ℝ := ∫ u in Set.Ioc 0 s₀, u ^ (α - 1) * Real.exp (-u)
  have hc₀ : 0 < c₀ := setIntegral_Ioc_rpow_mul_exp_neg_pos (zero_lt_one.trans hα1) hs₀
  refine not_integrable_sq_of_tail_rpow_lb (measurable_inverseGammaLevyDensity hβ)
    (inverseGammaLevyDensity_nonneg α β) hα2 (by positivity : 0 < a₁ * c₀ / Real.pi ^ 2)
    fun y hy1 ↦ ?_
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hscale : ∫ s in Set.Ioc 0 s₀, s ^ (α - 1) * Real.exp (-s * y) =
      y ^ (-α) * ∫ u in Set.Ioc 0 (s₀ * y), u ^ (α - 1) * Real.exp (-u) := by
    have himg : (fun u : ℝ ↦ y⁻¹ * u) '' Set.Ioc 0 (s₀ * y) = Set.Ioc 0 s₀ := by
      rw [image_mul_pos_Ioc (inv_pos.mpr hy0)]; congr 1; field_simp [hy0.ne']
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ ↦ hasDerivWithinAt_const_mul y⁻¹ (Set.Ioc 0 (s₀ * y)) u)
      ((mul_right_injective₀ (inv_ne_zero hy0.ne')).injOn), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Set.Ioc 0 (s₀ * y)) ↦ ?_
    have h1 := rpow_mul_exp_neg_mul_subst_eq (p := α) hy0 hu.1
    rwa [show -y * (y⁻¹ * u) = -(y⁻¹ * u) * y by ring, mul_comm (Real.exp (-u))] at h1
  have hdom_s :
      IntegrableOn (fun s : ℝ ↦ a₁ * (s ^ (α - 1) * Real.exp (-s * y))) (Set.Ioc 0 s₀) :=
    IntegrableOn.congr_fun
      (((integrableOn_Ioi_rpow_mul_exp_neg_mul (zero_lt_one.trans hα1) hy0).mono_set
        Set.Ioc_subset_Ioi_self).const_mul a₁)
      (fun s _ ↦ by rw [show -y * s = -s * y by ring]) measurableSet_Ioc
  have hI_lo : a₁ * c₀ * y ^ (-α) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * y) * (besselModulusWeighted α (4 * β) s)⁻¹ := by
    have hc_le : c₀ ≤ ∫ u in Set.Ioc 0 (s₀ * y), u ^ (α - 1) * Real.exp (-u) :=
      setIntegral_Ioc_rpow_mul_exp_neg_le_mul (zero_lt_one.trans hα1) hs₀.le hy1.le
    have h1 : a₁ * c₀ * y ^ (-α) ≤
        a₁ * (y ^ (-α) * ∫ u in Set.Ioc 0 (s₀ * y), u ^ (α - 1) * Real.exp (-u)) := by
      simpa only [mul_one, one_mul] using
        mul_rpow_Ioc_le (K := 1) ha₁.le zero_le_one hy0.le hc_le
    rw [← hscale, ← integral_const_mul (f := fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * y))] at h1
    refine h1.trans (setIntegral_Ioc_le_Ioi_of_le hdom_s
      (inverseGamma_inner_integrableOn hα1 hβ hy0)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le
        (inv_nonneg.mpr (besselModulusWeighted_pos h4β hs).le))
      fun s hs ↦ ?_)
    have h2 := (hIoc s hs).1; nlinarith [Real.exp_pos (-s * y)]
  rw [inverseGammaLevyDensity_eq_besselModulusWeighted hy0,
    ← sq_mul_inv_pi_sq_mul_rpow_neg (C := a₁ * c₀) (q := α) hy0]
  gcongr

end Papers.arxiv_2407_06806
