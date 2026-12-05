module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetrized Euler `L²`-Difference, `H²` Energy, and Low-Order Derivative Estimates

Formalizes the spatial `L²`-difference inner-product bound (`symm_l2_diff_inner_bound`), the
general-order inner-product estimate (`symm_deriv_inner_le`), the unweighted homogeneous `H²`
energy inner-product bound (`symm_h2_energy_inner_bound`), the third-order chain rule
`iteratedDeriv_comp_three`, and `L²` bounds on derivatives `k ≤ 3` of `symmF` and `symmG`
(`symm_rhs_deriv_l2_bound`) for `arXiv:2405.03431v1`, completely under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open scoped ContDiff

/-! ### 1. Global Lipschitz and Parameter Helper Lemmas -/

/-- Global Lipschitz bound from a uniform derivative bound on `ℝ`. -/
theorem lipschitz_of_abs_deriv_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ContDiff ℝ 1 g) (hd : ∀ w, |deriv g w| ≤ C) (x y : ℝ) :
    |g x - g y| ≤ C * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hg.differentiable_one z)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hd z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

private lemma abs_sub_zero_of_abs_deriv_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hd : ∀ w, |deriv g w| ≤ C) (w : ℝ) :
    |g w| ≤ C * |w| := by
  simpa [hg0] using lipschitz_of_abs_deriv_le hg hd w 0

private lemma rpow_neg_le_one {α t : ℝ} (hα₀ : 0 < α) (ht : 1 ≤ t) : t ^ (-α) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)

private lemma rpow_neg_nonneg {α t : ℝ} (ht : 1 ≤ t) : 0 ≤ t ^ (-α) :=
  Real.rpow_nonneg (by linarith) (-α)

theorem abs_damp_coeff_le_one {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : 1 ≤ t) :
    |α * (1 - 3 * K) / t| ≤ 1 := by
  have hnum : 0 < α * (1 - 3 * K) := mul_pos hα₀ (by linarith)
  have hle : α * (1 - 3 * K) ≤ 1 := by nlinarith
  rw [abs_of_pos (div_pos hnum (by linarith))]
  exact (div_le_one (by linarith)).mpr (hle.trans ht)

theorem abs_reactW_coeff_le_one {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : 1 ≤ t) {wSrc : ℝ → ℝ} (hw : |wSrc t| ≤ t ^ (-α)) :
    |α * (1 - K) * (1 - 3 * K) * wSrc t| ≤ 1 := by
  have h1 : 0 ≤ 1 - K := by linarith
  have h2 : 0 ≤ 1 - 3 * K := by linarith
  have hc0 : 0 ≤ α * (1 - K) * (1 - 3 * K) := by positivity
  have hc1 : α * (1 - K) * (1 - 3 * K) ≤ 1 := by
    have h12 : α * (1 - K) ≤ 1 * 1 := mul_le_mul hα₁.le (by linarith) h1 zero_le_one
    exact (mul_le_mul (by linarith) (by linarith) h2 zero_le_one).trans_eq (one_mul 1)
  have hw1 : |wSrc t| ≤ 1 := hw.trans (rpow_neg_le_one hα₀ ht)
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul hc1 hw1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_reactZ_coeff_le_one {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : 1 ≤ t) {wSrc : ℝ → ℝ} (hw : |wSrc t| ≤ t ^ (-α)) :
    |α * Real.sqrt K * (1 - 3 * K) * wSrc t| ≤ 1 := by
  have hrt : Real.sqrt K ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h2 : 0 ≤ 1 - 3 * K := by linarith
  have hc0 : 0 ≤ α * Real.sqrt K * (1 - 3 * K) := by positivity
  have hc1 : α * Real.sqrt K * (1 - 3 * K) ≤ 1 := by
    have h12 : α * Real.sqrt K ≤ 1 * 1 := mul_le_mul hα₁.le hrt (Real.sqrt_nonneg _) zero_le_one
    exact (mul_le_mul (by linarith) (by linarith) h2 zero_le_one).trans_eq (one_mul 1)
  have hw1 : |wSrc t| ≤ 1 := hw.trans (rpow_neg_le_one hα₀ ht)
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul hc1 hw1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem two_pi_sqrt_le_three : Real.sqrt (2 * Real.pi) ≤ 3 := by
  rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])

theorem symmH2Sq_l2_le {w z : ℝ → ℝ} {k : ℕ} (hk : k ≤ 2) :
    periodicL2Sq (iteratedDeriv k w) ≤ symmH2Sq w z ∧
      periodicL2Sq (iteratedDeriv k z) ≤ symmH2Sq w z := by
  have hnn : ∀ j, 0 ≤ periodicL2Sq (iteratedDeriv j w) + periodicL2Sq (iteratedDeriv j z) :=
    fun j ↦ add_nonneg (periodicL2Sq_nonneg _) (periodicL2Sq_nonneg _)
  have hle := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← symmH2Sq_apply] at hle
  exact ⟨by linarith [periodicL2Sq_nonneg (iteratedDeriv k z)],
    by linarith [periodicL2Sq_nonneg (iteratedDeriv k w)]⟩

theorem periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq {w z : ℝ → ℝ} {k : ℕ} (hk : k ≤ 2) :
    periodicL2Norm (iteratedDeriv k w) ≤ Real.sqrt (symmH2Sq w z) ∧
      periodicL2Norm (iteratedDeriv k z) ≤ Real.sqrt (symmH2Sq w z) := by
  rw [periodicL2Norm_apply, periodicL2Norm_apply]
  exact ⟨Real.sqrt_le_sqrt (symmH2Sq_l2_le hk).1, Real.sqrt_le_sqrt (symmH2Sq_l2_le hk).2⟩

/-! ### 2. Spatial `L²`-Difference Inner-Product Bound -/

/-- Spatial `L²`-difference inner-product estimate for `symmF` and `symmG`. -/
theorem symm_l2_diff_inner_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ {wSrc : ℝ → ℝ}, |wSrc t| ≤ t ^ (-α) →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {w₁ z₁ w₂ z₂ : ℝ → ℝ},
        Function.Periodic w₁ (2 * Real.pi) → Function.Periodic z₁ (2 * Real.pi) →
        Function.Periodic w₂ (2 * Real.pi) → Function.Periodic z₂ (2 * Real.pi) →
        ContDiff ℝ 2 w₁ → ContDiff ℝ 2 z₁ → ContDiff ℝ 2 w₂ → ContDiff ℝ 2 z₂ →
        (∀ x, |deriv w₁ x| ≤ M ∧ |deriv w₂ x| ≤ M ∧ |deriv z₁ x| ≤ M ∧ |deriv z₂ x| ≤ M) →
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            (w₁ x - w₂ x) * (symmF wSrc α K t w₁ z₁ x - symmF wSrc α K t w₂ z₂ x) +
            (z₁ x - z₂ x) * (symmG wSrc α K t w₁ z₁ x - symmG wSrc α K t w₂ z₂ x)) ≤
          C * (1 + M) * ((∫ x in (0 : ℝ)..(2 * Real.pi), (w₁ x - w₂ x) ^ 2) +
            (∫ x in (0 : ℝ)..(2 * Real.pi), (z₁ x - z₂ x) ^ 2)) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨_, C₀, hC₀_pos, hbd⟩ := symmCoeff_smooth_and_iteratedDeriv_bounds_le_six hK₁.le
  have hA1 : ContDiff ℝ 1 (symmTransA K) := contDiff_symmTransA hKlt
  have hB1 : ContDiff ℝ 1 (symmCoupB K) := contDiff_symmCoupB hKlt
  have hD1 : ContDiff ℝ 1 symmDampNonlin := contDiff_symmDampNonlin (n := (1 : ℕ∞))
  have hRW1 : ContDiff ℝ 1 (symmReactW K) := contDiff_symmReactW hKlt (n := (1 : ℕ∞))
  have hRZ1 : ContDiff ℝ 1 (symmReactZ K) := contDiff_symmReactZ hKlt (n := (1 : ℕ∞))
  have hdA : ∀ y, |deriv (symmTransA K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).1
  have hdB : ∀ y, |deriv (symmCoupB K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.1
  have hdD : ∀ y, |deriv symmDampNonlin y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.1
  have hdRW : ∀ y, |deriv (symmReactW K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.1
  have hdRZ : ∀ y, |deriv (symmReactZ K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.2
  refine ⟨1 + 4 * C₀, by positivity, fun {t} ht {wSrc} hwSrc {M} hM {w₁ z₁ w₂ z₂}
      hw₁_per hz₁_per hw₂_per hz₂_per hw₁_reg hz₁_reg hw₂_reg hz₂_reg hMbd ↦ ?_⟩
  let u : ℝ → ℝ := fun x ↦ w₁ x - w₂ x
  let v : ℝ → ℝ := fun x ↦ z₁ x - z₂ x
  let a : ℝ → ℝ := fun x ↦ symmTransA K (w₁ x)
  let b : ℝ → ℝ := fun x ↦ symmCoupB K (w₁ x)
  have hu_per : Function.Periodic u (2 * Real.pi) := fun x ↦ by simp [u, hw₁_per x, hw₂_per x]
  have hv_per : Function.Periodic v (2 * Real.pi) := fun x ↦ by simp [v, hz₁_per x, hz₂_per x]
  have ha_per : Function.Periodic a (2 * Real.pi) := fun x ↦ by simp [a, hw₁_per x]
  have hb_per : Function.Periodic b (2 * Real.pi) := fun x ↦ by simp [b, hw₁_per x]
  have hw₁_1 : ContDiff ℝ 1 w₁ := hw₁_reg.of_le (by norm_num)
  have hz₁_1 : ContDiff ℝ 1 z₁ := hz₁_reg.of_le (by norm_num)
  have hw₂_1 : ContDiff ℝ 1 w₂ := hw₂_reg.of_le (by norm_num)
  have hz₂_1 : ContDiff ℝ 1 z₂ := hz₂_reg.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hw₁_1.sub hw₂_1
  have hv1 : ContDiff ℝ 1 v := hz₁_1.sub hz₂_1
  have ha1 : ContDiff ℝ 1 a := hA1.comp hw₁_1
  have hb1 : ContDiff ℝ 1 b := hB1.comp hw₁_1
  have hdu : ∀ x, deriv u x = deriv w₁ x - deriv w₂ x := fun x ↦
    ((hw₁_1.differentiable_one x).hasDerivAt.sub (hw₂_1.differentiable_one x).hasDerivAt).deriv
  have hdv : ∀ x, deriv v x = deriv z₁ x - deriv z₂ x := fun x ↦
    ((hz₁_1.differentiable_one x).hasDerivAt.sub (hz₂_1.differentiable_one x).hasDerivAt).deriv
  have hda : ∀ x, |deriv a x| ≤ C₀ * M := fun x ↦ by
    have hdx : deriv a x = deriv (symmTransA K) (w₁ x) * deriv w₁ x :=
      ((hA1.differentiable_one (w₁ x)).hasDerivAt.comp x
        (hw₁_1.differentiable_one x).hasDerivAt).deriv
    rw [hdx, abs_mul]
    exact mul_le_mul (hdA (w₁ x)) (hMbd x).1 (abs_nonneg _) hC₀_pos.le
  have hdb : ∀ x, |deriv b x| ≤ C₀ * M := fun x ↦ by
    have hdx : deriv b x = deriv (symmCoupB K) (w₁ x) * deriv w₁ x :=
      ((hB1.differentiable_one (w₁ x)).hasDerivAt.comp x
        (hw₁_1.differentiable_one x).hasDerivAt).deriv
    rw [hdx, abs_mul]
    exact mul_le_mul (hdB (w₁ x)) (hMbd x).1 (abs_nonneg _) hC₀_pos.le
  have htr := abs_integral_symm_transport_le (mul_nonneg hC₀_pos.le hM)
    ha_per hb_per hu_per hv_per ha1 hb1 hu1 hv1 hda hdb
  let tr : ℝ → ℝ := fun x ↦ u x * (a x * deriv u x + b x * deriv v x) +
    v x * (b x * deriv u x + a x * deriv v x)
  let rem : ℝ → ℝ := fun x ↦
    u x * (-(α * (1 - 3 * K) / t) * (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x))) -
      t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
        (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x) +
      α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K (w₁ x) - symmReactW K (w₂ x))) +
    v x * (-t ^ (-α) * ((symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv w₂ x +
        (symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv z₂ x) +
      α * Real.sqrt K * (1 - 3 * K) * wSrc t * (symmReactZ K (w₁ x) - symmReactZ K (w₂ x)))
  have hid : ∀ x, (w₁ x - w₂ x) * (symmF wSrc α K t w₁ z₁ x - symmF wSrc α K t w₂ z₂ x) +
      (z₁ x - z₂ x) * (symmG wSrc α K t w₁ z₁ x - symmG wSrc α K t w₂ z₂ x) =
      -(t ^ (-α)) * tr x + rem x := fun x ↦ by
    simp only [symmF_apply, symmG_apply, symmVelRhsWith_apply, symmDensRhsWith_apply,
      tr, rem, u, v, a, b, hdu x, hdv x]
    ring
  have hF1 := (contDiff_symmF 1 wSrc α hKlt t hw₁_reg hz₁_reg).continuous
  have hF2 := (contDiff_symmF 1 wSrc α hKlt t hw₂_reg hz₂_reg).continuous
  have hG1 := (contDiff_symmG 1 wSrc α hKlt t hw₁_reg hz₁_reg).continuous
  have hG2 := (contDiff_symmG 1 wSrc α hKlt t hw₂_reg hz₂_reg).continuous
  have htr_c : Continuous tr :=
    (hu1.continuous.mul ((ha1.continuous.mul (hu1.continuous_deriv le_rfl)).add
      (hb1.continuous.mul (hv1.continuous_deriv le_rfl)))).add
      (hv1.continuous.mul ((hb1.continuous.mul (hu1.continuous_deriv le_rfl)).add
        (ha1.continuous.mul (hv1.continuous_deriv le_rfl))))
  have hrem_c : Continuous rem := by
    have hdiff_c : Continuous fun x ↦
        (w₁ x - w₂ x) * (symmF wSrc α K t w₁ z₁ x - symmF wSrc α K t w₂ z₂ x) +
        (z₁ x - z₂ x) * (symmG wSrc α K t w₁ z₁ x - symmG wSrc α K t w₂ z₂ x) :=
      (hu1.continuous.mul (hF1.sub hF2)).add (hv1.continuous.mul (hG1.sub hG2))
    have hrew : rem = fun x ↦
        ((w₁ x - w₂ x) * (symmF wSrc α K t w₁ z₁ x - symmF wSrc α K t w₂ z₂ x) +
        (z₁ x - z₂ x) * (symmG wSrc α K t w₁ z₁ x - symmG wSrc α K t w₂ z₂ x)) -
        (-(t ^ (-α)) * tr x) := funext fun x ↦ by rw [hid x]; ring
    rw [hrew]; exact hdiff_c.sub (continuous_const.mul htr_c)
  have ht_le : t ^ (-α) ≤ 1 := rpow_neg_le_one hα₀ ht
  have ht_nn : 0 ≤ t ^ (-α) := rpow_neg_nonneg ht
  have hd_c := abs_damp_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht
  have hrW_c := abs_reactW_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have hrZ_c := abs_reactZ_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have hrem_pt : ∀ x, rem x ≤ (1 + 3 * C₀ + 3 * C₀ * M) * (u x ^ 2 + v x ^ 2) := fun x ↦ by
    have hD_lip := lipschitz_of_abs_deriv_le hD1 hdD (w₁ x) (w₂ x)
    have hA_lip := lipschitz_of_abs_deriv_le hA1 hdA (w₁ x) (w₂ x)
    have hB_lip := lipschitz_of_abs_deriv_le hB1 hdB (w₁ x) (w₂ x)
    have hRW_lip := lipschitz_of_abs_deriv_le hRW1 hdRW (w₁ x) (w₂ x)
    have hRZ_lip := lipschitz_of_abs_deriv_le hRZ1 hdRZ (w₁ x) (w₂ x)
    have hM2 := hMbd x
    have ht1 : |-(α * (1 - 3 * K) / t) *
        (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x)))| ≤ (1 + C₀) * |u x| := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul hd_c ((abs_add_le _ _).trans (add_le_add le_rfl hD_lip))
        (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have ht2 : |t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
        (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x)| ≤ 2 * C₀ * M * |u x| := by
      rw [abs_mul, abs_of_nonneg ht_nn]
      have hin : |(symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
          (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x| ≤ 2 * C₀ * M * |u x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hA_lip hM2.2.1 (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hB_lip hM2.2.2.2 (abs_nonneg _) (by positivity)
        change |symmTransA K (w₁ x) - symmTransA K (w₂ x)| * |deriv w₂ x| +
          |symmCoupB K (w₁ x) - symmCoupB K (w₂ x)| * |deriv z₂ x| ≤ _
        linarith
      exact (mul_le_mul ht_le hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : |α * (1 - K) * (1 - 3 * K) * wSrc t *
        (symmReactW K (w₁ x) - symmReactW K (w₂ x))| ≤ C₀ * |u x| := by
      rw [abs_mul]; exact (mul_le_mul hrW_c hRW_lip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hbdF : |-(α * (1 - 3 * K) / t) * (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x))) -
        t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
          (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x) +
        α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K (w₁ x) - symmReactW K (w₂ x))| ≤
        (1 + 2 * C₀ + 2 * C₀ * M) * |u x| := by
      refine (abs_add_le _ _).trans ?_
      have hsub := abs_sub_le
        (-(α * (1 - 3 * K) / t) * (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x)))) 0
        (t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
          (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x))
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      linarith only [hsub, ht1, ht2, ht3]
    have hg1 : |-t ^ (-α) * ((symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv w₂ x +
        (symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv z₂ x)| ≤ 2 * C₀ * M * |u x| := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht_nn]
      have hin : |(symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv w₂ x +
          (symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv z₂ x| ≤ 2 * C₀ * M * |u x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hB_lip hM2.2.1 (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hA_lip hM2.2.2.2 (abs_nonneg _) (by positivity)
        change |symmCoupB K (w₁ x) - symmCoupB K (w₂ x)| * |deriv w₂ x| +
          |symmTransA K (w₁ x) - symmTransA K (w₂ x)| * |deriv z₂ x| ≤ _
        linarith only [h1, h2]
      exact (mul_le_mul ht_le hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hg2 : |α * Real.sqrt K * (1 - 3 * K) * wSrc t *
        (symmReactZ K (w₁ x) - symmReactZ K (w₂ x))| ≤ C₀ * |u x| := by
      rw [abs_mul]; exact (mul_le_mul hrZ_c hRZ_lip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hbdG : |-t ^ (-α) * ((symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv w₂ x +
          (symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv z₂ x) +
        α * Real.sqrt K * (1 - 3 * K) * wSrc t * (symmReactZ K (w₁ x) - symmReactZ K (w₂ x))| ≤
        (C₀ + 2 * C₀ * M) * |u x| := (abs_add_le _ _).trans (by linarith only [hg1, hg2])
    have hprod : |u x| * |v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    have h1 : u x * (-(α * (1 - 3 * K) / t) *
        (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x))) -
        t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
          (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x) +
        α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K (w₁ x) - symmReactW K (w₂ x))) ≤
        (1 + 2 * C₀ + 2 * C₀ * M) * u x ^ 2 := by
      calc u x * _ ≤ |u x * _| := le_abs_self _
        _ = |u x| * |_| := abs_mul _ _
        _ ≤ |u x| * ((1 + 2 * C₀ + 2 * C₀ * M) * |u x|) :=
          mul_le_mul_of_nonneg_left hbdF (abs_nonneg _)
        _ = (1 + 2 * C₀ + 2 * C₀ * M) * u x ^ 2 := by rw [← sq_abs (u x)]; ring
    have h2 : v x * (-t ^ (-α) * ((symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv w₂ x +
          (symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv z₂ x) +
        α * Real.sqrt K * (1 - 3 * K) * wSrc t * (symmReactZ K (w₁ x) - symmReactZ K (w₂ x))) ≤
        (C₀ / 2 + C₀ * M) * (u x ^ 2 + v x ^ 2) := by
      calc v x * _ ≤ |v x * _| := le_abs_self _
        _ = |v x| * |_| := abs_mul _ _
        _ ≤ |v x| * ((C₀ + 2 * C₀ * M) * |u x|) := mul_le_mul_of_nonneg_left hbdG (abs_nonneg _)
        _ = (C₀ + 2 * C₀ * M) * (|u x| * |v x|) := by ring
        _ ≤ (C₀ + 2 * C₀ * M) * ((u x ^ 2 + v x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (C₀ / 2 + C₀ * M) * (u x ^ 2 + v x ^ 2) := by ring
    have h1' : u x * (-(α * (1 - 3 * K) / t) *
        (u x + (symmDampNonlin (w₁ x) - symmDampNonlin (w₂ x))) -
        t ^ (-α) * ((symmTransA K (w₁ x) - symmTransA K (w₂ x)) * deriv w₂ x +
          (symmCoupB K (w₁ x) - symmCoupB K (w₂ x)) * deriv z₂ x) +
        α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K (w₁ x) - symmReactW K (w₂ x))) ≤
        (1 + 2 * C₀ + 2 * C₀ * M) * (u x ^ 2 + v x ^ 2) := by
      have hnonneg : 0 ≤ 1 + 2 * C₀ + 2 * C₀ * M := by positivity
      calc u x * _ ≤ (1 + 2 * C₀ + 2 * C₀ * M) * u x ^ 2 := h1
        _ ≤ (1 + 2 * C₀ + 2 * C₀ * M) * (u x ^ 2 + v x ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (v x))) hnonneg
    have hcoeff : (1 + 2 * C₀ + 2 * C₀ * M) + (C₀ / 2 + C₀ * M) ≤ 1 + 3 * C₀ + 3 * C₀ * M := by
      linarith only [hC₀_pos]
    have hsum_le : (1 + 2 * C₀ + 2 * C₀ * M) * (u x ^ 2 + v x ^ 2) +
        (C₀ / 2 + C₀ * M) * (u x ^ 2 + v x ^ 2) ≤
        (1 + 3 * C₀ + 3 * C₀ * M) * (u x ^ 2 + v x ^ 2) :=
      (add_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right hcoeff (add_nonneg (sq_nonneg (u x)) (sq_nonneg (v x))))
    dsimp only [rem]
    linarith only [h1', h2, hsum_le]
  have hi_u2 : IntervalIntegrable (fun x ↦ u x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hu1.continuous.pow 2).intervalIntegrable _ _
  have hi_v2 : IntervalIntegrable (fun x ↦ v x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hv1.continuous.pow 2).intervalIntegrable _ _
  have hrhs_c : Continuous fun x ↦ (1 + 3 * C₀ + 3 * C₀ * M) * (u x ^ 2 + v x ^ 2) :=
    continuous_const.mul ((hu1.continuous.pow 2).add (hv1.continuous.pow 2))
  have hrem_int : (∫ x in (0 : ℝ)..(2 * Real.pi), rem x) ≤
      (1 + 3 * C₀ + 3 * C₀ * M) * (periodicL2Sq u + periodicL2Sq v) := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hrem_c.intervalIntegrable _ _) (hrhs_c.intervalIntegrable _ _) fun x _ ↦ hrem_pt x
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_u2 hi_v2,
      ← periodicL2Sq_apply u, ← periodicL2Sq_apply v] at hm
  have htr_int : -(t ^ (-α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), tr x ≤
      (C₀ * M) * (periodicL2Sq u + periodicL2Sq v) := by
    have htr' : |-(t ^ (-α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), tr x| ≤
        (C₀ * M) * (periodicL2Sq u + periodicL2Sq v) := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht_nn]
      exact (mul_le_mul ht_le htr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (le_abs_self _).trans htr'
  have htot : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (w₁ x - w₂ x) * (symmF wSrc α K t w₁ z₁ x - symmF wSrc α K t w₂ z₂ x) +
      (z₁ x - z₂ x) * (symmG wSrc α K t w₁ z₁ x - symmG wSrc α K t w₂ z₂ x)) =
      -(t ^ (-α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), tr x) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), rem x) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hid x,
      intervalIntegral.integral_add ((htr_c.const_mul _).intervalIntegrable _ _)
        (hrem_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  rw [htot]
  have hsq_nn : 0 ≤ periodicL2Sq u + periodicL2Sq v :=
    add_nonneg (periodicL2Sq_nonneg u) (periodicL2Sq_nonneg v)
  have hcm : C₀ * M + (1 + 3 * C₀ + 3 * C₀ * M) ≤ (1 + 4 * C₀) * (1 + M) := by
    nlinarith only [hC₀_pos, hM]
  have hfin : (C₀ * M) * (periodicL2Sq u + periodicL2Sq v) +
      (1 + 3 * C₀ + 3 * C₀ * M) * (periodicL2Sq u + periodicL2Sq v) ≤
      (1 + 4 * C₀) * (1 + M) * (periodicL2Sq u + periodicL2Sq v) :=
    (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hcm hsq_nn)
  have hcomb : -(t ^ (-α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), tr x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), rem x) ≤
      (1 + 4 * C₀) * (1 + M) * (periodicL2Sq u + periodicL2Sq v) := by
    linarith only [htr_int, hrem_int, hfin]
  simpa only [periodicL2Sq_apply, u, v] using hcomb

/-! ### 3. General Order-`k` Energy Inner-Product Lemma and Unweighted `H²` Bound -/

/-- General order-`k` periodic energy inner-product estimate for `(symmF, symmG)`. -/
theorem symm_deriv_inner_le {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : 1 ≤ t) {wSrc : ℝ → ℝ} (hwSrc : |wSrc t| ≤ t ^ (-α))
    (k : ℕ) {w z : ℝ → ℝ} (hw_per : Function.Periodic w (2 * Real.pi))
    (hz_per : Function.Periodic z (2 * Real.pi))
    (hw : ContDiff ℝ (k + 1 : ℕ) w) (hz : ContDiff ℝ (k + 1 : ℕ) z)
    {L BD BRW BRZ BF BG : ℝ} (hL : 0 ≤ L)
    (hda : ∀ x, |deriv (fun y ↦ symmTransA K (w y)) x| ≤ L)
    (hdb : ∀ x, |deriv (fun y ↦ symmCoupB K (w y)) x| ≤ L)
    (hBD : periodicL2Norm (iteratedDeriv k (symmDampNonlin ∘ w)) ≤ BD)
    (hBRW : periodicL2Norm (iteratedDeriv k (symmReactW K ∘ w)) ≤ BRW)
    (hBRZ : periodicL2Norm (iteratedDeriv k (symmReactZ K ∘ w)) ≤ BRZ)
    (hBF : periodicL2Norm (fun x ↦
      (iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv w y) x -
        symmTransA K (w x) * iteratedDeriv (k + 1) w x) +
      (iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv z y) x -
        symmCoupB K (w x) * iteratedDeriv (k + 1) z x)) ≤ BF)
    (hBG : periodicL2Norm (fun x ↦
      (iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv w y) x -
        symmCoupB K (w x) * iteratedDeriv (k + 1) w x) +
      (iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv z y) x -
        symmTransA K (w x) * iteratedDeriv (k + 1) z x)) ≤ BG) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k w x * iteratedDeriv k (symmF wSrc α K t w z) x +
        iteratedDeriv k z x * iteratedDeriv k (symmG wSrc α K t w z) x) ≤
      L * (periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z)) +
        periodicL2Norm (iteratedDeriv k w) * (BD + BF + BRW) +
        periodicL2Norm (iteratedDeriv k z) * (BG + BRZ) := by
  have hKlt : K < 1 := by linarith
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have hwk : ContDiff ℝ k w := hw.of_le (by exact_mod_cast Nat.le_succ k)
  have hzk : ContDiff ℝ k z := hz.of_le (by exact_mod_cast Nat.le_succ k)
  let uk := iteratedDeriv k w
  let vk := iteratedDeriv k z
  let a : ℝ → ℝ := fun x ↦ symmTransA K (w x)
  let b : ℝ → ℝ := fun x ↦ symmCoupB K (w x)
  have huk : ContDiff ℝ 1 uk := by
    simpa only [Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := k) (by omega : 1 + k ≤ k + 1) hw
  have hvk : ContDiff ℝ 1 vk := by
    simpa only [Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := k) (by omega : 1 + k ≤ k + 1) hz
  have ha1 : ContDiff ℝ 1 a := (contDiff_symmTransA hKlt).comp hw1
  have hb1 : ContDiff ℝ 1 b := (contDiff_symmCoupB hKlt).comp hw1
  have htr := abs_integral_symm_transport_le hL
    (fun x ↦ by simp [a, hw_per x]) (fun x ↦ by simp [b, hw_per x])
    (periodic_iteratedDeriv_two_pi k hw_per) (periodic_iteratedDeriv_two_pi k hz_per)
    ha1 hb1 huk hvk hda hdb
  let commF : ℝ → ℝ := fun x ↦
    (iteratedDeriv k (fun y ↦ a y * deriv w y) x - a x * iteratedDeriv (k + 1) w x) +
      (iteratedDeriv k (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv (k + 1) z x)
  let commG : ℝ → ℝ := fun x ↦
    (iteratedDeriv k (fun y ↦ b y * deriv w y) x - b x * iteratedDeriv (k + 1) w x) +
      (iteratedDeriv k (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv (k + 1) z x)
  let tr : ℝ → ℝ := fun x ↦ uk x * (a x * deriv uk x + b x * deriv vk x) +
    vk x * (b x * deriv uk x + a x * deriv vk x)
  let c0 : ℝ := α * (1 - 3 * K) / t
  let cW : ℝ := α * (1 - K) * (1 - 3 * K) * wSrc t
  let cZ : ℝ := α * Real.sqrt K * (1 - 3 * K) * wSrc t
  have hid : ∀ x, uk x * iteratedDeriv k (symmF wSrc α K t w z) x +
      vk x * iteratedDeriv k (symmG wSrc α K t w z) x =
      -(t ^ (-α)) * tr x + (-c0 * uk x ^ 2) -
        c0 * (uk x * iteratedDeriv k (symmDampNonlin ∘ w) x) -
        t ^ (-α) * (uk x * commF x + vk x * commG x) +
        cW * (uk x * iteratedDeriv k (symmReactW K ∘ w) x) +
        cZ * (vk x * iteratedDeriv k (symmReactZ K ∘ w) x) := fun x ↦ by
    rw [iteratedDeriv_symmF_eq (n := k) le_rfl wSrc α hKlt t hw hz x,
      iteratedDeriv_symmG_eq (n := k) le_rfl wSrc α hKlt t hw hz x]
    have hdu : deriv uk x = iteratedDeriv (k + 1) w x := by rw [iteratedDeriv_succ]
    have hdv : deriv vk x = iteratedDeriv (k + 1) z x := by rw [iteratedDeriv_succ]
    simp only [tr, commF, commG, a, b, uk, vk, c0, cW, cZ, hdu, hdv]
    ring
  have htr_c : Continuous tr :=
    (huk.continuous.mul ((ha1.continuous.mul (huk.continuous_deriv le_rfl)).add
      (hb1.continuous.mul (hvk.continuous_deriv le_rfl)))).add
      (hvk.continuous.mul ((hb1.continuous.mul (huk.continuous_deriv le_rfl)).add
        (ha1.continuous.mul (hvk.continuous_deriv le_rfl))))
  have ha_k : ContDiff ℝ k a := (contDiff_symmTransA hKlt).comp hwk
  have hb_k : ContDiff ℝ k b := (contDiff_symmCoupB hKlt).comp hwk
  have hdw_k : ContDiff ℝ k (deriv w) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (le_refl (k + 1)) hw
  have hdz_k : ContDiff ℝ k (deriv z) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (le_refl (k + 1)) hz
  have hcommF_c : Continuous commF :=
    (((ha_k.mul hdw_k).continuous_iteratedDeriv' k).sub
      (ha1.continuous.mul (hw.continuous_iteratedDeriv' (k + 1)))).add
      (((hb_k.mul hdz_k).continuous_iteratedDeriv' k).sub
        (hb1.continuous.mul (hz.continuous_iteratedDeriv' (k + 1))))
  have hcommG_c : Continuous commG :=
    (((hb_k.mul hdw_k).continuous_iteratedDeriv' k).sub
      (hb1.continuous.mul (hw.continuous_iteratedDeriv' (k + 1)))).add
      (((ha_k.mul hdz_k).continuous_iteratedDeriv' k).sub
        (ha1.continuous.mul (hz.continuous_iteratedDeriv' (k + 1))))
  have hD_c : Continuous (iteratedDeriv k (symmDampNonlin ∘ w)) :=
    ((contDiff_symmDampNonlin (n := (k : ℕ∞))).comp hwk).continuous_iteratedDeriv' k
  have hRW_c : Continuous (iteratedDeriv k (symmReactW K ∘ w)) :=
    ((contDiff_symmReactW hKlt (n := (k : ℕ∞))).comp hwk).continuous_iteratedDeriv' k
  have hRZ_c : Continuous (iteratedDeriv k (symmReactZ K ∘ w)) :=
    ((contDiff_symmReactZ hKlt (n := (k : ℕ∞))).comp hwk).continuous_iteratedDeriv' k
  have hi_tr : IntervalIntegrable (fun x ↦ -(t ^ (-α)) * tr x) MeasureTheory.volume
      0 (2 * Real.pi) := (continuous_const.mul htr_c).intervalIntegrable _ _
  have hi_lin : IntervalIntegrable (fun x ↦ -c0 * uk x ^ 2) MeasureTheory.volume
      0 (2 * Real.pi) := (continuous_const.mul (huk.continuous.pow 2)).intervalIntegrable _ _
  have hi_D : IntervalIntegrable (fun x ↦ uk x * iteratedDeriv k (symmDampNonlin ∘ w) x)
      MeasureTheory.volume 0 (2 * Real.pi) := (huk.continuous.mul hD_c).intervalIntegrable _ _
  have hi_F : IntervalIntegrable (fun x ↦ uk x * commF x) MeasureTheory.volume 0 (2 * Real.pi) :=
    (huk.continuous.mul hcommF_c).intervalIntegrable _ _
  have hi_G : IntervalIntegrable (fun x ↦ vk x * commG x) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hvk.continuous.mul hcommG_c).intervalIntegrable _ _
  have hi_RW : IntervalIntegrable (fun x ↦ uk x * iteratedDeriv k (symmReactW K ∘ w) x)
      MeasureTheory.volume 0 (2 * Real.pi) := (huk.continuous.mul hRW_c).intervalIntegrable _ _
  have hi_RZ : IntervalIntegrable (fun x ↦ vk x * iteratedDeriv k (symmReactZ K ∘ w) x)
      MeasureTheory.volume 0 (2 * Real.pi) := (hvk.continuous.mul hRZ_c).intervalIntegrable _ _
  have h12 := hi_tr.add hi_lin
  have h123 := h12.sub (hi_D.const_mul c0)
  have h1234 := h123.sub ((hi_F.add hi_G).const_mul (t ^ (-α)))
  have h12345 := h1234.add (hi_RW.const_mul cW)
  have hexp : (∫ x in (0 : ℝ)..(2 * Real.pi),
      uk x * iteratedDeriv k (symmF wSrc α K t w z) x +
      vk x * iteratedDeriv k (symmG wSrc α K t w z) x) =
      -(t ^ (-α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), tr x) +
      (-c0 * (∫ x in (0 : ℝ)..(2 * Real.pi), uk x ^ 2)) -
      c0 * (∫ x in (0 : ℝ)..(2 * Real.pi), uk x * iteratedDeriv k (symmDampNonlin ∘ w) x) -
      t ^ (-α) * ((∫ x in (0 : ℝ)..(2 * Real.pi), uk x * commF x) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), vk x * commG x)) +
      cW * (∫ x in (0 : ℝ)..(2 * Real.pi), uk x * iteratedDeriv k (symmReactW K ∘ w) x) +
      cZ * (∫ x in (0 : ℝ)..(2 * Real.pi), vk x * iteratedDeriv k (symmReactZ K ∘ w) x) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hid x,
      intervalIntegral.integral_add h12345 (hi_RZ.const_mul _),
      intervalIntegral.integral_add h1234 (hi_RW.const_mul _),
      intervalIntegral.integral_sub h123 ((hi_F.add hi_G).const_mul _),
      intervalIntegral.integral_sub h12 (hi_D.const_mul _),
      intervalIntegral.integral_add hi_tr hi_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi_F hi_G]
  have hc0_le := abs_damp_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht
  have hcW_le := abs_reactW_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have hcZ_le := abs_reactZ_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have hlin_le : -c0 * (∫ x in (0 : ℝ)..(2 * Real.pi), uk x ^ 2) ≤ 0 := by
    have hc0_nn : 0 ≤ c0 := div_nonneg (mul_nonneg hα₀.le (by linarith)) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0_nn)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  have htr_le : -(t ^ (-α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), tr x ≤
      L * (periodicL2Sq uk + periodicL2Sq vk) := by
    have ha : |-(t ^ (-α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), tr x| ≤
        L * (periodicL2Sq uk + periodicL2Sq vk) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (rpow_neg_nonneg ht)]
      exact (mul_le_mul (rpow_neg_le_one hα₀ ht) htr (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    exact (le_abs_self _).trans ha
  have hcs : ∀ {c : ℝ} {f₁ f₂ : ℝ → ℝ} {B : ℝ}, |c| ≤ 1 → Continuous f₁ → Continuous f₂ →
      periodicL2Norm f₂ ≤ B →
      |c * ∫ x in (0 : ℝ)..(2 * Real.pi), f₁ x * f₂ x| ≤ periodicL2Norm f₁ * B :=
    fun {c f₁ f₂ B} hc hf₁ hf₂ hB ↦ by
      rw [abs_mul]
      have h1 := abs_integral_mul_le_periodicL2Norm hf₁ hf₂
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hB (periodicL2Norm_nonneg _))
      exact (mul_le_mul hc h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hID := hcs hc0_le huk.continuous hD_c hBD
  have hIF := hcs (by rw [abs_of_nonneg (rpow_neg_nonneg ht)]; exact rpow_neg_le_one hα₀ ht)
    huk.continuous hcommF_c hBF
  have hIG := hcs (by rw [abs_of_nonneg (rpow_neg_nonneg ht)]; exact rpow_neg_le_one hα₀ ht)
    hvk.continuous hcommG_c hBG
  have hIRW := hcs hcW_le huk.continuous hRW_c hBRW
  have hIRZ := hcs hcZ_le hvk.continuous hRZ_c hBRZ
  have hnegD := neg_le_abs (c0 * ∫ x in (0 : ℝ)..(2 * Real.pi),
    uk x * iteratedDeriv k (symmDampNonlin ∘ w) x)
  have hnegF := neg_le_abs (t ^ (-α) * ∫ x in (0 : ℝ)..(2 * Real.pi), uk x * commF x)
  have hnegG := neg_le_abs (t ^ (-α) * ∫ x in (0 : ℝ)..(2 * Real.pi), vk x * commG x)
  have hposRW := le_abs_self (cW * ∫ x in (0 : ℝ)..(2 * Real.pi),
    uk x * iteratedDeriv k (symmReactW K ∘ w) x)
  have hposRZ := le_abs_self (cZ * ∫ x in (0 : ℝ)..(2 * Real.pi),
    vk x * iteratedDeriv k (symmReactZ K ∘ w) x)
  change (∫ x in (0 : ℝ)..(2 * Real.pi),
    uk x * iteratedDeriv k (symmF wSrc α K t w z) x +
    vk x * iteratedDeriv k (symmG wSrc α K t w z) x) ≤ _
  rw [hexp]
  linarith

private lemma periodicL2Norm_comp_zero_le {g w z : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hw : ContDiff ℝ 1 w)
    (hdg : ∀ y, |deriv g y| ≤ C₀) :
    periodicL2Norm (g ∘ w) ≤ C₀ * Real.sqrt (symmH2Sq w z) := by
  have hbd : ∀ x, |(g ∘ w) x| ≤ C₀ * |w x| := fun x ↦ abs_sub_zero_of_abs_deriv_le hg hg0 hdg (w x)
  have hCw : Continuous (fun x ↦ C₀ * |w x|) := continuous_const.mul hw.continuous.abs
  have hle := periodicL2Norm_le_of_abs_le (hg.continuous.comp hw.continuous) hCw hbd
  rw [periodicL2Norm_const_mul, abs_of_nonneg hC₀, periodicL2Norm_abs] at hle
  have hw_n : periodicL2Norm w ≤ Real.sqrt (symmH2Sq w z) := by
    simpa only [iteratedDeriv_zero] using
      (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 0) (by norm_num)).1
  exact hle.trans (mul_le_mul_of_nonneg_left hw_n hC₀)

private lemma periodicL2Norm_comp_one_le {g w z : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hg : ContDiff ℝ 1 g) (hw : ContDiff ℝ 1 w) (hdg : ∀ y, |deriv g y| ≤ C₀) :
    periodicL2Norm (iteratedDeriv 1 (g ∘ w)) ≤ C₀ * Real.sqrt (symmH2Sq w z) := by
  have heq : iteratedDeriv 1 (g ∘ w) = fun x ↦ deriv g (w x) * deriv w x :=
    funext fun x ↦ iteratedDeriv_comp_one hg hw x
  rw [heq]
  have hdg_c : Continuous (fun x ↦ deriv g (w x)) := (hg.continuous_deriv le_rfl).comp hw.continuous
  have hdw_c : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hle := periodicL2Norm_mul_le_left hC₀ hdg_c hdw_c fun x ↦ hdg (w x)
  have hdw_n : periodicL2Norm (deriv w) ≤ Real.sqrt (symmH2Sq w z) := by
    simpa only [iteratedDeriv_one] using
      (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 1) (by norm_num)).1
  exact hle.trans (mul_le_mul_of_nonneg_left hdw_n hC₀)

private lemma periodicL2Norm_comp_two_le {g w z : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hg : ContDiff ℝ 2 g) (hw_per : Function.Periodic w (2 * Real.pi)) (hw : ContDiff ℝ 3 w)
    (hH2 : symmH2Sq w z ≤ 1)
    (hdg1 : ∀ y, |deriv g y| ≤ C₀) (hdg2 : ∀ y, |iteratedDeriv 2 g y| ≤ C₀) :
    periodicL2Norm (iteratedDeriv 2 (g ∘ w)) ≤ 4 * C₀ * Real.sqrt (symmH2Sq w z) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg_c : Continuous (deriv g) := hg1.continuous_deriv le_rfl
  have hdw_c : Continuous (deriv w) := hw1.continuous_deriv le_rfl
  have hid2g_c : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv' 2
  have hid2w_c : Continuous (iteratedDeriv 2 w) := hw2.continuous_iteratedDeriv' 2
  have hdw_bd : ∀ x, |deriv w x| ≤ 3 := fun x ↦
    (abs_deriv_le_three_sqrt_symmH2Sq hw_per hw2 x).trans (by nlinarith [Real.sqrt_le_one.mpr hH2])
  have heq : iteratedDeriv 2 (g ∘ w) = fun x ↦
      iteratedDeriv 2 g (w x) * deriv w x ^ 2 + deriv g (w x) * iteratedDeriv 2 w x :=
    funext fun x ↦ iteratedDeriv_comp_two hg hw2 x
  have hfn1 : Continuous fun x ↦ iteratedDeriv 2 g (w x) * deriv w x ^ 2 :=
    (hid2g_c.comp hw1.continuous).mul (hdw_c.pow 2)
  have hfn2 : Continuous fun x ↦ deriv g (w x) * iteratedDeriv 2 w x :=
    (hdg_c.comp hw1.continuous).mul hid2w_c
  have hterm1 : periodicL2Norm (fun x ↦ iteratedDeriv 2 g (w x) * deriv w x ^ 2) ≤
      3 * C₀ * Real.sqrt (symmH2Sq w z) := by
    have hmul : (fun x ↦ iteratedDeriv 2 g (w x) * deriv w x ^ 2) =
        fun x ↦ (iteratedDeriv 2 g (w x) * deriv w x) * deriv w x := by ext x; ring
    rw [hmul]
    have hprod_c : Continuous fun x ↦ iteratedDeriv 2 g (w x) * deriv w x :=
      (hid2g_c.comp hw1.continuous).mul hdw_c
    have hle := periodicL2Norm_mul_le_left (by positivity : 0 ≤ 3 * C₀)
      hprod_c hdw_c fun x ↦ by
        rw [abs_mul]
        calc |iteratedDeriv 2 g (w x)| * |deriv w x| ≤ C₀ * 3 :=
            mul_le_mul (hdg2 (w x)) (hdw_bd x) (abs_nonneg _) hC₀
          _ = 3 * C₀ := by ring
    have hdw_n : periodicL2Norm (deriv w) ≤ Real.sqrt (symmH2Sq w z) := by
      simpa only [iteratedDeriv_one] using
        (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 1) (by norm_num)).1
    exact hle.trans (mul_le_mul_of_nonneg_left hdw_n (by positivity))
  have hterm2 : periodicL2Norm (fun x ↦ deriv g (w x) * iteratedDeriv 2 w x) ≤
      C₀ * Real.sqrt (symmH2Sq w z) :=
    (periodicL2Norm_mul_le_left hC₀ (hdg_c.comp hw1.continuous) hid2w_c fun x ↦ hdg1 (w x)).trans
      (mul_le_mul_of_nonneg_left
        (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 2) le_rfl).1 hC₀)
  have htri := periodicL2Norm_add_le hfn1 hfn2
  rw [heq]
  linarith

/-- Homogeneous unweighted `H²` energy inner-product estimate for `symmF` and `symmG`. -/
theorem symm_h2_energy_inner_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ {wSrc : ℝ → ℝ}, |wSrc t| ≤ t ^ (-α) →
      ∀ {w z : ℝ → ℝ},
        Function.Periodic w (2 * Real.pi) → Function.Periodic z (2 * Real.pi) →
        ContDiff ℝ 3 w → ContDiff ℝ 3 z →
        symmH2Sq w z ≤ 1 →
        (∑ k ∈ Finset.range 3,
            ∫ x in (0 : ℝ)..(2 * Real.pi),
              iteratedDeriv k w x * iteratedDeriv k (symmF wSrc α K t w z) x +
              iteratedDeriv k z x * iteratedDeriv k (symmG wSrc α K t w z) x) ≤
          C * symmH2Sq w z := by
  have hKlt : K < 1 := by linarith
  obtain ⟨_, C₀, hC₀_pos, hbd⟩ := symmCoeff_smooth_and_iteratedDeriv_bounds_le_six hK₁.le
  have hA2 : ContDiff ℝ 2 (symmTransA K) := contDiff_symmTransA hKlt
  have hB2 : ContDiff ℝ 2 (symmCoupB K) := contDiff_symmCoupB hKlt
  have hD2 : ContDiff ℝ 2 symmDampNonlin := contDiff_symmDampNonlin (n := (2 : ℕ∞))
  have hRW2 : ContDiff ℝ 2 (symmReactW K) := contDiff_symmReactW hKlt (n := (2 : ℕ∞))
  have hRZ2 : ContDiff ℝ 2 (symmReactZ K) := contDiff_symmReactZ hKlt (n := (2 : ℕ∞))
  have hA1 : ContDiff ℝ 1 (symmTransA K) := hA2.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 (symmCoupB K) := hB2.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 symmDampNonlin := hD2.of_le (by norm_num)
  have hRW1 : ContDiff ℝ 1 (symmReactW K) := hRW2.of_le (by norm_num)
  have hRZ1 : ContDiff ℝ 1 (symmReactZ K) := hRZ2.of_le (by norm_num)
  have hdA : ∀ y, |deriv (symmTransA K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).1
  have hdB : ∀ y, |deriv (symmCoupB K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.1
  have hdD : ∀ y, |deriv symmDampNonlin y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.1
  have hdRW : ∀ y, |deriv (symmReactW K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.1
  have hdRZ : ∀ y, |deriv (symmReactZ K) y| ≤ C₀ := fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.2
  have hd2A : ∀ y, |iteratedDeriv 2 (symmTransA K) y| ≤ C₀ := fun y ↦ (hbd 2 (by norm_num) y).1
  have hd2B : ∀ y, |iteratedDeriv 2 (symmCoupB K) y| ≤ C₀ := fun y ↦ (hbd 2 (by norm_num) y).2.1
  have hd2D : ∀ y, |iteratedDeriv 2 symmDampNonlin y| ≤ C₀ := fun y ↦ (hbd 2 (by norm_num) y).2.2.1
  have hd2RW : ∀ y, |iteratedDeriv 2 (symmReactW K) y| ≤ C₀ := fun y ↦
    (hbd 2 (by norm_num) y).2.2.2.1
  have hd2RZ : ∀ y, |iteratedDeriv 2 (symmReactZ K) y| ≤ C₀ := fun y ↦
    (hbd 2 (by norm_num) y).2.2.2.2
  refine ⟨111 * C₀, by positivity, fun {t} ht {wSrc} hwSrc {w z} hw_per hz_per hw hz hH2 ↦ ?_⟩
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
  have hdw_bd : ∀ x, |deriv w x| ≤ 3 := fun x ↦
    (abs_deriv_le_three_sqrt_symmH2Sq hw_per hw2 x).trans (by nlinarith [Real.sqrt_le_one.mpr hH2])
  have hdz_bd : ∀ x, |deriv z x| ≤ 3 := fun x ↦ by
    have hbd_z := abs_deriv_le_three_sqrt_symmH2Sq (w := z) (z := w) hz_per hz2 x
    rw [symmH2Sq_comm] at hbd_z
    exact hbd_z.trans (by nlinarith [Real.sqrt_le_one.mpr hH2])
  let a : ℝ → ℝ := fun x ↦ symmTransA K (w x)
  let b : ℝ → ℝ := fun x ↦ symmCoupB K (w x)
  have ha2 : ContDiff ℝ 2 a := hA2.comp hw2
  have hb2 : ContDiff ℝ 2 b := hB2.comp hw2
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb2.of_le (by norm_num)
  have hda : ∀ x, |deriv a x| ≤ 3 * C₀ := fun x ↦ by
    have hdx : deriv a x = deriv (symmTransA K) (w x) * deriv w x :=
      ((hA1.differentiable_one (w x)).hasDerivAt.comp x
        (hw1.differentiable_one x).hasDerivAt).deriv
    rw [hdx, abs_mul]
    exact (mul_le_mul (hdA (w x)) (hdw_bd x) (abs_nonneg _) hC₀_pos.le).trans_eq (mul_comm _ _)
  have hdb : ∀ x, |deriv b x| ≤ 3 * C₀ := fun x ↦ by
    have hdx : deriv b x = deriv (symmCoupB K) (w x) * deriv w x :=
      ((hB1.differentiable_one (w x)).hasDerivAt.comp x
        (hw1.differentiable_one x).hasDerivAt).deriv
    rw [hdx, abs_mul]
    exact (mul_le_mul (hdB (w x)) (hdw_bd x) (abs_nonneg _) hC₀_pos.le).trans_eq (mul_comm _ _)
  have hE_sq : Real.sqrt (symmH2Sq w z) * Real.sqrt (symmH2Sq w z) = symmH2Sq w z :=
    Real.mul_self_sqrt (symmH2Sq_nonneg w z)
  have hsum_le : ∀ {k : ℕ}, k ≤ 2 →
      periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z) ≤ symmH2Sq w z :=
    fun {k} hk ↦ by
      have hk_mem : k ∈ Finset.range 3 := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle := Finset.single_le_sum (fun j _ ↦
        add_nonneg (periodicL2Sq_nonneg (iteratedDeriv j w))
          (periodicL2Sq_nonneg (iteratedDeriv j z))) hk_mem
      rwa [← symmH2Sq_apply] at hle
  have hk0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv 0 w x * iteratedDeriv 0 (symmF wSrc α K t w z) x +
      iteratedDeriv 0 z x * iteratedDeriv 0 (symmG wSrc α K t w z) x) ≤
      (6 * C₀) * symmH2Sq w z := by
    have h0z : periodicL2Norm (fun _ : ℝ ↦ (0 : ℝ)) ≤ 0 := by
      rw [periodicL2Norm_apply, periodicL2Sq_apply]; simp
    have hF0 : (fun x ↦ (iteratedDeriv 0 (fun y ↦ a y * deriv w y) x -
        a x * iteratedDeriv 1 w x) +
        (iteratedDeriv 0 (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv 1 z x)) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_zero, iteratedDeriv_one]
    have hG0 : (fun x ↦ (iteratedDeriv 0 (fun y ↦ b y * deriv w y) x -
        b x * iteratedDeriv 1 w x) +
        (iteratedDeriv 0 (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv 1 z x)) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_zero, iteratedDeriv_one]
    have hstep := symm_deriv_inner_le hα₀ hα₁ hK₀ hK₁ ht hwSrc 0 hw_per hz_per hw1 hz1
      (by positivity : 0 ≤ 3 * C₀) hda hdb
      (by simpa only [iteratedDeriv_zero] using
        periodicL2Norm_comp_zero_le (z := z) hC₀_pos.le hD1 symmDampNonlin_zero hw1 hdD)
      (by simpa only [iteratedDeriv_zero] using
        periodicL2Norm_comp_zero_le (z := z) hC₀_pos.le hRW1 (symmReactW_zero K) hw1 hdRW)
      (by simpa only [iteratedDeriv_zero] using
        periodicL2Norm_comp_zero_le (z := z) hC₀_pos.le hRZ1 (symmReactZ_zero K) hw1 hdRZ)
      (BF := 0) (BG := 0) (by rw [hF0]; exact h0z) (by rw [hG0]; exact h0z)
    have hnw := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 0) (by norm_num)).1
    have hnz := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 0) (by norm_num)).2
    have hm1 := mul_le_mul_of_nonneg_right hnw
      (by positivity : 0 ≤ 2 * C₀ * Real.sqrt (symmH2Sq w z))
    have hm2 := mul_le_mul_of_nonneg_right hnz (by positivity : 0 ≤ C₀ * Real.sqrt (symmH2Sq w z))
    have hl0 := hsum_le (k := 0) (by norm_num)
    nlinarith [hC₀_pos, hE_sq]
  have hk1 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv 1 w x * iteratedDeriv 1 (symmF wSrc α K t w z) x +
      iteratedDeriv 1 z x * iteratedDeriv 1 (symmG wSrc α K t w z) x) ≤
      (18 * C₀) * symmH2Sq w z := by
    have hdw_c : Continuous (deriv w) := hw1.continuous_deriv le_rfl
    have hdz_c : Continuous (deriv z) := hz1.continuous_deriv le_rfl
    have ha1_c : Continuous (deriv a) := ha1.continuous_deriv le_rfl
    have hb1_c : Continuous (deriv b) := hb1.continuous_deriv le_rfl
    have heq1 : ∀ {h u : ℝ → ℝ}, ContDiff ℝ 1 h → ContDiff ℝ 2 u → ∀ x,
        iteratedDeriv 1 (fun y ↦ h y * deriv u y) x - h x * iteratedDeriv 2 u x =
          deriv h x * deriv u x := fun {h u} hh hu x ↦ by
      rw [iteratedDeriv_mul_deriv_eq (k := 1) hh hu x]
      simp only [Finset.sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, iteratedDeriv_one]
      ring
    have hnw1 : periodicL2Norm (deriv w) ≤ Real.sqrt (symmH2Sq w z) := by
      simpa only [iteratedDeriv_one] using
        (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 1) (by norm_num)).1
    have hnz1 : periodicL2Norm (deriv z) ≤ Real.sqrt (symmH2Sq w z) := by
      simpa only [iteratedDeriv_one] using
        (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) (k := 1) (by norm_num)).2
    have h_aw : Continuous fun x ↦ deriv a x * deriv w x := ha1_c.mul hdw_c
    have h_bz : Continuous fun x ↦ deriv b x * deriv z x := hb1_c.mul hdz_c
    have h_bw : Continuous fun x ↦ deriv b x * deriv w x := hb1_c.mul hdw_c
    have h_az : Continuous fun x ↦ deriv a x * deriv z x := ha1_c.mul hdz_c
    have hBF1 : periodicL2Norm (fun x ↦
        (iteratedDeriv 1 (fun y ↦ a y * deriv w y) x - a x * iteratedDeriv 2 w x) +
        (iteratedDeriv 1 (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv 2 z x)) ≤
        6 * C₀ * Real.sqrt (symmH2Sq w z) := by
      have hfn : (fun x ↦
          (iteratedDeriv 1 (fun y ↦ a y * deriv w y) x - a x * iteratedDeriv 2 w x) +
          (iteratedDeriv 1 (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv 2 z x)) =
          fun x ↦ deriv a x * deriv w x + deriv b x * deriv z x :=
        funext fun x ↦ by rw [heq1 ha1 hw2 x, heq1 hb1 hz2 x]
      rw [hfn]
      have h1 := (periodicL2Norm_mul_le_left (by positivity : 0 ≤ 3 * C₀) ha1_c hdw_c hda).trans
        (mul_le_mul_of_nonneg_left hnw1 (by positivity))
      have h2 := (periodicL2Norm_mul_le_left (by positivity : 0 ≤ 3 * C₀) hb1_c hdz_c hdb).trans
        (mul_le_mul_of_nonneg_left hnz1 (by positivity))
      exact (periodicL2Norm_add_le h_aw h_bz).trans (by linarith)
    have hBG1 : periodicL2Norm (fun x ↦
        (iteratedDeriv 1 (fun y ↦ b y * deriv w y) x - b x * iteratedDeriv 2 w x) +
        (iteratedDeriv 1 (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv 2 z x)) ≤
        6 * C₀ * Real.sqrt (symmH2Sq w z) := by
      have hfn : (fun x ↦
          (iteratedDeriv 1 (fun y ↦ b y * deriv w y) x - b x * iteratedDeriv 2 w x) +
          (iteratedDeriv 1 (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv 2 z x)) =
          fun x ↦ deriv b x * deriv w x + deriv a x * deriv z x :=
        funext fun x ↦ by rw [heq1 hb1 hw2 x, heq1 ha1 hz2 x]
      rw [hfn]
      have h1 := (periodicL2Norm_mul_le_left (by positivity : 0 ≤ 3 * C₀) hb1_c hdw_c hdb).trans
        (mul_le_mul_of_nonneg_left hnw1 (by positivity))
      have h2 := (periodicL2Norm_mul_le_left (by positivity : 0 ≤ 3 * C₀) ha1_c hdz_c hda).trans
        (mul_le_mul_of_nonneg_left hnz1 (by positivity))
      exact (periodicL2Norm_add_le h_bw h_az).trans (by linarith)
    have hstep := symm_deriv_inner_le hα₀ hα₁ hK₀ hK₁ ht hwSrc 1 hw_per hz_per hw2 hz2
      (by positivity : 0 ≤ 3 * C₀) hda hdb
      (periodicL2Norm_comp_one_le (z := z) hC₀_pos.le hD1 hw1 hdD)
      (periodicL2Norm_comp_one_le (z := z) hC₀_pos.le hRW1 hw1 hdRW)
      (periodicL2Norm_comp_one_le (z := z) hC₀_pos.le hRZ1 hw1 hdRZ) hBF1 hBG1
    have hnw := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 1) (by norm_num)).1
    have hnz := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 1) (by norm_num)).2
    have hm1 := mul_le_mul_of_nonneg_right hnw
      (by positivity : 0 ≤ 8 * C₀ * Real.sqrt (symmH2Sq w z))
    have hm2 := mul_le_mul_of_nonneg_right hnz
      (by positivity : 0 ≤ 7 * C₀ * Real.sqrt (symmH2Sq w z))
    have hl1 := hsum_le (k := 1) (by norm_num)
    nlinarith [hC₀_pos, hE_sq]
  have hk2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv 2 w x * iteratedDeriv 2 (symmF wSrc α K t w z) x +
      iteratedDeriv 2 z x * iteratedDeriv 2 (symmG wSrc α K t w z) x) ≤
      (87 * C₀) * symmH2Sq w z := by
    have hdw_c : Continuous (deriv w) := hw1.continuous_deriv le_rfl
    have hdz_c : Continuous (deriv z) := hz1.continuous_deriv le_rfl
    have hu2_c : Continuous (iteratedDeriv 2 w) := hw2.continuous_iteratedDeriv' 2
    have hv2_c : Continuous (iteratedDeriv 2 z) := hz2.continuous_iteratedDeriv' 2
    have ha1_c : Continuous (deriv a) := ha1.continuous_deriv le_rfl
    have hb1_c : Continuous (deriv b) := hb1.continuous_deriv le_rfl
    have ha2_c : Continuous (iteratedDeriv 2 a) := ha2.continuous_iteratedDeriv' 2
    have hb2_c : Continuous (iteratedDeriv 2 b) := hb2.continuous_iteratedDeriv' 2
    have ha2_n : periodicL2Norm (iteratedDeriv 2 a) ≤ 4 * C₀ * Real.sqrt (symmH2Sq w z) :=
      periodicL2Norm_comp_two_le hC₀_pos.le hA2 hw_per hw hH2 hdA hd2A
    have hb2_n : periodicL2Norm (iteratedDeriv 2 b) ≤ 4 * C₀ * Real.sqrt (symmH2Sq w z) :=
      periodicL2Norm_comp_two_le hC₀_pos.le hB2 hw_per hw hH2 hdB hd2B
    have hnw2 := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 2) le_rfl).1
    have hnz2 := (periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z)
      (k := 2) le_rfl).2
    have heq2 : ∀ {h u : ℝ → ℝ}, ContDiff ℝ 2 h → ContDiff ℝ 3 u → ∀ x,
        iteratedDeriv 2 (fun y ↦ h y * deriv u y) x - h x * iteratedDeriv 3 u x =
          2 * deriv h x * iteratedDeriv 2 u x + iteratedDeriv 2 h x * deriv u x :=
      fun {h u} hh hu x ↦ by
        rw [iteratedDeriv_mul_deriv_eq (k := 2) hh hu x,
          Finset.sum_range_succ, Finset.sum_range_one]
        norm_num [iteratedDeriv_one]
    have hpart : ∀ {h u : ℝ → ℝ}, Continuous (deriv h) → Continuous (iteratedDeriv 2 h) →
        Continuous (deriv u) → Continuous (iteratedDeriv 2 u) →
        (∀ x, |deriv h x| ≤ 3 * C₀) →
        periodicL2Norm (iteratedDeriv 2 h) ≤ 4 * C₀ * Real.sqrt (symmH2Sq w z) →
        (∀ x, |deriv u x| ≤ 3) →
        periodicL2Norm (iteratedDeriv 2 u) ≤ Real.sqrt (symmH2Sq w z) →
        periodicL2Norm (fun x ↦ 2 * deriv h x * iteratedDeriv 2 u x +
          iteratedDeriv 2 h x * deriv u x) ≤ 18 * C₀ * Real.sqrt (symmH2Sq w z) :=
      fun {h u} h1c h2c u1c u2c h1b h2n u1b u2n ↦ by
        have h2dh_c : Continuous fun x ↦ 2 * deriv h x := continuous_const.mul h1c
        have hc_1 : Continuous fun x ↦ 2 * deriv h x * iteratedDeriv 2 u x := h2dh_c.mul u2c
        have hc_2 : Continuous fun x ↦ iteratedDeriv 2 h x * deriv u x := h2c.mul u1c
        have ht1 : periodicL2Norm (fun x ↦ 2 * deriv h x * iteratedDeriv 2 u x) ≤
            6 * C₀ * Real.sqrt (symmH2Sq w z) := by
          rw [show (fun x ↦ 2 * deriv h x * iteratedDeriv 2 u x) =
            fun x ↦ (2 * deriv h x) * iteratedDeriv 2 u x by ext x; ring]
          have hle := periodicL2Norm_mul_le_left (by positivity : 0 ≤ 6 * C₀)
            h2dh_c u2c fun x ↦ by
              rw [abs_mul, abs_of_pos two_pos]; linarith [h1b x]
          exact hle.trans (mul_le_mul_of_nonneg_left u2n (by positivity))
        have ht2 : periodicL2Norm (fun x ↦ iteratedDeriv 2 h x * deriv u x) ≤
            12 * C₀ * Real.sqrt (symmH2Sq w z) := by
          rw [show (fun x ↦ iteratedDeriv 2 h x * deriv u x) =
            fun x ↦ deriv u x * iteratedDeriv 2 h x by ext x; ring]
          have hle := periodicL2Norm_mul_le_left (by norm_num : (0 : ℝ) ≤ 3) u1c h2c u1b
          exact hle.trans (by linarith)
        exact (periodicL2Norm_add_le hc_1 hc_2).trans (by linarith)
    have hc_aw : Continuous fun x ↦ 2 * deriv a x * iteratedDeriv 2 w x +
        iteratedDeriv 2 a x * deriv w x :=
      ((continuous_const.mul ha1_c).mul hu2_c).add (ha2_c.mul hdw_c)
    have hc_bz : Continuous fun x ↦ 2 * deriv b x * iteratedDeriv 2 z x +
        iteratedDeriv 2 b x * deriv z x :=
      ((continuous_const.mul hb1_c).mul hv2_c).add (hb2_c.mul hdz_c)
    have hc_bw : Continuous fun x ↦ 2 * deriv b x * iteratedDeriv 2 w x +
        iteratedDeriv 2 b x * deriv w x :=
      ((continuous_const.mul hb1_c).mul hu2_c).add (hb2_c.mul hdw_c)
    have hc_az : Continuous fun x ↦ 2 * deriv a x * iteratedDeriv 2 z x +
        iteratedDeriv 2 a x * deriv z x :=
      ((continuous_const.mul ha1_c).mul hv2_c).add (ha2_c.mul hdz_c)
    have hBF2 : periodicL2Norm (fun x ↦
        (iteratedDeriv 2 (fun y ↦ a y * deriv w y) x - a x * iteratedDeriv 3 w x) +
        (iteratedDeriv 2 (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv 3 z x)) ≤
        36 * C₀ * Real.sqrt (symmH2Sq w z) := by
      have hfn : (fun x ↦
          (iteratedDeriv 2 (fun y ↦ a y * deriv w y) x - a x * iteratedDeriv 3 w x) +
          (iteratedDeriv 2 (fun y ↦ b y * deriv z y) x - b x * iteratedDeriv 3 z x)) =
          fun x ↦ (2 * deriv a x * iteratedDeriv 2 w x + iteratedDeriv 2 a x * deriv w x) +
            (2 * deriv b x * iteratedDeriv 2 z x + iteratedDeriv 2 b x * deriv z x) :=
        funext fun x ↦ by rw [heq2 ha2 hw x, heq2 hb2 hz x]
      rw [hfn]
      have hpa := hpart ha1_c ha2_c hdw_c hu2_c hda ha2_n hdw_bd hnw2
      have hpb := hpart hb1_c hb2_c hdz_c hv2_c hdb hb2_n hdz_bd hnz2
      exact (periodicL2Norm_add_le hc_aw hc_bz).trans (by linarith)
    have hBG2 : periodicL2Norm (fun x ↦
        (iteratedDeriv 2 (fun y ↦ b y * deriv w y) x - b x * iteratedDeriv 3 w x) +
        (iteratedDeriv 2 (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv 3 z x)) ≤
        36 * C₀ * Real.sqrt (symmH2Sq w z) := by
      have hfn : (fun x ↦
          (iteratedDeriv 2 (fun y ↦ b y * deriv w y) x - b x * iteratedDeriv 3 w x) +
          (iteratedDeriv 2 (fun y ↦ a y * deriv z y) x - a x * iteratedDeriv 3 z x)) =
          fun x ↦ (2 * deriv b x * iteratedDeriv 2 w x + iteratedDeriv 2 b x * deriv w x) +
            (2 * deriv a x * iteratedDeriv 2 z x + iteratedDeriv 2 a x * deriv z x) :=
        funext fun x ↦ by rw [heq2 hb2 hw x, heq2 ha2 hz x]
      rw [hfn]
      have hpb := hpart hb1_c hb2_c hdw_c hu2_c hdb hb2_n hdw_bd hnw2
      have hpa := hpart ha1_c ha2_c hdz_c hv2_c hda ha2_n hdz_bd hnz2
      exact (periodicL2Norm_add_le hc_bw hc_az).trans (by linarith)
    have hstep := symm_deriv_inner_le hα₀ hα₁ hK₀ hK₁ ht hwSrc 2 hw_per hz_per hw hz
      (by positivity : 0 ≤ 3 * C₀) hda hdb
      (periodicL2Norm_comp_two_le hC₀_pos.le hD2 hw_per hw hH2 hdD hd2D)
      (periodicL2Norm_comp_two_le hC₀_pos.le hRW2 hw_per hw hH2 hdRW hd2RW)
      (periodicL2Norm_comp_two_le hC₀_pos.le hRZ2 hw_per hw hH2 hdRZ hd2RZ) hBF2 hBG2
    have hm1 := mul_le_mul_of_nonneg_right hnw2
      (by positivity : 0 ≤ 44 * C₀ * Real.sqrt (symmH2Sq w z))
    have hm2 := mul_le_mul_of_nonneg_right hnz2
      (by positivity : 0 ≤ 40 * C₀ * Real.sqrt (symmH2Sq w z))
    have hl2 := hsum_le (k := 2) le_rfl
    nlinarith [hC₀_pos, hE_sq]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  linarith

/-! ### 4. Third-Order Chain Rule and `L²` Bounds on `k ≤ 3` Derivatives of `symmF`, `symmG` -/

/-- Explicit `iteratedDeriv 3 (g ∘ w) x` chain rule. -/
theorem iteratedDeriv_comp_three {g w : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hw : ContDiff ℝ 3 w)
    (x : ℝ) :
    iteratedDeriv 3 (g ∘ w) x =
      iteratedDeriv 3 g (w x) * deriv w x ^ 3 +
        3 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x +
        deriv g (w x) * iteratedDeriv 3 w x := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hid2g : ContDiff ℝ 1 (iteratedDeriv 2 g) := by
    simpa only [Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 2) (le_refl 3) hg
  have hid2w : ContDiff ℝ 1 (iteratedDeriv 2 w) := by
    simpa only [Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 2) (le_refl 3) hw
  have hdg : ContDiff ℝ 1 (deriv g) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 1) (by norm_num : 1 + 1 ≤ 3) hg
  have hdw : ContDiff ℝ 1 (deriv w) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 1) (by norm_num : 1 + 1 ≤ 3) hw
  have h2 : iteratedDeriv 2 (g ∘ w) = fun y ↦
      iteratedDeriv 2 g (w y) * deriv w y ^ 2 + deriv g (w y) * iteratedDeriv 2 w y :=
    funext fun y ↦ iteratedDeriv_comp_two hg2 hw2 y
  rw [iteratedDeriv_succ, h2]
  have ht1 : HasDerivAt (fun y ↦ iteratedDeriv 2 g (w y) * deriv w y ^ 2)
      ((deriv (iteratedDeriv 2 g) (w x) * deriv w x) * deriv w x ^ 2 +
        iteratedDeriv 2 g (w x) * (2 * deriv w x * deriv (deriv w) x)) x :=
    ((hid2g.differentiable_one (w x)).hasDerivAt.comp x (hw1.differentiable_one x).hasDerivAt).mul
      (((hdw.differentiable_one x).hasDerivAt.pow 2).congr_deriv (by ring))
  have ht2 : HasDerivAt (fun y ↦ deriv g (w y) * iteratedDeriv 2 w y)
      ((deriv (deriv g) (w x) * deriv w x) * iteratedDeriv 2 w x +
        deriv g (w x) * deriv (iteratedDeriv 2 w) x) x :=
    ((hdg.differentiable_one (w x)).hasDerivAt.comp x (hw1.differentiable_one x).hasDerivAt).mul
      (hid2w.differentiable_one x).hasDerivAt
  have hsum : HasDerivAt (fun y ↦
      iteratedDeriv 2 g (w y) * deriv w y ^ 2 + deriv g (w y) * iteratedDeriv 2 w y) _ x :=
    ht1.add ht2
  rw [hsum.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ,
    show deriv (deriv g) = iteratedDeriv 2 g from by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv w) = iteratedDeriv 2 w from by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private lemma abs_iteratedDeriv_comp_le_three {g w : ℝ → ℝ} {C₀ R : ℝ}
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hg : ContDiff ℝ 3 g) (hw : ContDiff ℝ 4 w)
    (hgb : ∀ r ≤ 3, ∀ y, |iteratedDeriv r g y| ≤ C₀)
    (hwb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x, |iteratedDeriv j w x| ≤ 3 * R)
    {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k (g ∘ w) x| ≤ 57 * C₀ * R ^ 3 := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hw3 : ContDiff ℝ 3 w := hw.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd1 : |deriv w x| ≤ 3 * R := by
    simpa only [iteratedDeriv_one] using hwb 1 le_rfl (by norm_num) x
  have hd2 : |iteratedDeriv 2 w x| ≤ 3 * R := hwb 2 (by norm_num) (by norm_num) x
  have hd3 : |iteratedDeriv 3 w x| ≤ 3 * R := hwb 3 (by norm_num) le_rfl x
  have hg0 : |g (w x)| ≤ C₀ := by simpa only [iteratedDeriv_zero] using hgb 0 (by norm_num) (w x)
  have hg1b : |deriv g (w x)| ≤ C₀ := by
    simpa only [iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
  have hg2b : |iteratedDeriv 2 g (w x)| ≤ C₀ := hgb 2 (by norm_num) (w x)
  have hg3b : |iteratedDeriv 3 g (w x)| ≤ C₀ := hgb 3 le_rfl (w x)
  have hR12 : R ≤ R ^ 2 := by nlinarith
  have hR23 : R ^ 2 ≤ R ^ 3 := by nlinarith
  have hR13 : R ≤ R ^ 3 := hR12.trans hR23
  have hR03 : 1 ≤ R ^ 3 := le_trans hR hR13
  rcases Nat.le_succ_iff.mp hk with hk2 | rfl
  · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp only [iteratedDeriv_zero, Function.comp_apply]
        exact hg0.trans (by nlinarith)
      · rw [iteratedDeriv_comp_one hg1 hw1 x, abs_mul]
        calc |deriv g (w x)| * |deriv w x| ≤ C₀ * (3 * R) :=
            mul_le_mul hg1b hd1 (abs_nonneg _) hC₀
          _ ≤ 57 * C₀ * R ^ 3 := by nlinarith
    · rw [iteratedDeriv_comp_two hg2 hw2 x]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow]
      have t1 : |iteratedDeriv 2 g (w x)| * |deriv w x| ^ 2 ≤ 9 * C₀ * R ^ 2 :=
        (mul_le_mul hg2b (pow_le_pow_left₀ (abs_nonneg _) hd1 2) (by positivity) hC₀).trans_eq
          (by ring)
      have t2 : |deriv g (w x)| * |iteratedDeriv 2 w x| ≤ 3 * C₀ * R :=
        (mul_le_mul hg1b hd2 (abs_nonneg _) hC₀).trans_eq (by ring)
      nlinarith
  · rw [iteratedDeriv_comp_three hg hw3 x]
    have htri1 := abs_add_le
      (iteratedDeriv 3 g (w x) * deriv w x ^ 3 +
        3 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x)
      (deriv g (w x) * iteratedDeriv 3 w x)
    have htri2 := abs_add_le
      (iteratedDeriv 3 g (w x) * deriv w x ^ 3)
      (3 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x)
    rw [abs_mul] at htri1
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri2
    have t1 : |iteratedDeriv 3 g (w x)| * |deriv w x| ^ 3 ≤ 27 * C₀ * R ^ 3 :=
      (mul_le_mul hg3b (pow_le_pow_left₀ (abs_nonneg _) hd1 3) (by positivity) hC₀).trans_eq
        (by ring)
    have t2 : 3 * |iteratedDeriv 2 g (w x)| * |deriv w x| * |iteratedDeriv 2 w x| ≤
        27 * C₀ * R ^ 2 := by
      have h12 := mul_le_mul hg2b hd1 (abs_nonneg _) hC₀
      have h123 := mul_le_mul (mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 3)) hd2
        (abs_nonneg _) (by positivity)
      linarith
    have t3 : |deriv g (w x)| * |iteratedDeriv 3 w x| ≤ 3 * C₀ * R :=
      (mul_le_mul hg1b hd3 (abs_nonneg _) hC₀).trans_eq (by ring)
    nlinarith

private lemma abs_iteratedDeriv_mul_deriv_le_three {h u w : ℝ → ℝ} {C₀ R : ℝ}
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hh : ContDiff ℝ 3 h) (hw : ContDiff ℝ 4 w) (hu : ContDiff ℝ 4 u)
    (hhb : ∀ r ≤ 3, ∀ y, |iteratedDeriv r h y| ≤ C₀)
    (hwb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x, |iteratedDeriv j w x| ≤ 3 * R)
    (hub : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ 3 * R)
    {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k (fun y ↦ h (w y) * deriv u y) x| ≤ 1542 * C₀ * R ^ 4 := by
  have hwk : ContDiff ℝ k w := hw.of_le (by exact_mod_cast (by omega : k ≤ 4))
  have huk1 : ContDiff ℝ (k + 1 : ℕ) u := hu.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))
  have hhk : ContDiff ℝ k h := hh.of_le (by exact_mod_cast (by omega : k ≤ 3))
  have hrew : (fun y ↦ h (w y) * deriv u y) = fun y ↦ (h ∘ w) y * deriv u y := rfl
  rw [hrew, iteratedDeriv_mul_deriv_eq (hhk.comp hwk) huk1 x]
  simp only [Function.comp_apply]
  refine (abs_add_le _ _).trans ?_
  have htop : |h (w x) * iteratedDeriv (k + 1) u x| ≤ 3 * C₀ * R ^ 4 := by
    rw [abs_mul]
    have h0 : |h (w x)| ≤ C₀ := by simpa only [iteratedDeriv_zero] using hhb 0 (by norm_num) (w x)
    have hu1 : |iteratedDeriv (k + 1) u x| ≤ 3 * R := hub (k + 1) (by omega) (by omega) x
    have hR1 : R ≤ R ^ 4 := by
      have hR2 : R ≤ R ^ 2 := by nlinarith
      have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
      have hR4 : R ^ 3 ≤ R ^ 4 := by nlinarith
      linarith
    exact (mul_le_mul h0 hu1 (abs_nonneg _) hC₀).trans (by nlinarith)
  have hsum : |∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) *
      iteratedDeriv (i + 1) (h ∘ w) x * iteratedDeriv (k - i) u x| ≤ 1539 * C₀ * R ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range k, |(k.choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) (h ∘ w) x * iteratedDeriv (k - i) u x| ≤ 513 * C₀ * R ^ 4 :=
      fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        have hch : (k.choose (i + 1) : ℝ) ≤ 3 := by
          have : k.choose (i + 1) ≤ 3 := by
            rcases Nat.le_succ_iff.mp hk with hk2 | rfl
            · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
              · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
                · omega
                · interval_cases i; decide
              · interval_cases i <;> decide
            · interval_cases i <;> decide
          exact_mod_cast this
        have hcomp := abs_iteratedDeriv_comp_le_three hC₀ hR hh hw hhb hwb (by omega : i + 1 ≤ 3) x
        have hu_bd := hub (k - i) (by omega) (by omega) x
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hprod := mul_le_mul (mul_le_mul hch hcomp (abs_nonneg _) (by norm_num)) hu_bd
          (abs_nonneg _) (by positivity)
        linarith [show (3 : ℝ) * (57 * C₀ * R ^ 3) * (3 * R) = 513 * C₀ * R ^ 4 by ring]
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    nlinarith [show (0 : ℝ) ≤ 513 * C₀ * R ^ 4 by positivity]
  linarith

/-- `L²` bounds on spatial derivatives `k ≤ 3` of `symmF` and `symmG` in terms of `H⁵`. -/
theorem symm_rhs_deriv_l2_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ {wSrc : ℝ → ℝ}, |wSrc t| ≤ t ^ (-α) →
      ∀ {w z : ℝ → ℝ},
        Function.Periodic w (2 * Real.pi) → Function.Periodic z (2 * Real.pi) →
        ContDiff ℝ 5 w → ContDiff ℝ 5 z → ∀ k ≤ 3,
        periodicL2Sq (iteratedDeriv k (symmF wSrc α K t w z)) +
            periodicL2Sq (iteratedDeriv k (symmG wSrc α K t w z)) ≤
          C * (1 + periodicHmSq 5 w + periodicHmSq 5 z) ^ 4 := by
  have hKlt : K < 1 := by linarith
  obtain ⟨_, C₀, hC₀_pos, hbd⟩ := symmCoeff_smooth_and_iteratedDeriv_bounds_le_six hK₁.le
  have hA3 : ContDiff ℝ 3 (symmTransA K) := contDiff_symmTransA hKlt
  have hB3 : ContDiff ℝ 3 (symmCoupB K) := contDiff_symmCoupB hKlt
  have hD3 : ContDiff ℝ 3 symmDampNonlin := contDiff_symmDampNonlin (n := (3 : ℕ∞))
  have hRW3 : ContDiff ℝ 3 (symmReactW K) := contDiff_symmReactW hKlt (n := (3 : ℕ∞))
  have hRZ3 : ContDiff ℝ 3 (symmReactZ K) := contDiff_symmReactZ hKlt (n := (3 : ℕ∞))
  let CF : ℝ := 5 + 3198 * C₀
  let CG : ℝ := 3141 * C₀
  refine ⟨9 * CF ^ 2 + 9 * CG ^ 2, by positivity, fun {t} ht {wSrc} hwSrc {w z}
      hw_per hz_per hw hz k hk ↦ ?_⟩
  let E : ℝ := 1 + periodicHmSq 5 w + periodicHmSq 5 z
  let R : ℝ := Real.sqrt E
  have hE1 : 1 ≤ E := by linarith [zero_le_periodicHmSq 5 w, zero_le_periodicHmSq 5 z]
  have hR1 : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hE1
  have hR2 : R ^ 2 = E := Real.sq_sqrt (by linarith)
  have hR4 : (R ^ 4) ^ 2 = E ^ 4 := by
    rw [show (R ^ 4) ^ 2 = (R ^ 2) ^ 4 by ring, hR2]
  have hR2' : R ≤ R ^ 2 := by nlinarith
  have hR3' : R ^ 2 ≤ R ^ 3 := by nlinarith
  have hR4' : R ^ 3 ≤ R ^ 4 := by nlinarith
  have hw4 : ContDiff ℝ 4 w := hw.of_le (by norm_num)
  have hz4 : ContDiff ℝ 4 z := hz.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hwu : ∀ j ≤ 5, periodicL2Norm (iteratedDeriv j w) ≤ R := fun j hj ↦ by
    rw [periodicL2Norm_apply, periodicL2Sq_apply]
    exact Real.sqrt_le_sqrt ((integral_sq_iteratedDeriv_le_periodicHmSq hj hw_per hw).trans
      (by linarith [zero_le_periodicHmSq 5 z]))
  have hzu : ∀ j ≤ 5, periodicL2Norm (iteratedDeriv j z) ≤ R := fun j hj ↦ by
    rw [periodicL2Norm_apply, periodicL2Sq_apply]
    exact Real.sqrt_le_sqrt ((integral_sq_iteratedDeriv_le_periodicHmSq hj hz_per hz).trans
      (by linarith [zero_le_periodicHmSq 5 w]))
  have hwb : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j w x| ≤ 3 * R := fun j hj1 hj4 x ↦ by
    have hreg : ContDiff ℝ (j + 1 : ℕ) w := hw.of_le (by exact_mod_cast (by omega : j + 1 ≤ 5))
    exact (abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 hj1 hw_per hreg x).trans
      (mul_le_mul two_pi_sqrt_le_three (hwu (j + 1) (by omega))
        (periodicL2Norm_nonneg _) (by norm_num))
  have hzb : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j z x| ≤ 3 * R := fun j hj1 hj4 x ↦ by
    have hreg : ContDiff ℝ (j + 1 : ℕ) z := hz.of_le (by exact_mod_cast (by omega : j + 1 ≤ 5))
    exact (abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 hj1 hz_per hreg x).trans
      (mul_le_mul two_pi_sqrt_le_three (hzu (j + 1) (by omega))
        (periodicL2Norm_nonneg _) (by norm_num))
  have hw0 : ∀ x, |w x| ≤ 5 * R := fun x ↦ by
    have h1 := abs_le_three_mul_sqrt_l2_add_deriv hw_per hw1 x
    have hsq : periodicL2Sq w + periodicL2Sq (deriv w) ≤ 2 * E := by
      have h0 := (integral_sq_iteratedDeriv_le_periodicHmSq (by norm_num : 0 ≤ 5) hw_per hw).trans
        (by linarith [zero_le_periodicHmSq 5 z] : periodicHmSq 5 w ≤ E)
      have h1' := (integral_sq_iteratedDeriv_le_periodicHmSq (by norm_num : 1 ≤ 5) hw_per hw).trans
        (by linarith [zero_le_periodicHmSq 5 z] : periodicHmSq 5 w ≤ E)
      simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1'
      rw [periodicL2Sq_apply, periodicL2Sq_apply]; linarith
    have hrt : 3 * Real.sqrt (periodicL2Sq w + periodicL2Sq (deriv w)) ≤ 5 * R := by
      rw [show (5 : ℝ) * R = Real.sqrt (25 * E) by
          rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)],
        show (3 : ℝ) * Real.sqrt (periodicL2Sq w + periodicL2Sq (deriv w)) =
          Real.sqrt (9 * (periodicL2Sq w + periodicL2Sq (deriv w))) by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h1.trans hrt
  have hwk : ∀ x, |iteratedDeriv k w x| ≤ 5 * R ^ 4 := fun x ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa only [iteratedDeriv_zero] using (hw0 x).trans (by nlinarith)
    · exact (hwb k hkpos (by omega) x).trans (by nlinarith)
  have hd_c := abs_damp_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht
  have hrW_c := abs_reactW_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have hrZ_c := abs_reactZ_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht hwSrc
  have ht_le := rpow_neg_le_one hα₀ ht
  have ht_nn := rpow_neg_nonneg (α := α) ht
  have hwb3 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x, |iteratedDeriv j w x| ≤ 3 * R :=
    fun j hj1 hj3 x ↦ hwb j hj1 (by omega) x
  have hF_pt : ∀ x, |iteratedDeriv k (symmF wSrc α K t w z) x| ≤ CF * R ^ 4 := fun x ↦ by
    rw [iteratedDeriv_symmF_eq (n := 4) (by omega : k ≤ 4) wSrc α hKlt t hw hz x]
    have h1 : |-(α * (1 - 3 * K) / t) *
        (iteratedDeriv k w x + iteratedDeriv k (symmDampNonlin ∘ w) x)| ≤
        (5 + 57 * C₀) * R ^ 4 := by
      rw [abs_mul, abs_neg]
      have hD := abs_iteratedDeriv_comp_le_three hC₀_pos.le hR1 hD3 hw4
        (fun r hr y ↦ (hbd r (by omega) y).2.2.1) hwb3 hk x
      exact (mul_le_mul hd_c ((abs_add_le _ _).trans (add_le_add (hwk x) hD))
        (abs_nonneg _) zero_le_one).trans (by nlinarith)
    have h2 : |t ^ (-α) * (iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv w y) x +
        iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv z y) x)| ≤ (3084 * C₀) * R ^ 4 := by
      rw [abs_mul, abs_of_nonneg ht_nn]
      have hAW := abs_iteratedDeriv_mul_deriv_le_three hC₀_pos.le hR1 hA3 hw4 hw4
        (fun r hr y ↦ (hbd r (by omega) y).1) hwb3 hwb hk x
      have hBZ := abs_iteratedDeriv_mul_deriv_le_three hC₀_pos.le hR1 hB3 hw4 hz4
        (fun r hr y ↦ (hbd r (by omega) y).2.1) hwb3 hzb hk x
      exact (mul_le_mul ht_le ((abs_add_le _ _).trans (add_le_add hAW hBZ))
        (abs_nonneg _) zero_le_one).trans (by linarith)
    have h3 : |α * (1 - K) * (1 - 3 * K) * wSrc t * iteratedDeriv k (symmReactW K ∘ w) x| ≤
        (57 * C₀) * R ^ 4 := by
      rw [abs_mul]
      have hRW := abs_iteratedDeriv_comp_le_three hC₀_pos.le hR1 hRW3 hw4
        (fun r hr y ↦ (hbd r (by omega) y).2.2.2.1) hwb3 hk x
      exact (mul_le_mul hrW_c hRW (abs_nonneg _) zero_le_one).trans (by nlinarith)
    refine (abs_add_le _ _).trans ?_
    have hsub := abs_sub_le
      (-(α * (1 - 3 * K) / t) *
        (iteratedDeriv k w x + iteratedDeriv k (symmDampNonlin ∘ w) x)) 0
      (t ^ (-α) * (iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv w y) x +
        iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv z y) x))
    simp only [sub_zero, zero_sub, abs_neg] at hsub
    dsimp only [CF]; linarith
  have hG_pt : ∀ x, |iteratedDeriv k (symmG wSrc α K t w z) x| ≤ CG * R ^ 4 := fun x ↦ by
    rw [iteratedDeriv_symmG_eq (n := 4) (by omega : k ≤ 4) wSrc α hKlt t hw hz x]
    have h1 : |-(t ^ (-α)) * (iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv w y) x +
        iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv z y) x)| ≤ (3084 * C₀) * R ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht_nn]
      have hBW := abs_iteratedDeriv_mul_deriv_le_three hC₀_pos.le hR1 hB3 hw4 hw4
        (fun r hr y ↦ (hbd r (by omega) y).2.1) hwb3 hwb hk x
      have hAZ := abs_iteratedDeriv_mul_deriv_le_three hC₀_pos.le hR1 hA3 hw4 hz4
        (fun r hr y ↦ (hbd r (by omega) y).1) hwb3 hzb hk x
      exact (mul_le_mul ht_le ((abs_add_le _ _).trans (add_le_add hBW hAZ))
        (abs_nonneg _) zero_le_one).trans (by linarith)
    have h2 : |α * Real.sqrt K * (1 - 3 * K) * wSrc t * iteratedDeriv k (symmReactZ K ∘ w) x| ≤
        (57 * C₀) * R ^ 4 := by
      rw [abs_mul]
      have hRZ := abs_iteratedDeriv_comp_le_three hC₀_pos.le hR1 hRZ3 hw4
        (fun r hr y ↦ (hbd r (by omega) y).2.2.2.2) hwb3 hk x
      exact (mul_le_mul hrZ_c hRZ (abs_nonneg _) zero_le_one).trans (by nlinarith)
    refine (abs_add_le _ _).trans ?_
    dsimp only [CG]; linarith only [h1, h2]
  have hF_c : Continuous (iteratedDeriv k (symmF wSrc α K t w z)) :=
    ((contDiff_four_symmF wSrc α hKlt t hw hz).of_le
      (by exact_mod_cast (by omega : k ≤ 4))).continuous_iteratedDeriv' k
  have hG_c : Continuous (iteratedDeriv k (symmG wSrc α K t w z)) :=
    ((contDiff_four_symmG wSrc α hKlt t hw hz).of_le
      (by exact_mod_cast (by omega : k ≤ 4))).continuous_iteratedDeriv' k
  have hF_n := periodicL2Norm_const_le (by positivity : 0 ≤ CF * R ^ 4) hF_c hF_pt
  have hG_n := periodicL2Norm_const_le (by positivity : 0 ≤ CG * R ^ 4) hG_c hG_pt
  have hF_sq : periodicL2Sq (iteratedDeriv k (symmF wSrc α K t w z)) ≤ (9 * CF ^ 2) * E ^ 4 := by
    have hpow := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hF_n 2
    rw [sq_periodicL2Norm] at hpow
    calc periodicL2Sq (iteratedDeriv k (symmF wSrc α K t w z))
        ≤ (3 * (CF * R ^ 4)) ^ 2 := hpow
      _ = 9 * CF ^ 2 * (R ^ 4) ^ 2 := by ring
      _ = (9 * CF ^ 2) * E ^ 4 := by rw [hR4]
  have hG_sq : periodicL2Sq (iteratedDeriv k (symmG wSrc α K t w z)) ≤ (9 * CG ^ 2) * E ^ 4 := by
    have hpow := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hG_n 2
    rw [sq_periodicL2Norm] at hpow
    calc periodicL2Sq (iteratedDeriv k (symmG wSrc α K t w z))
        ≤ (3 * (CG * R ^ 4)) ^ 2 := hpow
      _ = 9 * CG ^ 2 * (R ^ 4) ^ 2 := by ring
      _ = (9 * CG ^ 2) * E ^ 4 := by rw [hR4]
  dsimp only [E] at hF_sq hG_sq
  linarith

end Papers.arxiv_2405_03431
