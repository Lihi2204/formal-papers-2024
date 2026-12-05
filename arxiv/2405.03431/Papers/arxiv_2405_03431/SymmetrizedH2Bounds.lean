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
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Sobolev Interpolation, Symmetric IBP, and `symmF` / `symmG` Regularity

Formalizes periodic Sobolev interpolation and `L^∞` embedding bounds, periodic `L²` norm algebra,
symmetric hyperbolic integration by parts, the spatial right-hand side operators `symmF` and
`symmG` (with periodicity, smoothness, and iterated derivative expansions), and `symmH2Sq` bounds
for `arXiv:2405.03431v1`, completely under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open scoped ContDiff

/-! ### 1. Periodic Sobolev Interpolation, `L²` Norm Algebra, and Symmetric IBP -/

/-- Every iterated derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem periodic_iteratedDeriv_two_pi (k : ℕ) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (iteratedDeriv k f) (2 * Real.pi) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact periodic_deriv_two_pi ih

/-- `L²` Cauchy-Schwarz inequality `|∫ g h| ≤ ‖g‖_{L²} ‖h‖_{L²}` on `[0, 2π]`. -/
theorem abs_integral_mul_le_periodicL2Norm {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), g x * h x| ≤ periodicL2Norm g * periodicL2Norm h :=
  abs_integral_mul_le_periodicL2Norm_mul hg hh

/-- Squared Cauchy-Schwarz inequality `(∫ g h)² ≤ ‖g‖²_{L²} ‖h‖²_{L²}` on `[0, 2π]`. -/
theorem sq_integral_mul_le_periodic {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g x * h x) ^ 2 ≤ periodicL2Sq g * periodicL2Sq h := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_integral_mul_le_periodicL2Norm hg hh) 2
  rw [sq_abs, mul_pow, sq_periodicL2Norm, sq_periodicL2Norm] at h1
  exact h1

/-- Nonnegativity of `periodicHmSq m f` for any `f : ℝ → ℝ`. -/
theorem zero_le_periodicHmSq (m : ℕ) (f : ℝ → ℝ) : 0 ≤ periodicHmSq m f := by
  rw [periodicHmSq_apply]
  exact tsum_nonneg fun n ↦ mul_nonneg (by rw [periodicSobolevWeight_apply]; positivity)
    (sq_nonneg _)

/-- `periodicL2Norm` is invariant under taking pointwise absolute value. -/
theorem periodicL2Norm_abs (f : ℝ → ℝ) : periodicL2Norm (fun x ↦ |f x|) = periodicL2Norm f := by
  simp only [periodicL2Norm_apply, periodicL2Sq_apply, sq_abs]

/-- Monotonicity of `periodicL2Norm` from a pointwise `|f x| ≤ g x` bound. -/
theorem periodicL2Norm_le_of_abs_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : ℝ, |f x| ≤ g x) : periodicL2Norm f ≤ periodicL2Norm g := by
  rw [periodicL2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply, periodicL2Sq_apply]
  have hf2 : Continuous (fun x ↦ f x ^ 2) := hf.pow 2
  have hg2 : Continuous (fun x ↦ g x ^ 2) := hg.pow 2
  refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    Real.two_pi_pos.le (hf2.intervalIntegrable _ _) (hg2.intervalIntegrable _ _) fun x _ ↦ ?_)
  rw [← sq_abs (f x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

/-- Scalar homogeneity `‖c f‖_{L²} = |c| ‖f‖_{L²}` for `periodicL2Norm`. -/
theorem periodicL2Norm_const_mul (c : ℝ) (f : ℝ → ℝ) :
    periodicL2Norm (fun x ↦ c * f x) = |c| * periodicL2Norm f := by
  rw [periodicL2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply, periodicL2Sq_apply,
    show (fun x ↦ (c * f x) ^ 2) = fun x ↦ c ^ 2 * f x ^ 2 by ext x; ring,
    intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `L²` triangle inequality `‖f + g‖_{L²} ≤ ‖f‖_{L²} + ‖g‖_{L²}` on `[0, 2π]`. -/
theorem periodicL2Norm_add_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    periodicL2Norm (fun x ↦ f x + g x) ≤ periodicL2Norm f + periodicL2Norm g := by
  have hnn : 0 ≤ periodicL2Norm f + periodicL2Norm g :=
    add_nonneg (periodicL2Norm_nonneg f) (periodicL2Norm_nonneg g)
  rw [← Real.sqrt_sq hnn, periodicL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hi1 : IntervalIntegrable (fun x ↦ f x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ 2 * (f x * g x)) MeasureTheory.volume
      0 (2 * Real.pi) := ((hf.mul hg).const_mul 2).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x ↦ g x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.pow 2).intervalIntegrable _ _
  have hexp : periodicL2Sq (fun x ↦ f x + g x) = periodicL2Sq f +
      2 * (∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x) + periodicL2Sq g := by
    rw [periodicL2Sq_apply,
      show (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 by
        ext x; ring,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, periodicL2Sq_apply, periodicL2Sq_apply]
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_periodicL2Norm hf hg)
  rw [hexp, add_sq, sq_periodicL2Norm, sq_periodicL2Norm]
  linarith

/-- `L²` difference triangle inequality `‖f - g‖_{L²} ≤ ‖f‖_{L²} + ‖g‖_{L²}`. -/
theorem periodicL2Norm_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    periodicL2Norm (fun x ↦ f x - g x) ≤ periodicL2Norm f + periodicL2Norm g := by
  have hg' : Continuous (fun x ↦ (-1 : ℝ) * g x) := continuous_const.mul hg
  have h := periodicL2Norm_add_le hf hg'
  rw [periodicL2Norm_const_mul, abs_neg, abs_one, one_mul] at h
  simpa only [sub_eq_add_neg, neg_one_mul] using h

/-- `L^∞`-`L²` product bound `‖f g‖_{L²} ≤ B ‖g‖_{L²}` when `|f x| ≤ B`. -/
theorem periodicL2Norm_mul_le_left {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x : ℝ, |f x| ≤ B) :
    periodicL2Norm (fun x ↦ f x * g x) ≤ B * periodicL2Norm g := by
  have hfg : Continuous (fun x ↦ f x * g x) := hf.mul hg
  have hBg : Continuous (fun x ↦ B * |g x|) := continuous_const.mul hg.abs
  have hle := periodicL2Norm_le_of_abs_le hfg hBg
    fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  rwa [periodicL2Norm_const_mul, abs_of_nonneg hB, periodicL2Norm_abs] at hle

/-- `L²` bound `‖f‖_{L²} ≤ 3 B` when `|f x| ≤ B` on `[0, 2π]`. -/
theorem periodicL2Norm_const_le {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : Continuous f) (h : ∀ x : ℝ, |f x| ≤ B) : periodicL2Norm f ≤ 3 * B := by
  have hle := periodicL2Norm_le_of_abs_le hf continuous_const h
  have hconst : periodicL2Norm (fun _ ↦ B) = Real.sqrt (2 * Real.pi) * B := by
    rw [periodicL2Norm_apply, periodicL2Sq_apply, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq hB]
  have hrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  rw [hconst] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hrt hB)

/-- Squared `L²` sum bound `‖f + g‖²_{L²} ≤ 2 ‖f‖²_{L²} + 2 ‖g‖²_{L²}`. -/
theorem periodicL2Sq_add_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    periodicL2Sq (fun x ↦ f x + g x) ≤ 2 * periodicL2Sq f + 2 * periodicL2Sq g := by
  have h1 := pow_le_pow_left₀ (periodicL2Norm_nonneg _) (periodicL2Norm_add_le hf hg) 2
  rw [sq_periodicL2Norm] at h1
  have h2 : (periodicL2Norm f + periodicL2Norm g) ^ 2 ≤
      2 * (periodicL2Norm f ^ 2 + periodicL2Norm g ^ 2) := by
    nlinarith [sq_nonneg (periodicL2Norm f - periodicL2Norm g)]
  rw [sq_periodicL2Norm, sq_periodicL2Norm] at h2
  linarith

/-- Every intermediate derivative `L²`-norm `k ≤ m` is bounded by `periodicHmSq m f`. -/
theorem integral_sq_iteratedDeriv_le_periodicHmSq {m k : ℕ} (hk : k ≤ m) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ m f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k f x ^ 2) ≤ periodicHmSq m f := by
  let a : ℕ → ℝ := fun j ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv j f x ^ 2
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hlog : ∀ j, j + 2 ≤ m → a (j + 1) ^ 2 ≤ a j * a (j + 2) := fun j hj ↦
    sq_integral_sq_iteratedDeriv_succ_le j hf_per (hf_reg.of_le (by exact_mod_cast hj))
  have hmax : ∀ j ≤ m, a j ≤ max (a 0) (a m) := by
    let S : Finset ℕ := Finset.range (m + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    set M := S.sup' hSne a
    have hleM : ∀ j ≤ m, a j ≤ M := fun j hj ↦
      Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hex : ∃ j, j ≤ m ∧ a j = M := by
      obtain ⟨j, hjS, hjM⟩ := Finset.exists_mem_eq_sup' hSne a
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hjS), hjM.symm⟩
    classical
    let j0 := Nat.find hex
    have hj0_spec : j0 ≤ m ∧ a j0 = M := Nat.find_spec hex
    have hM_le : M ≤ max (a 0) (a m) := by
      by_contra hgt
      push Not at hgt
      have hMpos : 0 < M := lt_of_le_of_lt (le_trans (ha_nn 0) (le_max_left _ _)) hgt
      have hj0_ne0 : j0 ≠ 0 := fun h0 ↦ by
        have := hj0_spec.2; rw [h0] at this; linarith [le_max_left (a 0) (a m)]
      have hj0_nem : j0 ≠ m := fun hm ↦ by
        have := hj0_spec.2; rw [hm] at this; linarith [le_max_right (a 0) (a m)]
      have hj0_pos : 0 < j0 := Nat.pos_of_ne_zero hj0_ne0
      have hj0_lt : j0 < m := lt_of_le_of_ne hj0_spec.1 hj0_nem
      have hprev_lt : a (j0 - 1) < M := by
        have hle := hleM (j0 - 1) (by omega)
        have hne : a (j0 - 1) ≠ M := fun heq ↦
          Nat.find_min hex (Nat.sub_lt hj0_pos Nat.one_pos) ⟨by omega, heq⟩
        exact lt_of_le_of_ne hle hne
      have hnext_le : a (j0 + 1) ≤ M := hleM (j0 + 1) (by omega)
      have hstep := hlog (j0 - 1) (by omega)
      have h1 : j0 - 1 + 1 = j0 := by omega
      have h2 : j0 - 1 + 2 = j0 + 1 := by omega
      rw [h1, h2, hj0_spec.2] at hstep
      have hprod : a (j0 - 1) * a (j0 + 1) < M * M := by
        rcases eq_or_lt_of_le (ha_nn (j0 + 1)) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hprev_lt hpos)
            (mul_le_mul_of_nonneg_left hnext_le hMpos.le)
      nlinarith
    exact fun j hj ↦ (hleM j hj).trans hM_le
  rw [periodicHmSq_eq_of_contDiff m hf_per hf_reg]
  have h0m : max (a 0) (a m) ≤ a 0 + a m := max_le (by linarith [ha_nn m]) (by linarith [ha_nn 0])
  have ha0 : a 0 = ∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2 := by simp [a]
  exact (hmax k hk).trans (by rw [← ha0]; exact h0m)

/-- Third-order periodic Gagliardo-Nirenberg interpolation `I₃³ ≤ I₂² I₅` for `2π`-periodic `C⁵`
functions. -/
theorem cube_integral_sq_iteratedDeriv_three_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 5 f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 3 f x ^ 2) ^ 3 ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 f x ^ 2) ^ 2 *
        (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 f x ^ 2) := by
  set I2 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 f x ^ 2
  set I3 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 3 f x ^ 2
  set I4 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 f x ^ 2
  set I5 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 f x ^ 2
  have h3 : 0 ≤ I3 := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ I5 := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h34 : I3 ^ 2 ≤ I2 * I4 :=
    sq_integral_sq_iteratedDeriv_succ_le 2 hf_per (hf_reg.of_le (by norm_num))
  have h45 : I4 ^ 2 ≤ I3 * I5 :=
    sq_integral_sq_iteratedDeriv_succ_le 3 hf_per (hf_reg.of_le (by norm_num))
  rcases eq_or_lt_of_le h3 with h30 | h3pos
  · rw [← h30, zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) h5
  · have h4 : I3 ^ 4 ≤ I2 ^ 2 * (I3 * I5) := by
      have hsq := pow_le_pow_left₀ (sq_nonneg I3) h34 2
      have hmul := mul_le_mul_of_nonneg_left h45 (sq_nonneg I2)
      nlinarith
    exact le_of_mul_le_mul_left (by linarith : I3 * I3 ^ 3 ≤ I3 * (I2 ^ 2 * I5)) h3pos

/-- Fourth-order periodic Gagliardo-Nirenberg interpolation `I₄³ ≤ I₂ I₅²` for `2π`-periodic `C⁵`
functions. -/
theorem cube_integral_sq_iteratedDeriv_four_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 5 f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 f x ^ 2) ^ 3 ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 f x ^ 2) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 f x ^ 2) ^ 2 := by
  set I2 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 f x ^ 2
  set I3 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 3 f x ^ 2
  set I4 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 f x ^ 2
  set I5 := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 f x ^ 2
  have h2 : 0 ≤ I2 := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ I4 := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ I5 := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h34 : I3 ^ 2 ≤ I2 * I4 :=
    sq_integral_sq_iteratedDeriv_succ_le 2 hf_per (hf_reg.of_le (by norm_num))
  have h45 : I4 ^ 2 ≤ I3 * I5 :=
    sq_integral_sq_iteratedDeriv_succ_le 3 hf_per (hf_reg.of_le (by norm_num))
  rcases eq_or_lt_of_le h4 with h40 | h4pos
  · rw [← h40, zero_pow (by norm_num)]; exact mul_nonneg h2 (sq_nonneg _)
  · have h4p : I4 ^ 4 ≤ (I2 * I4) * I5 ^ 2 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg I4) h45 2
      have hmul := mul_le_mul_of_nonneg_right h34 (sq_nonneg I5)
      nlinarith
    exact le_of_mul_le_mul_left (by linarith : I4 * I4 ^ 3 ≤ I4 * (I2 * I5 ^ 2)) h4pos

/-- Pointwise `L^∞` Sobolev bound for `2π`-periodic `C¹` functions. -/
theorem abs_le_sqrt_l2_add_deriv {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) (x : ℝ) :
    |f x| ≤ (1 / Real.sqrt (2 * Real.pi)) * periodicL2Norm f +
      Real.sqrt (2 * Real.pi) * periodicL2Norm (deriv f) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hdev := abs_sub_mean_le_sqrt_two_pi_mul_l2_deriv hf_per hf_reg x
  have hmean : |(2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y| ≤
      (1 / Real.sqrt (2 * Real.pi)) * periodicL2Norm f := by
    have hcs := abs_integral_mul_le_periodicL2Norm (g := fun _ ↦ (1 : ℝ)) (h := f)
      continuous_const hf_reg.continuous
    simp only [one_mul] at hcs
    have h1 : periodicL2Norm (fun _ ↦ (1 : ℝ)) = Real.sqrt (2 * Real.pi) := by
      rw [periodicL2Norm_apply, periodicL2Sq_apply]; simp [intervalIntegral.integral_const]
    rw [h1] at hcs
    rw [abs_mul, abs_of_pos (inv_pos.mpr h2pi)]
    have hinv : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
      have hs := (Real.sqrt_pos.mpr h2pi).ne'
      have hsq := Real.mul_self_sqrt h2pi.le
      field_simp [hs, h2pi.ne']; linarith
    calc (2 * Real.pi)⁻¹ * |∫ y in (0 : ℝ)..(2 * Real.pi), f y|
        ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) * periodicL2Norm f) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr h2pi.le)
      _ = (1 / Real.sqrt (2 * Real.pi)) * periodicL2Norm f := by rw [← mul_assoc, hinv]
  have htri := abs_add_le ((2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y)
    (f x - (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y)
  rw [add_sub_cancel] at htri
  have hdev' : |f x - (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y| ≤
      Real.sqrt (2 * Real.pi) * periodicL2Norm (deriv f) := by
    simpa only [periodicL2Norm_apply, periodicL2Sq_apply] using hdev
  linarith

/-- Coarse `H¹ ↪ L^∞` Sobolev bound `|f x| ≤ 3 √(‖f‖²_{L²} + ‖f'‖²_{L²})`. -/
theorem abs_le_three_mul_sqrt_l2_add_deriv {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) (x : ℝ) :
    |f x| ≤ 3 * Real.sqrt (periodicL2Sq f + periodicL2Sq (deriv f)) := by
  have h1 := abs_le_sqrt_l2_add_deriv hf_per hf_reg x
  have h2pi_gt : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_lt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have hcoeff : (1 / Real.sqrt (2 * Real.pi)) ^ 2 + Real.sqrt (2 * Real.pi) ^ 2 ≤ 9 := by
    rw [div_pow, one_pow, Real.sq_sqrt Real.two_pi_pos.le]
    have hinv : 1 / (2 * Real.pi) ≤ 1 := (div_le_one Real.two_pi_pos).mpr (by linarith)
    linarith
  set a := 1 / Real.sqrt (2 * Real.pi); set b := Real.sqrt (2 * Real.pi)
  set u := periodicL2Norm f; set v := periodicL2Norm (deriv f)
  have hcs : (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (a * v - b * u)]
  have hle : (a * u + b * v) ^ 2 ≤ 9 * (periodicL2Sq f + periodicL2Sq (deriv f)) := by
    rw [sq_periodicL2Norm, sq_periodicL2Norm] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hcoeff
      (add_nonneg (periodicL2Sq_nonneg _) (periodicL2Sq_nonneg _)))
  have hnn : 0 ≤ a * u + b * v :=
    add_nonneg (mul_nonneg (by positivity) (periodicL2Norm_nonneg f))
      (mul_nonneg (by positivity) (periodicL2Norm_nonneg (deriv f)))
  have hsq : a * u + b * v ≤ 3 * Real.sqrt (periodicL2Sq f + periodicL2Sq (deriv f)) := by
    rw [← Real.sqrt_sq hnn, show (3 : ℝ) * Real.sqrt (periodicL2Sq f + periodicL2Sq (deriv f)) =
      Real.sqrt (9 * (periodicL2Sq f + periodicL2Sq (deriv f))) by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hle
  exact h1.trans hsq

/-- Pointwise `L^∞` bound on `iteratedDeriv k f` (`k ≥ 1`) for `2π`-periodic `C^{k+1}` `f`. -/
theorem abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ (k + 1 : ℕ) f) (x : ℝ) :
    |iteratedDeriv k f x| ≤ Real.sqrt (2 * Real.pi) * periodicL2Norm (iteratedDeriv (k + 1) f) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hreg1 : ContDiff ℝ 1 (iteratedDeriv j f) := by
    have h' : ContDiff ℝ (j + 1 : ℕ) f := hf_reg.of_le (by exact_mod_cast Nat.le_succ (j + 1))
    exact ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := j)).mp h').2
  have hreg2 : ContDiff ℝ 1 (iteratedDeriv (j + 1) f) :=
    ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := j + 1)).mp hf_reg).2
  have hmean : (∫ y in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (j + 1) f y) = 0 := by
    rw [iteratedDeriv_succ]
    exact integral_deriv_eq_zero_of_periodic (periodic_iteratedDeriv_two_pi j hf_per) hreg1
  have hbd := abs_le_sqrt_two_pi_mul_l2_deriv_of_integral_eq_zero
    (periodic_iteratedDeriv_two_pi (j + 1) hf_per) hreg2 hmean x
  simpa only [← iteratedDeriv_succ, periodicL2Norm_apply, periodicL2Sq_apply] using hbd

/-- Diagonal periodic integration by parts `∫ u (a u') = -(1/2) ∫ a' u²`. -/
theorem integral_mul_coeff_mul_deriv_self {a u : ℝ → ℝ}
    (ha_per : Function.Periodic a (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 1 u) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), u x * (a x * deriv u x)) =
      -(1 / 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * u x ^ 2 := by
  have hper : Function.Periodic (fun x ↦ a x * u x) (2 * Real.pi) := ha_per.mul hu_per
  have hcd : ContDiff ℝ 1 (fun x ↦ a x * u x) := ha.mul hu
  have hibp := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hper hu_per hcd hu
  have hd : ∀ x, deriv (fun y ↦ a y * u y) x = deriv a x * u x + a x * deriv u x := fun x ↦
    ((ha.differentiable_one x).hasDerivAt.mul (hu.differentiable_one x).hasDerivAt).deriv
  have hlhs : (∫ x in (0 : ℝ)..(2 * Real.pi), (a x * u x) * deriv u x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), u x * (a x * deriv u x) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hi1 : IntervalIntegrable (fun x ↦ deriv a x * u x ^ 2) MeasureTheory.volume
      0 (2 * Real.pi) :=
    ((ha.continuous_deriv le_rfl).mul (hu.continuous.pow 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ u x * (a x * deriv u x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hu.continuous.mul (ha.continuous.mul (hu.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hrhs : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y ↦ a y * u y) x * u x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * u x ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), u x * (a x * deriv u x)) := by
    have h1 : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y ↦ a y * u y) x * u x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv a x * u x ^ 2 + u x * (a x * deriv u x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hd x]; ring
    rw [h1, intervalIntegral.integral_add hi1 hi2]
  rw [hlhs, hrhs] at hibp; linarith

/-- Symmetric off-diagonal periodic integration by parts `∫ (u b v' + v b u') = -∫ b' u v`. -/
theorem integral_symm_coupling_deriv {b u v : ℝ → ℝ}
    (hb_per : Function.Periodic b (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hb : ContDiff ℝ 1 b) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (u x * (b x * deriv v x) + v x * (b x * deriv u x))) =
      -∫ x in (0 : ℝ)..(2 * Real.pi), deriv b x * (u x * v x) := by
  have hper : Function.Periodic (fun x ↦ b x * u x) (2 * Real.pi) := hb_per.mul hu_per
  have hcd : ContDiff ℝ 1 (fun x ↦ b x * u x) := hb.mul hu
  have hibp := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hper hv_per hcd hv
  have hd : ∀ x, deriv (fun y ↦ b y * u y) x = deriv b x * u x + b x * deriv u x := fun x ↦
    ((hb.differentiable_one x).hasDerivAt.mul (hu.differentiable_one x).hasDerivAt).deriv
  have hi1 : IntervalIntegrable (fun x ↦ u x * (b x * deriv v x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hu.continuous.mul (hb.continuous.mul (hv.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ v x * (b x * deriv u x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hv.continuous.mul (hb.continuous.mul (hu.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x ↦ deriv b x * (u x * v x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    ((hb.continuous_deriv le_rfl).mul (hu.continuous.mul hv.continuous)).intervalIntegrable _ _
  have hlhs : (∫ x in (0 : ℝ)..(2 * Real.pi), (b x * u x) * deriv v x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), u x * (b x * deriv v x) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrhs : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y ↦ b y * u y) x * v x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv b x * (u x * v x)) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), v x * (b x * deriv u x)) := by
    have h1 : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y ↦ b y * u y) x * v x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv b x * (u x * v x) + v x * (b x * deriv u x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hd x]; ring
    rw [h1, intervalIntegral.integral_add hi3 hi2]
  rw [hlhs, hrhs] at hibp; rw [intervalIntegral.integral_add hi1 hi2]; linarith

private lemma abs_integral_deriv_mul_sq_le {a u : ℝ → ℝ} {L : ℝ}
    (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 1 u) (hda : ∀ x, |deriv a x| ≤ L) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * u x ^ 2| ≤ L * periodicL2Sq u := by
  calc |∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * u x ^ 2|
      ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), |deriv a x * u x ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le
    _ ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), L * u x ^ 2 :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (((ha.continuous_deriv le_rfl).mul (hu.continuous.pow 2)).abs.intervalIntegrable _ _)
          ((continuous_const.mul (hu.continuous.pow 2)).intervalIntegrable _ _)
          fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
            exact mul_le_mul_of_nonneg_right (hda x) (sq_nonneg _)
    _ = L * periodicL2Sq u := by rw [intervalIntegral.integral_const_mul, periodicL2Sq_apply]

/-- Symmetric hyperbolic transport inner-product bound via integration by parts. -/
theorem abs_integral_symm_transport_le {a b u v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha_per : Function.Periodic a (2 * Real.pi)) (hb_per : Function.Periodic b (2 * Real.pi))
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi))
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hda : ∀ x, |deriv a x| ≤ L) (hdb : ∀ x, |deriv b x| ≤ L) :
    |∫ x in (0 : ℝ)..(2 * Real.pi),
        (u x * (a x * deriv u x + b x * deriv v x) +
          v x * (b x * deriv u x + a x * deriv v x))| ≤
      L * (periodicL2Sq u + periodicL2Sq v) := by
  have hi_uu : IntervalIntegrable (fun x ↦ u x * (a x * deriv u x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hu.continuous.mul (ha.continuous.mul (hu.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hi_vv : IntervalIntegrable (fun x ↦ v x * (a x * deriv v x)) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hv.continuous.mul (ha.continuous.mul (hv.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hi_uv : IntervalIntegrable (fun x ↦ u x * (b x * deriv v x) + v x * (b x * deriv u x))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hu.continuous.mul (hb.continuous.mul (hv.continuous_deriv le_rfl))).add
      (hv.continuous.mul (hb.continuous.mul (hu.continuous_deriv le_rfl)))).intervalIntegrable
      _ _
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (u x * (a x * deriv u x + b x * deriv v x) +
        v x * (b x * deriv u x + a x * deriv v x))) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), u x * (a x * deriv u x)) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), v x * (a x * deriv v x)) +
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (u x * (b x * deriv v x) + v x * (b x * deriv u x))) := by
    rw [← intervalIntegral.integral_add hi_uu hi_vv,
      ← intervalIntegral.integral_add (hi_uu.add hi_vv) hi_uv]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplit, integral_mul_coeff_mul_deriv_self ha_per hu_per ha hu,
    integral_mul_coeff_mul_deriv_self ha_per hv_per ha hv,
    integral_symm_coupling_deriv hb_per hu_per hv_per hb hu hv]
  have h1 := abs_integral_deriv_mul_sq_le ha hu hda
  have h2 := abs_integral_deriv_mul_sq_le ha hv hda
  have h3 : |∫ x in (0 : ℝ)..(2 * Real.pi), deriv b x * (u x * v x)| ≤
      (L / 2) * (periodicL2Sq u + periodicL2Sq v) := by
    have hcs := abs_integral_mul_le_periodicL2Norm (g := fun x ↦ deriv b x * u x) (h := v)
      ((hb.continuous_deriv le_rfl).mul hu.continuous) hv.continuous
    have hbu : periodicL2Norm (fun x ↦ deriv b x * u x) ≤ L * periodicL2Norm u :=
      periodicL2Norm_mul_le_left hL (hb.continuous_deriv le_rfl) hu.continuous hdb
    have hmul : periodicL2Norm (fun x ↦ deriv b x * u x) * periodicL2Norm v ≤
        L * (periodicL2Norm u * periodicL2Norm v) := by
      have := mul_le_mul_of_nonneg_right hbu (periodicL2Norm_nonneg v); linarith
    have huv : periodicL2Norm u * periodicL2Norm v ≤ (periodicL2Sq u + periodicL2Sq v) / 2 := by
      nlinarith [sq_nonneg (periodicL2Norm u - periodicL2Norm v),
        sq_periodicL2Norm u, sq_periodicL2Norm v]
    have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv b x * (u x * v x)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv b x * u x) * v x :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr]
    exact hcs.trans (hmul.trans (by nlinarith [hL]))
  set I1 := ∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * u x ^ 2
  set I2 := ∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * v x ^ 2
  set I3 := ∫ x in (0 : ℝ)..(2 * Real.pi), deriv b x * (u x * v x)
  have htri : |-(1 / 2 : ℝ) * I1 + -(1 / 2 : ℝ) * I2 + -I3| ≤
      (1 / 2 : ℝ) * |I1| + (1 / 2 : ℝ) * |I2| + |I3| := by
    calc |-(1 / 2 : ℝ) * I1 + -(1 / 2 : ℝ) * I2 + -I3|
        ≤ |-(1 / 2 : ℝ) * I1 + -(1 / 2 : ℝ) * I2| + |-I3| := abs_add_le _ _
      _ ≤ (|-(1 / 2 : ℝ) * I1| + |-(1 / 2 : ℝ) * I2|) + |-I3| := add_le_add (abs_add_le _ _) le_rfl
      _ = (1 / 2 : ℝ) * |I1| + (1 / 2 : ℝ) * |I2| + |I3| := by simp [abs_mul, abs_neg]
  linarith

/-! ### 2. Spatial Right-Hand Sides `symmF`, `symmG`, Periodicity, Smoothness, and Derivatives -/

/-- Spatial velocity right-hand side operator `symmF wSrc α K t w z` of the symmetrized system. -/
def symmF (wSrc : ℝ → ℝ) (α K t : ℝ) (w z : ℝ → ℝ) (x : ℝ) : ℝ :=
  symmVelRhsWith wSrc α K t (w x) (deriv w x) (deriv z x)

theorem symmF_def : symmF = fun wSrc α K t w z x ↦
    symmVelRhsWith wSrc α K t (w x) (deriv w x) (deriv z x) := by rfl

@[simp, grind =] theorem symmF_apply (wSrc : ℝ → ℝ) (α K t : ℝ) (w z : ℝ → ℝ) (x : ℝ) :
    symmF wSrc α K t w z x = symmVelRhsWith wSrc α K t (w x) (deriv w x) (deriv z x) := by rfl

/-- Spatial density right-hand side operator `symmG wSrc α K t w z` of the symmetrized system. -/
def symmG (wSrc : ℝ → ℝ) (α K t : ℝ) (w z : ℝ → ℝ) (x : ℝ) : ℝ :=
  symmDensRhsWith wSrc α K t (w x) (deriv w x) (deriv z x)

theorem symmG_def : symmG = fun wSrc α K t w z x ↦
    symmDensRhsWith wSrc α K t (w x) (deriv w x) (deriv z x) := by rfl

@[simp, grind =] theorem symmG_apply (wSrc : ℝ → ℝ) (α K t : ℝ) (w z : ℝ → ℝ) (x : ℝ) :
    symmG wSrc α K t w z x = symmDensRhsWith wSrc α K t (w x) (deriv w x) (deriv z x) := by rfl

/-- Periodicity of `symmF wSrc α K t w z` for `2π`-periodic `w, z`. -/
theorem periodic_symmF (wSrc : ℝ → ℝ) (α K t : ℝ) {w z : ℝ → ℝ}
    (hw : Function.Periodic w (2 * Real.pi)) (hz : Function.Periodic z (2 * Real.pi)) :
    Function.Periodic (symmF wSrc α K t w z) (2 * Real.pi) := fun x ↦ by
  simp only [symmF_apply, hw x, periodic_deriv_two_pi hw x, periodic_deriv_two_pi hz x]

/-- Periodicity of `symmG wSrc α K t w z` for `2π`-periodic `w, z`. -/
theorem periodic_symmG (wSrc : ℝ → ℝ) (α K t : ℝ) {w z : ℝ → ℝ}
    (hw : Function.Periodic w (2 * Real.pi)) (hz : Function.Periodic z (2 * Real.pi)) :
    Function.Periodic (symmG wSrc α K t w z) (2 * Real.pi) := fun x ↦ by
  simp only [symmG_apply, hw x, periodic_deriv_two_pi hw x, periodic_deriv_two_pi hz x]

/-- Every iterated derivative `iteratedDeriv k f` (`m + k ≤ n`) of a `C^n` function is `C^m`. -/
theorem contDiff_iteratedDeriv_of_add_le {n m k : ℕ} (hmk : m + k ≤ n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ m (iteratedDeriv k f) := by
  have hmk' : ContDiff ℝ (m + k : ℕ) f := hf.of_le (by exact_mod_cast hmk)
  clear hmk hf
  induction k generalizing m f with
  | zero => simpa using hmk'
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hd : ContDiff ℝ (m + k : ℕ) (deriv f) := by
      have hsucc : ContDiff ℝ (((m + k : ℕ) : WithTop ℕ∞) + 1) f := by
        simpa [Nat.cast_add, add_assoc] using hmk'
      exact (contDiff_succ_iff_deriv.mp hsucc).2.2
    exact ih hd

/-- `ContDiff ℝ n (symmF wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^{n+1}`. -/
theorem contDiff_symmF (n : ℕ) (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ (n + 1 : ℕ) w) (hz : ContDiff ℝ (n + 1 : ℕ) z) :
    ContDiff ℝ n (symmF wSrc α K t w z) := by
  have hw_n : ContDiff ℝ n w := hw.of_le (by exact_mod_cast Nat.le_succ n)
  have hdw_n : ContDiff ℝ n (deriv w) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := n) (k := 1) (le_refl (n + 1)) hw
  have hdz_n : ContDiff ℝ n (deriv z) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := n) (k := 1) (le_refl (n + 1)) hz
  have hA : ContDiff ℝ n (symmTransA K) := contDiff_symmTransA hK
  have hB : ContDiff ℝ n (symmCoupB K) := contDiff_symmCoupB hK
  have hD : ContDiff ℝ n symmDampNonlin := contDiff_symmDampNonlin (n := (n : ℕ∞))
  have hRW : ContDiff ℝ n (symmReactW K) := contDiff_symmReactW hK (n := (n : ℕ∞))
  rw [symmF_def]; simp_rw [symmVelRhsWith_apply]
  exact ((contDiff_const.mul (hw_n.add (hD.comp hw_n))).sub
    (contDiff_const.mul (((hA.comp hw_n).mul hdw_n).add ((hB.comp hw_n).mul hdz_n)))).add
    (contDiff_const.mul (hRW.comp hw_n))

/-- `ContDiff ℝ n (symmG wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^{n+1}`. -/
theorem contDiff_symmG (n : ℕ) (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ (n + 1 : ℕ) w) (hz : ContDiff ℝ (n + 1 : ℕ) z) :
    ContDiff ℝ n (symmG wSrc α K t w z) := by
  have hw_n : ContDiff ℝ n w := hw.of_le (by exact_mod_cast Nat.le_succ n)
  have hdw_n : ContDiff ℝ n (deriv w) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := n) (k := 1) (le_refl (n + 1)) hw
  have hdz_n : ContDiff ℝ n (deriv z) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := n) (k := 1) (le_refl (n + 1)) hz
  have hA : ContDiff ℝ n (symmTransA K) := contDiff_symmTransA hK
  have hB : ContDiff ℝ n (symmCoupB K) := contDiff_symmCoupB hK
  have hRZ : ContDiff ℝ n (symmReactZ K) := contDiff_symmReactZ hK (n := (n : ℕ∞))
  rw [symmG_def]; simp_rw [symmDensRhsWith_apply]
  exact (contDiff_const.mul (((hB.comp hw_n).mul hdw_n).add ((hA.comp hw_n).mul hdz_n))).add
    (contDiff_const.mul (hRZ.comp hw_n))

/-- `ContDiff ℝ 4 (symmF wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^5`. -/
theorem contDiff_four_symmF (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ 5 w) (hz : ContDiff ℝ 5 z) :
    ContDiff ℝ 4 (symmF wSrc α K t w z) :=
  contDiff_symmF 4 wSrc α hK t hw hz

/-- `ContDiff ℝ 4 (symmG wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^5`. -/
theorem contDiff_four_symmG (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ 5 w) (hz : ContDiff ℝ 5 z) :
    ContDiff ℝ 4 (symmG wSrc α K t w z) :=
  contDiff_symmG 4 wSrc α hK t hw hz

/-- `ContDiff ℝ ∞ (symmF wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^∞`. -/
theorem contDiff_infty_symmF (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (symmF wSrc α K t w z) := by
  have hdw : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hdz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hA : ContDiff ℝ ∞ (symmTransA K) := contDiff_symmTransA hK
  have hB : ContDiff ℝ ∞ (symmCoupB K) := contDiff_symmCoupB hK
  have hD : ContDiff ℝ ∞ symmDampNonlin := contDiff_symmDampNonlin
  have hRW : ContDiff ℝ ∞ (symmReactW K) := contDiff_symmReactW hK
  rw [symmF_def]; simp_rw [symmVelRhsWith_apply]
  exact ((contDiff_const.mul (hw.add (hD.comp hw))).sub
    (contDiff_const.mul (((hA.comp hw).mul hdw).add ((hB.comp hw).mul hdz)))).add
    (contDiff_const.mul (hRW.comp hw))

/-- `ContDiff ℝ ∞ (symmG wSrc α K t w z)` whenever `K < 1` and `w, z` are `C^∞`. -/
theorem contDiff_infty_symmG (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1) (t : ℝ)
    {w z : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (symmG wSrc α K t w z) := by
  have hdw : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hdz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hA : ContDiff ℝ ∞ (symmTransA K) := contDiff_symmTransA hK
  have hB : ContDiff ℝ ∞ (symmCoupB K) := contDiff_symmCoupB hK
  have hRZ : ContDiff ℝ ∞ (symmReactZ K) := contDiff_symmReactZ hK
  rw [symmG_def]; simp_rw [symmDensRhsWith_apply]
  exact (contDiff_const.mul (((hB.comp hw).mul hdw).add ((hA.comp hw).mul hdz))).add
    (contDiff_const.mul (hRZ.comp hw))

/-- General Leibniz commutator formula for `iteratedDeriv k (fun y ↦ h y * deriv u y) x`. -/
theorem iteratedDeriv_mul_deriv_eq {k : ℕ} {h u : ℝ → ℝ}
    (hh : ContDiff ℝ k h) (hu : ContDiff ℝ (k + 1 : ℕ) u) (x : ℝ) :
    iteratedDeriv k (fun y ↦ h y * deriv u y) x =
      h x * iteratedDeriv (k + 1) u x +
        ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) h x * iteratedDeriv (k - i) u x := by
  have hdu : ContDiff ℝ k (deriv u) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (le_refl (k + 1)) hu
  rw [iteratedDeriv_fun_mul (hh.contDiffAt.of_le le_rfl) (hdu.contDiffAt.of_le le_rfl),
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
    ← iteratedDeriv_succ']
  rw [add_comm]
  refine congrArg (h x * iteratedDeriv (k + 1) u x + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hik : i < k := Finset.mem_range.mp hi
  have hsub : k - (i + 1) + 1 = k - i := by omega
  rw [hsub]

/-- Exact linear expansion of `iteratedDeriv k (symmF wSrc α K t w z) x` for `k ≤ n`. -/
theorem iteratedDeriv_symmF_eq {n k : ℕ} (hk : k ≤ n) (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1)
    (t : ℝ) {w z : ℝ → ℝ} (hw : ContDiff ℝ (n + 1 : ℕ) w) (hz : ContDiff ℝ (n + 1 : ℕ) z)
    (x : ℝ) :
    iteratedDeriv k (symmF wSrc α K t w z) x =
      -(α * (1 - 3 * K) / t) * (iteratedDeriv k w x + iteratedDeriv k (symmDampNonlin ∘ w) x) -
        t ^ (-α) * (iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv w y) x +
          iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv z y) x) +
        α * (1 - K) * (1 - 3 * K) * wSrc t * iteratedDeriv k (symmReactW K ∘ w) x := by
  have hw_k : ContDiff ℝ k w := hw.of_le (by exact_mod_cast (by omega : k ≤ n + 1))
  have hdw_k : ContDiff ℝ k (deriv w) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (by omega : k + 1 ≤ n + 1) hw
  have hdz_k : ContDiff ℝ k (deriv z) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (by omega : k + 1 ≤ n + 1) hz
  have hD : ContDiff ℝ k (fun y ↦ symmDampNonlin (w y)) :=
    (contDiff_symmDampNonlin (n := (k : ℕ∞))).comp hw_k
  have hAW : ContDiff ℝ k (fun y ↦ symmTransA K (w y) * deriv w y) :=
    ((contDiff_symmTransA hK).comp hw_k).mul hdw_k
  have hBZ : ContDiff ℝ k (fun y ↦ symmCoupB K (w y) * deriv z y) :=
    ((contDiff_symmCoupB hK).comp hw_k).mul hdz_k
  have hRW : ContDiff ℝ k (fun y ↦ symmReactW K (w y)) :=
    (contDiff_symmReactW hK (n := (k : ℕ∞))).comp hw_k
  have h1 : ContDiffAt ℝ k (fun y ↦ -(α * (1 - 3 * K) / t) * (w y + symmDampNonlin (w y))) x :=
    (contDiff_const.mul (hw_k.add hD)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun y ↦ t ^ (-α) *
      (symmTransA K (w y) * deriv w y + symmCoupB K (w y) * deriv z y)) x :=
    (contDiff_const.mul (hAW.add hBZ)).contDiffAt
  rw [symmF_def]; simp_rw [symmVelRhsWith_apply]
  rw [iteratedDeriv_fun_add (h1.sub h2) (contDiff_const.mul hRW).contDiffAt,
    iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_add hw_k.contDiffAt hD.contDiffAt,
    iteratedDeriv_fun_add hAW.contDiffAt hBZ.contDiffAt]; rfl

/-- Exact linear expansion of `iteratedDeriv k (symmG wSrc α K t w z) x` for `k ≤ n`. -/
theorem iteratedDeriv_symmG_eq {n k : ℕ} (hk : k ≤ n) (wSrc : ℝ → ℝ) (α : ℝ) {K : ℝ} (hK : K < 1)
    (t : ℝ) {w z : ℝ → ℝ} (hw : ContDiff ℝ (n + 1 : ℕ) w) (hz : ContDiff ℝ (n + 1 : ℕ) z)
    (x : ℝ) :
    iteratedDeriv k (symmG wSrc α K t w z) x =
      -(t ^ (-α)) * (iteratedDeriv k (fun y ↦ symmCoupB K (w y) * deriv w y) x +
          iteratedDeriv k (fun y ↦ symmTransA K (w y) * deriv z y) x) +
        α * Real.sqrt K * (1 - 3 * K) * wSrc t * iteratedDeriv k (symmReactZ K ∘ w) x := by
  have hw_k : ContDiff ℝ k w := hw.of_le (by exact_mod_cast (by omega : k ≤ n + 1))
  have hdw_k : ContDiff ℝ k (deriv w) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (by omega : k + 1 ≤ n + 1) hw
  have hdz_k : ContDiff ℝ k (deriv z) := by
    simpa only [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (m := k) (k := 1) (by omega : k + 1 ≤ n + 1) hz
  have hBW : ContDiff ℝ k (fun y ↦ symmCoupB K (w y) * deriv w y) :=
    ((contDiff_symmCoupB hK).comp hw_k).mul hdw_k
  have hAZ : ContDiff ℝ k (fun y ↦ symmTransA K (w y) * deriv z y) :=
    ((contDiff_symmTransA hK).comp hw_k).mul hdz_k
  have hRZ : ContDiff ℝ k (fun y ↦ symmReactZ K (w y)) :=
    (contDiff_symmReactZ hK (n := (k : ℕ∞))).comp hw_k
  rw [symmG_def]; simp_rw [symmDensRhsWith_apply]
  rw [iteratedDeriv_fun_add (contDiff_const.mul (hBW.add hAZ)).contDiffAt
      (contDiff_const.mul hRZ).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hBW.contDiffAt hAZ.contDiffAt]; rfl

/-- Explicit `iteratedDeriv 1 (g ∘ w) x` chain rule. -/
theorem iteratedDeriv_comp_one {g w : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hw : ContDiff ℝ 1 w) (x : ℝ) :
    iteratedDeriv 1 (g ∘ w) x = deriv g (w x) * deriv w x := by
  rw [iteratedDeriv_one]
  exact ((hg.differentiable_one (w x)).hasDerivAt.comp x (hw.differentiable_one x).hasDerivAt).deriv

/-- Explicit `iteratedDeriv 2 (g ∘ w) x` chain rule. -/
theorem iteratedDeriv_comp_two {g w : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    iteratedDeriv 2 (g ∘ w) x =
      iteratedDeriv 2 g (w x) * deriv w x ^ 2 + deriv g (w x) * iteratedDeriv 2 w x := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (deriv g) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 1) (le_refl 2) hg
  have hdw : ContDiff ℝ 1 (deriv w) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := 1) (le_refl 2) hw
  have h1 : iteratedDeriv 1 (g ∘ w) = fun y ↦ deriv g (w y) * deriv w y :=
    funext fun y ↦ iteratedDeriv_comp_one hg1 hw1 y
  rw [iteratedDeriv_succ, h1]
  have hd : HasDerivAt (fun y ↦ deriv g (w y) * deriv w y)
      ((deriv (deriv g) (w x) * deriv w x) * deriv w x + deriv g (w x) * deriv (deriv w) x) x :=
    ((hdg.differentiable_one (w x)).hasDerivAt.comp x (hw1.differentiable_one x).hasDerivAt).mul
      (hdw.differentiable_one x).hasDerivAt
  rw [hd.deriv,
    show iteratedDeriv 2 g = deriv (deriv g) from by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 2 w = deriv (deriv w) from by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

/-! ### 3. Unweighted `H²` Energy Functional and `L^∞` Sobolev Bounds -/

/-- Squared unweighted `H²` energy `∑_{k=0}^2 (‖∂_x^k w‖²_{L²} + ‖∂_x^k z‖²_{L²})`. -/
def symmH2Sq (w z : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 3, (periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z))

theorem symmH2Sq_def : symmH2Sq = fun w z ↦ ∑ k ∈ Finset.range 3,
    (periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z)) := by rfl

@[simp, grind =] theorem symmH2Sq_apply (w z : ℝ → ℝ) : symmH2Sq w z =
    ∑ k ∈ Finset.range 3,
      (periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z)) := by rfl

theorem symmH2Sq_nonneg (w z : ℝ → ℝ) : 0 ≤ symmH2Sq w z := by
  rw [symmH2Sq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (periodicL2Sq_nonneg _) (periodicL2Sq_nonneg _)

theorem symmH2Sq_comm (w z : ℝ → ℝ) : symmH2Sq w z = symmH2Sq z w := by
  simp only [symmH2Sq_apply]; exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

theorem symmH2Sq_eq (w z : ℝ → ℝ) : symmH2Sq w z =
    (periodicL2Sq w + periodicL2Sq z) +
      (periodicL2Sq (deriv w) + periodicL2Sq (deriv z)) +
      (periodicL2Sq (iteratedDeriv 2 w) + periodicL2Sq (iteratedDeriv 2 z)) := by
  rw [symmH2Sq_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one]

/-- Pointwise `L^∞` bound `|w x| ≤ 3 √(symmH2Sq w z)` for `2π`-periodic `C¹` `w`. -/
theorem abs_le_three_sqrt_symmH2Sq {w z : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw_reg : ContDiff ℝ 1 w) (x : ℝ) :
    |w x| ≤ 3 * Real.sqrt (symmH2Sq w z) := by
  refine (abs_le_three_mul_sqrt_l2_add_deriv hw_per hw_reg x).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [symmH2Sq_eq]
  linarith [periodicL2Sq_nonneg z, periodicL2Sq_nonneg (deriv z),
    periodicL2Sq_nonneg (iteratedDeriv 2 w), periodicL2Sq_nonneg (iteratedDeriv 2 z)]

/-- Pointwise `L^∞` bound `|deriv w x| ≤ 3 √(symmH2Sq w z)` for `2π`-periodic `C²` `w`. -/
theorem abs_deriv_le_three_sqrt_symmH2Sq {w z : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw_reg : ContDiff ℝ 2 w) (x : ℝ) :
    |deriv w x| ≤ 3 * Real.sqrt (symmH2Sq w z) := by
  have hbd := abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 (k := 1) le_rfl hw_per hw_reg x
  rw [iteratedDeriv_one, periodicL2Norm_apply] at hbd
  have hrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hsq : Real.sqrt (periodicL2Sq (iteratedDeriv 2 w)) ≤ Real.sqrt (symmH2Sq w z) := by
    refine Real.sqrt_le_sqrt ?_
    rw [symmH2Sq_eq]
    linarith [periodicL2Sq_nonneg w, periodicL2Sq_nonneg z, periodicL2Sq_nonneg (deriv w),
      periodicL2Sq_nonneg (deriv z), periodicL2Sq_nonneg (iteratedDeriv 2 z)]
  calc |deriv w x| ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (periodicL2Sq (iteratedDeriv 2 w)) := hbd
    _ ≤ 3 * Real.sqrt (symmH2Sq w z) := mul_le_mul hrt hsq (Real.sqrt_nonneg _) (by norm_num)

end Papers.arxiv_2405_03431
