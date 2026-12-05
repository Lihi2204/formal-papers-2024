module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3RobinKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Section 3 (Part III-C1): Constant-Robin Semigroup Operator & Parabolic PDE

Defines `constRobinSol` and establishes its integrability, nonnegativity, exponential growth,
interior differentiability, heat PDE `w_t = ε w_{xx}`, and Robin boundary condition
`2 ε w_x(0+, t) + β w(0, t) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 1. Constant-Robin semigroup operator `constRobinSol` -/

/-- One-step constant-coefficient Robin heat evolution operator
`(S_{ε,β}(t) φ)(x) = ∫_0^∞ R_ε^β(x, y, t) φ(y) dy` (`t > 0`), with `φ(x)` for `t ≤ 0`. -/
def constRobinSol (ε β : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ 0 then φ x
  else ∫ y in Ioi (0 : ℝ), constRobinHeatKernel ε β x y t * φ y

theorem constRobinSol_def (ε β : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    constRobinSol ε β φ x t =
      if t ≤ 0 then φ x
      else ∫ y in Ioi (0 : ℝ), constRobinHeatKernel ε β x y t * φ y := by
  rfl

@[simp]
theorem constRobinSol_of_pos {ε β : ℝ} {φ : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) :
    constRobinSol ε β φ x t =
      ∫ y in Ioi (0 : ℝ), constRobinHeatKernel ε β x y t * φ y := by
  simp [constRobinSol, not_le.mpr ht]

@[simp]
theorem constRobinSol_of_nonpos {ε β : ℝ} {φ : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 0) :
    constRobinSol ε β φ x t = φ x := by
  simp [constRobinSol, ht]

/-! ### 2. Integrability, nonnegativity, and exponential growth of `constRobinSol` -/

theorem continuous_halfKer_y (ε x t : ℝ) :
    Continuous (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t) := by
  simp_rw [halfLineHeatKernel_def]
  exact continuous_const.mul (Real.continuous_exp.comp
    (((continuous_const.sub continuous_id).pow 2).neg.div_const (4 * ε * t)))

theorem continuous_halfKerAdd_y (ε x t : ℝ) :
    Continuous (fun y : ℝ ↦ halfLineHeatKernel ε (x + y) t) := by
  rw [show (fun y : ℝ ↦ halfLineHeatKernel ε (x + y) t) =
      fun y ↦ halfLineHeatKernel ε (x - -y) t from funext fun y ↦ by rw [sub_neg_eq_add]]
  exact (continuous_halfKer_y ε x t).comp continuous_neg

theorem continuous_halfMode_y (ε β x t : ℝ) :
    Continuous (fun y : ℝ ↦ halfLineHeatMode ε (-β) (-(x + y)) t) := by
  simp_rw [halfLineHeatMode_def]
  exact (Real.continuous_exp.comp (((((continuous_const.mul
    (continuous_const.add continuous_id).neg).sub continuous_const)).neg).div_const
    (2 * ε))).mul (continuous_gaussianQ.comp
    ((continuous_const.sub (continuous_const.add continuous_id).neg).div_const _))

theorem continuous_constRobinHeatKernel_y (ε β x t : ℝ) :
    Continuous (fun y : ℝ ↦ constRobinHeatKernel ε β x y t) := by
  simp_rw [constRobinHeatKernel_def]
  exact ((continuous_halfKer_y ε x t).add (continuous_halfKerAdd_y ε x t)).add
    (continuous_const.mul (continuous_halfMode_y ε β x t))

theorem halfKerAdd_eq_sub_neg (ε x y t : ℝ) :
    halfLineHeatKernel ε (x + y) t = halfLineHeatKernel ε ((-x) - y) t := by
  rw [← halfLineHeatKernel_neg_x]; congr 1; ring

private lemma constRobinKer_abs_le_of_mode {ε β x y t M : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hM : halfLineHeatMode ε (-β) (-(x + y)) t ≤ M * halfLineHeatKernel ε ((-x) - y) t) :
    |constRobinHeatKernel ε β x y t| ≤
      halfLineHeatKernel ε (x - y) t + (1 + (|β| / ε) * M) * halfLineHeatKernel ε ((-x) - y) t := by
  rw [constRobinHeatKernel_def]
  have htri : |halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t +
      (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t| ≤
      halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t +
        (|β| / ε) * halfLineHeatMode ε (-β) (-(x + y)) t :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (add_nonneg
      (halfLineHeatKernel_nonneg hε.le ht.le _) (halfLineHeatKernel_nonneg hε.le ht.le _))])
      (by rw [abs_mul, abs_div, abs_of_pos hε,
        abs_of_nonneg (halfLineHeatMode_nonneg _ _ _ _)]))
  have hm := mul_le_mul_of_nonneg_left hM (div_nonneg (abs_nonneg β) hε.le)
  rw [halfKerAdd_eq_sub_neg] at htri ⊢; linarith

/-- Integrability of `y ↦ R_ε^β(x, y, t) φ(y)` on `(0, ∞)` for `ε > 0, t > 0` and
exponentially bounded continuous `φ` on `[0, ∞)`. -/
theorem constRobinSol_integrableOn {ε β C₀ A₀ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (_hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y))
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y ↦ constRobinHeatKernel ε β x y t * φ y) (Ioi 0) volume := by
  have hb1 := (halfLineHeatKernel_mul_exp_bound hε ht hA₀ x ht le_rfl).1
  have hb2 := (halfLineHeatKernel_mul_exp_bound hε ht hA₀ (-x) ht le_rfl).1
  set M_box := Real.sqrt (4 * Real.pi * ε * t) *
    Real.exp ((|β| * (|x| + |β| * t) + β ^ 2 * t / 2) / (2 * ε) +
      (|x| + |β| * t) ^ 2 / (4 * ε * t))
  have hdom : IntegrableOn (fun y : ℝ ↦
      C₀ * (halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|) + (1 + (|β| / ε) * M_box) *
        (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|)))) (Ioi 0) volume :=
    ((hb1.add (hb2.const_mul _)).const_mul C₀).integrableOn
  refine hdom.mono' (((continuous_constRobinHeatKernel_y ε β x t).continuousOn.mul
    (hφ_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hE := halfLineHeatMode_neg_bound_box (β := β) hε (abs_nonneg x) ht le_rfl
    (le_refl |x|) hy.le le_rfl le_rfl
  rw [halfKerAdd_eq_sub_neg] at hE
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy]
  have hnn : 0 ≤ halfLineHeatKernel ε (x - y) t +
      (1 + |β| / ε * M_box) * halfLineHeatKernel ε (-x - y) t :=
    add_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _)
      (mul_nonneg (by positivity) (halfLineHeatKernel_nonneg hε.le ht.le _))
  exact (mul_le_mul (constRobinKer_abs_le_of_mode hε ht hE) (hφ_bd y hy.le) (abs_nonneg _)
    hnn).trans_eq (by ring)

/-- Nonnegativity preservation for `constRobinSol` on `[0, ∞) × [0, ∞)`. -/
theorem constRobinSol_nonneg {ε β : ℝ} {φ : ℝ → ℝ} (hε : 0 < ε)
    (hφ_nn : ∀ y ≥ 0, 0 ≤ φ y) {x t : ℝ} (hx : 0 ≤ x) (_ht : 0 ≤ t) :
    0 ≤ constRobinSol ε β φ x t := by
  rw [constRobinSol_def]; split_ifs with ht0
  · exact hφ_nn x hx
  · exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (constRobinHeatKernel_pos hε (not_le.mp ht0) β hx hy.le).le (hφ_nn y hy.le)

/-- Exponential spatial growth bound for `constRobinSol` on `[0, ∞) × [0, T]`. -/
theorem constRobinSol_exp_growth {ε β T C₀ A₀ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y)) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x ≥ 0, ∀ t ∈ Icc 0 T,
      |constRobinSol ε β φ x t| ≤ C * Real.exp (A * x) := by
  set M_T := Real.sqrt (4 * Real.pi * ε * T) * Real.exp (β ^ 2 * T / (2 * ε))
  set K := 1 + (|β| / ε) * M_T; set C_ker := 2 + (|β| / ε) * M_T
  set C := C₀ * C_ker * (Real.sqrt 2 * Real.exp (2 * ε * T * A₀ ^ 2)) + C₀
  refine ⟨C, A₀, by positivity, hA₀, fun x hx t ⟨ht0, htT⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [constRobinSol_of_nonpos le_rfl]
    have hnn : 0 ≤ C₀ * C_ker * (Real.sqrt 2 * Real.exp (2 * ε * T * A₀ ^ 2)) := by positivity
    nlinarith [hφ_bd x hx, Real.exp_pos (A₀ * x)]
  · rw [constRobinSol_of_pos ht_pos]
    have hint := constRobinSol_integrableOn (β := β) hε hC₀ hA₀ hφ_cont hφ_bd x ht_pos
    have hb1 := halfLineHeatKernel_mul_exp_bound hε hT hA₀ x ht_pos htT
    have hb2 := halfLineHeatKernel_mul_exp_bound hε hT hA₀ (-x) ht_pos htT
    have hdom_full : Integrable (fun y : ℝ ↦
        C₀ * (halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|) +
          K * (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|)))) volume :=
      (hb1.1.add (hb2.1.const_mul K)).const_mul C₀
    have hnorm_le : ‖∫ y in Ioi (0 : ℝ), constRobinHeatKernel ε β x y t * φ y‖ ≤
        ∫ y in Ioi (0 : ℝ), C₀ * (halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|) +
          K * (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|))) := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hint.norm hdom_full.integrableOn ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hmode : halfLineHeatMode ε (-β) (-(x + y)) t ≤
          M_T * halfLineHeatKernel ε ((-x) - y) t := by
        rw [← halfKerAdd_eq_sub_neg]
        exact (halfLineHeatMode_neg_bound_nonneg hε ht_pos β (by linarith [hy.le])).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt (by gcongr))
            (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le (by positivity))
            (halfLineHeatKernel_nonneg hε.le ht_pos.le _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy]
      have hnn : 0 ≤ halfLineHeatKernel ε (x - y) t +
          (1 + |β| / ε * M_T) * halfLineHeatKernel ε (-x - y) t :=
        add_nonneg (halfLineHeatKernel_nonneg hε.le ht_pos.le _)
          (mul_nonneg (by positivity) (halfLineHeatKernel_nonneg hε.le ht_pos.le _))
      exact (mul_le_mul (constRobinKer_abs_le_of_mode hε ht_pos hmode) (hφ_bd y hy.le)
        (abs_nonneg _) hnn).trans_eq (by dsimp [K]; ring)
    have hset_le := setIntegral_le_integral (s := Ioi (0 : ℝ)) hdom_full (ae_of_all _ fun y ↦
      mul_nonneg hC₀ (add_nonneg (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht_pos.le _)
        (Real.exp_pos _).le) (mul_nonneg (by positivity)
          (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht_pos.le _) (Real.exp_pos _).le))))
    have hfull_eq : (∫ y : ℝ, C₀ * (halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|) +
          K * (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|)))) =
        C₀ * ((∫ y : ℝ, halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|)) +
          K * ∫ y : ℝ, halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|)) := by
      rw [integral_const_mul, integral_add hb1.1 (hb2.1.const_mul K), integral_const_mul]
    rw [Real.norm_eq_abs] at hnorm_le
    have h1 := hb1.2; have h2 := hb2.2; rw [abs_neg] at h2; rw [abs_of_nonneg hx] at h1 h2
    have hsum : (∫ y : ℝ, halfLineHeatKernel ε (x - y) t * Real.exp (A₀ * |y|)) +
          K * ∫ y : ℝ, halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|) ≤
        C_ker * (Real.sqrt 2 * Real.exp (2 * ε * T * A₀ ^ 2) * Real.exp (A₀ * x)) := by
      calc _ ≤ Real.sqrt 2 * Real.exp (2 * ε * T * A₀ ^ 2) * Real.exp (A₀ * x) +
            K * (Real.sqrt 2 * Real.exp (2 * ε * T * A₀ ^ 2) * Real.exp (A₀ * x)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = _ := by dsimp [C_ker, K]; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum hC₀, Real.exp_pos (A₀ * x)]

/-! ### 3. Interior differentiability, heat PDE, and Robin BC of `constRobinSol` -/

private def gaussKer1 (ε z t : ℝ) : ℝ := -(z / (2 * ε * t)) * halfLineHeatKernel ε z t

private def gaussKer2 (ε z t : ℝ) : ℝ :=
  ((z ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * halfLineHeatKernel ε z t

private def gaussKer3 (ε z t : ℝ) : ℝ :=
  ((6 * ε * t * z - z ^ 3) / (8 * ε ^ 3 * t ^ 3)) * halfLineHeatKernel ε z t

/-- First spatial derivative `∂_x R_ε^β(x, y, t)` of the constant-coefficient Robin heat
kernel `constRobinHeatKernel ε β x y t` (for `ε, t > 0`). -/
def robinKerDx (ε β x y t : ℝ) : ℝ :=
  gaussKer1 ε (x - y) t + gaussKer1 ε (x + y) t +
    (β / ε) * (-(β / (2 * ε)) * halfLineHeatMode ε (-β) (-(x + y)) t -
      halfLineHeatKernel ε (x + y) t)

/-- Second spatial derivative `∂_{xx} R_ε^β(x, y, t)` of the constant-coefficient Robin heat
kernel `constRobinHeatKernel ε β x y t` (for `ε, t > 0`). -/
def robinKerDxx (ε β x y t : ℝ) : ℝ :=
  gaussKer2 ε (x - y) t + gaussKer2 ε (x + y) t +
    (β / ε) * ((β / (2 * ε)) ^ 2 * halfLineHeatMode ε (-β) (-(x + y)) t +
      (β / (2 * ε)) * halfLineHeatKernel ε (x + y) t - gaussKer1 ε (x + y) t)

/-- Third spatial derivative `∂_{xxx} R_ε^β(x, y, t)` of the constant-coefficient Robin heat
kernel `constRobinHeatKernel ε β x y t` (for `ε, t > 0`). -/
def robinKerDxxx (ε β x y t : ℝ) : ℝ :=
  gaussKer3 ε (x - y) t + gaussKer3 ε (x + y) t +
    (β / ε) * (-(β / (2 * ε)) ^ 3 * halfLineHeatMode ε (-β) (-(x + y)) t -
      (β / (2 * ε)) ^ 2 * halfLineHeatKernel ε (x + y) t +
      (β / (2 * ε)) * gaussKer1 ε (x + y) t - gaussKer2 ε (x + y) t)

private lemma hasDerivAt_gaussKer1 {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun w ↦ gaussKer1 ε w t) (gaussKer2 ε z t) z := by
  rw [show (fun w ↦ gaussKer1 ε w t) = fun w ↦ deriv (fun r ↦ halfLineHeatKernel ε r t) w from
    funext fun w ↦ (hasDerivAt_halfLineHeatKernel_all hε ht w).1.deriv.symm]
  exact (hasDerivAt_halfLineHeatKernel_all hε ht z).2.1

private lemma hasDerivAt_gaussKer2 {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun w ↦ gaussKer2 ε w t) (gaussKer3 ε z t) z := by
  have hp : HasDerivAt (fun w : ℝ ↦ (w ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2))
      (2 * z / (4 * ε ^ 2 * t ^ 2)) z := by
    convert (((hasDerivAt_pow 2 z).sub_const (2 * ε * t)).div_const
      (4 * ε ^ 2 * t ^ 2)) using 1; ring
  refine (hp.fun_mul (hasDerivAt_halfLineHeatKernel_all hε ht z).1).congr_deriv ?_
  have halg : 2 * z / (4 * ε ^ 2 * t ^ 2) +
      (z ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2) * -(z / (2 * ε * t)) =
      (6 * ε * t * z - z ^ 3) / (8 * ε ^ 3 * t ^ 3) := by field_simp [hε.ne', ht.ne']; ring
  dsimp only [gaussKer3]; rw [← halg]; ring

private lemma hasDerivAt_robinKer_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (β x y : ℝ) :
    HasDerivAt (fun w ↦ constRobinHeatKernel ε β w y t) (robinKerDx ε β x y t) x ∧
    HasDerivAt (fun w ↦ robinKerDx ε β w y t) (robinKerDxx ε β x y t) x ∧
    HasDerivAt (fun w ↦ robinKerDxx ε β w y t) (robinKerDxxx ε β x y t) x := by
  have hE : HasDerivAt (fun w ↦ halfLineHeatMode ε (-β) (-(w + y)) t)
      (-(β / (2 * ε)) * halfLineHeatMode ε (-β) (-(x + y)) t -
        halfLineHeatKernel ε (x + y) t) x := by
    have hc := (hasDerivAt_halfLineHeatMode_x hε ht (-β) (x + y)).2.comp x
      ((hasDerivAt_id' x).add_const y)
    refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp [Function.comp_def]
    · ring
  have hg0m := (hasDerivAt_halfLineHeatKernel_all hε ht (x - y)).1.comp x
    ((hasDerivAt_id' x).sub_const y)
  have hg0p := (hasDerivAt_halfLineHeatKernel_all hε ht (x + y)).1.comp x
    ((hasDerivAt_id' x).add_const y)
  have hg1m := (hasDerivAt_gaussKer1 hε ht (x - y)).comp x ((hasDerivAt_id' x).sub_const y)
  have hg1p := (hasDerivAt_gaussKer1 hε ht (x + y)).comp x ((hasDerivAt_id' x).add_const y)
  have hg2m := (hasDerivAt_gaussKer2 hε ht (x - y)).comp x ((hasDerivAt_id' x).sub_const y)
  have hg2p := (hasDerivAt_gaussKer2 hε ht (x + y)).comp x ((hasDerivAt_id' x).add_const y)
  simp only [Function.comp_def, mul_one] at hg0m hg0p hg1m hg1p hg2m hg2p
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun w ↦ constRobinHeatKernel ε β w y t) = fun w ↦
      halfLineHeatKernel ε (w - y) t + halfLineHeatKernel ε (w + y) t +
        (β / ε) * halfLineHeatMode ε (-β) (-(w + y)) t from
      funext fun w ↦ constRobinHeatKernel_def ε β w y t]
    exact (hg0m.fun_add hg0p).fun_add (hE.const_mul (β / ε))
  · exact ((hg1m.fun_add hg1p).fun_add
      (((hE.const_mul (-(β / (2 * ε)))).fun_sub hg0p).const_mul (β / ε))).congr_deriv
      (by dsimp only [robinKerDxx, gaussKer1]; ring)
  · exact ((hg2m.fun_add hg2p).fun_add ((((hE.const_mul ((β / (2 * ε)) ^ 2)).fun_add
      (hg0p.const_mul (β / (2 * ε)))).fun_sub hg1p).const_mul (β / ε))).congr_deriv
      (by dsimp only [robinKerDxxx, gaussKer1]; ring)

private lemma continuous_robinKers_y (ε β x t : ℝ) :
    Continuous (fun y : ℝ ↦ robinKerDx ε β x y t) ∧
    Continuous (fun y : ℝ ↦ robinKerDxx ε β x y t) ∧
    Continuous (fun y : ℝ ↦ robinKerDxxx ε β x y t) := by
  have hg1m : Continuous (fun y ↦ gaussKer1 ε (x - y) t) :=
    (((continuous_const.sub continuous_id).div_const _).neg).mul (continuous_halfKer_y ε x t)
  have hg1p : Continuous (fun y ↦ gaussKer1 ε (x + y) t) :=
    (((continuous_const.add continuous_id).div_const _).neg).mul (continuous_halfKerAdd_y ε x t)
  have hg2m : Continuous (fun y ↦ gaussKer2 ε (x - y) t) :=
    ((((continuous_const.sub continuous_id).pow 2).sub continuous_const).div_const _).mul
      (continuous_halfKer_y ε x t)
  have hg2p : Continuous (fun y ↦ gaussKer2 ε (x + y) t) :=
    ((((continuous_const.add continuous_id).pow 2).sub continuous_const).div_const _).mul
      (continuous_halfKerAdd_y ε x t)
  have hg3m : Continuous (fun y ↦ gaussKer3 ε (x - y) t) :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).sub
      ((continuous_const.sub continuous_id).pow 3)).div_const _).mul (continuous_halfKer_y ε x t)
  have hg3p : Continuous (fun y ↦ gaussKer3 ε (x + y) t) :=
    (((continuous_const.mul (continuous_const.add continuous_id)).sub
      ((continuous_const.add continuous_id).pow 3)).div_const _).mul
      (continuous_halfKerAdd_y ε x t)
  have hE := continuous_halfMode_y ε β x t; have hGp := continuous_halfKerAdd_y ε x t
  exact ⟨(hg1m.add hg1p).add (continuous_const.mul ((continuous_const.mul hE).sub hGp)),
    (hg2m.add hg2p).add (continuous_const.mul
      (((continuous_const.mul hE).add (continuous_const.mul hGp)).sub hg1p)),
    (hg3m.add hg3p).add (continuous_const.mul ((((continuous_const.mul hE).sub
      (continuous_const.mul hGp)).add (continuous_const.mul hg1p)).sub hg2p))⟩

private lemma halfLineHeatKernel_sub_box_le {ε R t₁ t₂ : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (ht₁ : 0 < t₁) (_ht₁₂ : t₁ ≤ t₂) {z y t : ℝ} (hz : |z| ≤ R) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) :
    halfLineHeatKernel ε (z - y) t ≤
      (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ * Real.exp (R ^ 2 / (4 * ε * t₂)) *
        Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht_pos ht2
  rw [halfLineHeatKernel_def]
  have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * t))⁻¹ ≤ (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt (by gcongr))
  have hsq_in : y ^ 2 / 2 - R ^ 2 ≤ (z - y) ^ 2 := by
    have hz2 : z ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
    nlinarith [sq_nonneg (2 * z - y)]
  have hexp_arg : -(z - y) ^ 2 / (4 * ε * t) ≤
      R ^ 2 / (4 * ε * t₂) + -(8 * ε * t₂)⁻¹ * y ^ 2 := by
    have h1 : -(z - y) ^ 2 / (4 * ε * t) ≤ -(z - y) ^ 2 / (4 * ε * t₂) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
    have h2 : -(z - y) ^ 2 / (4 * ε * t₂) ≤ -(y ^ 2 / 2 - R ^ 2) / (4 * ε * t₂) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq_in) (by positivity)
    exact h1.trans (h2.trans_eq (by field_simp [hε.ne', ht₂_pos.ne']; ring))
  exact (mul_le_mul hsqrt_le ((Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_add _ _))
    (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private lemma robinKers_box_bounds {ε β R t₁ t₂ : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {x y t : ℝ}, |x| ≤ R → 0 ≤ y → t₁ ≤ t → t ≤ t₂ →
        |robinKerDx ε β x y t| ≤ C₁ * (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) ∧
        |robinKerDxx ε β x y t| ≤ C₂ * (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) ∧
        |robinKerDxxx ε β x y t| ≤ C₃ * (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) := by
  set K₀ := (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ * Real.exp (R ^ 2 / (4 * ε * t₂))
  set M := max 1 R; set K₁ := (M / (2 * ε * t₁)) * K₀
  set K₂ := ((M ^ 2 + 2 * ε * t₂) / (4 * ε ^ 2 * t₁ ^ 2)) * K₀
  set K₃ := ((6 * ε * t₂ * M + M ^ 3) / (8 * ε ^ 3 * t₁ ^ 3)) * K₀
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
  set M_box := Real.sqrt (4 * Real.pi * ε * t₂) *
    Real.exp ((|β| * (R + |β| * t₂) + β ^ 2 * t₂ / 2) / (2 * ε) +
      (R + |β| * t₂) ^ 2 / (4 * ε * t₁))
  set KE := M_box * K₀; set r := |β| / (2 * ε)
  set C₁ := 2 * K₁ + (|β| / ε) * (r * KE + K₀)
  set C₂ := 2 * K₂ + (|β| / ε) * (r ^ 2 * KE + r * K₀ + K₁)
  set C₃ := 2 * K₃ + (|β| / ε) * (r ^ 3 * KE + r ^ 2 * K₀ + r * K₁ + K₂)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 R)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hKE : 0 ≤ KE := by dsimp [KE, M_box]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, r]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, r]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃, r]; positivity
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, fun {x y t} hx hy ht1 ht2 ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht1
  have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  set B := (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hker : ∀ z : ℝ, |z| ≤ M * (1 + |y|) →
      halfLineHeatKernel ε z t ≤ K₀ * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) →
      halfLineHeatKernel ε z t ≤ K₀ * B ∧ |gaussKer1 ε z t| ≤ K₁ * B ∧
      |gaussKer2 ε z t| ≤ K₂ * B ∧ |gaussKer3 ε z t| ≤ K₃ * B := fun z hz hGz ↦ by
    have hGz_nn := halfLineHeatKernel_nonneg hε.le ht_pos.le z
    have hpow_g : ∀ k : ℕ, k ≤ 3 → |z| ^ k * halfLineHeatKernel ε z t ≤ M ^ k * K₀ * B := by
      intro k hk
      have hzk : |z| ^ k ≤ M ^ k * (1 + |y|) ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg _) hz k).trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y hk) (by positivity))
      exact (mul_le_mul hzk hGz hGz_nn (by positivity)).trans_eq (by dsimp [B]; ring)
    have h0 : halfLineHeatKernel ε z t ≤ K₀ * B := by simpa using hpow_g 0 (by omega)
    have h1 : |gaussKer1 ε z t| ≤ K₁ * B := by
      dsimp only [gaussKer1]; rw [abs_mul, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 2 * ε * t), abs_of_nonneg hGz_nn, div_mul_eq_mul_div]
      calc |z| * halfLineHeatKernel ε z t / (2 * ε * t)
          ≤ (M * K₀ * B) / (2 * ε * t) :=
            div_le_div_of_nonneg_right (by simpa using hpow_g 1 (by omega)) (by positivity)
        _ ≤ (M * K₀ * B) / (2 * ε * t₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ = K₁ * B := by dsimp [K₁]; ring
    have h2 : |gaussKer2 ε z t| ≤ K₂ * B := by
      dsimp only [gaussKer2]; rw [abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 4 * ε ^ 2 * t ^ 2), abs_of_nonneg hGz_nn,
          div_mul_eq_mul_div]
      have hab : |z ^ 2 - 2 * ε * t| ≤ |z| ^ 2 + 2 * ε * t₂ := by
        have h := abs_sub (z ^ 2) (2 * ε * t)
        rw [abs_pow, abs_of_pos (by positivity : 0 < 2 * ε * t)] at h
        linarith [mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 2 * ε)]
      have hn : |z ^ 2 - 2 * ε * t| * halfLineHeatKernel ε z t ≤
          (M ^ 2 + 2 * ε * t₂) * K₀ * B := by
        refine (mul_le_mul_of_nonneg_right hab hGz_nn).trans ?_
        rw [add_mul]
        calc |z| ^ 2 * halfLineHeatKernel ε z t + 2 * ε * t₂ * halfLineHeatKernel ε z t
            ≤ M ^ 2 * K₀ * B + 2 * ε * t₂ * (K₀ * B) :=
              add_le_add (hpow_g 2 (by omega)) (mul_le_mul_of_nonneg_left h0 (by positivity))
          _ = (M ^ 2 + 2 * ε * t₂) * K₀ * B := by ring
      calc |z ^ 2 - 2 * ε * t| * halfLineHeatKernel ε z t / (4 * ε ^ 2 * t ^ 2)
          ≤ ((M ^ 2 + 2 * ε * t₂) * K₀ * B) / (4 * ε ^ 2 * t ^ 2) :=
            div_le_div_of_nonneg_right hn (by positivity)
        _ ≤ ((M ^ 2 + 2 * ε * t₂) * K₀ * B) / (4 * ε ^ 2 * t₁ ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ = K₂ * B := by dsimp [K₂]; ring
    have h3 : |gaussKer3 ε z t| ≤ K₃ * B := by
      dsimp only [gaussKer3]; rw [abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 8 * ε ^ 3 * t ^ 3), abs_of_nonneg hGz_nn,
          div_mul_eq_mul_div]
      have hab : |6 * ε * t * z - z ^ 3| ≤ 6 * ε * t₂ * |z| + |z| ^ 3 := by
        have h := abs_sub (6 * ε * t * z) (z ^ 3)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * ε * t), abs_pow] at h
        linarith [mul_le_mul_of_nonneg_left ht2 (mul_nonneg (by positivity : 0 ≤
          6 * ε) (abs_nonneg z))]
      have h1z : |z| * halfLineHeatKernel ε z t ≤ M ^ 1 * K₀ * B := by
        simpa using hpow_g 1 (by omega)
      have hn : |6 * ε * t * z - z ^ 3| * halfLineHeatKernel ε z t ≤
          (6 * ε * t₂ * M + M ^ 3) * K₀ * B := by
        refine (mul_le_mul_of_nonneg_right hab hGz_nn).trans ?_
        rw [add_mul]
        calc 6 * ε * t₂ * |z| * halfLineHeatKernel ε z t + |z| ^ 3 * halfLineHeatKernel ε z t
            ≤ 6 * ε * t₂ * (M ^ 1 * K₀ * B) + M ^ 3 * K₀ * B := by
              rw [mul_assoc (6 * ε * t₂)]
              exact add_le_add (mul_le_mul_of_nonneg_left h1z (by positivity)) (hpow_g 3 (by omega))
          _ = (6 * ε * t₂ * M + M ^ 3) * K₀ * B := by ring
      calc |6 * ε * t * z - z ^ 3| * halfLineHeatKernel ε z t / (8 * ε ^ 3 * t ^ 3)
          ≤ ((6 * ε * t₂ * M + M ^ 3) * K₀ * B) / (8 * ε ^ 3 * t ^ 3) :=
            div_le_div_of_nonneg_right hn (by positivity)
        _ ≤ ((6 * ε * t₂ * M + M ^ 3) * K₀ * B) / (8 * ε ^ 3 * t₁ ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ = K₃ * B := by dsimp [K₃]; ring
    exact ⟨h0, h1, h2, h3⟩
  have hM1 : 1 ≤ M := le_max_left 1 R; have hMR : R ≤ M := le_max_right 1 R
  obtain ⟨hG0m, hG1m, hG2m, hG3m⟩ := hker (x - y)
    ((abs_sub _ _).trans (by nlinarith [le_mul_of_one_le_left (abs_nonneg y) hM1]))
    (halfLineHeatKernel_sub_box_le hε hR ht₁ ht₁₂ hx ht1 ht2)
  obtain ⟨hG0p, hG1p, hG2p, hG3p⟩ := hker (x + y)
    ((abs_add_le _ _).trans (by nlinarith [le_mul_of_one_le_left (abs_nonneg y) hM1])) (by
      rw [show x + y = -((-x) - y) by ring, halfLineHeatKernel_neg_x]
      exact halfLineHeatKernel_sub_box_le hε hR ht₁ ht₁₂ (by rwa [abs_neg]) ht1 ht2)
  have hE_le : |halfLineHeatMode ε (-β) (-(x + y)) t| ≤ KE * B := by
    rw [abs_of_nonneg (halfLineHeatMode_nonneg _ _ _ _)]
    exact (halfLineHeatMode_neg_bound_box (β := β) hε hR ht₁ ht₁₂ hx hy ht1 ht2).trans
      ((mul_le_mul_of_nonneg_left hG0p (by positivity)).trans_eq (by dsimp [KE]; ring))
  have hr_eq : |β / (2 * ε)| = r := by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε)]
  have hβ_eq : |β / ε| = |β| / ε := by rw [abs_div, abs_of_pos hε]
  have hG0p_abs : |halfLineHeatKernel ε (x + y) t| ≤ K₀ * B := by
    rwa [abs_of_nonneg (halfLineHeatKernel_nonneg hε.le ht_pos.le _)]
  have h1 : |robinKerDx ε β x y t| ≤ C₁ * B := by
    have hterm : |(β / ε) * (-(β / (2 * ε)) * halfLineHeatMode ε (-β) (-(x + y)) t -
        halfLineHeatKernel ε (x + y) t)| ≤ (|β| / ε) * (r * (KE * B) + K₀ * B) := by
      rw [abs_mul, hβ_eq]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ hG0p_abs))
        (by positivity)
      rw [abs_mul, abs_neg, hr_eq]; exact mul_le_mul_of_nonneg_left hE_le (by dsimp [r]; positivity)
    dsimp only [robinKerDx, C₁]
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hG1m hG1p)) hterm).trans_eq (by ring))
  have h2 : |robinKerDxx ε β x y t| ≤ C₂ * B := by
    have hterm : |(β / ε) * ((β / (2 * ε)) ^ 2 * halfLineHeatMode ε (-β) (-(x + y)) t +
        (β / (2 * ε)) * halfLineHeatKernel ε (x + y) t - gaussKer1 ε (x + y) t)| ≤
        (|β| / ε) * (r ^ 2 * (KE * B) + r * (K₀ * B) + K₁ * B) := by
      rw [abs_mul, hβ_eq]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hG1p)) (by positivity)
      · rw [abs_mul, abs_pow, hr_eq]
        exact mul_le_mul_of_nonneg_left hE_le (by dsimp [r]; positivity)
      · rw [abs_mul, hr_eq]; exact mul_le_mul_of_nonneg_left hG0p_abs (by dsimp [r]; positivity)
    dsimp only [robinKerDxx, C₂]
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hG2m hG2p)) hterm).trans_eq (by ring))
  have h3 : |robinKerDxxx ε β x y t| ≤ C₃ * B := by
    have hterm : |(β / ε) * (-(β / (2 * ε)) ^ 3 * halfLineHeatMode ε (-β) (-(x + y)) t -
        (β / (2 * ε)) ^ 2 * halfLineHeatKernel ε (x + y) t +
        (β / (2 * ε)) * gaussKer1 ε (x + y) t - gaussKer2 ε (x + y) t)| ≤
        (|β| / ε) * (r ^ 3 * (KE * B) + r ^ 2 * (K₀ * B) + r * (K₁ * B) + K₂ * B) := by
      rw [abs_mul, hβ_eq]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_))
        hG2p)) (by positivity)
      · rw [abs_mul, abs_neg, abs_pow, hr_eq]
        exact mul_le_mul_of_nonneg_left hE_le (by dsimp [r]; positivity)
      · rw [abs_mul, abs_pow, hr_eq]
        exact mul_le_mul_of_nonneg_left hG0p_abs (by dsimp [r]; positivity)
      · rw [abs_mul, hr_eq]; exact mul_le_mul_of_nonneg_left hG1p (by dsimp [r]; positivity)
    dsimp only [robinKerDxxx, C₃]
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hG3m hG3p)) hterm).trans_eq (by ring))
  exact ⟨h1.trans_eq (by dsimp [B]; ring), h2.trans_eq (by dsimp [B]; ring),
    h3.trans_eq (by dsimp [B]; ring)⟩

private lemma hasFDerivAt_of_partials_of_differentiableAt {g : ℝ × ℝ → ℝ} {x t fx ft : ℝ}
    (hg : DifferentiableAt ℝ g (x, t)) (hx : HasDerivAt (fun z ↦ g (z, t)) fx x)
    (ht : HasDerivAt (fun s ↦ g (x, s)) ft t) :
    HasFDerivAt g
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + ft • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
  refine hg.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have h1 : fderiv ℝ g (x, t) (1, 0) = fx := by
    have hd : HasDerivAt (fun z ↦ g (z, t)) (fderiv ℝ g (x, t) (1, 0)) x := by
      simpa [Function.comp_def] using
        hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    exact hd.unique hx
  have h2 : fderiv ℝ g (x, t) (0, 1) = ft := by
    have hd : HasDerivAt (fun s ↦ g (x, s)) (fderiv ℝ g (x, t) (0, 1)) t := by
      simpa [Function.comp_def] using
        hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    exact hd.unique ht
  rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; simp [mul_comm]

theorem constRobinSol_hasFDerivAt_on_box {ε β C₀ A₀ R t₁ t₂ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y))
    (hR : 0 < R) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let S : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo t₁ t₂
    (∀ q ∈ S, HasFDerivAt (Function.uncurry (constRobinSol ε β φ))
      ((∫ y in Ioi (0 : ℝ), robinKerDx ε β q.1 y q.2 * φ y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ y in Ioi (0 : ℝ), ε * robinKerDxx ε β q.1 y q.2 * φ y) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) q) ∧
    (∀ q ∈ S, HasFDerivAt (fun r : ℝ × ℝ ↦ ∫ y in Ioi (0 : ℝ), robinKerDx ε β r.1 y r.2 * φ y)
      ((∫ y in Ioi (0 : ℝ), robinKerDxx ε β q.1 y q.2 * φ y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ y in Ioi (0 : ℝ), ε * robinKerDxxx ε β q.1 y q.2 * φ y) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) q) := by
  intro S
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hS_sub : S ⊆ univ ×ˢ Ioi 0 := fun ⟨_, t⟩ ⟨_, ht⟩ ↦ ⟨mem_univ _, lt_trans ht₁ ht.1⟩
  have hopen_ui : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have ht₂_pos : 0 < t₂ := lt_trans ht₁ ht₁₂
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hK_bd⟩ := robinKers_box_bounds (β := β) hε hR.le ht₁ ht₁₂.le
  let B_base : ℝ → ℝ := fun y ↦ (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2 + A₀ * |y|)
  have hB_int : Integrable B_base μ :=
    (integrable_pow_abs_mul_exp_neg (by positivity : 0 < (8 * ε * t₂)⁻¹) hA₀ 3).integrableOn
  have hKer_c3 : ∀ y : ℝ, ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ constRobinHeatKernel ε β p.1 y p.2)
      (univ ×ˢ Ioi 0) := fun y ↦ (constRobinHeatKernel_smooth_heat_robin hε β y).1
  have hKer_t : ∀ y x : ℝ, ∀ t > 0, HasDerivAt (fun s ↦ constRobinHeatKernel ε β x y s)
      (ε * robinKerDxx ε β x y t) t := fun y x t ht ↦ by
    have hs := (constRobinHeatKernel_smooth_heat_robin hε β y).2.1 x t ht
    have hdxx : deriv (fun z ↦ deriv (fun w ↦ constRobinHeatKernel ε β w y t) z) x =
        robinKerDxx ε β x y t := by
      rw [show (fun w ↦ deriv (fun r ↦ constRobinHeatKernel ε β r y t) w) =
          fun w ↦ robinKerDx ε β w y t from
          funext fun w ↦ (hasDerivAt_robinKer_x hε ht β w y).1.deriv]
      exact (hasDerivAt_robinKer_x hε ht β x y).2.1.deriv
    have hs1 := hs.1
    rwa [hs.2.2.2, hdxx] at hs1
  have hF_bd : ∀ {C : ℝ} {K : ℝ × ℝ → ℝ → ℝ}, 0 ≤ C →
      (∀ q ∈ S, ∀ y ≥ 0, |K q y| ≤ C * (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2)) →
      ∀ᵐ y ∂μ, ∀ q ∈ S, |K q y * φ y| ≤ (C * C₀) * B_base y := by
    intro C K _ hK; filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy q hq
    rw [abs_mul]
    calc |K q y| * |φ y| ≤ (C * (1 + |y|) ^ 3 * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2)) *
            (C₀ * Real.exp (A₀ * y)) := mul_le_mul (hK q hq y hy.le) (hφ_bd y hy.le)
              (abs_nonneg _) (by positivity)
      _ = (C * C₀) * B_base y := by dsimp only [B_base]; rw [abs_of_pos hy, Real.exp_add]; ring
  have hbd_dx : ∀ q ∈ S, ∀ y ≥ 0, |robinKerDx ε β q.1 y q.2| ≤ _ := fun q hq y hy ↦
    (hK_bd (abs_lt.mpr hq.1).le hy hq.2.1.le hq.2.2.le).1
  have hbd_dxx : ∀ q ∈ S, ∀ y ≥ 0, |robinKerDxx ε β q.1 y q.2| ≤ _ := fun q hq y hy ↦
    (hK_bd (abs_lt.mpr hq.1).le hy hq.2.1.le hq.2.2.le).2.1
  have hbd_dxxx : ∀ q ∈ S, ∀ y ≥ 0, |robinKerDxxx ε β q.1 y q.2| ≤ _ := fun q hq y hy ↦
    (hK_bd (abs_lt.mpr hq.1).le hy hq.2.1.le hq.2.2.le).2.2
  have hmeas : ∀ {K : ℝ × ℝ → ℝ → ℝ}, (∀ q ∈ S, Continuous (fun y ↦ K q y)) →
      ∀ q ∈ S, AEStronglyMeasurable (fun y ↦ K q y * φ y) μ := fun hK q hq ↦
    ((hK q hq).continuousOn.mul (hφ_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi
  have hp1 := hasFDerivAt_integral_of_partials
    (F := fun r y ↦ constRobinHeatKernel ε β r.1 y r.2 * φ y)
    (Fx := fun q y ↦ robinKerDx ε β q.1 y q.2 * φ y)
    (Ft := fun q y ↦ ε * robinKerDxx ε β q.1 y q.2 * φ y)
    hS (hB_int.const_mul (C₁ * C₀)) (hB_int.const_mul (ε * C₂ * C₀))
    (hmeas (K := fun q y ↦ constRobinHeatKernel ε β q.1 y q.2)
      fun q _ ↦ continuous_constRobinHeatKernel_y ε β q.1 q.2)
    (fun q hq ↦ constRobinSol_integrableOn hε hC₀ hA₀ hφ_cont hφ_bd q.1 (hS_sub hq).2)
    (hmeas (K := fun q y ↦ robinKerDx ε β q.1 y q.2)
      fun q _ ↦ (continuous_robinKers_y ε β q.1 q.2).1)
    (hmeas (K := fun q y ↦ ε * robinKerDxx ε β q.1 y q.2)
      fun q _ ↦ continuous_const.mul (continuous_robinKers_y ε β q.1 q.2).2.1)
    (hF_bd hC₁ hbd_dx) (by
      filter_upwards [hF_bd hC₂ hbd_dxx] with y hy q hq
      rw [show ε * robinKerDxx ε β q.1 y q.2 * φ y = ε * (robinKerDxx ε β q.1 y q.2 * φ y)
        by ring, abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hy q hq) hε.le).trans_eq (by ring))
    (ae_of_all _ fun y q hq ↦ by
      have hq_ui := hS_sub hq
      have hf := hasFDerivAt_of_partials_of_differentiableAt
        (((hKer_c3 y q hq_ui).contDiffAt (hopen_ui.mem_nhds hq_ui)).differentiableAt (by norm_num))
        (hasDerivAt_robinKer_x hε hq_ui.2 β q.1 y).1 (hKer_t y q.1 q.2 hq_ui.2)
      exact (hf.mul_const (φ y)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]; ring))
  have hF₂_int : ∀ q ∈ S, Integrable (fun y ↦ robinKerDx ε β q.1 y q.2 * φ y) μ := fun q hq ↦
    (hB_int.const_mul (C₁ * C₀)).mono'
      (hmeas (K := fun r y ↦ robinKerDx ε β r.1 y r.2)
        (fun r _ ↦ (continuous_robinKers_y ε β r.1 r.2).1) q hq)
      (by filter_upwards [hF_bd hC₁ hbd_dx] with y hy; rw [Real.norm_eq_abs]; exact hy q hq)
  have hp2 := hasFDerivAt_integral_of_partials
    (F := fun r y ↦ robinKerDx ε β r.1 y r.2 * φ y)
    (Fx := fun q y ↦ robinKerDxx ε β q.1 y q.2 * φ y)
    (Ft := fun q y ↦ ε * robinKerDxxx ε β q.1 y q.2 * φ y)
    hS (hB_int.const_mul (C₂ * C₀)) (hB_int.const_mul (ε * C₃ * C₀))
    (hmeas (K := fun q y ↦ robinKerDx ε β q.1 y q.2)
      fun q _ ↦ (continuous_robinKers_y ε β q.1 q.2).1) hF₂_int
    (hmeas (K := fun q y ↦ robinKerDxx ε β q.1 y q.2)
      fun q _ ↦ (continuous_robinKers_y ε β q.1 q.2).2.1)
    (hmeas (K := fun q y ↦ ε * robinKerDxxx ε β q.1 y q.2)
      fun q _ ↦ continuous_const.mul (continuous_robinKers_y ε β q.1 q.2).2.2)
    (hF_bd hC₂ hbd_dxx) (by
      filter_upwards [hF_bd hC₃ hbd_dxxx] with y hy q hq
      rw [show ε * robinKerDxxx ε β q.1 y q.2 * φ y = ε * (robinKerDxxx ε β q.1 y q.2 * φ y)
        by ring, abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hy q hq) hε.le).trans_eq (by ring))
    (ae_of_all _ fun y q hq ↦ by
      have hq_ui := hS_sub hq
      let Φ : ℝ × ℝ → ℝ := fun p ↦ constRobinHeatKernel ε β p.1 y p.2
      have hc3 := (hKer_c3 y q hq_ui).contDiffAt (hopen_ui.mem_nhds hq_ui)
      have hc2 : ContDiffAt ℝ 2 Φ q := hc3.of_le (by norm_num)
      have hdf_diff : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
        (hc3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
      have hfx_eq : ∀ {z s : ℝ}, 0 < s → robinKerDx ε β z y s = fderiv ℝ Φ (z, s) (1, 0) :=
        fun {z s} hs ↦ by
          have hdr := ((hKer_c3 y (z, s) ⟨mem_univ _, hs⟩).contDiffAt
            (hopen_ui.mem_nhds ⟨mem_univ _, hs⟩)).differentiableAt (by norm_num)
          exact (hasDerivAt_robinKer_x hε hs β z y).1.unique (by
            simpa [Function.comp_def, Φ] using hdr.hasFDerivAt.comp_hasDerivAt z
              ((hasDerivAt_id' z).prodMk (hasDerivAt_const z s)))
      have hdiff_dx : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ robinKerDx ε β r.1 y r.2) q :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp q
          hdf_diff).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen_ui.mem_nhds hq_ui) fun r hr ↦ hfx_eq hr.2)
      have ht_dx : HasDerivAt (fun s ↦ robinKerDx ε β q.1 y s)
          (ε * robinKerDxxx ε β q.1 y q.2) q.2 := by
        have hz_ev : ∀ z : ℝ, fderiv ℝ Φ (z, q.2) (0, 1) = ε * robinKerDxx ε β z y q.2 :=
          fun z ↦ by
            have hdr := ((hKer_c3 y (z, q.2) ⟨mem_univ _, hq_ui.2⟩).contDiffAt
              (hopen_ui.mem_nhds ⟨mem_univ _, hq_ui.2⟩)).differentiableAt (by norm_num)
            have ht : HasDerivAt (fun s ↦ Φ (z, s)) (fderiv ℝ Φ (z, q.2) (0, 1)) q.2 := by
              simpa [Function.comp_def, Φ] using hdr.hasFDerivAt.comp_hasDerivAt q.2
                ((hasDerivAt_const q.2 z).prodMk (hasDerivAt_id' q.2))
            exact ht.unique (hKer_t y z q.2 hq_ui.2)
        have h1 : HasDerivAt (fun z ↦ ε * robinKerDxx ε β z y q.2)
            (fderiv ℝ (fderiv ℝ Φ) q (1, 0) (0, 1)) q.1 := by
          have h1_raw := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q
            hdf_diff.hasFDerivAt).comp_hasDerivAt (f := fun z ↦ (z, q.2)) q.1
            ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
          simpa [Function.comp_def, hz_ev] using h1_raw
        have hval : fderiv ℝ (fderiv ℝ Φ) q (0, 1) (1, 0) = ε * robinKerDxxx ε β q.1 y q.2 := by
          rw [(hc2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]
          exact h1.unique ((hasDerivAt_robinKer_x hε hq_ui.2 β q.1 y).2.2.const_mul ε)
        have h2 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q
          hdf_diff.hasFDerivAt).comp_hasDerivAt (f := fun s ↦ (q.1, s)) q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
        refine (by simpa [Function.comp_def, hval] using h2 :
            HasDerivAt _ _ q.2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq_ui.2) fun s hs ↦ hfx_eq hs)
      have hf := hasFDerivAt_of_partials_of_differentiableAt hdiff_dx
        (hasDerivAt_robinKer_x hε hq_ui.2 β q.1 y).2.1 ht_dx
      exact (hf.mul_const (φ y)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]; ring))
  exact ⟨fun q hq ↦ (hp1 q hq).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hS.mem_nhds hq) fun r hr ↦ constRobinSol_of_pos (hS_sub hr).2),
    hp2⟩

/-- Interior regularity, linear heat equation `w_t = ε w_{xx}`, and exact Robin boundary
condition `2 ε w_x(0+, t) + β w(0, t) = 0` for `constRobinSol`. -/
theorem constRobinSol_smooth_heat_robin {ε β C₀ A₀ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y)) :
    (∀ x : ℝ, ∀ t > 0,
      HasDerivAt (fun s ↦ constRobinSol ε β φ x s)
        (deriv (fun s ↦ constRobinSol ε β φ x s) t) t ∧
      HasDerivAt (fun z ↦ constRobinSol ε β φ z t)
        (deriv (fun z ↦ constRobinSol ε β φ z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ constRobinSol ε β φ w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ constRobinSol ε β φ w t) z) x) x ∧
      deriv (fun s ↦ constRobinSol ε β φ x s) t =
        ε * deriv (fun z ↦ deriv (fun w ↦ constRobinSol ε β φ w t) z) x) ∧
    (∀ t > 0,
      HasDerivWithinAt (fun z ↦ constRobinSol ε β φ z t)
        (-(β / (2 * ε)) * constRobinSol ε β φ 0 t) (Ici 0) 0 ∧
      2 * ε * derivWithin (fun z ↦ constRobinSol ε β φ z t) (Ici 0) 0 +
        β * constRobinSol ε β φ 0 t = 0) := by
  constructor
  · intro x t ht
    obtain ⟨hp1, hp2⟩ := constRobinSol_hasFDerivAt_on_box (β := β) hε hC₀ hA₀ hφ_cont hφ_bd
      (by positivity : 0 < |x| + 1) (by positivity : 0 < t / 2) (by linarith : t / 2 < t + 1)
    have hxt : (x, t) ∈ Ioo (-(|x| + 1)) (|x| + 1) ×ˢ Ioo (t / 2) (t + 1) :=
      ⟨⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩, ⟨by linarith, by linarith⟩⟩
    have h1 := hasDerivAt_prod_partials (hp1 (x, t) hxt)
    have h2 := hasDerivAt_prod_partials (hp2 (x, t) hxt)
    dsimp only [Function.uncurry] at h1
    have hdxx : HasDerivAt (fun z ↦ deriv (fun w ↦ constRobinSol ε β φ w t) z)
        (∫ y in Ioi (0 : ℝ), robinKerDxx ε β x y t * φ y) x :=
      h2.1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxt.1) fun z hz ↦
        ((hasDerivAt_prod_partials (hp1 (z, t) ⟨hz, hxt.2⟩)).1 :
          HasDerivAt (fun w ↦ constRobinSol ε β φ w t) _ z).deriv)
    have hpde : deriv (fun s ↦ constRobinSol ε β φ x s) t =
        ε * deriv (fun z ↦ deriv (fun w ↦ constRobinSol ε β φ w t) z) x := by
      rw [h1.2.deriv, hdxx.deriv, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
    exact ⟨h1.2.deriv ▸ h1.2, h1.1.deriv ▸ h1.1, hdxx.deriv ▸ hdxx, hpde⟩
  · intro t ht
    obtain ⟨hp1, _⟩ := constRobinSol_hasFDerivAt_on_box (β := β) hε hC₀ hA₀ hφ_cont hφ_bd
      one_pos (by positivity : 0 < t / 2) (by linarith : t / 2 < t + 1)
    have hx0 := (hasDerivAt_prod_partials (hp1 (0, t)
      ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)).1
    dsimp only [Function.uncurry] at hx0
    have hbc_pt : ∀ y : ℝ, robinKerDx ε β 0 y t * φ y =
        -(β / (2 * ε)) * (constRobinHeatKernel ε β 0 y t * φ y) := fun y ↦ by
      have hker_bc := (constRobinHeatKernel_smooth_heat_robin hε β y).2.2 t ht
      rw [(hasDerivAt_robinKer_x hε ht β 0 y).1.deriv] at hker_bc
      have hid : robinKerDx ε β 0 y t = -(β / (2 * ε)) * constRobinHeatKernel ε β 0 y t :=
        mul_left_cancel₀ (by positivity : 2 * ε ≠ 0) (by
          linarith [show 2 * ε * (-(β / (2 * ε)) * constRobinHeatKernel ε β 0 y t) =
            -(β * constRobinHeatKernel ε β 0 y t) by field_simp [hε.ne']])
      rw [hid]; ring
    rw [show (∫ y in Ioi (0 : ℝ), robinKerDx ε β 0 y t * φ y) =
        -(β / (2 * ε)) * constRobinSol ε β φ 0 t from by
      rw [constRobinSol_of_pos ht, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hbc_pt)] at hx0
    have hdw := hx0.hasDerivWithinAt (s := Ici 0)
    refine ⟨hdw, ?_⟩
    rw [hdw.derivWithin (uniqueDiffWithinAt_Ici 0)]; field_simp [hε.ne']; ring

end Papers.arxiv_2408_08748
