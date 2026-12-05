module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.JacobianComparison

/-!
# Random Perturbation Score-Difference Bound (Lemma `lem:random`)

Formalizes the global log-density shift bound (`neg_log_tildeDensity_shift_le`), the global
score growth bound (`norm_tildeScore_le_global_of_neg_log_density`), the second-order Gaussian
Taylor remainder bound (`integral_tildeScore_taylor_rem_sq_le`), and Lemma `lem:random`
(`eq:lemma-random-claim`) in `arXiv:2410.23285v3` under standard Lean axioms.

## Main declarations

* `neg_log_tildeDensity_shift_le`
* `norm_tildeScore_le_global_of_neg_log_density`
* `integral_tildeScore_taylor_rem_sq_le`
* `integral_random_perturbation_sq_le`, `lemma_random`

## Formalization notes

See `Papers/arxiv-2410.23285/README.md` (`## Formalization Notes`) regarding the index typo in the
printed first term of `proof-lemma.tex` (`s_t^\star` and `J_t` in place of `s_{t-1}^\star` and
`J_{t-1}`), which is corrected to `tildeScore` and `tildeJacobian` at `tauMid` here.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

section GlobalShiftAndScore

private lemma sq_add_sq_bound {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

private lemma sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b ^ 2) ≤ √a + b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sqrt_nonneg a, Real.mul_self_sqrt ha]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma basic_params {d T : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hτ : τ ∈ Set.Ioo 0 1) :
    0 < τ ∧ (0 : ℝ) < T ∧ (1 : ℝ) ≤ T ∧ (1 : ℝ) ≤ d ∧ 1 / 2 ≤ Real.log T :=
  ⟨hτ.1, by positivity, by exact_mod_cast (by omega : 1 ≤ T), by exact_mod_cast hd,
    log_ge_half hT⟩

/-- Global log-density shift bound from a single reference point `x`: if
`-log p̃_τ(x) ≤ θ d log T` and `T^(-c) ≤ τ`, then every `y` obeys
`-log p̃_τ(y) ≤ ((c + 6) θ + ‖y - x‖² / (τ d log T)) d log T`. -/
theorem neg_log_tildeDensity_shift_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T)
    (y : EuclideanSpace ℝ (Fin d)) :
    -Real.log (tildeDensity P₀ τ y) ≤
      ((c + 6) * θ + ‖y - x‖ ^ 2 / (τ * d * Real.log T)) * d * Real.log T := by
  obtain ⟨hτ0, hT_pos, hT_ge1, hd1, hlog⟩ := basic_params hd hT hτ
  have hdlog_pos : 0 < (d : ℝ) * Real.log T := by positivity
  set Z₀ : ℝ := ∫ x₀, postWeight τ x x₀ ∂P₀
  have hZ₀_pos : 0 < Z₀ := integral_postWeight_pos P₀ hτ0 x
  have hZ_eq : Z₀ = (2 * π * τ) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ x := by
    rw [tildeDensity_eq_integral_gaussian P₀ hτ x]; simp_rw [← postWeight_def]
    dsimp only [Z₀]
    rw [← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      ← Real.rpow_add (by positivity : 0 < 2 * π * τ), add_neg_cancel, Real.rpow_zero, one_mul]
  have hZ₀_lb : (T : ℝ) ^ (-((c / 2 + 1) * θ * d)) ≤ Z₀ := by
    have hden_lb : (T : ℝ) ^ (-(θ * d)) ≤ tildeDensity P₀ τ x := by
      rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log (tildeDensity_pos P₀ hτ x), Real.exp_le_exp]
      nlinarith
    have h2piτ : (T : ℝ) ^ (-c) ≤ 2 * π * τ :=
      hτ_lb.trans (le_mul_of_one_le_left hτ0.le (by linarith [Real.pi_gt_three]))
    have hpre_lb : (T : ℝ) ^ (-(c / 2 * θ * d)) ≤ (2 * π * τ) ^ ((d : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hT_ge1
        (by nlinarith [mul_nonneg hc (Nat.cast_nonneg d)] : -(c / 2 * θ * d) ≤ -(c / 2 * d))
      have h2 : (T : ℝ) ^ (-(c / 2 * d)) = ((T : ℝ) ^ (-c)) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
      exact h1.trans (h2 ▸ Real.rpow_le_rpow (by positivity) h2piτ (by positivity))
    rw [hZ_eq, show -((c / 2 + 1) * θ * d) = -(c / 2 * θ * d) + -(θ * d) by ring,
      Real.rpow_add hT_pos]
    exact mul_le_mul hpre_lb hden_lb (by positivity) (by positivity)
  set R : ℝ := √((c + 4) * θ * d * τ * Real.log T)
  have hR_sq : R ^ 2 = (c + 4) * θ * d * τ * Real.log T := Real.sq_sqrt (by positivity)
  set G : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R}
  have hG_meas : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hint_x : Integrable (fun x₀ ↦ postWeight τ x x₀) P₀ := integrable_postWeight P₀ hτ0 x
  have hGc_le : ∫ x₀ in Gᶜ, postWeight τ x x₀ ∂P₀ ≤ (1 / 2) * Z₀ := by
    have hpt : ∀ x₀ ∈ Gᶜ, postWeight τ x x₀ ≤ (1 / 2) * Z₀ := fun x₀ hx₀ ↦ by
      have hgt : R < ‖x - √(1 - τ) • x₀‖ := not_le.mp hx₀
      have hsq : R ^ 2 < ‖x - √(1 - τ) • x₀‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
      have harg : -‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ) ≤
          -((c / 2 + 2) * θ * d * Real.log T) := by
        have hR_div : R ^ 2 / (2 * τ) = (c / 2 + 2) * θ * d * Real.log T := by
          rw [hR_sq]; field_simp [hτ0.ne']; ring
        rw [neg_div, neg_le_neg_iff, ← hR_div]
        exact div_le_div_of_nonneg_right hsq.le (by positivity)
      have hexp : postWeight τ x x₀ ≤ (T : ℝ) ^ (-((c / 2 + 2) * θ * d)) := by
        rw [postWeight_def]; refine (Real.exp_le_exp.mpr harg).trans_eq ?_
        rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
      have hθd : (1 : ℝ) ≤ θ * d := by nlinarith
      have hhalf : (T : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, one_div, inv_le_inv₀ hT_pos zero_lt_two]; exact_mod_cast hT
      have hpow : (T : ℝ) ^ (-((c / 2 + 2) * θ * d)) ≤
          (1 / 2) * (T : ℝ) ^ (-((c / 2 + 1) * θ * d)) := by
        have hex : (T : ℝ) ^ (-((c / 2 + 2) * θ * d)) ≤
            (T : ℝ) ^ (-((c / 2 + 1) * θ * d) + (-1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
        rw [Real.rpow_add hT_pos] at hex
        exact hex.trans ((mul_le_mul_of_nonneg_left hhalf (by positivity)).trans_eq (mul_comm _ _))
      exact hexp.trans (hpow.trans (mul_le_mul_of_nonneg_left hZ₀_lb (by norm_num)))
    refine (setIntegral_mono_on hint_x.integrableOn (integrable_const _).integrableOn
      hG_meas.compl hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm (P₀.real Gᶜ)]
    exact mul_le_of_le_one_right (by positivity)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hG_ge : (1 / 2) * Z₀ ≤ ∫ x₀ in G, postWeight τ x x₀ ∂P₀ := by
    have hsum := integral_add_compl hG_meas hint_x
    change (∫ x₀ in G, postWeight τ x x₀ ∂P₀) +
      (∫ x₀ in Gᶜ, postWeight τ x x₀ ∂P₀) = Z₀ at hsum
    linarith
  set B : ℝ := ‖y - x‖ ^ 2 / τ + (c + 4) * θ * d * Real.log T
  have hG_y : Real.exp (-B) * ((1 / 2) * Z₀) ≤ ∫ x₀, postWeight τ y x₀ ∂P₀ := by
    have hint_y : Integrable (fun x₀ ↦ postWeight τ y x₀) P₀ := integrable_postWeight P₀ hτ0 y
    have hpt : ∀ x₀ ∈ G, Real.exp (-B) * postWeight τ x x₀ ≤ postWeight τ y x₀ := fun x₀ hx₀ ↦ by
      have hv : ‖x - √(1 - τ) • x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₀ 2
      have hsq : ‖y - √(1 - τ) • x₀‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * R ^ 2 := by
        have hsplit : y - √(1 - τ) • x₀ = (y - x) + (x - √(1 - τ) • x₀) := by abel
        rw [hsplit]; linarith [sq_add_sq_bound (y - x) (x - √(1 - τ) • x₀)]
      have harg : -B ≤ -‖y - √(1 - τ) • x₀‖ ^ 2 / (2 * τ) := by
        have hdiv : (2 * ‖y - x‖ ^ 2 + 2 * R ^ 2) / (2 * τ) = B := by
          dsimp only [B]; rw [hR_sq]; field_simp [hτ0.ne']
        rw [neg_div, neg_le_neg_iff, ← hdiv]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      calc Real.exp (-B) * postWeight τ x x₀
          ≤ Real.exp (-B) * 1 := mul_le_mul_of_nonneg_left
              (postWeight_le_one hτ0 x x₀) (Real.exp_pos _).le
        _ ≤ postWeight τ y x₀ := by rw [mul_one, postWeight_def]; exact Real.exp_le_exp.mpr harg
    have hmono := setIntegral_mono_on (hint_x.const_mul (Real.exp (-B))).integrableOn
      hint_y.integrableOn hG_meas hpt
    rw [integral_const_mul] at hmono
    have hle_univ : ∫ x₀ in G, postWeight τ y x₀ ∂P₀ ≤ ∫ x₀, postWeight τ y x₀ ∂P₀ :=
      setIntegral_le_integral hint_y (ae_of_all _ fun x₀ ↦ (postWeight_pos τ y x₀).le)
    calc Real.exp (-B) * ((1 / 2) * Z₀) ≤ Real.exp (-B) * ∫ x₀ in G, postWeight τ x x₀ ∂P₀ :=
          mul_le_mul_of_nonneg_left hG_ge (Real.exp_pos _).le
      _ ≤ ∫ x₀ in G, postWeight τ y x₀ ∂P₀ := hmono
      _ ≤ ∫ x₀, postWeight τ y x₀ ∂P₀ := hle_univ
  have hdens_ge : (1 / 2) * Real.exp (-B) * tildeDensity P₀ τ x ≤ tildeDensity P₀ τ y := by
    rw [tildeDensity_eq_integral_gaussian P₀ hτ x, tildeDensity_eq_integral_gaussian P₀ hτ y]
    simp_rw [← postWeight_def]
    calc (1 / 2) * Real.exp (-B) * ((2 * π * τ) ^ (-(d : ℝ) / 2) * Z₀)
        = (2 * π * τ) ^ (-(d : ℝ) / 2) * (Real.exp (-B) * ((1 / 2) * Z₀)) := by ring
      _ ≤ (2 * π * τ) ^ (-(d : ℝ) / 2) * ∫ x₀, postWeight τ y x₀ ∂P₀ :=
          mul_le_mul_of_nonneg_left hG_y (by positivity)
  have hlog_ge := Real.log_le_log
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos (-B))) (tildeDensity_pos P₀ hτ x)) hdens_ge
  rw [Real.log_mul (mul_pos (by norm_num) (Real.exp_pos (-B))).ne'
      (tildeDensity_pos P₀ hτ x).ne',
    Real.log_mul (by norm_num) (Real.exp_pos (-B)).ne', Real.log_exp, one_div, Real.log_inv]
    at hlog_ge
  have hlog2 : Real.log 2 ≤ θ * d * Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    nlinarith [mul_le_mul hθ hd1 zero_le_one (by linarith)]
  have hB_eq : B = (‖y - x‖ ^ 2 / (τ * d * Real.log T) + (c + 4) * θ) * d * Real.log T := by
    dsimp only [B]; field_simp [hτ0.ne', hdlog_pos.ne']
  linarith [hB_eq]

/-- Global score norm growth bound from `-log p̃_τ(x) ≤ θ d log T` and `T^(-c) ≤ τ`. -/
theorem norm_tildeScore_le_global_of_neg_log_density {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖tildeScore P₀ τ y‖ ≤
      (√(2 * c + 6) + 2 * √8) * (√((c + 6) * θ * d * Real.log T / τ) + ‖y - x‖ / τ) := by
  have hτ0 : 0 < τ := hτ.1
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hdlog_pos : 0 < (d : ℝ) * Real.log T := by positivity
  set θ_y : ℝ := (c + 6) * θ + ‖y - x‖ ^ 2 / (τ * d * Real.log T)
  have hθ_y : 1 ≤ θ_y := by
    have h1 : 0 ≤ ‖y - x‖ ^ 2 / (τ * d * Real.log T) := by positivity
    dsimp only [θ_y]; nlinarith
  have hbd := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ_y hτ hτ_lb
    (neg_log_tildeDensity_shift_le P₀ hd hT hc hθ hτ hτ_lb hx y)
  have harg : θ_y * d * Real.log T / τ =
      (c + 6) * θ * d * Real.log T / τ + (‖y - x‖ / τ) ^ 2 := by
    dsimp only [θ_y]; field_simp [hτ0.ne', hdlog_pos.ne']
  rw [harg] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left
    (sqrt_add_sq_le (by positivity) (div_nonneg (norm_nonneg _) hτ0.le)) (by positivity))

end GlobalShiftAndScore

section TaylorRemainder

private lemma taylor_rem_good_ball_bound {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ δ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ) (hδ_nn : 0 ≤ δ)
    (hδ_small : δ * (4 * √(c + 3)) ≤ (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * τ / 2))
    {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : -Real.log (tildeDensity P₀ τ y₀) ≤ θ * d * Real.log T)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 4 * √(c + 3) * √(d * Real.log T)) :
    let M₃ := (2 * c + 6) ^ ((3 : ℝ) / 2) + (1 + (Nat.factorial 3 : ℝ)) * 8 ^ ((3 : ℝ) / 2)
    let C_DJ := 8 * M₃ * 2 ^ ((3 : ℝ) / 2)
    ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ -
        δ • (tildeJacobian P₀ τ y₀ z)‖ ≤
      C_DJ * (θ * d * Real.log T) ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * δ ^ 2 * ‖z‖ ^ 2 := by
  intro M₃ C_DJ
  have hτ0 : 0 < τ := hτ.1
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  set h : EuclideanSpace ℝ (Fin d) := δ • z
  have hh_norm : ‖h‖ = δ * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hδ_nn]
  have hh_small : ‖h‖ ≤ (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * d * τ * Real.log T / 2) := by
    calc ‖h‖ = δ * ‖z‖ := hh_norm
      _ ≤ δ * (4 * √(c + 3) * √(d * Real.log T)) := mul_le_mul_of_nonneg_left hz hδ_nn
      _ = (δ * (4 * √(c + 3))) * √(d * Real.log T) := by ring
      _ ≤ ((2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * τ / 2)) * √(d * Real.log T) :=
          mul_le_mul_of_nonneg_right hδ_small (Real.sqrt_nonneg _)
      _ = (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * d * τ * Real.log T / 2) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          congr 2; ring
  set B_J : ℝ := C_DJ * (θ * d * Real.log T) ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2)
  have hBJ_nn : 0 ≤ B_J := by dsimp only [B_J]; positivity
  have hfderiv_bd : ∀ u ∈ Metric.closedBall y₀ ‖h‖,
      ‖fderiv ℝ (tildeJacobian P₀ τ) u‖ ≤ B_J := fun u hu ↦ by
    have hu_ball : ‖u - y₀‖ ≤
        (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * d * τ * Real.log T / 2) :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu : ‖u - y₀‖ ≤ ‖h‖).trans hh_small
    have hu_dens := neg_log_tildeDensity_ball_le P₀ hd hT hc hθ hτ hτ_lb hy₀ hu_ball
    have hmom3 := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc (by linarith : 1 ≤ 2 * θ)
      hτ hτ_lb hu_dens 3
    have hmom3_eq : M₃ * (2 * θ * d * τ * Real.log T) ^ ((3 : ℝ) / 2) =
        M₃ * 2 ^ ((3 : ℝ) / 2) * (θ * d * Real.log T) ^ ((3 : ℝ) / 2) * τ ^ ((3 : ℝ) / 2) := by
      have h1 : (2 * θ * d * τ * Real.log T) ^ ((3 : ℝ) / 2) =
          (2 : ℝ) ^ ((3 : ℝ) / 2) * ((θ * d * Real.log T) ^ ((3 : ℝ) / 2) * τ ^ ((3 : ℝ) / 2)) := by
        rw [show 2 * θ * d * τ * Real.log T = 2 * ((θ * d * Real.log T) * τ) by ring,
          Real.mul_rpow zero_le_two (by positivity),
          Real.mul_rpow (by positivity) hτ0.le]
      rw [h1]; ring
    have hτ_pow : τ⁻¹ ^ 3 * τ ^ ((3 : ℝ) / 2) = τ ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast τ⁻¹ 3, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le,
        ← Real.rpow_add hτ0]; congr 1; ring
    refine ContinuousLinearMap.opNorm_le_bound _ hBJ_nn fun v ↦ ?_
    have h3 := (norm_fderiv_tildeJacobian_le P₀ hτ u v).trans
      (mul_le_mul_of_nonneg_left hmom3 (by positivity))
    calc ‖fderiv ℝ (tildeJacobian P₀ τ) u v‖
        ≤ 8 * τ⁻¹ ^ 3 * ‖v‖ * (M₃ * (2 * θ * d * τ * Real.log T) ^ ((3 : ℝ) / 2)) := h3
      _ = (8 * M₃ * 2 ^ ((3 : ℝ) / 2) * (θ * d * Real.log T) ^ ((3 : ℝ) / 2) *
            (τ⁻¹ ^ 3 * τ ^ ((3 : ℝ) / 2))) * ‖v‖ := by rw [hmom3_eq]; ring
      _ = B_J * ‖v‖ := by rw [hτ_pow]
  have hjac_diff : ∀ u ∈ Metric.closedBall y₀ ‖h‖,
      ‖tildeJacobian P₀ τ u - tildeJacobian P₀ τ y₀‖ ≤ B_J * ‖h‖ := fun u hu ↦ by
    have hcvx := convex_closedBall y₀ ‖h‖
    have hy0_mem : y₀ ∈ Metric.closedBall y₀ ‖h‖ := Metric.mem_closedBall_self (norm_nonneg h)
    have hdiff : ∀ w ∈ Metric.closedBall y₀ ‖h‖, DifferentiableAt ℝ (tildeJacobian P₀ τ) w :=
      fun w _ ↦ (contDiff_tildeJacobian P₀ hτ).differentiable (by simp) w
    have hmvt := hcvx.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_bd hy0_mem hu
    exact hmvt.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hBJ_nn)
  set φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ tildeScore P₀ τ u - (tildeJacobian P₀ τ y₀) u
  have hφ_has (u : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt φ (tildeJacobian P₀ τ u - tildeJacobian P₀ τ y₀) u := by
    have h1 := ((contDiff_tildeScore P₀ hτ).differentiable (by simp) u).hasFDerivAt
    rw [← tildeJacobian_def] at h1
    exact h1.sub (tildeJacobian P₀ τ y₀).hasFDerivAt
  have hmvt2 : ‖φ (y₀ + h) - φ y₀‖ ≤ (B_J * ‖h‖) * ‖(y₀ + h) - y₀‖ :=
    (convex_closedBall y₀ ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ (hφ_has u).differentiableAt)
      (fun u hu ↦ by rw [(hφ_has u).fderiv]; exact hjac_diff u hu)
      (Metric.mem_closedBall_self (norm_nonneg h))
      (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hrem_eq : φ (y₀ + h) - φ y₀ =
      tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ - δ • (tildeJacobian P₀ τ y₀ z) := by
    dsimp only [φ, h]; rw [map_add, map_smul]; abel
  rw [← hrem_eq]; refine hmvt2.trans_eq ?_
  rw [add_sub_cancel_left, hh_norm]; dsimp only [B_J]; ring

private lemma taylor_rem_global_bound {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ δ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ τ)
    {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : -Real.log (tildeDensity P₀ τ y₀) ≤ θ * d * Real.log T)
    (z : EuclideanSpace ℝ (Fin d)) :
    let K_s := √(2 * c + 6) + 2 * √8
    let C_tail := 2 * K_s * √(c + 6) + 2 * K_s + (2 * K_s + (2 * c + 32))
    ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ - δ • (tildeJacobian P₀ τ y₀ z)‖ ^ 2 ≤
      2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c * (1 + ‖z‖ ^ 2) := by
  intro K_s C_tail
  obtain ⟨hτ0, hT_pos, hT_ge1, hd1, hlog⟩ := basic_params hd hT hτ
  have hdlog_ge : (1 / 2 : ℝ) ≤ θ * d * Real.log T := by
    nlinarith [mul_le_mul hθ hd1 zero_le_one (by linarith)]
  have hsqrt_le : √(θ * d * Real.log T) ≤ 2 * (θ * d * Real.log T) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hτ_inv : τ⁻¹ ≤ (T : ℝ) ^ c := by
    calc τ⁻¹ ≤ ((T : ℝ) ^ (-c))⁻¹ := inv_anti₀ (by positivity) hτ_lb
      _ = (T : ℝ) ^ c := by rw [← Real.rpow_neg hT_pos.le, neg_neg]
  have hsqrt_τ_inv : (√τ)⁻¹ ≤ (T : ℝ) ^ (c / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ0.le, show -(1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2) by ring,
      Real.rpow_mul hτ0.le, Real.rpow_neg_one,
      show c / 2 = c * (1 / 2 : ℝ) by ring, Real.rpow_mul hT_pos.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hτ0.le) hτ_inv (by norm_num)
  have hTc_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ (c / 2) := Real.one_le_rpow hT_ge1 (by positivity)
  have hdiv_τ_inv (A : ℝ) (hA : 0 ≤ A) : √(A / τ) = √A * (√τ)⁻¹ := by
    rw [Real.sqrt_div hA, div_eq_mul_inv]
  have hsc_y := norm_tildeScore_le_global_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hy₀
    (y₀ + δ • z)
  have hsc_0 := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hy₀
  have hjac_0 := opNorm_tildeJacobian_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hy₀
  have ht1 : ‖tildeScore P₀ τ (y₀ + δ • z)‖ ≤
      2 * K_s * √(c + 6) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) +
      2 * K_s * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖ := by
    have hnorm_δz : ‖y₀ + δ • z - y₀‖ / τ ≤ ‖z‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_nn]
      calc δ * ‖z‖ / τ = (δ / τ) * ‖z‖ := by ring
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ((div_le_one hτ0).mpr hδ_le) (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    have h1 : √((c + 6) * θ * d * Real.log T / τ) ≤
        2 * √(c + 6) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) := by
      rw [hdiv_τ_inv _ (by positivity), show (c + 6) * θ * d * Real.log T =
        (c + 6) * (θ * d * Real.log T) by ring, Real.sqrt_mul (by positivity)]
      calc √(c + 6) * √(θ * d * Real.log T) * (√τ)⁻¹
          ≤ √(c + 6) * (2 * (θ * d * Real.log T)) * (T : ℝ) ^ (c / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hsqrt_τ_inv
              (by positivity) (by positivity)
        _ = 2 * √(c + 6) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) := by ring
    have h2 : ‖z‖ ≤ 2 * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖ := by
      have h12 : 1 ≤ 2 * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) := by nlinarith
      nlinarith [norm_nonneg z]
    have hKs_nn : 0 ≤ K_s := by dsimp only [K_s]; positivity
    calc ‖tildeScore P₀ τ (y₀ + δ • z)‖
        ≤ K_s * (√((c + 6) * θ * d * Real.log T / τ) + ‖y₀ + δ • z - y₀‖ / τ) := hsc_y
      _ ≤ K_s * (2 * √(c + 6) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) +
            2 * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 (hnorm_δz.trans h2)) hKs_nn
      _ = _ := by ring
  have ht2 : ‖tildeScore P₀ τ y₀‖ ≤ 2 * K_s * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) := by
    rw [hdiv_τ_inv _ (by positivity)] at hsc_0
    have hKs_nn : 0 ≤ K_s := by dsimp only [K_s]; positivity
    calc ‖tildeScore P₀ τ y₀‖ ≤ K_s * (√(θ * d * Real.log T) * (√τ)⁻¹) := hsc_0
      _ ≤ K_s * (2 * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_le hsqrt_τ_inv (by positivity) (by positivity)) hKs_nn
      _ = _ := by ring
  have ht3 : ‖δ • (tildeJacobian P₀ τ y₀ z)‖ ≤
      (2 * c + 32) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hδ_nn]
    have h1 := (tildeJacobian P₀ τ y₀).le_opNorm z
    have h2 : δ * ‖tildeJacobian P₀ τ y₀ z‖ ≤ (2 * c + 32) * (θ * d * Real.log T) * ‖z‖ := by
      calc δ * ‖tildeJacobian P₀ τ y₀ z‖
          ≤ τ * (((2 * c + 32) * (θ * d * Real.log T) / τ) * ‖z‖) :=
            mul_le_mul hδ_le (h1.trans (mul_le_mul_of_nonneg_right hjac_0 (norm_nonneg z)))
              (norm_nonneg _) hτ0.le
        _ = (2 * c + 32) * (θ * d * Real.log T) * ‖z‖ := by field_simp [hτ0.ne']
    calc δ * ‖tildeJacobian P₀ τ y₀ z‖
        ≤ (2 * c + 32) * (θ * d * Real.log T) * ‖z‖ := h2
      _ ≤ (2 * c + 32) * (θ * d * Real.log T) * ‖z‖ * (T : ℝ) ^ (c / 2) :=
          le_mul_of_one_le_right (by positivity) hTc_ge1
      _ = (2 * c + 32) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖ := by ring
  have hnorm_sum : ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ -
      δ • (tildeJacobian P₀ τ y₀ z)‖ ≤
      C_tail * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * (1 + ‖z‖) := by
    have htri : ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ -
        δ • (tildeJacobian P₀ τ y₀ z)‖ ≤
        ‖tildeScore P₀ τ (y₀ + δ • z)‖ + ‖tildeScore P₀ τ y₀‖ +
          ‖δ • (tildeJacobian P₀ τ y₀ z)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    calc ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ - δ • (tildeJacobian P₀ τ y₀ z)‖
        ≤ ‖tildeScore P₀ τ (y₀ + δ • z)‖ + ‖tildeScore P₀ τ y₀‖ +
            ‖δ • (tildeJacobian P₀ τ y₀ z)‖ := htri
      _ ≤ C_tail * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * (1 + ‖z‖) := by
          have hpos1 :
              0 ≤ (2 * K_s + (2 * c + 32)) * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) := by
            positivity
          have hpos2 : 0 ≤ (2 * K_s * √(c + 6) + 2 * K_s) *
              (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * ‖z‖ := by
            positivity
          linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have h1z : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - ‖z‖)]
  have hT_sq : ((T : ℝ) ^ (c / 2)) ^ 2 = (T : ℝ) ^ c := by
    rw [← Real.rpow_natCast ((T : ℝ) ^ (c / 2)) 2, ← Real.rpow_mul hT_pos.le]; congr 1; ring
  calc ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ - δ • (tildeJacobian P₀ τ y₀ z)‖ ^ 2
      ≤ (C_tail * (θ * d * Real.log T) * (T : ℝ) ^ (c / 2) * (1 + ‖z‖)) ^ 2 := hsq
    _ = C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * ((T : ℝ) ^ (c / 2)) ^ 2 * (1 + ‖z‖) ^ 2 := by
        ring
    _ ≤ C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c * (2 * (1 + ‖z‖ ^ 2)) := by
        rw [hT_sq]; exact mul_le_mul_of_nonneg_left h1z (by positivity)
    _ = 2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c * (1 + ‖z‖ ^ 2) := by ring

private lemma integrable_one_add_norm_sq_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hbd (z : EuclideanSpace ℝ (Fin d)) : (1 + ‖z‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 4) := by
    nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 2 * (1 + ‖z‖ ^ 4))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussian d 4)).const_mul 2
  exact hint_rhs.mono'
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖z‖ ^ 2) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd z)

private lemma integral_one_add_norm_sq_sq_stdGaussian_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ z : EuclideanSpace ℝ (Fin d), (1 + ‖z‖ ^ 2) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 130 * (d : ℝ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 2 * (1 + ‖z‖ ^ 4))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussian d 4)).const_mul 2
  have h1 : ∫ z, (1 + ‖z‖ ^ 2) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ z, 2 * (1 + ‖z‖ ^ 4) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integral_mono (integrable_one_add_norm_sq_sq_stdGaussian d) hint_rhs fun z ↦ by
      nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hm4 : ∫ z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 64 * (d : ℝ) ^ 2 := by
    refine (moment_norm_stdGaussian_le d (k := 4) (by norm_num)).trans_eq ?_
    norm_num [show (8 : ℝ) ^ (2 : ℝ) = (8 : ℝ) ^ (2 : ℕ) from Real.rpow_natCast 8 2,
      Real.rpow_natCast]
  have h_eq : ∫ z, 2 * (1 + ‖z‖ ^ 4) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 * (1 + ∫ z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    rw [integral_const_mul,
      integral_add (integrable_const 1) (integrable_norm_pow_stdGaussian d 4),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [h_eq] at h1
  nlinarith [show (1 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]

private lemma tail_integral_one_add_norm_sq_le {d T : ℕ} {c : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) :
    let G_Z : Set (EuclideanSpace ℝ (Fin d)) :=
      {z | ‖z‖ ≤ 4 * √(c + 3) * √(d * Real.log T)}
    ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      131 * d * (T : ℝ) ^ (-(2 * c + 5)) := by
  intro G_Z
  set K := 4 * √(c + 3)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hGZ_meas : MeasurableSet G_Z := measurableSet_le measurable_norm measurable_const
  have hprob_tail : (stdGaussian (EuclideanSpace ℝ (Fin d))).real G_Zᶜ ≤
      (T : ℝ) ^ (-(4 * c + 10)) := by
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hch := stdGaussian_norm_gt_le_exp d (T := T) (by omega) (K := K) hK_nn
    have hset : G_Zᶜ = {z : EuclideanSpace ℝ (Fin d) | K * √(d * Real.log T) < ‖z‖} := by
      ext z; simp [G_Z, K]
    have harg : -(K ^ 2 / 4) * d * Real.log T + d ≤ -(4 * c + 10) * Real.log T := by
      have hK2 : K ^ 2 / 4 = 4 * c + 12 := by
        dsimp only [K]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hK2]
      have hd_le : (d : ℝ) ≤ 2 * d * Real.log T := by nlinarith
      have h_nonneg : 0 ≤ (4 * c + 10) * Real.log T := by positivity
      have hc_le : (4 * c + 10) * Real.log T ≤ (4 * c + 10) * d * Real.log T := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 h_nonneg]
      linarith
    have hreal : (stdGaussian (EuclideanSpace ℝ (Fin d))).real G_Zᶜ ≤
        Real.exp (-(K ^ 2 / 4) * d * Real.log T + d) := by
      rw [hset, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hch
    exact hreal.trans ((Real.exp_le_exp.mpr harg).trans_eq
      (by rw [Real.rpow_def_of_pos hT_pos, mul_comm]))
  set A : ℝ := (T : ℝ) ^ (-(2 * c + 5)) / d
  have hA_pos : 0 < A := by positivity
  have h_amgm (z : EuclideanSpace ℝ (Fin d)) :
      1 + ‖z‖ ^ 2 ≤ A * (1 + ‖z‖ ^ 2) ^ 2 + (4 * A)⁻¹ := by
    have hmul : 2 * (√A * (1 + ‖z‖ ^ 2)) * (2 * √A)⁻¹ = 1 + ‖z‖ ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
    have hA1 : (√A * (1 + ‖z‖ ^ 2)) ^ 2 = A * (1 + ‖z‖ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]
    have hA2 : ((2 * √A)⁻¹) ^ 2 = (4 * A)⁻¹ := by
      rw [inv_pow, mul_pow, Real.sq_sqrt hA_pos.le]; ring
    nlinarith [sq_nonneg (√A * (1 + ‖z‖ ^ 2) - (2 * √A)⁻¹)]
  have hint_z2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const 1).add (integrable_norm_pow_stdGaussian d 2)
  have hint_z4 := integrable_one_add_norm_sq_sq_stdGaussian d
  have hint_rhs : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ A * (1 + ‖z‖ ^ 2) ^ 2 + (4 * A)⁻¹)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (hint_z4.const_mul A).add (integrable_const (4 * A)⁻¹)
  have hmono := setIntegral_mono_on hint_z2.integrableOn hint_rhs.integrableOn
    hGZ_meas.compl fun z _ ↦ h_amgm z
  rw [integral_add ((hint_z4.const_mul A).integrableOn)
    (integrable_const (4 * A)⁻¹).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  have hterm1 : A * ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      130 * d * (T : ℝ) ^ (-(2 * c + 5)) := by
    have hle : ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        ∫ z, (1 + ‖z‖ ^ 2) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      setIntegral_le_integral hint_z4 (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc A * ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ A * (130 * (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hle.trans (integral_one_add_norm_sq_sq_stdGaussian_le hd))
            hA_pos.le
      _ = 130 * d * (T : ℝ) ^ (-(2 * c + 5)) := by dsimp only [A]; field_simp
  have hterm2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real G_Zᶜ * (4 * A)⁻¹ ≤
      (1 / 4) * d * (T : ℝ) ^ (-(2 * c + 5)) := by
    have hinv : (4 * A)⁻¹ = (d : ℝ) / 4 * (T : ℝ) ^ (2 * c + 5) := by
      dsimp only [A]; rw [Real.rpow_neg hT_pos.le]; field_simp
    have hexp : (T : ℝ) ^ (-(4 * c + 10)) * (T : ℝ) ^ (2 * c + 5) =
        (T : ℝ) ^ (-(2 * c + 5)) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real G_Zᶜ * (4 * A)⁻¹
        ≤ (T : ℝ) ^ (-(4 * c + 10)) * ((d : ℝ) / 4 * (T : ℝ) ^ (2 * c + 5)) := by
          rw [hinv]; exact mul_le_mul_of_nonneg_right hprob_tail (by positivity)
      _ = (d : ℝ) / 4 * ((T : ℝ) ^ (-(4 * c + 10)) * (T : ℝ) ^ (2 * c + 5)) := by ring
      _ = (1 / 4) * d * (T : ℝ) ^ (-(2 * c + 5)) := by rw [hexp]; ring
  have hdT_nn : 0 ≤ (d : ℝ) * (T : ℝ) ^ (-(2 * c + 5)) := by positivity
  linarith

/-- Second-order Taylor remainder `L^2` expectation bound under a standard Gaussian perturbation
`y₀ + δ Z`, `Z ~ N(0, I_d)`. -/
theorem integral_tildeScore_taylor_rem_sq_le {c : ℝ} (hc : 0 ≤ c) :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {θ τ δ : ℝ} (_hd : 1 ≤ d) (_hT : 2 ≤ T) (_hθ : 1 ≤ θ)
      (_hτ : τ ∈ Set.Ioo 0 1) (_hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
      (_hδ_le : δ ≤ τ) (_hδ_inv : (T : ℝ)⁻¹ ≤ δ / τ)
      (_hδ_small : δ * (4 * √(c + 3)) ≤ (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * τ / 2))
      {y₀ : EuclideanSpace ℝ (Fin d)}
      (_hy₀ : -Real.log (tildeDensity P₀ τ y₀) ≤ θ * d * Real.log T),
      Integrable (fun z ↦ ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ -
          δ • (tildeJacobian P₀ τ y₀ z)‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ z, ‖tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ -
          δ • (tildeJacobian P₀ τ y₀ z)‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        C * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
  set K := 4 * √(c + 3)
  set M₃ := (2 * c + 6) ^ ((3 : ℝ) / 2) + (1 + (Nat.factorial 3 : ℝ)) * 8 ^ ((3 : ℝ) / 2)
  set C_DJ := 8 * M₃ * 2 ^ ((3 : ℝ) / 2)
  set K_s := √(2 * c + 6) + 2 * √8
  set C_tail := 2 * K_s * √(c + 6) + 2 * K_s + (2 * K_s + (2 * c + 32))
  set C : ℝ := 256 * C_DJ ^ 2 + 2096 * C_tail ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {d T} P₀ _ {θ τ δ} hd hT hθ hτ hτ_lb hδ_le hδ_inv hδ_small {y₀} hy₀ ↦ ?_⟩
  obtain ⟨hτ0, hT_pos, hT_ge1, hd1, hlog⟩ := basic_params hd hT hτ
  have hδ_nn : 0 ≤ δ := by
    have h1 : (0 : ℝ) < δ / τ := lt_of_lt_of_le (by positivity) hδ_inv
    exact (mul_pos h1 hτ0).le.trans_eq (div_mul_cancel₀ δ hτ0.ne')
  set rem : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    tildeScore P₀ τ (y₀ + δ • z) - tildeScore P₀ τ y₀ - δ • (tildeJacobian P₀ τ y₀ z)
  have hrem_cont : Continuous rem :=
    (((contDiff_tildeScore P₀ hτ).continuous.comp (continuous_const.add
      (continuous_id.const_smul δ))).sub continuous_const).sub
      ((tildeJacobian P₀ τ y₀).continuous.const_smul δ)
  have hglob : ∀ z, ‖rem z‖ ^ 2 ≤
      2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c * (1 + ‖z‖ ^ 2) :=
    fun z ↦ taylor_rem_global_bound P₀ hd hT hc hθ hτ hτ_lb hδ_nn hδ_le hy₀ z
  have hint_z2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const 1).add (integrable_norm_pow_stdGaussian d 2)
  have hint_rem : Integrable (fun z ↦ ‖rem z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (hint_z2.const_mul (2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c)).mono'
      (hrem_cont.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hglob z)
  refine ⟨hint_rem, ?_⟩
  set G_Z : Set (EuclideanSpace ℝ (Fin d)) := {z | ‖z‖ ≤ K * √(d * Real.log T)}
  have hGZ_meas : MeasurableSet G_Z := measurableSet_le measurable_norm measurable_const
  have hint_good : ∫ z in G_Z, ‖rem z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      256 * C_DJ ^ 2 * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
    have hpt : ∀ z ∈ G_Z, ‖rem z‖ ^ 2 ≤
        C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * τ ^ (-3 : ℝ) * δ ^ 4 * ‖z‖ ^ 4 := fun z hz ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (taylor_rem_good_ball_bound P₀ hd hT hc hθ hτ hτ_lb hδ_nn hδ_small hy₀ hz) 2
      have hsq1 : ((θ * d * Real.log T) ^ ((3 : ℝ) / 2)) ^ 2 = (θ * d * Real.log T) ^ 3 :=
        rpow_three_halves_sq (by positivity)
      have hsq2 : (τ ^ (-(3 : ℝ) / 2)) ^ 2 = τ ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast (τ ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul hτ0.le]; norm_num
      refine h1.trans_eq ?_
      dsimp only [C_DJ, M₃] at h1 ⊢
      calc (C_DJ * (θ * d * Real.log T) ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * δ ^ 2 * ‖z‖ ^ 2) ^ 2
          = C_DJ ^ 2 * ((θ * d * Real.log T) ^ ((3 : ℝ) / 2)) ^ 2 *
              (τ ^ (-(3 : ℝ) / 2)) ^ 2 * δ ^ 4 * ‖z‖ ^ 4 := by ring
        _ = C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * τ ^ (-3 : ℝ) * δ ^ 4 * ‖z‖ ^ 4 := by
            rw [hsq1, hsq2]
    have hmono := setIntegral_mono_on hint_rem.integrableOn
      ((integrable_norm_pow_stdGaussian d 4).const_mul
        (C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * τ ^ (-3 : ℝ) * δ ^ 4)).integrableOn
      hGZ_meas hpt
    rw [integral_const_mul] at hmono
    have hz4_le : ∫ z in G_Z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        64 * (d : ℝ) ^ 2 := by
      have h1 : ∫ z in G_Z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
          ∫ z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        setIntegral_le_integral (integrable_norm_pow_stdGaussian d 4)
          (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)
      have h2 := moment_norm_stdGaussian_le d (k := 4) (by norm_num)
      have h64 : ((2 * (4 : ℕ) : ℝ) ^ ((4 : ℕ) / 2 : ℝ) * (d : ℝ) ^ ((4 : ℕ) / 2 : ℝ)) =
          64 * (d : ℝ) ^ 2 := by
        norm_num [show (8 : ℝ) ^ (2 : ℝ) = (8 : ℝ) ^ (2 : ℕ) from Real.rpow_natCast 8 2,
          Real.rpow_natCast]
      exact h1.trans (h2.trans_eq h64)
    have hτ_δ : τ ^ (-3 : ℝ) * δ ^ 4 ≤ (δ / τ) ^ 4 := by
      have h_eq : τ ^ (-3 : ℝ) * δ ^ 4 = τ * (δ / τ) ^ 4 := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ0.le, Real.rpow_natCast,
          div_pow]; field_simp [hτ0.ne']
      rw [h_eq]; exact mul_le_of_le_one_left (by positivity) hτ.2.le
    have hlog2 : 1 ≤ 4 * Real.log T ^ 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.log T ^ 2 := pow_le_pow_left₀ (by norm_num) hlog 2
      linarith
    have hmul_pos : 0 ≤ C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 := by positivity
    calc ∫ z in G_Z, ‖rem z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * τ ^ (-3 : ℝ) * δ ^ 4 *
            ∫ z in G_Z, ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := hmono
      _ ≤ C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * (τ ^ (-3 : ℝ) * δ ^ 4) * (64 * (d : ℝ) ^ 2) := by
          rw [mul_assoc (C_DJ ^ 2 * (θ * d * Real.log T) ^ 3)]
          exact mul_le_mul_of_nonneg_left hz4_le (by positivity)
      _ ≤ C_DJ ^ 2 * (θ * d * Real.log T) ^ 3 * (δ / τ) ^ 4 * (64 * (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_δ hmul_pos) (by positivity)
      _ = 64 * C_DJ ^ 2 * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) ^ 5 * Real.log T ^ 3 * 1) := by ring
      _ ≤ 64 * C_DJ ^ 2 * θ ^ 3 * (δ / τ) ^ 4 *
            ((d : ℝ) ^ 5 * Real.log T ^ 3 * (4 * Real.log T ^ 2)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2 (by positivity)) (by positivity)
      _ = 256 * C_DJ ^ 2 * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by ring
  have hint_tail : ∫ z in G_Zᶜ, ‖rem z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      2096 * C_tail ^ 2 * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
    have hint_z2_tail : ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        131 * d * (T : ℝ) ^ (-(2 * c + 5)) :=
      tail_integral_one_add_norm_sq_le hd hT hc
    have hmono_rem := setIntegral_mono_on hint_rem.integrableOn
      (hint_z2.const_mul (2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c)).integrableOn
      hGZ_meas.compl fun z _ ↦ hglob z
    rw [integral_const_mul] at hmono_rem
    have hT_pow : (T : ℝ) ^ c * (T : ℝ) ^ (-(2 * c + 5)) ≤ (δ / τ) ^ 4 := by
      have h1 : (T : ℝ) ^ c * (T : ℝ) ^ (-(2 * c + 5)) = (T : ℝ) ^ (-(c + 5)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have h2 : (T : ℝ) ^ (-(c + 5)) ≤ (T : ℝ) ^ (-(4 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num; linarith)
      have h3 : (T : ℝ) ^ (-(4 : ℕ) : ℝ) = ((T : ℝ)⁻¹) ^ 4 := by
        rw [Real.rpow_neg hT_pos.le, Real.rpow_natCast, inv_pow]
      rw [h1]; exact h2.trans (h3 ▸ pow_le_pow_left₀ (by positivity) hδ_inv 4)
    have hdeg : (θ * d * Real.log T) ^ 2 * d ≤ 8 * θ ^ 3 * ((d : ℝ) * Real.log T) ^ 5 := by
      have hθ_pow : θ ^ 2 ≤ θ ^ 3 := pow_le_pow_right₀ hθ (by norm_num)
      have hd_pow : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 := pow_le_pow_right₀ hd1 (by norm_num)
      have hl_pow : Real.log T ^ 2 ≤ 8 * Real.log T ^ 5 := by
        have h3 : (1 / 8 : ℝ) ≤ Real.log T ^ 3 :=
          (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hlog 3
        have h1 : 1 ≤ 8 * Real.log T ^ 3 := by linarith
        calc Real.log T ^ 2 = Real.log T ^ 2 * 1 := (mul_one _).symm
          _ ≤ Real.log T ^ 2 * (8 * Real.log T ^ 3) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = 8 * Real.log T ^ 5 := by ring
      calc (θ * d * Real.log T) ^ 2 * d
          = θ ^ 2 * (d : ℝ) ^ 3 * Real.log T ^ 2 := by ring
        _ ≤ θ ^ 3 * (d : ℝ) ^ 5 * (8 * Real.log T ^ 5) :=
            mul_le_mul (mul_le_mul hθ_pow hd_pow (by positivity) (by positivity)) hl_pow
              (by positivity) (by positivity)
        _ = 8 * θ ^ 3 * ((d : ℝ) * Real.log T) ^ 5 := by ring
    have hC_nn : 0 ≤ 2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (Real.rpow_nonneg hT_pos.le _)
    calc ∫ z in G_Zᶜ, ‖rem z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ 2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c *
            ∫ z in G_Zᶜ, (1 + ‖z‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := hmono_rem
      _ ≤ 2 * C_tail ^ 2 * (θ * d * Real.log T) ^ 2 * (T : ℝ) ^ c *
            (131 * d * (T : ℝ) ^ (-(2 * c + 5))) :=
          mul_le_mul_of_nonneg_left hint_z2_tail hC_nn
      _ = 262 * C_tail ^ 2 * ((θ * d * Real.log T) ^ 2 * d) *
            ((T : ℝ) ^ c * (T : ℝ) ^ (-(2 * c + 5))) := by ring
      _ ≤ 262 * C_tail ^ 2 * (8 * θ ^ 3 * ((d : ℝ) * Real.log T) ^ 5) * (δ / τ) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdeg (mul_nonneg (by norm_num) (sq_nonneg _)))
            hT_pow (by positivity) (by positivity)
      _ = 2096 * C_tail ^ 2 * θ ^ 3 * (δ / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by ring
  rw [← integral_add_compl hGZ_meas hint_rem]
  exact (add_le_add hint_good hint_tail).trans_eq (by dsimp only [C]; ring)

end TaylorRemainder

section LemmaRandom

/-- Explicit smallness constant `randomSmall C₁ C₂` under which `lemma_random` holds. -/
private noncomputable def randomSmall (C₁ C₂ : ℝ) : ℝ :=
  min (16 * compConst C₁ C₂)⁻¹
    (1 / (64 * (√(2 * (2 * C₁ + 2) + 6) + 2 * √8) * √(2 * C₁ + 5) + 1))

private lemma randomSmall_pos {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 < randomSmall C₁ C₂ := by
  dsimp only [randomSmall]
  have h1 := compConst_pos hC₁ hC₂
  positivity

private lemma randomSmall_step_le {C₁ C₂ a c' θ' τ' : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc'_nn : 0 ≤ c') (hc' : c' ≤ 2 * C₁ + 2)
    (hθ' : 1 ≤ θ') (hτ' : τ' ∈ Set.Ioo 0 1)
    (hq' : (1 - a) / τ' ≤ 4 * randomSmall C₁ C₂) :
    (1 - a) * (4 * √(c' + 3)) ≤ (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * √(θ' * τ' / 2) := by
  have hc_small_pos : 0 < randomSmall C₁ C₂ := randomSmall_pos hC₁ hC₂
  have hτ'_le_sqrt : τ' ≤ √τ' := by
    conv_lhs => rw [← Real.sqrt_sq hτ'.1.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ'.1, hτ'.2])
  have hK_ub : 4 * √(c' + 3) ≤ 4 * √(2 * C₁ + 5) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
  have hKs_ub : √(2 * c' + 6) + 2 * √8 ≤ √(2 * (2 * C₁ + 2) + 6) + 2 * √8 :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl
  have hc_small_ub : randomSmall C₁ C₂ ≤
      (64 * (√(2 * (2 * C₁ + 2) + 6) + 2 * √8) * √(2 * C₁ + 5) + 1)⁻¹ := by
    have h1 := min_le_right (16 * compConst C₁ C₂)⁻¹
      (1 / (64 * (√(2 * (2 * C₁ + 2) + 6) + 2 * √8) * √(2 * C₁ + 5) + 1))
    simpa only [randomSmall, one_div] using h1
  have hden'_pos : 0 < √(2 * c' + 6) + 2 * √8 := by positivity
  have hrt_pos : 0 < √(2 * C₁ + 5) := by positivity
  have hinv_le : (64 * (√(2 * (2 * C₁ + 2) + 6) + 2 * √8) * √(2 * C₁ + 5) + 1)⁻¹ ≤
      (64 * (√(2 * c' + 6) + 2 * √8) * √(2 * C₁ + 5))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have hmul : 64 * (√(2 * c' + 6) + 2 * √8) * √(2 * C₁ + 5) ≤
        64 * (√(2 * (2 * C₁ + 2) + 6) + 2 * √8) * √(2 * C₁ + 5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKs_ub (by norm_num)) hrt_pos.le
    linarith
  have hprod_le : 4 * randomSmall C₁ C₂ * (4 * √(c' + 3)) ≤
      (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * √(1 / 2) := by
    have h12_sqrt : (1 / 2 : ℝ) ≤ √(1 / 2) := by
      conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc 4 * randomSmall C₁ C₂ * (4 * √(c' + 3))
        ≤ 4 * (64 * (√(2 * c' + 6) + 2 * √8) * √(2 * C₁ + 5))⁻¹ * (4 * √(2 * C₁ + 5)) := by
          gcongr; exact hc_small_ub.trans hinv_le
      _ = (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * (1 / 2) := by
          field_simp [hden'_pos.ne', hrt_pos.ne']; ring
      _ ≤ (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * √(1 / 2) := by gcongr
  have h_τ_eq : (1 - a) * (4 * √(c' + 3)) = ((1 - a) / τ') * (4 * √(c' + 3)) * τ' := by
    field_simp [hτ'.1.ne']
  have hsqrt_le_θτ : √(1 / 2) * √τ' ≤ √(θ' * τ' / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ'.1])
  calc (1 - a) * (4 * √(c' + 3))
      = ((1 - a) / τ') * (4 * √(c' + 3)) * τ' := h_τ_eq
    _ ≤ (4 * randomSmall C₁ C₂ * (4 * √(c' + 3))) * √τ' :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq' (by positivity)) hτ'_le_sqrt hτ'.1.le
          (by positivity)
    _ ≤ ((2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * √(1 / 2)) * √τ' :=
        mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)
    _ = (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * (√(1 / 2) * √τ') := by ring
    _ ≤ (2 * (√(2 * c' + 6) + 2 * √8))⁻¹ * √(θ' * τ' / 2) := by gcongr

/-- Pointwise-in-`x` form of Lemma `lem:random` (`eq:lemma-random-claim`) at any point `x`
with `-log p̃_{τ_t}(x) ≤ C₂ d log T`. -/
theorem integral_random_perturbation_sq_le (C₀ C₁ C₂ : ℝ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ c_small > 0, ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] (_hd : 1 ≤ d) (_hT : 2 ≤ T)
      (_hSmall : C₁ * d * Real.log T ^ 2 / T ≤ c_small)
      {t : ℕ} (_ht₁ : 2 ≤ t) (_ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
      (_hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T),
      let a := alpha T C₀ C₁ t
      let τ := tau T C₀ C₁ t
      let τm := tauMid T C₀ C₁ t
      let y := yStarMid P₀ T C₀ C₁ t x
      Integrable (fun z ↦ ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
          a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
          tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ z, ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
          a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
          tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        C * ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_nn : 0 ≤ C₁ := by linarith
  have hC₂_nn : 0 ≤ C₂ := by linarith
  set c₁ : ℝ := 2 * C₁ + 1; set c₂ : ℝ := 2 * C₁ + 2
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  obtain ⟨C_rem1, hCrem1_pos, hrem1⟩ := integral_tildeScore_taylor_rem_sq_le hc₁
  obtain ⟨C_rem2, hCrem2_pos, hrem2⟩ := integral_tildeScore_taylor_rem_sq_le hc₂
  obtain ⟨C_jac, hCjac_pos, hjac⟩ :=
    opNorm_alpha_rpow_tildeJacobian_yStarMid_sub_le C₀ C₁ C₂ hC₀ hC₁ hC₂
  set c_small : ℝ := randomSmall C₁ C₂
  set C : ℝ := 3 * (16 * C_rem2 * (2 * C₂) ^ 3 + C_rem1 * C₂ ^ 3 + 8 * C_jac ^ 2)
  have hc_small_pos : 0 < c_small := randomSmall_pos hC₁_nn hC₂_nn
  refine ⟨c_small, hc_small_pos, C, by positivity, ?_⟩
  intro d T P₀ _ hd hT hSmall t ht₁ ht₂ x hx a τ τm y
  have hSmall_cc : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹ :=
    hSmall.trans (min_le_left _ _)
  have hStep := step_le_of_small hd hT hC₁_nn hC₂_nn (by norm_num) hSmall_cc
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀_pos hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep ht₂
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨by linarith, hτm_lt.trans hτ.2⟩
  have hδ_le_τ : 1 - a ≤ τ := by
    have hq := (one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁).trans hStep
    rw [← tau_def, div_le_iff₀ hτ_pos] at hq; linarith
  have hδ_le_τm : 1 - a ≤ τm := by
    have hq := (one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁).trans hStep
    rw [← tau_def, div_le_iff₀ hτ_pos] at hq; linarith
  have hδ_inv : (T : ℝ)⁻¹ ≤ (1 - a) / τ := one_sub_alpha_div_tau_ge_inv_T hT hC₀ hC₁ hStep ht₁ ht₂
  have hδ_inv_m : (T : ℝ)⁻¹ ≤ (1 - a) / τm :=
    hδ_inv.trans (div_le_div_of_nonneg_left (sub_pos.mpr ha_lt).le hτm.1 hτm_lt.le)
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hSmall_step : C₁ * Real.log T / T ≤ 2 * c_small :=
    step_le_of_dlog_le hd hT hC₁_nn hSmall
  have hq_le : (1 - a) / τ ≤ 2 * c_small := by
    have h1 : (1 - a) / τ ≤ C₁ * Real.log T / T := by
      dsimp only [a, τ]; rw [tau_def]
      exact one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
    exact h1.trans hSmall_step
  have hy_dens := neg_log_tildeDensity_yStarMid_le P₀ hd hT hC₀ hC₁ hC₂ hSmall_cc ht₁ ht₂ hx
  have h1_sm : (1 - a) * (4 * √(c₁ + 3)) ≤ (2 * (√(2 * c₁ + 6) + 2 * √8))⁻¹ * √(C₂ * τ / 2) :=
    randomSmall_step_le hC₁_nn hC₂_nn hc₁ (by dsimp only [c₁]; linarith) hC₂ hτ
      (hq_le.trans (by linarith))
  have h2_sm : (1 - a) * (4 * √(c₂ + 3)) ≤
      (2 * (√(2 * c₂ + 6) + 2 * √8))⁻¹ * √((2 * C₂) * τm / 2) :=
    randomSmall_step_le hC₁_nn hC₂_nn hc₂ (by dsimp only [c₂]; linarith) (by linarith) hτm (by
      calc (1 - a) / τm ≤ 2 * ((1 - a) / τ) := by
            rw [mul_div_assoc', div_le_div_iff₀ hτm.1 hτ_pos]
            nlinarith [mul_le_mul_of_nonneg_left hτm_ge (by linarith : 0 ≤ 1 - a)]
        _ ≤ 4 * c_small := by linarith)
  obtain ⟨hint1, hbd1⟩ := hrem1 P₀ hd hT hC₂ hτ (tau_rpow_lb hT hC₀ hC₁ hStep t)
    hδ_le_τ hδ_inv h1_sm hx
  obtain ⟨hint2, hbd2⟩ := hrem2 P₀ hd hT (by linarith : 1 ≤ 2 * C₂) hτm
    (tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁) hδ_le_τm hδ_inv_m h2_sm hy_dens
  have hjac_pt := hjac P₀ hd hT hSmall_cc ht₁ ht₂ hx
  set r₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    tildeScore P₀ τm (y + (1 - a) • z) - tildeScore P₀ τm y -
      (1 - a) • (tildeJacobian P₀ τm y z)
  set r₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    tildeScore P₀ τ (x + (1 - a) • z) - tildeScore P₀ τ x -
      (1 - a) • (tildeJacobian P₀ τ x z)
  set r₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    (1 - a) • ((a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y - tildeJacobian P₀ τ x) z)
  have hdecomp (z : EuclideanSpace ℝ (Fin d)) :
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
        tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x =
      a ^ ((3 : ℝ) / 2) • r₁ z - r₂ z + r₃ z := by
    dsimp only [r₁, r₂, r₃]
    simp only [sub_apply, smul_apply, smul_sub]
    rw [smul_comm (1 - a) (a ^ ((3 : ℝ) / 2))]
    abel
  have hr3_bd (z : EuclideanSpace ℝ (Fin d)) :
      ‖r₃ z‖ ^ 2 ≤ C_jac ^ 2 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 4 * ‖z‖ ^ 2 := by
    have hnorm : ‖r₃ z‖ ≤ C_jac * ((1 - a) / τ) ^ 2 * ((d : ℝ) * Real.log T) ^ 2 * ‖z‖ := by
      rw [show r₃ z = (1 - a) • ((a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y -
          tildeJacobian P₀ τ x) z) from rfl, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ha_lt).le]
      have h1 := mul_le_mul_of_nonneg_left
        (((a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y - tildeJacobian P₀ τ x).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hjac_pt (norm_nonneg z))) (sub_pos.mpr ha_lt).le
      refine h1.trans_eq ?_; rw [← tau_def]; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  have hint3 : Integrable (fun z ↦ ‖r₃ z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((integrable_norm_pow_stdGaussian d 2).const_mul _).mono'
      ((Continuous.norm (by fun_prop : Continuous r₃)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr3_bd z)
  have hpt_sq (z : EuclideanSpace ℝ (Fin d)) :
      ‖a ^ ((3 : ℝ) / 2) • r₁ z - r₂ z + r₃ z‖ ^ 2 ≤
        3 * (‖r₁ z‖ ^ 2 + ‖r₂ z‖ ^ 2 + ‖r₃ z‖ ^ 2) := by
    have ha3 : a ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ha_pos.le ha_lt.le (by positivity)
    have hnorm : ‖a ^ ((3 : ℝ) / 2) • r₁ z - r₂ z + r₃ z‖ ≤ ‖r₁ z‖ + ‖r₂ z‖ + ‖r₃ z‖ := by
      have htri : ‖a ^ ((3 : ℝ) / 2) • r₁ z - r₂ z + r₃ z‖ ≤
          ‖a ^ ((3 : ℝ) / 2) • r₁ z‖ + ‖r₂ z‖ + ‖r₃ z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hsm : ‖a ^ ((3 : ℝ) / 2) • r₁ z‖ ≤ ‖r₁ z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
        exact mul_le_of_le_one_left (norm_nonneg _) ha3
      linarith
    have hsq3 : (‖r₁ z‖ + ‖r₂ z‖ + ‖r₃ z‖) ^ 2 ≤
        3 * (‖r₁ z‖ ^ 2 + ‖r₂ z‖ ^ 2 + ‖r₃ z‖ ^ 2) := by
      have h0 : 0 ≤ (‖r₁ z‖ - ‖r₂ z‖) ^ 2 + (‖r₁ z‖ - ‖r₃ z‖) ^ 2 + (‖r₂ z‖ - ‖r₃ z‖) ^ 2 := by
        positivity
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq3
  have hint_r1 : Integrable (fun z ↦ ‖r₁ z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hint2
  have hint_r2 : Integrable (fun z ↦ ‖r₂ z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hint1
  have hint_r12 : Integrable (fun z ↦ ‖r₁ z‖ ^ 2 + ‖r₂ z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hint_r1.add hint_r2
  have hint123 : Integrable (fun z ↦ ‖r₁ z‖ ^ 2 + ‖r₂ z‖ ^ 2 + ‖r₃ z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hint_r12.add hint3
  have hint_total : Integrable (fun z ↦ ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
      tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hcont : Continuous fun z ↦ ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
        tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x‖ ^ 2 := by
      refine (Continuous.norm ?_).pow 2
      exact (((((contDiff_tildeScore P₀ hτm).continuous.comp (continuous_const.add
        (continuous_id.const_smul (1 - a)))).const_smul (a ^ ((3 : ℝ) / 2))).sub
        continuous_const).sub ((contDiff_tildeScore P₀ hτ).continuous.comp
        (continuous_const.add (continuous_id.const_smul (1 - a))))).add continuous_const
    exact (hint123.const_mul 3).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hdecomp z]; exact hpt_sq z)
  refine ⟨hint_total, ?_⟩
  have hmono_total : ∫ z, ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (y + (1 - a) • z) -
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm y -
      tildeScore P₀ τ (x + (1 - a) • z) + tildeScore P₀ τ x‖ ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      3 * ((∫ z, ‖r₁ z‖ ^ 2 ∂(stdGaussian _)) + (∫ z, ‖r₂ z‖ ^ 2 ∂(stdGaussian _)) +
        (∫ z, ‖r₃ z‖ ^ 2 ∂(stdGaussian _))) := by
    have h1 := integral_mono hint_total (hint123.const_mul 3) fun z ↦ by
      rw [hdecomp z]; exact hpt_sq z
    rw [integral_const_mul, integral_add hint_r12 hint3,
      integral_add hint_r1 hint_r2] at h1
    exact h1
  have hterm1_le : ∫ z, ‖r₁ z‖ ^ 2 ∂(stdGaussian _) ≤
      16 * C_rem2 * (2 * C₂) ^ 3 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
    have hdiv : ((1 - a) / τm) ^ 4 ≤ 16 * ((1 - a) / τ) ^ 4 := by
      have h_le : (1 - a) / τm ≤ 2 * ((1 - a) / τ) := by
        rw [mul_div_assoc', div_le_div_iff₀ hτm.1 hτ_pos]
        nlinarith [mul_le_mul_of_nonneg_left hτm_ge (by linarith : 0 ≤ 1 - a)]
      exact (pow_le_pow_left₀ (div_nonneg (sub_pos.mpr ha_lt).le hτm.1.le) h_le 4).trans_eq
        (by ring)
    calc ∫ z, ‖r₁ z‖ ^ 2 ∂(stdGaussian _)
        ≤ C_rem2 * (2 * C₂) ^ 3 * ((1 - a) / τm) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := hbd2
      _ ≤ C_rem2 * (2 * C₂) ^ 3 * (16 * ((1 - a) / τ) ^ 4) * ((d : ℝ) * Real.log T) ^ 5 := by
          gcongr
      _ = 16 * C_rem2 * (2 * C₂) ^ 3 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by ring
  have hterm3_le : ∫ z, ‖r₃ z‖ ^ 2 ∂(stdGaussian _) ≤
      8 * C_jac ^ 2 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
    have h1 := integral_mono hint3 ((integrable_norm_pow_stdGaussian d 2).const_mul _) hr3_bd
    rw [integral_const_mul] at h1
    have hm2 : ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 4 * d := by
      refine (moment_norm_stdGaussian_le d (k := 2) (by norm_num)).trans_eq ?_
      norm_num [show (4 : ℝ) ^ (1 : ℝ) = 4 from Real.rpow_one 4]
    have hd_le : (d : ℝ) ≤ 2 * (d * Real.log T) := by nlinarith
    calc ∫ z, ‖r₃ z‖ ^ 2 ∂(stdGaussian _)
        ≤ C_jac ^ 2 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 4 * (4 * d) :=
          h1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
      _ ≤ C_jac ^ 2 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 4 *
            (4 * (2 * (d * Real.log T))) := by gcongr
      _ = 8 * C_jac ^ 2 * ((1 - a) / τ) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by ring
  refine hmono_total.trans ?_
  rw [← tau_def T C₀ C₁ t]
  have hsum := add_le_add (add_le_add hterm1_le hbd1) hterm3_le
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp only [C]; ring)

/-- Lemma `lem:random` (`eq:lemma-random-claim`): second moment of the difference between the
score at `Y_t^{\star,\mathrm{mid}} + (1 - α_t) Z` and at `X_t + (1 - α_t) Z` on `E_t`. -/
theorem lemma_random (C₀ C₁ C₂ C₃ c_R : ℝ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ c_small > 0, ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] (_hd : 1 ≤ d) (_hT : 2 ≤ T)
      (_hSmall : C₁ * d * Real.log T ^ 2 / T ≤ c_small)
      {t : ℕ} (_ht₁ : 2 ≤ t) (_ht₂ : t ≤ T),
      let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
      let a := alpha T C₀ C₁ t
      let τ := tau T C₀ C₁ t
      let τm := tauMid T C₀ C₁ t
      let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
        E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
            a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1
      Integrable f ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian _)) ∧
      ∫ p, f p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian _)) ≤
        C * ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5 := by
  classical
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_nn : 0 ≤ C₁ := by linarith
  have hC₂_nn : 0 ≤ C₂ := by linarith
  obtain ⟨c_pt, hc_pt_pos, C, hC_pos, hpt⟩ :=
    integral_random_perturbation_sq_le C₀ C₁ C₂ hC₀ hC₁ hC₂
  set c_small : ℝ := min (16 * compConst C₁ C₂)⁻¹ c_pt
  have hcc_pos : 0 < compConst C₁ C₂ := compConst_pos hC₁_nn hC₂_nn
  refine ⟨c_small, lt_min (by positivity) hc_pt_pos, C, hC_pos,
    fun {d T} P₀ _ hd hT hSmall {t} ht₁ ht₂ ↦ ?_⟩
  intro E a τ τm f
  have hSmall_pt : C₁ * d * Real.log T ^ 2 / T ≤ c_pt := hSmall.trans (min_le_right _ _)
  have hSmall_cc : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹ :=
    hSmall.trans (min_le_left _ _)
  have hStep := step_le_of_small hd hT hC₁_nn hC₂_nn (by norm_num) hSmall_cc
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨by linarith [tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁, hτ.1],
      (tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂).trans hτ.2⟩
  set g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2) -
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
      tildeScore P₀ τ (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1‖ ^ 2
  have hg_cont : Continuous g := by
    have hy_cont : Continuous (yStarMid P₀ T C₀ C₁ t) := continuous_yStarMid P₀ hτ
    have hsτ_cont : Continuous (tildeScore P₀ τ) := (contDiff_tildeScore P₀ hτ).continuous
    have hsτm_cont : Continuous (tildeScore P₀ τm) := (contDiff_tildeScore P₀ hτm).continuous
    refine (Continuous.norm ?_).pow 2
    exact ((((hsτm_cont.comp ((hy_cont.comp continuous_fst).add
      (continuous_snd.const_smul (1 - a)))).const_smul (a ^ ((3 : ℝ) / 2))).sub
      ((hsτm_cont.comp (hy_cont.comp continuous_fst)).const_smul (a ^ ((3 : ℝ) / 2)))).sub
      (hsτ_cont.comp (continuous_fst.add (continuous_snd.const_smul (1 - a))))).add
      (hsτ_cont.comp continuous_fst)
  have hE_meas : MeasurableSet E := measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  have hf_eq : f = (E ×ˢ Set.univ).indicator g := funext fun p ↦ by
    by_cases hp : p.1 ∈ E
    · have hp_prod : p ∈ E ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hp, Set.mem_univ _⟩
      simp [f, g, Set.indicator_of_mem hp, Set.indicator_of_mem hp_prod]
    · have hp_prod : p ∉ E ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ hp h.1
      simp [f, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp_prod]
  have hf_meas : Measurable f := by
    rw [hf_eq]; exact hg_cont.measurable.indicator (hE_meas.prod MeasurableSet.univ)
  set B : ℝ := C * ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5
  have hB_nn : 0 ≤ B := by dsimp only [B]; rw [← tau_def]; positivity
  have hf_nn : ∀ x z, 0 ≤ f (x, z) := fun x z ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> positivity
  have hx_pt : ∀ x, Integrable (fun z ↦ f (x, z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ z, ‖f (x, z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ B := fun x ↦ by
    by_cases hx : x ∈ E
    · have hx_dens : -Real.log (tildeDensity P₀ τ x) ≤ C₂ * d * Real.log T :=
        ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x).mp hx).1
      obtain ⟨hint_x, hbd_x⟩ := hpt P₀ hd hT hSmall_pt ht₁ ht₂ hx_dens
      have hfx (z : EuclideanSpace ℝ (Fin d)) : f (x, z) = g (x, z) := by
        simp [f, g, Set.indicator_of_mem hx]
      simp_rw [hfx]
      refine ⟨hint_x, ?_⟩
      calc ∫ z, ‖g (x, z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
          = ∫ z, g (x, z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
            integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_of_nonneg (sq_nonneg _))
        _ ≤ B := hbd_x
    · have hfz (z : EuclideanSpace ℝ (Fin d)) : f (x, z) = 0 := by
        simp [f, Set.indicator_of_notMem hx]
      have hfx : (fun z ↦ f (x, z)) = fun _ ↦ (0 : ℝ) := funext hfz
      refine ⟨by rw [hfx]; exact integrable_zero _ _ _, ?_⟩
      simp [hfz, hB_nn]
  have hint_prod : Integrable f ((forwardLaw P₀ (alpha T C₀ C₁) t).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    rw [MeasureTheory.integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hx_pt x).1, ?_⟩
    refine Integrable.of_bound
      (hf_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable B
      (ae_of_all _ fun x ↦ ?_)
    have hint_nn : 0 ≤ ∫ z, ‖f (x, z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hint_nn]
    exact (hx_pt x).2
  refine ⟨hint_prod, ?_⟩
  rw [MeasureTheory.integral_prod f hint_prod]
  have hint_outer : Integrable (fun x ↦ ∫ z, f (x, z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (forwardLaw P₀ (alpha T C₀ C₁) t) := hint_prod.integral_prod_left
  calc ∫ x, ∫ z, f (x, z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
          ∂(forwardLaw P₀ (alpha T C₀ C₁) t)
      ≤ ∫ _x, B ∂(forwardLaw P₀ (alpha T C₀ C₁) t) := by
        refine integral_mono hint_outer (integrable_const B) fun x ↦ ?_
        calc ∫ z, f (x, z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
            = ∫ z, ‖f (x, z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
              integral_congr_ae (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (hf_nn x z)).symm)
          _ ≤ B := (hx_pt x).2
    _ = B := by simp

end LemmaRandom

end

end Papers.arxiv_2410_23285
