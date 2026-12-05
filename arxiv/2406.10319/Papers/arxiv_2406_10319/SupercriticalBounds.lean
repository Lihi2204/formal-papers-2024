module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.IntegralFormulas
public import Papers.arxiv_2406_10319.UniformSpacings
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.EdgeSplit
import Papers.arxiv_2406_10319.ExpectedCountBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supercritical Lower-Bound Step for Diagonal Stability Probabilities

Helper estimates for the supercritical direction Theorem 1(ii) of `arXiv:2406.10319`
(`\label{thm1}`, `main.tex` lines 515–563):

1. `prod_one_sub_ge_exp_cube`: cubic Taylor + Jensen 1D lower bound on the `y`-integral over
   `[0, 1]^n` conditioned on bounded `L_2` spacing norm `sumSqSpacing (x / s) ≤ 3 / n`.
2. `diagStabilityProb_supercritical_step`: per-`n` Feller-simplex lower bound showing
   `diagStabilityProb n (log^2 n / n) ≥ ((n - 1)!)⁻¹ * (exp (-8) * log 2 / 4) / log^3 n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-- Cube lower bound on the inner `y`-integral of `completeDiagKernel` under
`1 ≤ p₀ * ∑ x_j` and `sumSqSpacing (x / ∑ x_i) ≤ 3 / n`. -/
theorem prod_one_sub_ge_exp_cube {n : ℕ} (hn1 : 1 ≤ n) (p₀ : unitInterval)
    (hp0_pos : 0 < (p₀ : ℝ)) (hp0_sixth : (p₀ : ℝ) ≤ 1 / 6) {x : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1))
    (hs_ge : 1 ≤ (p₀ : ℝ) * ∑ j, x j)
    (hssq : sumSqSpacing (fun j ↦ x j / ∑ i, x i) ≤ 3 / (n : ℝ)) :
    Real.exp (-8) * ((∑ j, x j) ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * ∑ j, x j))) ^ n ≤
      (p₀ : ℝ) ^ n * ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j) := by
  let Cube : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  set s : ℝ := ∑ j : Fin n, x j
  have hs_pos : 0 < s := by
    by_contra h
    have hns : (p₀ : ℝ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p₀.2.1 (not_lt.mp h)
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hssq_x : ∑ i : Fin n, (x i) ^ 2 ≤ 3 / (n : ℝ) * s ^ 2 := by
    rw [sumSqSpacing_def] at hssq
    have hdiv_eq : ∑ j : Fin n, (x j / s) ^ 2 = (∑ j : Fin n, (x j) ^ 2) / s ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rwa [hdiv_eq, div_le_iff₀ (sq_pos_of_pos hs_pos)] at hssq
  let g : Fin n → ℝ → ℝ := fun _j t ↦
    Real.exp (-((p₀ : ℝ) * s * t) - 2 / (n : ℝ) * ((p₀ : ℝ) * s * t) ^ 2)
  have hcontG : Continuous fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j (y j) := by fun_prop
  have hcontF : Continuous fun y : Fin n → ℝ ↦
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j) := by fun_prop
  have hprod_lb : ∀ y ∈ Cube,
      ∏ j : Fin n, g j (y j) ≤
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j) := by
    intro y hy
    have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j)) =
        ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, (1 - (p₀ : ℝ) * x i * y j) := by
      have h1 : ∀ i : Fin n,
          ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j) =
            ∏ j : Fin n, if j ≠ i then 1 - (p₀ : ℝ) * x i * y j else 1 := fun i ↦ by
        rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
      have h2 : ∀ j : Fin n,
          ∏ i ∈ Finset.univ.erase j, (1 - (p₀ : ℝ) * x i * y j) =
            ∏ i : Fin n, if j ≠ i then 1 - (p₀ : ℝ) * x i * y j else 1 := fun j ↦ by
        rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext i; simp [ne_comm]) fun _ _ ↦ rfl
      simp_rw [h1, h2]
      exact Finset.prod_comm
    rw [hswap]
    refine Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    have hyj := hy j trivial
    have hprod_cub : ∏ i ∈ Finset.univ.erase j, Real.exp
        (-((p₀ : ℝ) * x i * y j) - ((p₀ : ℝ) * x i * y j) ^ 2 / 2 -
          ((p₀ : ℝ) * x i * y j) ^ 3) ≤
        ∏ i ∈ Finset.univ.erase j, (1 - (p₀ : ℝ) * x i * y j) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦
        exp_sub_sq_sub_cube_le_one_sub ⟨mul_nonneg (mul_nonneg p₀.2.1 (hx i trivial).1) hyj.1, ?_⟩
      have hxi := hx i trivial
      have hp_half : (p₀ : ℝ) ≤ 1 / 2 := by linarith
      exact (mul_le_of_le_one_right (mul_nonneg p₀.2.1 hxi.1) hyj.2).trans
        ((mul_le_of_le_one_right p₀.2.1 hxi.2).trans hp_half)
    refine le_trans ?_ hprod_cub
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_x : ∑ i ∈ Finset.univ.erase j, x i ≤ s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦ (hx i trivial).1
    have hsum_x2 : ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦ sq_nonneg _
    have hsum_x3 : ∑ i ∈ Finset.univ.erase j, (x i) ^ 3 ≤ ∑ i : Fin n, (x i) ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase j, (x i) ^ 3
          ≤ ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have : (x i) ^ 3 = (x i) ^ 2 * x i := by ring
            rw [this]; exact mul_le_of_le_one_right (sq_nonneg _) (hx i trivial).2
        _ ≤ ∑ i : Fin n, (x i) ^ 2 := hsum_x2
    have hsum1 : ∑ i ∈ Finset.univ.erase j, (p₀ : ℝ) * x i * y j ≤ (p₀ : ℝ) * s * y j := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_x p₀.2.1) hyj.1
    have hsum2 : ∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 2 / 2 ≤
        (p₀ : ℝ) ^ 2 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2) / 2 := by
      have heq : ∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 2 / 2 =
          (p₀ : ℝ) ^ 2 * (y j) ^ 2 * (∑ i ∈ Finset.univ.erase j, (x i) ^ 2) / 2 := by
        trans (∑ i ∈ Finset.univ.erase j, (p₀ : ℝ) ^ 2 * (y j) ^ 2 * (x i) ^ 2) / 2
        · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [← Finset.mul_sum]
      rw [heq]; gcongr
    have hsum3 : ∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 3 ≤
        (p₀ : ℝ) ^ 3 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2) := by
      have hy32 : (y j) ^ 3 ≤ (y j) ^ 2 := by
        have : (y j) ^ 3 = (y j) ^ 2 * y j := by ring
        rw [this]; exact mul_le_of_le_one_right (sq_nonneg _) hyj.2
      have heq : ∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 3 =
          (p₀ : ℝ) ^ 3 * (y j) ^ 3 * (∑ i ∈ Finset.univ.erase j, (x i) ^ 3) := by
        trans ∑ i ∈ Finset.univ.erase j, (p₀ : ℝ) ^ 3 * (y j) ^ 3 * (x i) ^ 3
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [← Finset.mul_sum]
      rw [heq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy32 (by positivity)) hsum_x3
        (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx i trivial).1 3) (by positivity)
    have hcomb_23 : (p₀ : ℝ) ^ 2 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2) / 2 +
        (p₀ : ℝ) ^ 3 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2) ≤
        2 / (n : ℝ) * ((p₀ : ℝ) * s * y j) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ i : Fin n, (x i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      calc (p₀ : ℝ) ^ 2 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2) / 2 +
            (p₀ : ℝ) ^ 3 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2)
          = (1 / 2 + (p₀ : ℝ)) * ((p₀ : ℝ) ^ 2 * (y j) ^ 2 * (∑ i : Fin n, (x i) ^ 2)) := by
            ring
        _ ≤ (1 / 2 + 1 / 6) * ((p₀ : ℝ) ^ 2 * (y j) ^ 2 * (3 / (n : ℝ) * s ^ 2)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hssq_x (by positivity))
              (by positivity) (by norm_num)
        _ = 2 / (n : ℝ) * ((p₀ : ℝ) * s * y j) ^ 2 := by ring
    have hsum_rew : ∑ i ∈ Finset.univ.erase j,
        (-((p₀ : ℝ) * x i * y j) - ((p₀ : ℝ) * x i * y j) ^ 2 / 2 -
          ((p₀ : ℝ) * x i * y j) ^ 3) =
        -(∑ i ∈ Finset.univ.erase j, (p₀ : ℝ) * x i * y j) -
          (∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 2 / 2) -
          (∑ i ∈ Finset.univ.erase j, ((p₀ : ℝ) * x i * y j) ^ 3) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  have hint_1d : ∀ j : Fin n,
      ((p₀ : ℝ) * s)⁻¹ * ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ))) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, g j t := by
    intro j
    have hps_pos : 0 < (p₀ : ℝ) * s := mul_pos hp0_pos hs_pos
    have hcv : ∫ t in Set.Icc (0 : ℝ) 1, g j t =
        ((p₀ : ℝ) * s)⁻¹ * ∫ η in Set.Ioc (0 : ℝ) ((p₀ : ℝ) * s),
          Real.exp (-η - 2 / (n : ℝ) * η ^ 2) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le hps_pos.le]
      have heq := intervalIntegral.smul_integral_comp_mul_left
        (fun η : ℝ ↦ Real.exp (-η - 2 / (n : ℝ) * η ^ 2)) ((p₀ : ℝ) * s) (a := 0) (b := 1)
      exact (eq_inv_mul_iff_mul_eq₀ hps_pos.ne').mpr
        (by simpa only [g, mul_zero, mul_one, smul_eq_mul] using heq)
    have hjensen := integral_exp_neg_sub_sq_Ioc_ge hps_pos (by positivity : 0 ≤ 2 / (n : ℝ))
    have h1e_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) := by
      have he1 : Real.exp (-((p₀ : ℝ) * s)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have he_half : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    have hexp_ge : Real.exp (-(8 : ℝ) / (n : ℝ)) ≤
        Real.exp (-2 * (2 / (n : ℝ)) / (1 - Real.exp (-((p₀ : ℝ) * s)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : 4 / (n : ℝ) / (1 - Real.exp (-((p₀ : ℝ) * s))) ≤ 4 / (n : ℝ) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1e_ge
      linarith [show -2 * (2 / (n : ℝ)) / (1 - Real.exp (-((p₀ : ℝ) * s))) =
        -(4 / (n : ℝ) / (1 - Real.exp (-((p₀ : ℝ) * s)))) by ring,
        show 4 / (n : ℝ) / (1 / 2 : ℝ) = 8 / (n : ℝ) by ring,
        show -(8 : ℝ) / (n : ℝ) = -(8 / (n : ℝ)) by ring]
    have h1e_nn : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) := by linarith
    calc ((p₀ : ℝ) * s)⁻¹ *
          ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ)))
        ≤ ((p₀ : ℝ) * s)⁻¹ * ((1 - Real.exp (-((p₀ : ℝ) * s))) *
            Real.exp (-2 * (2 / (n : ℝ)) / (1 - Real.exp (-((p₀ : ℝ) * s))))) := by gcongr
      _ ≤ ((p₀ : ℝ) * s)⁻¹ * ∫ η in Set.Ioc (0 : ℝ) ((p₀ : ℝ) * s),
            Real.exp (-η - 2 / (n : ℝ) * η ^ 2) :=
          mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hps_pos.le)
      _ = ∫ t in Set.Icc (0 : ℝ) 1, g j t := hcv.symm
  have hprod_1d : Real.exp (-8) * (s ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n ≤
      (p₀ : ℝ) ^ n * ∫ y in Cube, ∏ j : Fin n, g j (y j) := by
    rw [integral_cube_prod_eq_prod g]
    have hpow_le : (((p₀ : ℝ) * s)⁻¹ *
          ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ)))) ^ n ≤
        ∏ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, g j t := by
      calc (((p₀ : ℝ) * s)⁻¹ *
            ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ)))) ^ n
          = ∏ _j : Fin n, ((p₀ : ℝ) * s)⁻¹ *
              ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ))) := by simp
        _ ≤ ∏ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, g j t := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ ?_) fun j _ ↦ hint_1d j
            have : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_pos hp0_pos hs_pos).le))
            positivity
    calc Real.exp (-8) * (s ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n
        = (p₀ : ℝ) ^ n * ((((p₀ : ℝ) * s)⁻¹ *
            ((1 - Real.exp (-((p₀ : ℝ) * s))) * Real.exp (-(8 : ℝ) / (n : ℝ)))) ^ n) := by
          rw [mul_pow, mul_pow, inv_pow, mul_pow, ← Real.exp_nat_mul]
          have hexp8 : (n : ℝ) * (-(8 : ℝ) / (n : ℝ)) = -8 := by field_simp [hn_pos.ne']
          rw [hexp8]
          field_simp [hp0_pos.ne', hs_pos.ne']
      _ ≤ (p₀ : ℝ) ^ n * ∏ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, g j t :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg p₀.2.1 _)
  have hmono_y : ∫ y in Cube, ∏ j : Fin n, g j (y j) ≤
      ∫ y in Cube, ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - (p₀ : ℝ) * x i * y j) :=
    setIntegral_mono_on (hcontG.continuousOn.integrableOn_compact hcompactCube)
      (hcontF.continuousOn.integrableOn_compact hcompactCube) hmeasCube hprod_lb
  exact hprod_1d.trans (mul_le_mul_of_nonneg_left hmono_y (pow_nonneg p₀.2.1 _))

/-- Per-`n` Feller-simplex lower bound on `diagStabilityProb n p₀` at `p₀ = log^2 n / n`. -/
theorem diagStabilityProb_supercritical_step {n : ℕ} (hn4 : 4 ≤ n) (p₀ : unitInterval)
    (hp0_eq : (p₀ : ℝ) = (Real.log n) ^ 2 / (n : ℝ)) (hp0_sixth : (p₀ : ℝ) ≤ 1 / 6)
    {ω₂ : ℝ} (hω₂ : 2 ≤ ω₂) (hlog_pos : 0 < Real.log n)
    (hω₁_eq : 2 * ω₂ = Real.log (Real.log n)) (hlog_ω1_le : Real.log (2 * ω₂) ≤ Real.log n)
    (hinter_p : (1 / 2 : ℝ) ≤ (uniformSpacingsLaw n).real
      {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂) ∧
        sumSqSpacing v ≤ 3 / (n : ℝ)}) :
    ((n - 1).factorial : ℝ)⁻¹ * ((Real.exp (-8) * Real.log 2 / 4) / (Real.log n) ^ 3) ≤
      diagStabilityProb n (p₀ : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have _ := isProbabilityMeasure_uniformSpacingsLaw hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hp0_pos : 0 < (p₀ : ℝ) := by rw [hp0_eq]; positivity
  let ω₁ : ℝ := 2 * ω₂
  have hω1_le_log : ω₁ ≤ Real.log n := by
    dsimp only [ω₁]; rw [hω₁_eq]; exact Real.log_le_self hlog_pos.le
  have hnω2_pos : 0 < Real.log ((n : ℝ) * ω₂) := Real.log_pos (by nlinarith)
  have hnω1_ge : Real.log ((n : ℝ) * ω₂) < Real.log ((n : ℝ) * ω₁) :=
    Real.log_lt_log (by positivity) (by dsimp only [ω₁]; nlinarith)
  have hnω1_pos : 0 < Real.log ((n : ℝ) * ω₁) := hnω2_pos.trans hnω1_ge
  let sLo : ℝ := (n : ℝ) / Real.log ((n : ℝ) * ω₁)
  let sHi : ℝ := (n : ℝ) / Real.log ((n : ℝ) * ω₂)
  have hsLo_pos : 0 < sLo := div_pos hn_pos hnω1_pos
  have hsLo_lt_sHi : sLo < sHi := div_lt_div_of_pos_left hn_pos hnω2_pos hnω1_ge
  have hnω1_le2 : Real.log ((n : ℝ) * ω₁) ≤ 2 * Real.log n := by
    rw [Real.log_mul hn_pos.ne' (by dsimp only [ω₁]; linarith)]; exact by linarith
  have hps_lo_ge1 : 1 ≤ (p₀ : ℝ) * sLo := by
    rw [hp0_eq]; dsimp only [sLo]
    calc (1 : ℝ) ≤ Real.log n / 2 := by
          have h4ω : 4 ≤ Real.log (Real.log n) := by linarith
          have hll4 : 4 ≤ Real.log n :=
            h4ω.trans (Real.log_le_self hlog_pos.le)
          linarith
      _ = (Real.log n) ^ 2 / (2 * Real.log n) := by field_simp [hlog_pos.ne']
      _ ≤ (Real.log n) ^ 2 / Real.log ((n : ℝ) * ω₁) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hnω1_pos hnω1_le2
      _ = ((Real.log n) ^ 2 / (n : ℝ)) * ((n : ℝ) / Real.log ((n : ℝ) * ω₁)) := by
          field_simp [hn_pos.ne']
  let Cube : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let E : Set (Fin n → ℝ) :=
    {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂) ∧ sumSqSpacing v ≤ 3 / (n : ℝ)}
  let h : ℝ → (Fin n → ℝ) → ℝ := fun s v ↦
    if sLo ≤ s ∧ s ≤ sHi ∧ v ∈ E then
      Real.exp (-8) * (s ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n
    else 0
  have hmE : MeasurableSet E :=
    (measurableSet_le measurable_maxSpacing measurable_const).inter
      (measurableSet_le measurable_sumSqSpacing measurable_const)
  have hh_meas : Measurable (fun q : ℝ × (Fin n → ℝ) ↦ h q.1 q.2) := by
    have hm_set : MeasurableSet {q : ℝ × (Fin n → ℝ) | sLo ≤ q.1 ∧ q.1 ≤ sHi ∧ q.2 ∈ E} :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter (hmE.preimage measurable_snd))
    have hcont_val : Continuous fun q : ℝ × (Fin n → ℝ) ↦
        (1 - Real.exp (-((p₀ : ℝ) * q.1))) ^ n := by fun_prop
    exact Measurable.ite hm_set
      ((measurable_const.mul (measurable_fst.pow_const n).inv).mul hcont_val.measurable)
      measurable_const
  have hh_nn : ∀ s v, 0 ≤ h s v := fun s v ↦ by
    dsimp only [h]; split_ifs with hc
    · have hs_pos : 0 < s := hsLo_pos.trans_le hc.1
      have h1e : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0_pos hs_pos).le))
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (pow_nonneg hs_pos.le _)))
        (pow_nonneg h1e n)
    · exact le_rfl
  have hcontK : Continuous fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      completeDiagKernel n (p₀ : ℝ) xy.1 xy.2 := by
    simp_rw [completeDiagKernel_def]; fun_prop
  have hpt_lb : ∀ x ∈ Cube,
      h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) ≤
        (p₀ : ℝ) ^ n * ∫ y in Cube, ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          (1 - (p₀ : ℝ) * x i * y j) := by
    intro x hx
    dsimp only [h]; split_ifs with hc
    · have hs_ge : 1 ≤ (p₀ : ℝ) * ∑ j, x j :=
        hps_lo_ge1.trans (mul_le_mul_of_nonneg_left hc.1 hp0_pos.le)
      exact prod_one_sub_ge_exp_cube hn1 p₀ hp0_pos hp0_sixth hx hs_ge hc.2.2.2
    · refine mul_nonneg (pow_nonneg p₀.2.1 _) (setIntegral_nonneg hmeasCube fun y hy ↦ ?_)
      refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_
      have hxi := hx i trivial; have hyj := hy j trivial
      have hpx : (p₀ : ℝ) * x i ≤ 1 := by nlinarith [p₀.2.1, p₀.2.2, hxi.1, hxi.2]
      nlinarith [p₀.2.1, hxi.1, hyj.1, hyj.2, hpx]
  have hint_h : IntegrableOn (fun x : Fin n → ℝ ↦ h (∑ j, x j) (fun j ↦ x j / ∑ i, x i))
      Cube := by
    have hfin : volume Cube ≠ ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
    have hmeas_comp : Measurable fun x : Fin n → ℝ ↦ h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) := by
      have hms : Measurable fun x : Fin n → ℝ ↦ ∑ j, x j :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      exact hh_meas.comp (hms.prodMk (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j).div hms))
    refine (integrableOn_const (C := Real.exp (-8) * (sLo ^ n)⁻¹) hfin).mono'
      hmeas_comp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x _
    rw [Real.norm_of_nonneg (hh_nn _ _)]
    dsimp only [h]; split_ifs with hc
    · have hs_pos : 0 < ∑ j, x j := hsLo_pos.trans_le hc.1
      have hpow_s : ((∑ j, x j) ^ n)⁻¹ ≤ (sLo ^ n)⁻¹ :=
        inv_anti₀ (pow_pos hsLo_pos _) (pow_le_pow_left₀ hsLo_pos.le hc.1 _)
      have h1e_nn : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * ∑ j, x j)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0_pos hs_pos).le))
      have hpow1 : (1 - Real.exp (-((p₀ : ℝ) * ∑ j, x j))) ^ n ≤ 1 :=
        pow_le_one₀ h1e_nn (by linarith [Real.exp_pos (-((p₀ : ℝ) * ∑ j, x j))])
      calc Real.exp (-8) * ((∑ j, x j) ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * ∑ j, x j))) ^ n
          ≤ Real.exp (-8) * ((∑ j, x j) ^ n)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ ≤ Real.exp (-8) * (sLo ^ n)⁻¹ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow_s (Real.exp_pos _).le
    · positivity
  have hint_diag : IntegrableOn (fun x : Fin n → ℝ ↦
      (p₀ : ℝ) ^ n * ∫ y in Cube, ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (1 - (p₀ : ℝ) * x i * y j)) Cube := by
    refine (integrableOn_integral_cube hcontK).congr_fun (fun x _ ↦ ?_) hmeasCube
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hmeasCube fun y _ ↦ completeDiagKernel_def n (p₀ : ℝ) x y
  have hdiag_ge : ∫ x in Cube, h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) ≤
      diagStabilityProb n (p₀ : ℝ) := by
    rw [diagStabilityProb_def]
    refine (setIntegral_mono_on hint_h hint_diag hmeasCube hpt_lb).trans_eq ?_
    refine setIntegral_congr_fun hmeasCube fun x _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hmeasCube fun y _ ↦ (completeDiagKernel_def n (p₀ : ℝ) x y).symm
  have hfeller_eq := integral_cube_comp_sum_normalize_eq hn1 hh_meas hh_nn hint_h
  let rhs : ℝ → ℝ := fun s ↦
    if s ∈ Set.Icc sLo sHi then
      Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n * (uniformSpacingsLaw n).real E
    else 0
  have hinner_eq : ∀ s ∈ Set.Ioo (0 : ℝ) (n : ℝ),
      s ^ (n - 1) * ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw n) =
        rhs s := by
    intro s hs
    dsimp only [rhs]
    by_cases hs_mem : s ∈ Set.Icc sLo sHi
    · simp only [hs_mem, ↓reduceIte]
      have hs_pos : 0 < s := hs.1
      have hs_inv_le : (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂) ≤ s⁻¹ := by
        have hs_le : s ≤ sHi := hs_mem.2
        dsimp only [sHi] at hs_le
        rw [le_div_iff₀ hnω2_pos] at hs_le
        rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ hn_pos hs_pos]
        linarith
      let Cval : ℝ := Real.exp (-8) * (s ^ n)⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n
      have hcongr_v : (fun v : Fin n → ℝ ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) =
          E.indicator (fun _ ↦ Cval) := by
        ext v
        by_cases hv : v ∈ E
        · have hvmax : maxSpacing v ≤ s⁻¹ := hv.1.trans hs_inv_le
          rw [Set.indicator_of_mem hv]
          dsimp only [h, Cval]
          simp only [hvmax, hs_mem.1, hs_mem.2, hv, and_self, ↓reduceIte]
        · rw [Set.indicator_of_notMem hv]
          split_ifs
          · dsimp only [h]; simp [hv]
          · rfl
      rw [hcongr_v, integral_indicator hmE, setIntegral_const, smul_eq_mul, ← mul_assoc]
      have hpow_eq : s ^ (n - 1) * Cval =
          Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n := by
        dsimp only [Cval]
        have hs_pow : s ^ n = s ^ (n - 1) * s := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        rw [hs_pow]
        field_simp [hs_pos.ne']
      calc s ^ (n - 1) * (uniformSpacingsLaw n).real E * Cval
          = (s ^ (n - 1) * Cval) * (uniformSpacingsLaw n).real E := by ring
        _ = Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n *
              (uniformSpacingsLaw n).real E := by rw [hpow_eq]
    · simp only [hs_mem, ↓reduceIte]
      have hzero_v : (fun v : Fin n → ℝ ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) =
          fun _ ↦ (0 : ℝ) := by
        ext v
        split_ifs
        · dsimp only [h]
          have hnot : ¬ (sLo ≤ s ∧ s ≤ sHi ∧ v ∈ E) := fun hc ↦ hs_mem ⟨hc.1, hc.2.1⟩
          simp only [hnot, ↓reduceIte]
        · rfl
      rw [hzero_v, integral_zero, mul_zero]
  have hsHi_lt_n : sHi < (n : ℝ) := by
    dsimp only [sHi]
    have hgt1 : 1 < Real.log ((n : ℝ) * ω₂) := by
      have hexp : Real.exp 1 < (n : ℝ) * ω₂ := by
        have := Real.exp_one_lt_d9
        nlinarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    exact div_lt_self hn_pos hgt1
  have hs_sub : Set.Ioo sLo sHi ⊆ Set.Ioo (0 : ℝ) (n : ℝ) := fun s hs ↦
    ⟨hsLo_pos.trans hs.1, hs.2.trans hsHi_lt_n⟩
  have hrhs_meas : Measurable rhs := by
    have hcont1 : Continuous fun s : ℝ ↦ (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n := by fun_prop
    exact Measurable.ite measurableSet_Icc
      (((measurable_const.mul measurable_inv).mul hcont1.measurable).mul measurable_const)
      measurable_const
  have hrhs_int : IntegrableOn rhs (Set.Ioo (0 : ℝ) (n : ℝ)) := by
    refine (integrableOn_const (C := Real.exp (-8) * sLo⁻¹)
      measure_Ioo_lt_top.ne).mono' hrhs_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [rhs]; split_ifs with hmem
    · have hs_pos : 0 < s := hs.1
      have h1e_nn : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0_pos hs_pos).le))
      have h1e_le : (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n ≤ 1 :=
        pow_le_one₀ h1e_nn (by linarith [Real.exp_pos (-((p₀ : ℝ) * s))])
      have hP_le : (uniformSpacingsLaw n).real E ≤ 1 := measureReal_le_one
      have hnn : 0 ≤ Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n *
          (uniformSpacingsLaw n).real E := by positivity
      rw [Real.norm_of_nonneg hnn]
      calc Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n *
            (uniformSpacingsLaw n).real E
          ≤ Real.exp (-8) * s⁻¹ * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1e_le ?_) hP_le measureReal_nonneg ?_
            · exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hs_pos.le)
            · exact mul_nonneg
                (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hs_pos.le)) zero_le_one
        _ = Real.exp (-8) * s⁻¹ := by ring
        _ ≤ Real.exp (-8) * sLo⁻¹ := by gcongr; exact hmem.1
    · rw [norm_zero]; positivity
  have hint_eq :
      ∫ s in Set.Ioo (0 : ℝ) (n : ℝ),
        s ^ (n - 1) * ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw n) =
        ∫ s in Set.Ioo (0 : ℝ) (n : ℝ), rhs s :=
    setIntegral_congr_fun measurableSet_Ioo hinner_eq
  have hlow_pow : ∀ s ∈ Set.Ioo sLo sHi,
      ((Real.log n) ^ 2)⁻¹ ≤ (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n := by
    intro s hs
    have hps_lo : Real.log n - Real.log ω₁ ≤ (p₀ : ℝ) * sLo := by
      rw [hp0_eq]; dsimp only [sLo]
      have hlog_mul : Real.log ((n : ℝ) * ω₁) = Real.log n + Real.log ω₁ :=
        Real.log_mul hn_pos.ne' (by dsimp only [ω₁]; linarith)
      have hmul : (Real.log n - Real.log ω₁) * Real.log ((n : ℝ) * ω₁) ≤ (Real.log n) ^ 2 := by
        rw [hlog_mul]; nlinarith [sq_nonneg (Real.log ω₁)]
      have hdiv : Real.log n - Real.log ω₁ ≤ (Real.log n) ^ 2 / Real.log ((n : ℝ) * ω₁) :=
        (le_div_iff₀ hnω1_pos).mpr hmul
      calc Real.log n - Real.log ω₁
          ≤ (Real.log n) ^ 2 / Real.log ((n : ℝ) * ω₁) := hdiv
        _ = ((Real.log n) ^ 2 / (n : ℝ)) * ((n : ℝ) / Real.log ((n : ℝ) * ω₁)) := by
            field_simp [hn_pos.ne']
    have hps : Real.log n - Real.log ω₁ ≤ (p₀ : ℝ) * s :=
      hps_lo.trans (mul_le_mul_of_nonneg_left hs.1.le hp0_pos.le)
    have hexp_s : Real.exp (-((p₀ : ℝ) * s)) ≤ ω₁ / (n : ℝ) := by
      calc Real.exp (-((p₀ : ℝ) * s))
          ≤ Real.exp (-(Real.log n - Real.log ω₁)) := Real.exp_le_exp.mpr (neg_le_neg hps)
        _ = Real.exp (Real.log ω₁ - Real.log n) := by ring_nf
        _ = ω₁ / (n : ℝ) := by
            rw [Real.exp_sub, Real.exp_log (by dsimp only [ω₁]; linarith), Real.exp_log hn_pos]
    have hω1_half : ω₁ / (n : ℝ) ≤ 1 / 2 := by
      have hlog_div12 : Real.log n / (n : ℝ) ≤ 1 / 12 := by
        have h1 : (Real.log n) ^ 2 ≤ (n : ℝ) / 6 :=
          (div_le_iff₀ hn_pos).mp (hp0_eq ▸ hp0_sixth) |>.trans_eq (by ring)
        rw [div_le_iff₀ hn_pos]; nlinarith
      have : ω₁ / (n : ℝ) ≤ Real.log n / (n : ℝ) := div_le_div_of_nonneg_right hω1_le_log hn_pos.le
      linarith
    have h1e_lb : Real.exp (-2 * (ω₁ / (n : ℝ))) ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_two_mul_le_one_sub
        ⟨(Real.exp_pos _).le, hexp_s.trans hω1_half⟩)
    have hpow_lb : (Real.exp (-2 * (ω₁ / (n : ℝ)))) ^ n ≤
        (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1e_lb n
    have hexp_n : (Real.exp (-2 * (ω₁ / (n : ℝ)))) ^ n = ((Real.log n) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have hmul : (n : ℝ) * (-2 * (ω₁ / (n : ℝ))) = -2 * ω₁ := by field_simp [hn_pos.ne']
      rw [hmul]
      dsimp only [ω₁]; rw [hω₁_eq]
      calc Real.exp (-2 * Real.log (Real.log n))
          = Real.exp (Real.log (Real.log n) * (-2 : ℝ)) := by ring_nf
        _ = (Real.log n) ^ (-2 : ℝ) := (Real.rpow_def_of_pos hlog_pos (-2)).symm
        _ = ((Real.log n) ^ (2 : ℕ))⁻¹ := by rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
    exact hexp_n ▸ hpow_lb
  let G : ℝ → ℝ := fun s ↦ (Real.exp (-8) * ((Real.log n) ^ 2)⁻¹ * (1 / 2)) * s⁻¹
  have hG_int : IntegrableOn G (Set.Ioo sLo sHi) :=
    (((continuousOn_inv₀.mono fun s (hs : s ∈ Set.Icc sLo sHi) ↦
      (hsLo_pos.trans_le hs.1).ne').const_mul _).integrableOn_Icc).mono Ioo_subset_Icc_self le_rfl
  have hmono_Ioo : ∫ s in Set.Ioo sLo sHi, G s ≤ ∫ s in Set.Ioo sLo sHi, rhs s := by
    refine setIntegral_mono_on hG_int (hrhs_int.mono_set hs_sub) measurableSet_Ioo
      fun s hs ↦ ?_
    dsimp only [G, rhs]
    simp only [Set.mem_Icc, hs.1.le, hs.2.le, and_self, ↓reduceIte]
    have hs_pos : 0 < s := hsLo_pos.trans hs.1
    have hlow := hlow_pow s hs
    have h1e_nn : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0_pos hs_pos).le))
    have hpow_nn : 0 ≤ Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hs_pos.le)) (pow_nonneg h1e_nn n)
    calc (Real.exp (-8) * ((Real.log n) ^ 2)⁻¹ * (1 / 2)) * s⁻¹
        = Real.exp (-8) * s⁻¹ * ((Real.log n) ^ 2)⁻¹ * (1 / 2) := by ring
      _ ≤ Real.exp (-8) * s⁻¹ * (1 - Real.exp (-((p₀ : ℝ) * s))) ^ n *
            (uniformSpacingsLaw n).real E := by
          refine mul_le_mul ?_ hinter_p (by norm_num) hpow_nn
          exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (Real.exp_pos _).le
            (inv_nonneg.mpr hs_pos.le))
  have hmono_set : ∫ s in Set.Ioo sLo sHi, rhs s ≤ ∫ s in Set.Ioo (0 : ℝ) (n : ℝ), rhs s := by
    refine setIntegral_mono_set hrhs_int ?_ hs_sub.eventuallySubset
    filter_upwards with s
    dsimp only [rhs]; split_ifs with hmem
    · have hs_pos : 0 < s := hsLo_pos.trans_le hmem.1
      have h1e_nn : 0 ≤ 1 - Real.exp (-((p₀ : ℝ) * s)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0_pos hs_pos).le))
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hs_pos.le))
        (pow_nonneg h1e_nn n)) measureReal_nonneg
    · exact le_rfl
  have hlog_ratio : Real.log 2 / (2 * Real.log n) ≤ Real.log (sHi / sLo) := by
    have hs_rat : sHi / sLo = Real.log ((n : ℝ) * ω₁) / Real.log ((n : ℝ) * ω₂) := by
      dsimp only [sHi, sLo]; field_simp [hn_pos.ne', hnω1_pos.ne', hnω2_pos.ne']
    have h1_sub := Real.one_sub_inv_le_log_of_pos (div_pos hnω1_pos hnω2_pos)
    have hω1_pos : 0 < ω₁ := by dsimp only [ω₁]; linarith
    have hlog2_eq : Real.log ((n : ℝ) * ω₁) - Real.log ((n : ℝ) * ω₂) = Real.log 2 := by
      rw [← Real.log_div (mul_pos hn_pos hω1_pos).ne' (mul_pos hn_pos (by linarith)).ne']
      congr 1; dsimp only [ω₁]
      field_simp [hn_pos.ne', (by linarith : ω₂ ≠ 0)]
    have hdiff_eq : 1 - (Real.log ((n : ℝ) * ω₁) / Real.log ((n : ℝ) * ω₂))⁻¹ =
        Real.log 2 / Real.log ((n : ℝ) * ω₁) := by
      rw [inv_div, ← hlog2_eq]; field_simp [hnω1_pos.ne']
    rw [hs_rat]
    calc Real.log 2 / (2 * Real.log n)
        ≤ Real.log 2 / Real.log ((n : ℝ) * ω₁) :=
          div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hnω1_pos hnω1_le2
      _ = 1 - (Real.log ((n : ℝ) * ω₁) / Real.log ((n : ℝ) * ω₂))⁻¹ := hdiff_eq.symm
      _ ≤ Real.log (Real.log ((n : ℝ) * ω₁) / Real.log ((n : ℝ) * ω₂)) := h1_sub
  have hG_eval : (Real.exp (-8) * Real.log 2 / 4) / (Real.log n) ^ 3 ≤
      ∫ s in Set.Ioo sLo sHi, G s := by
    have heq_G : ∫ s in Set.Ioo sLo sHi, G s =
        (Real.exp (-8) * ((Real.log n) ^ 2)⁻¹ * (1 / 2)) * Real.log (sHi / sLo) := by
      dsimp only [G]
      rw [integral_const_mul, integral_Ioo_inv_eq_log hsLo_pos hsLo_lt_sHi.le]
    rw [heq_G]
    calc (Real.exp (-8) * Real.log 2 / 4) / (Real.log n) ^ 3
        = (Real.exp (-8) * ((Real.log n) ^ 2)⁻¹ * (1 / 2)) * (Real.log 2 / (2 * Real.log n)) := by
            field_simp [hlog_pos.ne']; ring
      _ ≤ (Real.exp (-8) * ((Real.log n) ^ 2)⁻¹ * (1 / 2)) * Real.log (sHi / sLo) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
  calc ((n - 1).factorial : ℝ)⁻¹ * ((Real.exp (-8) * Real.log 2 / 4) / (Real.log n) ^ 3)
      ≤ ((n - 1).factorial : ℝ)⁻¹ * ∫ s in Set.Ioo sLo sHi, G s := by gcongr
    _ ≤ ((n - 1).factorial : ℝ)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) (n : ℝ), rhs s := by
        gcongr; exact hmono_Ioo.trans hmono_set
    _ = ((n - 1).factorial : ℝ)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) (n : ℝ),
          s ^ (n - 1) *
            ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw n) := by
        rw [hint_eq]
    _ = ∫ x in Cube, h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) := hfeller_eq.symm
    _ ≤ diagStabilityProb n (p₀ : ℝ) := hdiag_ge

end Papers.arxiv_2406_10319
