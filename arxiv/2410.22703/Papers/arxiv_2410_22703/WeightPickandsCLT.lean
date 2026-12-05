module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_22703.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2410_22703.RenyiOrderStats
import Papers.arxiv_2410_22703.SecondOrderRV
import Papers.arxiv_2410_22703.WeightHillCLT
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Normality of the Weight-Based Pickands Estimator

Formalizes the i.i.d. weight-based Pickands estimator asymptotic normality
(`\eqref{eq:asympnormHP}`) of Cirkovic, Wang, and Cline (`arXiv:2410.22703`, Section 4.1) under
second-order regular variation (`\eqref{eq:2rv}`) and `k(n) A(n / k(n)) → 0`.

## Main declarations

* `Papers.«arxiv-2410.22703».pickandsAsympVar_nonneg`: nonnegativity of `pickandsAsympVar γ`.
* `Papers.«arxiv-2410.22703».tendstoInDistribution_weightPickands`: asymptotic normality of the
  weight-based Pickands estimator `√(k n) * (pickandsEstimatorSeq n (k n) w - α⁻¹)` to
  `gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) _)`.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 4.1, equation `\eqref{eq:asympnormHP}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22703

/-! ### 1. Harmonic and Logarithm Lipschitz Helpers -/

section PickandsHelpers

private lemma sum_Ico_shift_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico (a - 1) (b - 1), f (j + 1) = ∑ r ∈ Finset.Ico a b, f r :=
  Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
    (fun _ hr ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hr; omega))
    (fun _ _ ↦ rfl) (fun _ hr ↦ by have := Finset.mem_Ico.mp hr; omega) (fun _ _ ↦ rfl)

private lemma sum_Ico_inv_tel {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, ((1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  rw [← neg_neg (∑ r ∈ Finset.Ico a b, _), ← Finset.sum_neg_distrib]
  simp_rw [neg_sub]; rw [sum_Ico_sub_succ (fun r ↦ (1 : ℝ) / (r : ℝ)) hab]; ring

private lemma sum_Ico_inv_sub_log_two_bounds {a : ℕ} (ha : 1 ≤ a) :
    0 ≤ (∑ j ∈ Finset.Ico (a - 1) (2 * a - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log 2 ∧
      (∑ j ∈ Finset.Ico (a - 1) (2 * a - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log 2 ≤
        1 / (2 * (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [sum_Ico_shift_one ha (by omega : 1 ≤ 2 * a) (fun r ↦ (1 : ℝ) / (r : ℝ))]
  have htel_log : ∑ r ∈ Finset.Ico a (2 * a),
      (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) = Real.log 2 := by
    rw [sum_Ico_sub_succ (fun r ↦ Real.log (r : ℝ)) (by omega),
      ← Real.log_div (by positivity) ha_pos.ne']
    congr 1; push_cast; field_simp [ha_pos.ne']
  constructor
  · rw [← htel_log, sub_nonneg]
    exact Finset.sum_le_sum fun _ hr ↦ log_succ_sub_log_le (ha.trans (Finset.mem_Ico.mp hr).1)
  · rw [← htel_log, ← Finset.sum_sub_distrib, show 1 / (2 * (a : ℝ)) =
        ∑ r ∈ Finset.Ico a (2 * a), ((1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) by
      rw [sum_Ico_inv_tel (by omega : a ≤ 2 * a)]; push_cast; field_simp [ha_pos.ne']; ring]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (ha.trans (Finset.mem_Ico.mp hr).1)
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr0 hr1)
    rw [Real.log_div hr0.ne' hr1.ne', show (r : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 =
      -(1 / ((r + 1 : ℕ) : ℝ)) by push_cast; field_simp [hr0.ne', hr1.ne']; ring] at hlog
    linarith

private lemma sum_Ico_inv_sq_bounds {a : ℕ} (ha : 2 ≤ a) :
    1 / (2 * (a : ℝ)) ≤ ∑ j ∈ Finset.Ico (a - 1) (2 * a - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ∧
      ∑ j ∈ Finset.Ico (a - 1) (2 * a - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((a : ℝ) - 1) - 1 / (2 * (a : ℝ) - 1) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  rw [sum_Ico_shift_one (by omega) (by omega) (fun r ↦ (1 : ℝ) / (r : ℝ) ^ 2)]; constructor
  · rw [show 1 / (2 * (a : ℝ)) = ∑ r ∈ Finset.Ico a (2 * a),
        ((1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) by
      rw [sum_Ico_inv_tel (by omega : a ≤ 2 * a)]; push_cast; field_simp [ha_pos.ne']; ring]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hr).1; omega)
    rw [show (1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = ((r : ℝ) * ((r + 1 : ℕ) : ℝ))⁻¹ by
      push_cast; field_simp [hr0.ne', (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]; ring, one_div]
    exact inv_anti₀ (sq_pos_of_pos hr0) (by push_cast; nlinarith)
  · rw [show 1 / ((a : ℝ) - 1) - 1 / (2 * (a : ℝ) - 1) = ∑ r ∈ Finset.Ico a (2 * a),
        ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) by
      rw [← neg_neg (∑ r ∈ Finset.Ico a (2 * a), _), ← Finset.sum_neg_distrib]; simp_rw [neg_sub]
      have hsub := sum_Ico_sub_succ (fun r ↦ (1 : ℝ) / ((r - 1 : ℕ) : ℝ)) (by omega : a ≤ 2 * a)
      simp only [Nat.add_sub_cancel] at hsub
      rw [hsub, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ 2 * a)]
      push_cast; ring]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr2 : 2 ≤ r := ha.trans (Finset.mem_Ico.mp hr).1
    have hr0 : (0 : ℝ) < r := by positivity
    have hrm : (0 : ℝ) < (r - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [show (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) = (((r - 1 : ℕ) : ℝ) * (r : ℝ))⁻¹ by
      field_simp [hr0.ne', hrm.ne']; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring,
      one_div]
    refine inv_anti₀ (mul_pos hrm hr0) ?_
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; nlinarith

private lemma tendsto_mul_sum_Ico_inv_sq {c : ℕ → ℕ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n ↦ (c n : ℝ) *
        ∑ j ∈ Finset.Ico (c n - 1) (2 * c n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc_r : Tendsto (fun n ↦ (c n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hc
  have hratio {a : ℝ} (ha : 1 ≤ a) :
      Tendsto (fun n ↦ (c n : ℝ) / (a * (c n : ℝ) - 1)) atTop (𝓝 a⁻¹) := by
    have hlim := ((tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hc_r)).inv₀ (by linarith)
    rw [sub_zero] at hlim
    refine hlim.congr' (hc.eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    have hcn : (2 : ℝ) ≤ c n := by exact_mod_cast hn
    field_simp [show (c n : ℝ) ≠ 0 by linarith, show a * (c n : ℝ) - 1 ≠ 0 by nlinarith]
  have h_hi : Tendsto (fun n ↦ (c n : ℝ) *
      (1 / ((c n : ℝ) - 1) - 1 / (2 * (c n : ℝ) - 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hd := (hratio (a := 1) le_rfl).sub (hratio (a := 2) (by norm_num))
    rw [show (1 : ℝ)⁻¹ - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hd
    exact hd.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 / 2 : ℝ))) h_hi
    (hc.eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    (hc.eventually_ge_atTop 2 |>.mono fun n hn ↦
      mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_bounds hn).2 (Nat.cast_nonneg _))
  have hc_pos : (0 : ℝ) < c n := by positivity
  rw [show (1 / 2 : ℝ) = (c n : ℝ) * (1 / (2 * (c n : ℝ))) by field_simp [hc_pos.ne']]
  exact mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_bounds hn).1 hc_pos.le

private lemma abs_log_sub_log_le_of_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ c⁻¹ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  have hx_pos : 0 < x := hc.trans_le hx; have hy_pos : 0 < y := hc.trans_le hy
  rw [abs_sub_comm x y, abs_sub_comm (Real.log x) (Real.log y),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx_pos hxy)),
    abs_of_nonneg (sub_nonneg.mpr hxy), ← Real.log_div hy_pos.ne' hx_pos.ne']
  calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    _ = x⁻¹ * (y - x) := by field_simp [hx_pos.ne']
    _ ≤ c⁻¹ * (y - x) := mul_le_mul_of_nonneg_right (inv_anti₀ hc hx) (sub_nonneg.mpr hxy)

end PickandsHelpers

/-! ### 2. Asymptotic Normality of the Weight-Based Pickands Estimator -/

section PickandsEstimator

/-- Nonnegativity of the Pickands asymptotic variance `pickandsAsympVar γ`. -/
theorem pickandsAsympVar_nonneg (γ : ℝ) : 0 ≤ pickandsAsympVar γ := by
  change 0 ≤ γ ^ 2 * (2 ^ (2 * γ + 1) + 1) / (4 * (Real.log 2) ^ 2 * (2 ^ γ - 1) ^ 2)
  positivity

private noncomputable def pickandsOfOrderStat (n k : ℕ) (y : Fin n → ℝ) : ℝ :=
  if hk : 0 < k ∧ 4 * k ≤ n then
    (Real.log 2)⁻¹ * Real.log
      ((y ⟨k - 1, by omega⟩ - y ⟨2 * k - 1, by omega⟩) /
        (y ⟨2 * k - 1, by omega⟩ - y ⟨4 * k - 1, by omega⟩))
  else 0

private lemma measurable_pickandsOfOrderStat (n k : ℕ) :
    Measurable (pickandsOfOrderStat n k) := by
  unfold pickandsOfOrderStat; split_ifs with hk
  · exact measurable_const.mul (Real.measurable_log.comp
      (((measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)).sub
          (measurable_pi_apply (⟨2 * k - 1, by omega⟩ : Fin n))).div
        ((measurable_pi_apply (⟨2 * k - 1, by omega⟩ : Fin n)).sub
          (measurable_pi_apply (⟨4 * k - 1, by omega⟩ : Fin n)))))
  · exact measurable_const

private noncomputable def pickandsU1 (k : ℕ → ℕ) (n : ℕ) (e : Fin n → ℝ) : ℝ :=
  if 0 < k n ∧ 4 * k n ≤ n then
    ∑ j ∈ Finset.Ico (k n - 1) (2 * k n - 1),
      (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ)
  else 0

private noncomputable def pickandsU2 (k : ℕ → ℕ) (n : ℕ) (e : Fin n → ℝ) : ℝ :=
  if 0 < k n ∧ 4 * k n ≤ n then
    ∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1),
      (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ)
  else 0

private lemma measurable_sum_Ico_eval (n a b : ℕ) : Measurable (fun e : Fin n → ℝ ↦
    ∑ j ∈ Finset.Ico a b, (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ)) :=
  Finset.measurable_sum _ fun j _ ↦ by
    by_cases hj : j < n <;>
      simp [hj, (measurable_pi_apply (⟨j, _⟩ : Fin n)).div_const, measurable_const]

private noncomputable def pickandsVec (k : ℕ → ℕ) (n : ℕ) (e : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![pickandsU1 k n e, pickandsU2 k n e]

private lemma measurable_pickandsVec (k : ℕ → ℕ) (n : ℕ) : Measurable (pickandsVec k n) := by
  have hm1 : Measurable (pickandsU1 k n) := by
    unfold pickandsU1; split_ifs <;> [exact measurable_sum_Ico_eval n _ _; exact measurable_const]
  have hm2 : Measurable (pickandsU2 k n) := by
    unfold pickandsU2; split_ifs <;> [exact measurable_sum_Ico_eval n _ _; exact measurable_const]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [simpa using hm1; simpa using hm2])

private noncomputable def pickandsCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 4]

private lemma posSemidef_pickandsCov : pickandsCov.PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

private noncomputable def pickandsTheta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.log 2, Real.log 2]

private lemma tendstoInDistribution_pickandsVec
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    (k : ℕ → ℕ) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (e : Fin n → ℝ) ↦ Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (multivariateGaussian 0 pickandsCov) := by
  let _ := h_exp
  let P_exp : (n : ℕ) → Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  have hX_aem (n : ℕ) :
      AEMeasurable (fun e : Fin n → ℝ ↦ Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta))
        (P_exp n) :=
    (((measurable_pickandsVec k n).sub measurable_const).const_smul
      (Real.sqrt (k n : ℝ))).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff posSemidef_pickandsCov hX_aem HasLaw.id]
  intro u
  have hk_gt1 : ∀ᶠ n in atTop, 2 ≤ k n := hk_top.eventually_ge_atTop 2
  have h4k_le_n : ∀ᶠ n in atTop, 4 * k n ≤ n :=
    eventually_mul_le_of_div_tendsto_zero (by norm_num) hkn_zero
  let c : ℕ → ℕ → ℝ := fun n j ↦
    if 0 < k n ∧ 4 * k n ≤ n then
      Real.sqrt (k n : ℝ) *
        ((if k n - 1 ≤ j ∧ j < 2 * k n - 1 then u 0 / ((j + 1 : ℕ) : ℝ) else 0) +
         (if 2 * k n - 1 ≤ j ∧ j < 4 * k n - 1 then u 1 / ((j + 1 : ℕ) : ℝ) else 0))
    else 0
  let v_u : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ pickandsCov.mulVec u.ofLp)
    (posSemidef_pickandsCov.dotProduct_mulVec_nonneg u.ofLp)
  have hv_eq : (v_u : ℝ) = u 0 ^ 2 * (1 / 2) + u 1 ^ 2 * (1 / 4) := by
    change u.ofLp ⬝ᵥ pickandsCov.mulVec u.ofLp = _
    simp [pickandsCov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 (v_u : ℝ)) := by
    rw [hv_eq]
    have h1 := tendsto_mul_sum_Ico_inv_sq hk_top
    have hk2_top : Tendsto (fun n ↦ 2 * k n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b; ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
    have h2 : Tendsto (fun n ↦ (k n : ℝ) *
        ∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2)
        atTop (𝓝 (1 / 4 : ℝ)) := by
      have h_half := (tendsto_mul_sum_Ico_inv_sq hk2_top).const_mul (1 / 2 : ℝ)
      rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h_half
      refine h_half.congr fun n ↦ ?_
      simp only [Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * k n) = 4 * k n by ring]; ring
    refine ((h1.const_mul (u 0 ^ 2)).add (h2.const_mul (u 1 ^ 2))).congr'
      ((hk_gt1.and h4k_le_n).mono fun n ⟨hk2, h4k⟩ ↦ ?_)
    have hpair : 0 < k n ∧ 4 * k n ≤ n := ⟨by omega, h4k⟩
    have hsub1 : Finset.Ico (k n - 1) (2 * k n - 1) ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hsub2 : Finset.Ico (2 * k n - 1) (4 * k n - 1) ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hterm (j : ℕ) : c n j ^ 2 =
        (if j ∈ Finset.Ico (k n - 1) (2 * k n - 1) then
          u 0 ^ 2 * ((k n : ℝ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) else 0) +
        (if j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1) then
          u 1 ^ 2 * ((k n : ℝ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) else 0) := by
      simp only [c, ite_eq_left hpair, Finset.mem_Ico]
      by_cases h1j : k n - 1 ≤ j ∧ j < 2 * k n - 1
      · have h2j : ¬ (2 * k n - 1 ≤ j ∧ j < 4 * k n - 1) := by omega
        rw [ite_eq_left h1j, ite_eq_right (fun h ↦ absurd h h2j),
          ite_eq_left h1j, ite_eq_right (fun h ↦ absurd h h2j)]
        simp only [add_zero, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]; ring
      · by_cases h2j : 2 * k n - 1 ≤ j ∧ j < 4 * k n - 1
        · rw [ite_eq_right (fun h ↦ absurd h h1j), ite_eq_left h2j,
            ite_eq_right (fun h ↦ absurd h h1j), ite_eq_left h2j]
          simp only [zero_add, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]; ring
        · rw [ite_eq_right (fun h ↦ absurd h h1j), ite_eq_right (fun h ↦ absurd h h2j),
            ite_eq_right (fun h ↦ absurd h h1j), ite_eq_right (fun h ↦ absurd h h2j)]
          norm_num
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub1, Finset.inter_eq_right.mpr hsub2, ← Finset.mul_sum]
  have hc_fourth : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 4) atTop (𝓝 0) := by
    let M : ℝ := (|u 0| + |u 1|) ^ 2
    have h_dom : Tendsto (fun n ↦ (M / (k n : ℝ)) * ∑ j ∈ Finset.range n, c n j ^ 2)
        atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk_top)).mul hc_sq
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ h_dom
    filter_upwards [hk_gt1, h4k_le_n] with n hk2 h4k
    have hpair : 0 < k n ∧ 4 * k n ≤ n := ⟨by omega, h4k⟩
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show c n j ^ 4 = c n j ^ 2 * c n j ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hsqrt_pos : 0 < Real.sqrt (k n : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hbnd (a : ℝ) (P : Prop) [Decidable P] (hP : P → k n ≤ j + 1) :
        |(if P then a / ((j + 1 : ℕ) : ℝ) else 0)| ≤ |a| / (k n : ℝ) := by
      split_ifs with h
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hk_pos (by exact_mod_cast hP h)
      · rw [abs_zero]; positivity
    have hc_abs : |c n j| ≤ (|u 0| + |u 1|) / Real.sqrt (k n : ℝ) := by
      simp only [c, ite_eq_left hpair, abs_mul, abs_of_nonneg hsqrt_pos.le]
      calc Real.sqrt (k n : ℝ) * |_ + _|
          ≤ Real.sqrt (k n : ℝ) * (|u 0| / (k n : ℝ) + |u 1| / (k n : ℝ)) := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add
              (hbnd (u 0) (k n - 1 ≤ j ∧ j < 2 * k n - 1) (fun h ↦ by omega))
              (hbnd (u 1) (2 * k n - 1 ≤ j ∧ j < 4 * k n - 1) (fun h ↦ by omega)))
        _ = Real.sqrt (k n : ℝ) * ((|u 0| + |u 1|) / (k n : ℝ)) := by rw [← add_div]
        _ = (|u 0| + |u 1|) / Real.sqrt (k n : ℝ) := by
            field_simp [hk_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hk_pos.le, mul_comm]
    rw [← sq_abs (c n j)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc_abs 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt hk_pos.le])
  have hS := tendstoInDistribution_sum_mul_exp_sub_one h_exp hc_sq hc_fourth
  let detBias : ℕ → ℝ := fun n ↦
    if 0 < k n ∧ 4 * k n ≤ n then
      Real.sqrt (k n : ℝ) *
        (u 0 * ((∑ j ∈ Finset.Ico (k n - 1) (2 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log 2) +
         u 1 * ((∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) -
           Real.log 2))
    else 0
  have hdet_zero : Tendsto detBias atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := |u 0| / 2 + |u 1| / 4).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top)))
    filter_upwards [hk_gt1, h4k_le_n] with n hk2 h4k
    have hpair : 0 < k n ∧ 4 * k n ≤ n := ⟨by omega, h4k⟩
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hsqrt_pos : 0 < Real.sqrt (k n : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hb1 := sum_Ico_inv_sub_log_two_bounds (a := k n) (by omega)
    have hb2 : 0 ≤ (∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1),
          1 / ((j + 1 : ℕ) : ℝ)) - Real.log 2 ∧
        (∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log 2 ≤
          1 / (4 * (k n : ℝ)) := by
      simpa [show 2 * (2 * k n) = 4 * k n by ring, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (2 * (k n : ℝ)) = 4 * (k n : ℝ) by ring] using
        sum_Ico_inv_sub_log_two_bounds (a := 2 * k n) (by omega)
    simp only [detBias, ite_eq_left hpair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_pos.le]
    have htri : |u 0 * ((∑ j ∈ Finset.Ico (k n - 1) (2 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) -
          Real.log 2) +
        u 1 * ((∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) -
          Real.log 2)| ≤ |u 0| / (2 * (k n : ℝ)) + |u 1| / (4 * (k n : ℝ)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, div_eq_mul_inv,
        div_eq_mul_inv]
      simp only [one_div] at hb1 hb2 ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left hb1.2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb2.2 (abs_nonneg _))
    calc Real.sqrt (k n : ℝ) * |_|
        ≤ Real.sqrt (k n : ℝ) * (|u 0| / (2 * (k n : ℝ)) + |u 1| / (4 * (k n : ℝ))) := by gcongr
      _ = (|u 0| / 2 + |u 1| / 4) * Real.sqrt (k n : ℝ) / (k n : ℝ) := by ring
      _ = (|u 0| / 2 + |u 1| / 4) / Real.sqrt (k n : ℝ) :=
          (div_eq_div_iff hk_pos.ne' hsqrt_pos.ne').mpr
            (by rw [mul_assoc, Real.mul_self_sqrt hk_pos.le])
  have hproj_aem (n : ℕ) : AEMeasurable
      (fun e : Fin n → ℝ ↦ ⟪Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta), u⟫)
      (P_exp n) := (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hX_aem n)
  rw [inner_zero_left]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS hproj_aem fun ε hε ↦
    tendsto_const_nhds.congr' ?_
  filter_upwards [hk_gt1, h4k_le_n,
    hdet_zero.eventually (Metric.ball_mem_nhds 0 hε)] with n hk2 h4k hdet_lt
  have hpair : 0 < k n ∧ 4 * k n ≤ n := ⟨by omega, h4k⟩
  have hemp : {e : Fin n → ℝ | ε ≤ dist
      ⟪Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta), u⟫
      (∑ j : Fin n, c n j.val * (e j - 1))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    have hinner : ⟪Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta), u⟫ =
        Real.sqrt (k n : ℝ) *
          (u 0 * (pickandsU1 k n e - Real.log 2) + u 1 * (pickandsU2 k n e - Real.log 2)) := by
      rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [pickandsVec, pickandsTheta, RCLike.inner_apply, mul_comm]
    have hsub1 : Finset.Ico (k n - 1) (2 * k n - 1) ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hsub2 : Finset.Ico (2 * k n - 1) (4 * k n - 1) ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hsum_eq : ∑ j : Fin n, c n j.val * (e j - 1) =
        Real.sqrt (k n : ℝ) * (u 0 * (pickandsU1 k n e -
          ∑ j ∈ Finset.Ico (k n - 1) (2 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ)) +
          u 1 * (pickandsU2 k n e -
          ∑ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1), 1 / ((j + 1 : ℕ) : ℝ))) := by
      have h_lhs : ∑ j : Fin n, c n j.val * (e j - 1) =
          ∑ j ∈ Finset.range n, (if hj : j < n then c n j * (e ⟨j, hj⟩ - 1) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      have h_term (j : ℕ) : (if hj : j < n then c n j * (e ⟨j, hj⟩ - 1) else 0) =
          (if j ∈ Finset.Ico (k n - 1) (2 * k n - 1) then Real.sqrt (k n : ℝ) * u 0 *
            (((if hjn : j < n then e ⟨j, hjn⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)) else 0) +
          (if j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1) then Real.sqrt (k n : ℝ) * u 1 *
            (((if hjn : j < n then e ⟨j, hjn⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ)) else 0) := by
        by_cases hjn : j < n
        · simp only [hjn, ↓reduceDIte, c, ite_eq_left hpair, Finset.mem_Ico]
          split_ifs <;> ring
        · have h1 : ¬ j ∈ Finset.Ico (k n - 1) (2 * k n - 1) := fun h ↦
            hjn (Finset.mem_range.mp (hsub1 h))
          have h2 : ¬ j ∈ Finset.Ico (2 * k n - 1) (4 * k n - 1) := fun h ↦
            hjn (Finset.mem_range.mp (hsub2 h))
          simp [hjn, h1, h2]
      rw [h_lhs]; simp_rw [h_term]; rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub1,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub2]
      simp_rw [← Finset.mul_sum]
      rw [pickandsU1, ite_eq_left hpair, pickandsU2, ite_eq_left hpair,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hsub_div (s : Finset ℕ) :
          ∑ j ∈ s, ((if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ) -
            1 / ((j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ s, ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) / ((j + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub_div, hsub_div]; ring
    have hpt : ⟪Real.sqrt (k n : ℝ) • (pickandsVec k n e - pickandsTheta), u⟫ =
        (∑ j : Fin n, c n j.val * (e j - 1)) + detBias n := by
      rw [hinner, hsum_eq]; simp only [detBias, ite_eq_left hpair]; ring
    rw [Set.mem_ofPred_eq, hpt, Real.dist_eq, add_sub_cancel_left] at he
    exact not_lt_of_ge he (by simpa [Real.dist_eq] using hdet_lt)
  rw [hemp, measureReal_empty]

private noncomputable def pickandsMap (γ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.log 2)⁻¹ *
    (Real.log (Real.exp (γ * z 0) - 1) + γ * z 1 - Real.log (Real.exp (γ * z 1) - 1))

private noncomputable def pickandsGrad (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.log 2)⁻¹ • WithLp.toLp 2 ![γ * 2 ^ γ / (2 ^ γ - 1), -γ / (2 ^ γ - 1)]

private lemma measurable_pickandsMap (γ : ℝ) : Measurable (pickandsMap γ) := by
  unfold pickandsMap
  have hm0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hm1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  exact measurable_const.mul (((Real.measurable_log.comp
    ((Real.measurable_exp.comp (measurable_const.mul hm0)).sub measurable_const)).add
    (measurable_const.mul hm1)).sub (Real.measurable_log.comp
    ((Real.measurable_exp.comp (measurable_const.mul hm1)).sub measurable_const)))

private lemma pickandsMap_theta (γ : ℝ) : pickandsMap γ pickandsTheta = γ := by
  dsimp only [pickandsMap, pickandsTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.log (Real.exp (γ * Real.log 2) - 1) + γ * Real.log 2 -
      Real.log (Real.exp (γ * Real.log 2) - 1) = γ * Real.log 2 by ring,
    mul_comm γ (Real.log 2), inv_mul_cancel_left₀ (Real.log_pos one_lt_two).ne']

private lemma hasFDerivAt_pickandsMap {γ : ℝ} (hγ : 0 < γ) :
    HasFDerivAt (pickandsMap γ) (innerSL ℝ (pickandsGrad γ)) pickandsTheta := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hexp_eq : Real.exp (γ * Real.log 2) = (2 : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have hden_ne : (2 : ℝ) ^ γ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two hγ).ne'
  have h_log_proj (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hp : p pickandsTheta = Real.log 2) :
      HasFDerivAt (fun z ↦ Real.log (Real.exp (γ * p z) - 1))
        ((γ * (2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1)) • p) pickandsTheta := by
    have he : HasFDerivAt (fun z ↦ Real.exp (γ * p z) - 1)
        ((γ * (2 : ℝ) ^ γ) • p) pickandsTheta := by
      refine ((p.hasFDerivAt (x := pickandsTheta).const_mul γ).exp.sub_const 1).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, hp, hexp_eq]; ring
    refine (he.log (by simp only [hp, hexp_eq]; exact hden_ne)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, hp, hexp_eq]; ring
  have h_full := (((h_log_proj p0 rfl).add
    ((p1.hasFDerivAt (x := pickandsTheta)).const_mul γ)).sub (h_log_proj p1 rfl)).const_mul
    (Real.log 2)⁻¹
  refine h_full.congr_fderiv ?_
  ext h
  have hp0_h (v : EuclideanSpace ℝ (Fin 2)) : p0 v = v 0 := rfl
  have hp1_h (v : EuclideanSpace ℝ (Fin 2)) : p1 v = v 1 := rfl
  simp only [smul_apply, add_apply, sub_apply, hp0_h, hp1_h, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, pickandsGrad,
    PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden_ne]; ring

private lemma pickandsGrad_quadForm {γ : ℝ} (hγ : 0 < γ) :
    (pickandsGrad γ).ofLp ⬝ᵥ pickandsCov.mulVec (pickandsGrad γ).ofLp =
      pickandsAsympVar γ := by
  have h2g : (2 : ℝ) ^ γ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two hγ).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show pickandsAsympVar γ =
    γ ^ 2 * (2 ^ (2 * γ + 1) + 1) / (4 * (Real.log 2) ^ 2 * (2 ^ γ - 1) ^ 2) from rfl]
  simp only [pickandsGrad, pickandsCov, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
    zero_ne_one, not_false_eq_true, one_ne_zero, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (2 : ℝ) ^ (2 * γ + 1) = 2 * ((2 : ℝ) ^ γ) ^ 2 by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm 2 γ, Real.rpow_mul two_pos.le,
      Real.rpow_two]; ring]
  field_simp [h2g, hlog2]; ring

private lemma tendstoInDistribution_pickandsMap_of_delta
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {α : ℝ} (hα : 0 < α) (k : ℕ → ℕ)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (e : Fin n → ℝ) ↦ Real.sqrt (k n : ℝ) * (pickandsMap α⁻¹ (pickandsVec k n e) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  let _ := h_exp
  let P_exp : (n : ℕ) → Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  have hγ : 0 < α⁻¹ := inv_pos.mpr hα
  let v_grad : ℝ≥0 := ⟨(pickandsGrad α⁻¹).ofLp ⬝ᵥ pickandsCov.mulVec (pickandsGrad α⁻¹).ofLp,
    posSemidef_pickandsCov.dotProduct_mulVec_nonneg (pickandsGrad α⁻¹).ofLp⟩
  have hW_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_grad)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) :=
    (NNReal.coe_injective (pickandsGrad_quadForm hγ) :
      v_grad = NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹)) ▸ HasLaw.id
  have hr_top : Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top)).congr fun _ ↦ rfl
  have h_delta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (P := P_exp) (P' := multivariateGaussian 0 pickandsCov)
    (P'' := gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹)))
    (r := fun n ↦ Real.sqrt (k n : ℝ))
    (Y := pickandsVec k) (θ := pickandsTheta) (grad := pickandsGrad α⁻¹)
    (W := id) posSemidef_pickandsCov hr_top
    (tendstoInDistribution_pickandsVec h_exp k hk_top hkn_zero) HasLaw.id
    (fun n ↦ ((measurable_pickandsMap α⁻¹).comp (measurable_pickandsVec k n)).aemeasurable)
    (hasFDerivAt_pickandsMap hγ) hW_law
  simpa only [pickandsMap_theta α⁻¹] using h_delta

private lemma tendsto_prob_weightPickands_rem
    (h_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1))
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ε ≤ dist
        (Real.sqrt (k n : ℝ) * (pickandsOfOrderStat n (k n)
          (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) - α⁻¹))
        (Real.sqrt (k n : ℝ) * (pickandsMap α⁻¹ (pickandsVec k n e) - α⁻¹))})
      atTop (𝓝 0) := by
  let _ := h_exp
  let P_exp : (n : ℕ) → Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  have hα : 0 < α := (hasRegularlyVaryingTailQuantile_iff.mp hrv).1
  have hγ : 0 < α⁻¹ := inv_pos.mpr hα
  let γ : ℝ := α⁻¹
  let k₄ : ℕ → ℕ := fun n ↦ 4 * k n
  have hk₄_top : Tendsto k₄ atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b
    ⟨N, fun n hn ↦ by have := hN n hn; dsimp only [k₄]; omega⟩
  have hk₄n_zero : Tendsto (fun n : ℕ ↦ (k₄ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [k₄, mul_div_assoc'] using hkn_zero.const_mul 4
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have ht₄_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k₄ n : ℝ)) atTop atTop := by
    rw [show (fun n : ℕ ↦ (n : ℝ) / (k₄ n : ℝ)) =
      fun n : ℕ ↦ (1 / 4 : ℝ) * ((n : ℝ) / (k n : ℝ)) from
      funext fun n ↦ by simp only [k₄, Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact Tendsto.const_mul_atTop (by norm_num) htn_top
  obtain ⟨T_A, hTA_gt1, hTA_prop, hA_mul⟩ := exists_abs_A_mul_factor_of_2rv hrv h2rv
  let Q_lim := secondOrderLimit α⁻¹ ρ
  have hQ_cont : ContinuousOn Q_lim (Icc (1 / 2 : ℝ) 8) := by
    rw [show Q_lim = fun x : ℝ ↦ x ^ α⁻¹ * if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ from
      funext fun x ↦ secondOrderLimit_apply α⁻¹ ρ x]
    refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (by change x ≠ 0; linarith [hx.1])).mul ?_
    split_ifs
    · exact continuousOn_id.log fun x hx ↦ by change x ≠ 0; linarith [hx.1]
    · exact ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (by change x ≠ 0; linarith [hx.1])).sub continuousOn_const).div_const ρ
  obtain ⟨M_Q, hM_Q_bd⟩ := (isCompact_Icc.image_of_continuousOn hQ_cont.abs).bddAbove
  let M : ℝ := max M_Q 1 + 1
  have hM_pos : 0 < M := by linarith [le_max_right M_Q 1]
  obtain ⟨T_Q, hT_Q⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (h2rv.tendstoUniformlyOn_Icc hrv (a := 1 / 2) (b := 8) (by norm_num)) 1 zero_lt_one)
  let c₀ : ℝ := ((2 : ℝ) ^ (γ / 2) - 1) / 2
  have hc₀_pos : 0 < c₀ := by
    have : (1 : ℝ) < (2 : ℝ) ^ (γ / 2) := Real.one_lt_rpow one_lt_two (by positivity)
    dsimp only [c₀]; linarith
  let K : ℝ := (Real.log 2)⁻¹ * c₀⁻¹ * 3 * M * (2 ^ (-ρ) + 1)
  have hK_pos : 0 < K := by have := Real.log_pos one_lt_two; positivity
  have h_A_t4_sqrt :
      Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k₄ n : ℝ))|) atTop (𝓝 0) := by
    have h_rv_A := h2rv.isRegularlyVarying_abs hrv
    have h_quot := (h_rv_A.tendsto_div (c := 1 / 4) (by norm_num)).comp htn_top
    have h_prod := (h_quot.mul (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2)
      hk_top)).mul (tendsto_natCast_mul_abs_zero hkA)
    rw [mul_zero] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [hk_top.eventually_ge_atTop 1,
      htn_top.eventually (eventually_ne_atTop 0),
      htn_top.eventually h_rv_A.eventually_ne_zero] with n hk1 _ hA_ne
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have h_t4_eq : (1 / 4 : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) / (k₄ n : ℝ) := by
      simp only [k₄, Nat.cast_mul, Nat.cast_ofNat]; ring
    have h_sqrt_eq : Real.sqrt (k n : ℝ) = (k n : ℝ) ^ (-(1 / 2 : ℝ)) * (k n : ℝ) := by
      calc Real.sqrt (k n : ℝ) = (k n : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by
            rw [Real.sqrt_eq_rpow]; congr 1; norm_num
        _ = (k n : ℝ) ^ (-(1 / 2 : ℝ)) * (k n : ℝ) := by rw [Real.rpow_add hk_pos, Real.rpow_one]
    dsimp only [Function.comp_apply]; rw [h_t4_eq, h_sqrt_eq]; field_simp [hA_ne]
  have h_A_t4_zero : Tendsto (fun n : ℕ ↦ |A ((n : ℝ) / (k₄ n : ℝ))|) atTop (𝓝 0) := by
    have h := ((hasSecondOrderRegularVariation_def _ _ _ _ ▸ h2rv).2.2.2.1.abs).comp ht₄_top
    rw [abs_zero] at h; exact h.congr fun _ ↦ rfl
  let B₁ (n : ℕ) : Set (Fin n → ℝ) :=
    {e | ¬ (0 < k₄ n ∧ k₄ n ≤ n ∧
      (if h : 0 < k₄ n ∧ k₄ n ≤ n then
        Real.exp (renyiExpOrderStat n e ⟨k₄ n - 1, by omega⟩) / ((n : ℝ) / (k₄ n : ℝ))
      else 0) ∈ Icc (1 / 2 : ℝ) 2)}
  let B₂ (n : ℕ) : Set (Fin n → ℝ) :=
    {e | Real.log 2 / 2 ≤ ‖pickandsVec k n e - pickandsTheta‖}
  have hB₁_zero := tendsto_prob_renyiExp_div_mem_Icc h_exp hk₄_top hk₄n_zero
  have hB₂_zero : Tendsto (fun n ↦ (P_exp n).real (B₂ n)) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top))
      (tendstoInDistribution_pickandsVec h_exp k hk_top hkn_zero) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hB₁_zero.add hB₂_zero)
  have h_c0_ev :
      ∀ᶠ (n : ℕ) in atTop, (2 * M * (2 ^ (-ρ) + 1)) * |A ((n : ℝ) / (k₄ n : ℝ))| ≤ c₀ := by
    have h := h_A_t4_zero.const_mul (2 * M * (2 ^ (-ρ) + 1)); rw [mul_zero] at h
    exact (h.congr fun _ ↦ rfl).eventually_le_const hc₀_pos
  have hK_ev :
      ∀ᶠ (n : ℕ) in atTop, K * (Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k₄ n : ℝ))|) < ε := by
    have h := h_A_t4_sqrt.const_mul K; rw [mul_zero] at h
    exact (h.congr fun _ ↦ rfl).eventually (gt_mem_nhds hε)
  filter_upwards [hk_top.eventually_ge_atTop 1,
    eventually_mul_le_of_div_tendsto_zero (by norm_num : 0 < 4) hkn_zero,
    ht₄_top.eventually_ge_atTop (2 * max T_A T_Q), h_c0_ev, hK_ev] with
    n hk1 h4k ht4_ge h_c0_le hK_lt
  refine measureReal_pi_exp_le_of_subset_bad n ?_
  intro e he; by_contra! hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  obtain ⟨_, hnot1, hnot2⟩ := hnot
  have hk4_pos : 0 < k₄ n := by omega
  have hT_mem : Real.exp (renyiExpOrderStat n e ⟨k₄ n - 1, by omega⟩) / ((n : ℝ) / (k₄ n : ℝ)) ∈
      Icc (1 / 2 : ℝ) 2 := by
    by_contra h_bad
    exact hnot1 fun h1 h2 h3 ↦ h_bad (by rwa [dite_eq_left ⟨h1, h2⟩] at h3)
  have hvec_lt : ‖pickandsVec k n e - pickandsTheta‖ < Real.log 2 / 2 := by
    by_contra! h_bad; exact hnot2 h_bad
  have hcoord_le (i : Fin 2) : |(pickandsVec k n e - pickandsTheta) i| ≤
      ‖pickandsVec k n e - pickandsTheta‖ := by
    simpa using PiLp.norm_apply_le (pickandsVec k n e - pickandsTheta) i
  let u₁ : ℝ := pickandsU1 k n e; let u₂ : ℝ := pickandsU2 k n e
  have hu1_lt : |u₁ - Real.log 2| < Real.log 2 / 2 := by
    have h0 : |u₁ - Real.log 2| ≤ ‖pickandsVec k n e - pickandsTheta‖ := by
      simpa [pickandsVec, pickandsTheta, u₁] using hcoord_le 0
    exact h0.trans_lt hvec_lt
  have hu2_lt : |u₂ - Real.log 2| < Real.log 2 / 2 := by
    have h1 : |u₂ - Real.log 2| ≤ ‖pickandsVec k n e - pickandsTheta‖ := by
      simpa [pickandsVec, pickandsTheta, u₂] using hcoord_le 1
    exact h1.trans_lt hvec_lt
  have hu1_lo : Real.log 2 / 2 < u₁ := by linarith [(abs_lt.mp hu1_lt).1]
  have hu1_hi : u₁ < 3 / 2 * Real.log 2 := by linarith [(abs_lt.mp hu1_lt).2]
  have hu2_lo : Real.log 2 / 2 < u₂ := by linarith [(abs_lt.mp hu2_lt).1]
  have hu2_hi : u₂ < 3 / 2 * Real.log 2 := by linarith [(abs_lt.mp hu2_lt).2]
  let x₁ : ℝ := Real.exp (u₁ + u₂); let x₂ : ℝ := Real.exp u₂
  have hexp_mem (z : ℝ) (hz0 : 0 ≤ z) (hz3 : z ≤ 3 * Real.log 2) :
      Real.exp z ∈ Icc (1 / 2 : ℝ) 8 :=
    ⟨(by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_exp hz0),
      (Real.exp_le_exp.mpr hz3).trans_eq (by
        rw [show (3 : ℝ) * Real.log 2 = Real.log (2 ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]; norm_num)⟩
  have hx1_mem := hexp_mem (u₁ + u₂) (by linarith [Real.log_pos one_lt_two]) (by linarith)
  have hx2_mem := hexp_mem u₂ (by linarith [Real.log_pos one_lt_two])
    (by linarith [Real.log_pos one_lt_two])
  let t₄ : ℝ := (n : ℝ) / (k₄ n : ℝ)
  have ht4_pos : 0 < t₄ :=
    div_pos (Nat.cast_pos.mpr (hk4_pos.trans_le h4k)) (Nat.cast_pos.mpr hk4_pos)
  let T₄ : ℝ := Real.exp (renyiExpOrderStat n e ⟨k₄ n - 1, by omega⟩)
  have hT₄_ge_half : t₄ / 2 ≤ T₄ := by
    have h := hT_mem.1; rw [le_div_iff₀ ht4_pos] at h; linarith
  have hT₄_ge_TA : T_A ≤ T₄ := (le_max_left _ _).trans (by linarith [ht4_ge])
  have hT₄_ge_TQ : T_Q ≤ T₄ := (le_max_right _ _).trans (by linarith [ht4_ge])
  have ht4_ge_TA : T_A ≤ t₄ := by linarith [le_max_left T_A T_Q, ht4_ge, hTA_gt1]
  have hUT_pos : 0 < tailQuantile μ T₄ := (hTA_prop T₄ hT₄_ge_TA).1
  have hAT_le : |A T₄| ≤ (2 ^ (-ρ) + 1) * |A t₄| := by
    rw [show T₄ = (T₄ / t₄) * t₄ by field_simp [ht4_pos.ne']]
    exact hA_mul t₄ ht4_ge_TA (T₄ / t₄) hT_mem
  have hQ_bd (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 8) :
      |tailQuantile μ (T₄ * x) / tailQuantile μ T₄ - x ^ γ| ≤ M * |A T₄| := by
    have hdist : |(tailQuantile μ (T₄ * x) / tailQuantile μ T₄ - x ^ γ) / A T₄ - Q_lim x| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm, γ, Q_lim] using hT_Q T₄ hT₄_ge_TQ x hx
    have hQ_le : |Q_lim x| ≤ max M_Q 1 :=
      (hM_Q_bd (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hdiv_le : |(tailQuantile μ (T₄ * x) / tailQuantile μ T₄ - x ^ γ) / A T₄| ≤ M := by
      linarith [abs_sub_abs_le_abs_sub
        ((tailQuantile μ (T₄ * x) / tailQuantile μ T₄ - x ^ γ) / A T₄) (Q_lim x)]
    rw [abs_div] at hdiv_le
    exact (div_le_iff₀ (abs_pos.mpr (hTA_prop T₄ hT₄_ge_TA).2)).mp hdiv_le
  let a_n := tailQuantile μ (T₄ * x₁) / tailQuantile μ T₄ -
    tailQuantile μ (T₄ * x₂) / tailQuantile μ T₄
  let b_n := tailQuantile μ (T₄ * x₂) / tailQuantile μ T₄ - 1
  let a₀ := x₁ ^ γ - x₂ ^ γ; let b₀ := x₂ ^ γ - 1
  have ha_err : |a_n - a₀| ≤ 2 * M * |A T₄| := by
    rw [show a_n - a₀ = (tailQuantile μ (T₄ * x₁) / tailQuantile μ T₄ - x₁ ^ γ) -
        (tailQuantile μ (T₄ * x₂) / tailQuantile μ T₄ - x₂ ^ γ) by dsimp only [a_n, a₀]; ring]
    exact (abs_sub _ _).trans (by linarith [hQ_bd x₁ hx1_mem, hQ_bd x₂ hx2_mem])
  have hb_err : |b_n - b₀| ≤ M * |A T₄| := by
    rw [show b_n - b₀ = tailQuantile μ (T₄ * x₂) / tailQuantile μ T₄ - x₂ ^ γ by
      dsimp only [b_n, b₀]; ring]
    exact hQ_bd x₂ hx2_mem
  have h2g_half : (2 : ℝ) ^ (γ / 2) ≤ Real.exp ((Real.log 2 / 2) * γ) :=
    le_of_eq (by rw [Real.rpow_def_of_pos two_pos]; ring_nf)
  have ha0_ge : 2 * c₀ ≤ a₀ := by
    have hx2_rpow : 1 ≤ x₂ ^ γ :=
      Real.one_le_rpow (Real.one_le_exp (by linarith [Real.log_pos one_lt_two])) hγ.le
    have hx1_eq : x₁ ^ γ = x₂ ^ γ * Real.exp (γ * u₁) := by
      dsimp only [x₁, x₂]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.log_exp, add_mul, Real.exp_add]; ring_nf
    have h_e1 : (2 : ℝ) ^ (γ / 2) - 1 ≤ Real.exp (γ * u₁) - 1 := by
      have hmul : (Real.log 2 / 2) * γ ≤ γ * u₁ := by
        nlinarith [hu1_lo, hγ]
      linarith [h2g_half, Real.exp_le_exp.mpr hmul]
    calc 2 * c₀ = (2 : ℝ) ^ (γ / 2) - 1 := by dsimp only [c₀]; ring
      _ ≤ x₂ ^ γ * (Real.exp (γ * u₁) - 1) := by
          nlinarith [Real.one_lt_rpow one_lt_two (by positivity : 0 < γ / 2)]
      _ = a₀ := by dsimp only [a₀]; rw [hx1_eq]; ring
  have hb0_ge : 2 * c₀ ≤ b₀ := by
    have h_e2 : (2 : ℝ) ^ (γ / 2) ≤ x₂ ^ γ := by
      refine h2g_half.trans ?_; dsimp only [x₂]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu2_lo.le hγ.le)
    dsimp only [b₀, c₀]; linarith
  have herr_c0 : 2 * M * |A T₄| ≤ c₀ :=
    (mul_le_mul_of_nonneg_left hAT_le (by positivity)).trans (by linarith [h_c0_le])
  have han_ge : c₀ ≤ a_n := by linarith [(abs_le.mp (ha_err.trans herr_c0)).1]
  have hbn_ge : c₀ ≤ b_n := by
    have h_m : M * |A T₄| ≤ c₀ := by linarith [herr_c0, mul_nonneg hM_pos.le (abs_nonneg (A T₄))]
    linarith [(abs_le.mp (hb_err.trans h_m)).1]
  have hpair_pick : 0 < k n ∧ 4 * k n ≤ n := ⟨hk1, h4k⟩
  have h_split1 : renyiExpOrderStat n e ⟨k n - 1, by omega⟩ =
      u₁ + u₂ + renyiExpOrderStat n e ⟨k₄ n - 1, by omega⟩ := by
    rw [renyiExpOrderStat_ico_split (a := k n - 1) (b := 2 * k n - 1) (by omega) (by omega) e,
      renyiExpOrderStat_ico_split (a := 2 * k n - 1) (b := 4 * k n - 1) (by omega) (by omega) e]
    simp only [u₁, u₂, pickandsU1, pickandsU2, ite_eq_left hpair_pick, k₄]; ring
  have h_split2 : renyiExpOrderStat n e ⟨2 * k n - 1, by omega⟩ =
      u₂ + renyiExpOrderStat n e ⟨k₄ n - 1, by omega⟩ := by
    rw [renyiExpOrderStat_ico_split (a := 2 * k n - 1) (b := 4 * k n - 1) (by omega) (by omega) e]
    simp only [u₂, pickandsU2, ite_eq_left hpair_pick, k₄]
  have h_pick_eq : pickandsOfOrderStat n (k n)
      (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) =
      (Real.log 2)⁻¹ * (Real.log a_n - Real.log b_n) := by
    rw [pickandsOfOrderStat, dite_eq_left hpair_pick,
      show Real.exp (renyiExpOrderStat n e ⟨k n - 1, by omega⟩) = T₄ * x₁ from by
        rw [h_split1, add_comm (u₁ + u₂), Real.exp_add],
      show Real.exp (renyiExpOrderStat n e ⟨2 * k n - 1, by omega⟩) = T₄ * x₂ from by
        rw [h_split2, add_comm u₂, Real.exp_add],
      show Real.exp (renyiExpOrderStat n e ⟨4 * k n - 1, by omega⟩) = T₄ from rfl,
      show (tailQuantile μ (T₄ * x₁) - tailQuantile μ (T₄ * x₂)) /
        (tailQuantile μ (T₄ * x₂) - tailQuantile μ T₄) = a_n / b_n from by
        dsimp only [a_n, b_n]; field_simp [hUT_pos.ne'],
      Real.log_div (hc₀_pos.trans_le han_ge).ne' (hc₀_pos.trans_le hbn_ge).ne']
  have h_map_eq : pickandsMap γ (pickandsVec k n e) =
      (Real.log 2)⁻¹ * (Real.log a₀ - Real.log b₀) := by
    have ha0_factor : a₀ = Real.exp (γ * u₂) * (Real.exp (γ * u₁) - 1) := by
      dsimp only [a₀, x₁, x₂]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.log_exp, mul_comm (u₁ + u₂), mul_comm u₂, mul_add, Real.exp_add]; ring
    have hb0_eq : b₀ = Real.exp (γ * u₂) - 1 := by
      dsimp only [b₀, x₂]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm u₂]
    have hgu1 : 0 < γ * u₁ := mul_pos hγ (by linarith [Real.log_pos one_lt_two])
    have he1_pos : 0 < Real.exp (γ * u₁) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hgu1)
    rw [ha0_factor, Real.log_mul (Real.exp_pos _).ne' he1_pos.ne', Real.log_exp, hb0_eq]
    dsimp only [pickandsMap, pickandsVec, u₁, u₂]; congr 1; simp [add_comm]
  have hdist_le : dist
      (Real.sqrt (k n : ℝ) * (pickandsOfOrderStat n (k n)
        (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) - γ))
      (Real.sqrt (k n : ℝ) * (pickandsMap γ (pickandsVec k n e) - γ)) ≤
      K * (Real.sqrt (k n : ℝ) * |A t₄|) := by
    rw [Real.dist_eq, h_pick_eq, h_map_eq,
      show Real.sqrt (k n : ℝ) * ((Real.log 2)⁻¹ * (Real.log a_n - Real.log b_n) - γ) -
        Real.sqrt (k n : ℝ) * ((Real.log 2)⁻¹ * (Real.log a₀ - Real.log b₀) - γ) =
        Real.sqrt (k n : ℝ) * (Real.log 2)⁻¹ *
          ((Real.log a_n - Real.log a₀) - (Real.log b_n - Real.log b₀)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (inv_pos.mpr (Real.log_pos one_lt_two))]
    have hlog_bd : |(Real.log a_n - Real.log a₀) - (Real.log b_n - Real.log b₀)| ≤
        c₀⁻¹ * 3 * M * |A T₄| := by
      calc |(Real.log a_n - Real.log a₀) - (Real.log b_n - Real.log b₀)|
          ≤ |Real.log a_n - Real.log a₀| + |Real.log b_n - Real.log b₀| := abs_sub _ _
        _ ≤ c₀⁻¹ * |a_n - a₀| + c₀⁻¹ * |b_n - b₀| :=
            add_le_add (abs_log_sub_log_le_of_le hc₀_pos han_ge (by linarith))
              (abs_log_sub_log_le_of_le hc₀_pos hbn_ge (by linarith))
        _ ≤ c₀⁻¹ * (2 * M * |A T₄|) + c₀⁻¹ * (M * |A T₄|) := by gcongr
        _ = c₀⁻¹ * 3 * M * |A T₄| := by ring
    calc Real.sqrt (k n : ℝ) * (Real.log 2)⁻¹ * |_ - _|
        ≤ Real.sqrt (k n : ℝ) * (Real.log 2)⁻¹ *
            (c₀⁻¹ * 3 * M * ((2 ^ (-ρ) + 1) * |A t₄|)) := by
          gcongr; exact hlog_bd.trans (mul_le_mul_of_nonneg_left hAT_le (by positivity))
      _ = K * (Real.sqrt (k n : ℝ) * |A t₄|) := by dsimp only [K]; ring
  exact not_lt_of_ge (he.trans hdist_le) hK_lt

/-- **Asymptotic normality of the weight-based Pickands estimator (`\eqref{eq:asympnormHP}`)**:
under second-order regular variation (`\eqref{eq:2rv}`) of the tail quantile function `U`,
`k(n) → ∞`, `k(n) / n → 0`, and `k(n) A(n / k(n)) → 0`, the centered and scaled Pickands
estimator `√(k n) (pickandsEstimatorSeq n (k n) w - α⁻¹)` converges in distribution to
`gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))`. -/
theorem tendstoInDistribution_weightPickands {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (w : Fin n → ℝ) ↦
        Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) w - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  let h_exp := isProbabilityMeasure_expMeasure one_pos
  have hα : 0 < α := (hasRegularlyVaryingTailQuantile_iff.mp hrv).1
  let F : (n : ℕ) → (Fin n → ℝ) → ℝ :=
    fun n y ↦ Real.sqrt (k n : ℝ) * (pickandsOfOrderStat n (k n) y - α⁻¹)
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_const.mul ((measurable_pickandsOfOrderStat n (k n)).sub measurable_const)
  exact tendstoInDistribution_of_ordstat_exp h_exp hpos hcont hFm
    (tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_pickandsMap_of_delta h_exp hα k hk_top hkn_zero)
      (fun n ↦ ((hFm n).comp (measurable_tailQuantile_exp_renyi μ n)).aemeasurable)
      fun _ hε ↦ tendsto_prob_weightPickands_rem h_exp hrv h2rv hk_top hkn_zero hkA hε)

end PickandsEstimator

end Papers.arxiv_2410_22703
