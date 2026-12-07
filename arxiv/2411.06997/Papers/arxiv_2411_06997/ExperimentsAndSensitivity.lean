module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v1, https://arxiv.org/abs/2411.06997v1, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2411_06997.WellPosedness
public import Papers.arxiv_2411_06997.PredictorCorrector

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Numerical Experiments, Separation Fronts, and Sensitivity Analysis

Formalization of Subsection 3.1 (toy convergence problem and space-time error / EOC metrics),
Section 4 (BCT, APT, UVT, and WPT scenarios, reflectance conversion, depth-dependent humidity
profiles, and the separation front and its logarithmic fit), and Section 5 (relative overall $CdS$
concentration and OAT local sensitivity analysis) of Maurizio Ceseri, Roberto Natalini, and Mario
Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation*
(`Ceseri_Natalini_Pezzella_Preprint.tex`).

## Main declarations

- **Subsection 3.1**: `toyWater`, `toyIrradiance`,
  `toyAbsorpDiff`, `toyAbsorpG`,
  `isContinuousSolution_toy`, `isContinuousSolution_toy_unique`,
  `isContinuousSolution_toy_mem_Ioc`,
  `isContinuousSolution_toy_anti_time`, `pcSol_toy_pos`,
  `pcSol_toy_antitone`, `predOnlySol_toy_pos`,
  `predOnlySol_toy_antitone`, `meanSpaceTimeError`,
  `meanSpaceTimeError_eq_zero_iff`, `meanSpaceTimeError_le_ratio_mul`,
  `meanSpaceTimeError_le_four_mul`, `expOrderOfConvergence`,
  `expOrderOfConvergence_rpow_mul`, `tendsto_expOrderOfConvergence`.
- **Section 4**: `absorpFromReflectance`, `bctAbsorpG`,
  `bctAbsorpG_bctNu`, `adimAbsorpDiff_bctAbsorpG`,
  `adimAbsorpG_of_proportional_dim`, `adimAbsorpDiff_of_proportional_dim`,
  `adimAbsorpDiff_self`, `adimAbsorpDiff_bctNu_self`,
  `adimAbsorpDiff_bctNu_bctAbsorpG`,
  `bctNu_eq`, `bctMu_bounds`, `bctXi_nm_bounds`,
  `bctXi_cm_bounds`, `bctWaterProfile`, `separationFront`,
  `isLeast_separationFront`, `separationFront_zero_time`,
  `separationFront_mono_threshold`, `separationFront_monoOn_time`,
  `logSeparationFit`, `deriv_logSeparationFit`,
  `deriv_deriv_logSeparationFit_neg`, `IsVIESolution.mono_absorpG`,
  `apt_nu_table_checks`, `apt_nu_table_printed_checks`,
  `discreteCumulativeConc`,
  `discreteCumulativeConc_pcSol_pos`,
  `discreteCumulativeConc_pcSol_antitone`, `continuousCumulativeConc`,
  `IsVIESolution.continuousCumulativeConc_pos`,
  `IsVIESolution.continuousCumulativeConc_antitoneOn`,
  `wptBarrierWater`, `wptBarrierWater_pcSol_eq_one_of_gt`,
  `wptBarrierWater_pcSol_eq_bct`, `wptBarrierWater_barrierConc_vie`,
  `wptConstWater`, `wptConstWater_conc_le_bct`,
  `wptConstWater_conc_le_bct_of_rate_bound`,
  `wptConstWater_conc_le_bct_nu_quarter_witness`.
- **Section 5**: `discreteOverallConc`, `discreteRelOverallConc`,
  `continuousOverallConc`, `continuousRelOverallConc`,
  `oatStep`, `oatFiniteDiffPlus`, `oatFiniteDiffMinus`,
  `continuousRelOverallConc_antitoneOn_xi`,
  `continuousRelOverallConc_monotoneOn_mu`,
  `continuousRelOverallConc_monotoneOn_nu`,
  `continuousRelOverallConc_oat_witness`,
  `adimAbsorpDiff_optical_depth_nonneg`,
  `IsVIESolution.zero_mu_le_of_adimAbsorpDiff`,
  `continuousRelOverallConc_zero_mu_le`,
  `continuousRelOverallConc_oat_bct_xi_witness`, and OAT finite-difference sign theorems.

## Source correspondence

- Subsection 3.1 (`lines 263–278`): Equations (3.11), (3.12), and (3.13) (Table 1).
- Section 4 (`lines 309–596`): Test 1 (BCT, Equations (4.14) and (4.15), Table 2 with
  $\mathrm{nm}$-to-$\mathrm{cm}$ wavelength conversion verified in `bctXi_nm_bounds` and
  `bctXi_cm_bounds`, Equation (4.16), Table 3, `lines 405–413`), Test 2 (APT, Table 4,
  `apt_nu_table_checks` and `apt_nu_table_printed_checks`), Test 3 (UVT, Equation (4.17)),
  and Test 4 (WPT).
- Section 5 (`lines 598–668`): Equation (5.18), Table 5, and OAT finite-difference quotients
  (`oatFiniteDiffPlus`, `oatFiniteDiffMinus` with signed decrement denominator) and monotonicity
  (`lines 618–626`).

-/

public section

open Set MeasureTheory Filter intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_2411_06997
noncomputable section

/-! ### 1. Convergence Toy Problem and Error / EOC Metrics -/

/-- Toy humidity profile $w(z) = 1 - z$ on $\mathbb{R}$. -/
def toyWater (z : ℝ) : ℝ := 1 - z
theorem toyWater_def (z : ℝ) : toyWater z = 1 - z := by rfl
@[simp, grind =] theorem toyWater_zero : toyWater 0 = 1 := by simp [toyWater_def]
@[simp, grind =] theorem toyWater_one : toyWater 1 = 0 := by simp [toyWater_def]
theorem toyWater_nonneg {z : ℝ} (hz : z ≤ 1) : 0 ≤ toyWater z := by rw [toyWater_def]; linarith
theorem contDiff_toyWater {n : WithTop ℕ∞} : ContDiff ℝ n toyWater := contDiff_const.sub contDiff_id

/-- Toy irradiance profile $I(\lambda) = e^\lambda - 1$ on $\mathbb{R}$. -/
def toyIrradiance (lam : ℝ) : ℝ := Real.exp lam - 1
theorem toyIrradiance_def (lam : ℝ) : toyIrradiance lam = Real.exp lam - 1 := by rfl
@[simp, grind =] theorem toyIrradiance_zero : toyIrradiance 0 = 0 := by simp [toyIrradiance_def]
theorem toyIrradiance_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ toyIrradiance lam := by
  rw [toyIrradiance_def, sub_nonneg]; exact Real.one_le_exp hlam
theorem contDiff_toyIrradiance {n : WithTop ℕ∞} : ContDiff ℝ n toyIrradiance :=
  Real.contDiff_exp.sub contDiff_const

/-- Toy weighted absorptivity difference $(\lambda - 9/10) / (6/5 - \lambda)$. -/
def toyAbsorpDiff (lam : ℝ) : ℝ := (lam - 9 / 10) / (6 / 5 - lam)
theorem toyAbsorpDiff_def (lam : ℝ) : toyAbsorpDiff lam = (lam - 9 / 10) / (6 / 5 - lam) := by rfl
theorem contDiffOn_toyAbsorpDiff {n : WithTop ℕ∞} : ContDiffOn ℝ n toyAbsorpDiff (Icc 0 1) :=
  (contDiff_id.sub contDiff_const).contDiffOn.div (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hlam ↦ by linarith [hlam.2]

/-- Toy sulfate absorptivity $1 - \lambda + 2 \lambda^2 - \frac{4}{5} \lambda^3$. -/
def toyAbsorpG (lam : ℝ) : ℝ := 1 - lam + 2 * lam ^ 2 - (4 / 5) * lam ^ 3
theorem toyAbsorpG_def (lam : ℝ) :
    toyAbsorpG lam = 1 - lam + 2 * lam ^ 2 - (4 / 5) * lam ^ 3 := by rfl
theorem toyAbsorpG_pos {lam : ℝ} (hlam : lam ∈ Icc 0 1) : 0 < toyAbsorpG lam := by
  rw [toyAbsorpG_def]
  nlinarith [sq_nonneg (lam - 5 / 12), mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hlam.2)]
theorem contDiff_toyAbsorpG {n : WithTop ℕ∞} : ContDiff ℝ n toyAbsorpG :=
  ((contDiff_const.sub contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))).sub
    (contDiff_const.mul (contDiff_id.pow 3))

private lemma continuousOn_toy_data :
    ContinuousOn toyWater (Icc 0 1) ∧ ContinuousOn toyIrradiance (Icc 0 1) ∧
      ContinuousOn toyAbsorpDiff (Icc 0 1) ∧ ContinuousOn toyAbsorpG (Icc 0 1) :=
  ⟨(contDiff_toyWater (n := ⊤)).continuous.continuousOn,
    (contDiff_toyIrradiance (n := ⊤)).continuous.continuousOn,
    (contDiffOn_toyAbsorpDiff (n := ⊤)).continuousOn,
    (contDiff_toyAbsorpG (n := ⊤)).continuous.continuousOn⟩
/-- Global existence of a classical PDE solution for the convergence toy problem. -/
theorem isContinuousSolution_toy :
    IsContinuousSolution 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG
      (continuousSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG) :=
  have ⟨hw, hI, hν, hg⟩ := continuousOn_toy_data; isContinuousSolution_continuousSol hw hI hν hg
/-- Global uniqueness of any classical PDE solution for the convergence toy problem. -/
theorem isContinuousSolution_toy_unique {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG c)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c z t = continuousSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG z t :=
  have ⟨hw, hI, hν, hg⟩ := continuousOn_toy_data
  hc.eq_on_Icc hw hI hν hg isContinuousSolution_toy hz ht
/-- Any classical solution to the toy problem lies in $(0, 1]$ on $[0, 1]^2$. -/
theorem isContinuousSolution_toy_mem_Ioc {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG c)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : c z t ∈ Ioc 0 1 :=
  have ⟨_, hI, hν, hg⟩ := continuousOn_toy_data
  ((isContinuousSolution_iff_isVIESolution hI hν hg).mp hc).mem_Ioc hz ht
    (by simpa using toyWater_nonneg hz.2) fun _ hl ↦ toyIrradiance_nonneg hl.1
/-- Any classical solution to the toy problem is non-increasing in time on $[0, 1]^2$. -/
theorem isContinuousSolution_toy_anti_time {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG c)
    {z t₁ t₂ : ℝ} (hz : z ∈ Icc 0 1) (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1) (htt : t₁ ≤ t₂) :
    c z t₂ ≤ c z t₁ :=
  have ⟨_, hI, hν, hg⟩ := continuousOn_toy_data
  ((isContinuousSolution_iff_isVIESolution hI hν hg).mp hc).anti_time hI hν hg
    (fun _ hl ↦ toyIrradiance_nonneg hl.1) hz ht₁ ht₂ (by simpa using toyWater_nonneg hz.2) htt
/-- Unconditional strict positivity of the Predictor–Corrector solution on the toy problem. -/
theorem pcSol_toy_pos (N_z N_t N_lam n j : ℕ) :
    0 < pcSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j :=
  pcSol_pos 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j
/-- Time antitonicity of the Predictor–Corrector solution on the toy problem for $j \le N_z$. -/
theorem pcSol_toy_antitone (N_z N_t N_lam : ℕ) {j : ℕ} (hj : j ≤ N_z) :
    Antitone
      (fun n ↦ pcSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j) :=
  pcSol_antitone_of_nonneg_on_Icc (fun _ hl ↦ toyIrradiance_nonneg hl.1)
    (by simpa using toyWater_nonneg (meshNode_mem_Icc hj).2)
/-- Unconditional strict positivity of the solo-predictor solution on the toy problem. -/
theorem predOnlySol_toy_pos (N_z N_t N_lam n j : ℕ) :
    0 < predOnlySol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j :=
  predOnlySol_pos 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j
/-- Time antitonicity of the solo-predictor solution on the toy problem for $j \le N_z$. -/
theorem predOnlySol_toy_antitone (N_z N_t N_lam : ℕ) {j : ℕ} (hj : j ≤ N_z) :
    Antitone (fun n ↦
      predOnlySol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j) :=
  predOnlySol_antitone_of_nonneg_on_Icc (fun _ hl ↦ toyIrradiance_nonneg hl.1)
    (by simpa using toyWater_nonneg (meshNode_mem_Icc hj).2)

/-- Discrete mean space-time $L^1$ error $E_c(\Delta z, \Delta t; \Delta\lambda)$. -/
def meanSpaceTimeError (N_z N_t : ℕ) (u U : ℕ → ℕ → ℝ) : ℝ :=
  meshStep N_z * meshStep N_t *
    ∑ j ∈ Finset.range (N_z + 1), ∑ n ∈ Finset.range (N_t + 1), |u n j - U n j|
theorem meanSpaceTimeError_def (N_z N_t : ℕ) (u U : ℕ → ℕ → ℝ) :
    meanSpaceTimeError N_z N_t u U = meshStep N_z * meshStep N_t *
      ∑ j ∈ Finset.range (N_z + 1), ∑ n ∈ Finset.range (N_t + 1), |u n j - U n j| := by rfl
@[simp, grind =] theorem meanSpaceTimeError_self (N_z N_t : ℕ) (u : ℕ → ℕ → ℝ) :
    meanSpaceTimeError N_z N_t u u = 0 := by simp [meanSpaceTimeError_def]
@[simp, grind =] theorem meanSpaceTimeError_zero_left (N_t : ℕ) (u U : ℕ → ℕ → ℝ) :
    meanSpaceTimeError 0 N_t u U = 0 := by simp [meanSpaceTimeError_def]
@[simp, grind =] theorem meanSpaceTimeError_zero_right (N_z : ℕ) (u U : ℕ → ℕ → ℝ) :
    meanSpaceTimeError N_z 0 u U = 0 := by simp [meanSpaceTimeError_def]
theorem meanSpaceTimeError_nonneg (N_z N_t : ℕ) (u U : ℕ → ℕ → ℝ) :
    0 ≤ meanSpaceTimeError N_z N_t u U :=
  mul_nonneg (mul_nonneg (meshStep_nonneg N_z) (meshStep_nonneg N_t))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
theorem meanSpaceTimeError_comm (N_z N_t : ℕ) (u U : ℕ → ℕ → ℝ) :
    meanSpaceTimeError N_z N_t u U = meanSpaceTimeError N_z N_t U u := by
  rw [meanSpaceTimeError_def, meanSpaceTimeError_def]; simp_rw [abs_sub_comm]
theorem meanSpaceTimeError_triangle (N_z N_t : ℕ) (u v w : ℕ → ℕ → ℝ) :
    meanSpaceTimeError N_z N_t u w ≤
      meanSpaceTimeError N_z N_t u v + meanSpaceTimeError N_z N_t v w := by
  rw [meanSpaceTimeError_def, meanSpaceTimeError_def, meanSpaceTimeError_def, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (mul_nonneg (meshStep_nonneg N_z) (meshStep_nonneg N_t))
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun n _ ↦ abs_sub_le (u n j) (v n j) _
/-- For $N_z, N_t > 0$, `meanSpaceTimeError` vanishes iff $u = U$ on the grid. -/
theorem meanSpaceTimeError_eq_zero_iff {N_z N_t : ℕ} (hNz : 0 < N_z) (hNt : 0 < N_t)
    {u U : ℕ → ℕ → ℝ} :
    meanSpaceTimeError N_z N_t u U = 0 ↔ ∀ j ≤ N_z, ∀ n ≤ N_t, u n j = U n j := by
  rw [meanSpaceTimeError_def, mul_eq_zero,
    or_iff_right (mul_pos (meshStep_pos hNz) (meshStep_pos hNt)).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h j hj n hn ↦ sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      (h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) n
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))), fun h j hj ↦ Finset.sum_eq_zero fun n hn ↦
    by rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), sub_self, abs_zero]⟩
/-- Sharp uniform-error bound $E_c \le \frac{N_z + 1}{N_z} \frac{N_t + 1}{N_t} E_{\max}$ for
$N_z, N_t > 0$. -/
theorem meanSpaceTimeError_le_ratio_mul {N_z N_t : ℕ} (hNz : 0 < N_z) (hNt : 0 < N_t)
    {u U : ℕ → ℕ → ℝ} {E_max : ℝ} (hE : ∀ j ≤ N_z, ∀ n ≤ N_t, |u n j - U n j| ≤ E_max) :
    meanSpaceTimeError N_z N_t u U ≤
      (((N_z : ℝ) + 1) / N_z) * (((N_t : ℝ) + 1) / N_t) * E_max := by
  rw [meanSpaceTimeError_def]
  have hsum : ∑ j ∈ Finset.range (N_z + 1), ∑ n ∈ Finset.range (N_t + 1), |u n j - U n j| ≤
      ((N_z : ℝ) + 1) * (((N_t : ℝ) + 1) * E_max) :=
    (Finset.sum_le_sum (g := fun _ ↦ ((N_t : ℝ) + 1) * E_max) fun j hj ↦
      (Finset.sum_le_sum fun n hn ↦ hE j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) n
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ])).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ])
  refine (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (meshStep_nonneg N_z) (meshStep_nonneg N_t))).trans_eq ?_
  rw [meshStep_def, meshStep_def]
  field_simp [Nat.cast_ne_zero.mpr hNz.ne', Nat.cast_ne_zero.mpr hNt.ne']
/-- Uniform gridwise error bound $E_c \le 4 E_{\max}$ valid for all $N_z, N_t \in \mathbb{N}$. -/
theorem meanSpaceTimeError_le_four_mul {N_z N_t : ℕ} {u U : ℕ → ℕ → ℝ} {E_max : ℝ}
    (hE : ∀ j ≤ N_z, ∀ n ≤ N_t, |u n j - U n j| ≤ E_max) :
    meanSpaceTimeError N_z N_t u U ≤ 4 * E_max := by
  have hE_nn : 0 ≤ E_max := (abs_nonneg _).trans (hE 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos N_z with rfl | hNz; · rw [meanSpaceTimeError_zero_left]; positivity
  rcases Nat.eq_zero_or_pos N_t with rfl | hNt; · rw [meanSpaceTimeError_zero_right]; positivity
  have hz : ((N_z : ℝ) + 1) / N_z ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNz)]; linarith [show (1 : ℝ) ≤ N_z by exact_mod_cast hNz]
  have ht : ((N_t : ℝ) + 1) / N_t ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNt)]; linarith [show (1 : ℝ) ≤ N_t by exact_mod_cast hNt]
  have h4 : (((N_z : ℝ) + 1) / N_z) * (((N_t : ℝ) + 1) / N_t) ≤ 4 := by
    nlinarith [show 0 ≤ ((N_t : ℝ) + 1) / N_t by positivity]
  exact ((meanSpaceTimeError_le_ratio_mul hNz hNt hE).trans
    (mul_le_mul_of_nonneg_right h4 hE_nn)).trans_eq (by ring)

/-- Experimental order of convergence $\rho_c = \log_2(E_{\mathrm{coarse}} / E_{\mathrm{fine}})$. -/
def expOrderOfConvergence (E_coarse E_fine : ℝ) : ℝ := Real.logb 2 (E_coarse / E_fine)
theorem expOrderOfConvergence_def (E_coarse E_fine : ℝ) :
    expOrderOfConvergence E_coarse E_fine = Real.logb 2 (E_coarse / E_fine) := by rfl
@[simp, grind =] theorem expOrderOfConvergence_self (E : ℝ) : expOrderOfConvergence E E = 0 := by
  by_cases hE : E = 0 <;> simp [expOrderOfConvergence_def, hE]
/-- Exact algebraic EOC law $\log_2((2^p E) / E) = p$ for $E > 0$. -/
theorem expOrderOfConvergence_rpow_mul (p : ℝ) {E : ℝ} (hE : 0 < E) :
    expOrderOfConvergence ((2 : ℝ) ^ p * E) E = p := by
  rw [expOrderOfConvergence_def, mul_div_cancel_right₀ _ hE.ne',
    Real.logb_rpow zero_lt_two (by norm_num)]
/-- Natural-exponent EOC law $\log_2((2^p E) / E) = p$ for $p \in \mathbb{N}$ and $E > 0$. -/
theorem expOrderOfConvergence_pow_mul (p : ℕ) {E : ℝ} (hE : 0 < E) :
    expOrderOfConvergence ((2 : ℝ) ^ p * E) E = p := by
  simpa [Real.rpow_natCast] using expOrderOfConvergence_rpow_mul (p : ℝ) hE
/-- Asymptotic EOC limit: if $E(k) / (2^{-k})^p \to \Theta > 0$, then
$\mathrm{EOC}(E(k), E(k+1)) \to p$. -/
theorem tendsto_expOrderOfConvergence {E : ℕ → ℝ} {p Θ : ℝ} (hΘ : 0 < Θ)
    (hE : Tendsto (fun k : ℕ ↦ E k / ((2 : ℝ) ^ (-(k : ℤ))) ^ p) atTop (𝓝 Θ)) :
    Tendsto (fun k : ℕ ↦ expOrderOfConvergence (E k) (E (k + 1))) atTop (𝓝 p) := by
  let q : ℕ → ℝ := fun k ↦ E k / ((2 : ℝ) ^ (-(k : ℤ))) ^ p
  have hq_shift : Tendsto (fun k ↦ q (k + 1)) atTop (𝓝 Θ) := (tendsto_add_atTop_iff_nat 1).mpr hE
  have hratio : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ p * (q k / q (k + 1))) atTop (𝓝 ((2 : ℝ) ^ p)) := by
    simpa [q, div_self hΘ.ne'] using (hE.div hq_shift hΘ.ne').const_mul ((2 : ℝ) ^ p)
  have heq : ∀ k : ℕ, expOrderOfConvergence (E k) (E (k + 1)) =
      Real.logb 2 ((2 : ℝ) ^ p * (q k / q (k + 1))) := fun k ↦ by
    have hk0 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    have hk1 : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
    have hpow_div : ((2 : ℝ) ^ (-(k : ℤ))) ^ p / ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ p =
        (2 : ℝ) ^ p := by
      rw [← Real.div_rpow hk0.le hk1.le]; congr 1
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; field_simp
    have hp0 : ((2 : ℝ) ^ (-(k : ℤ))) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk0 p).ne'
    have hp1 : ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk1 p).ne'
    rw [expOrderOfConvergence_def]; congr 1; dsimp only [q]
    calc E k / E (k + 1)
        = (((2 : ℝ) ^ (-(k : ℤ))) ^ p / ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ p) *
            ((E k / ((2 : ℝ) ^ (-(k : ℤ))) ^ p) /
              (E (k + 1) / ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ p)) := by field_simp [hp0, hp1]
      _ = (2 : ℝ) ^ p * (q k / q (k + 1)) := by rw [hpow_div]
  simp_rw [heq]
  have hlog := hratio.logb (b := 2) (Real.rpow_pos_of_pos zero_lt_two p).ne'
  rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog

/-! ### 2. Base Case Test (BCT): Reflectance, Water Profile, Parameters, and Separation Front -/

/-- Dimensionless $CdS$ molar absorptivity $\varepsilon_c(\lambda) = -\frac{\log R(\lambda)}
{c^{\mathrm{ref}} L_c \varepsilon_c^{\mathrm{ref}}}$ computed from diffuse reflectance $R$. -/
def absorpFromReflectance (c_ref L_c ε_c_ref : ℝ) (R : ℝ → ℝ) (lam : ℝ) : ℝ :=
  -(Real.log (R lam) / (c_ref * L_c)) * (1 / ε_c_ref)
theorem absorpFromReflectance_def (c_ref L_c ε_c_ref : ℝ) (R : ℝ → ℝ) (lam : ℝ) :
    absorpFromReflectance c_ref L_c ε_c_ref R lam =
      -(Real.log (R lam) / (c_ref * L_c)) * (1 / ε_c_ref) := by rfl
theorem absorpFromReflectance_eq_zero_of_eq_one (c_ref L_c ε_c_ref : ℝ) {R : ℝ → ℝ} {lam : ℝ}
    (hR : R lam = 1) : absorpFromReflectance c_ref L_c ε_c_ref R lam = 0 := by
  simp [absorpFromReflectance_def, hR]
@[simp, grind =] theorem absorpFromReflectance_const_one (c_ref L_c ε_c_ref lam : ℝ) :
    absorpFromReflectance c_ref L_c ε_c_ref (fun _ ↦ 1) lam = 0 :=
  absorpFromReflectance_eq_zero_of_eq_one c_ref L_c ε_c_ref rfl
/-- Positivity of `absorpFromReflectance` for $R(\lambda) \in (0, 1)$ and positive scales. -/
theorem absorpFromReflectance_pos {c_ref L_c ε_c_ref : ℝ} {R : ℝ → ℝ} {lam : ℝ}
    (hc : 0 < c_ref) (hL : 0 < L_c) (hε : 0 < ε_c_ref) (hR : R lam ∈ Ioo 0 1) :
    0 < absorpFromReflectance c_ref L_c ε_c_ref R lam :=
  mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hR.1 hR.2) (mul_pos hc hL)))
    (one_div_pos.mpr hε)
theorem absorpFromReflectance_nonneg {c_ref L_c ε_c_ref : ℝ} {R : ℝ → ℝ} {lam : ℝ}
    (hc : 0 ≤ c_ref) (hL : 0 ≤ L_c) (hε : 0 ≤ ε_c_ref) (hR : R lam ∈ Ioc 0 1) :
    0 ≤ absorpFromReflectance c_ref L_c ε_c_ref R lam :=
  mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hR.1.le hR.2)
    (mul_nonneg hc hL))) (one_div_nonneg.mpr hε)
theorem absorpFromReflectance_lt_of_lt {c_ref L_c ε_c_ref : ℝ} {R₁ R₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    (hc : 0 < c_ref) (hL : 0 < L_c) (hε : 0 < ε_c_ref)
    (hR₁ : 0 < R₁ lam₁) (hlt : R₁ lam₁ < R₂ lam₂) :
    absorpFromReflectance c_ref L_c ε_c_ref R₂ lam₂ <
      absorpFromReflectance c_ref L_c ε_c_ref R₁ lam₁ :=
  mul_lt_mul_of_pos_right (neg_lt_neg (div_lt_div_of_pos_right
    (Real.log_lt_log hR₁ hlt) (mul_pos hc hL))) (one_div_pos.mpr hε)
/-- `absorpFromReflectance` is strictly decreasing with respect to positive reflectance $R$. -/
theorem absorpFromReflectance_strictAntiOn {c_ref L_c ε_c_ref : ℝ}
    (hc : 0 < c_ref) (hL : 0 < L_c) (hε : 0 < ε_c_ref) :
    StrictAntiOn (fun r ↦ absorpFromReflectance c_ref L_c ε_c_ref (fun _ ↦ r) 0) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ absorpFromReflectance_lt_of_lt hc hL hε hx hxy

/-- Proportional sulfate absorptivity $\varepsilon_g(\lambda) = \nu^{-1} \varepsilon_c(\lambda)$. -/
def bctAbsorpG (ν : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) : ℝ := ν⁻¹ * ε_c lam
theorem bctAbsorpG_def (ν : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) :
    bctAbsorpG ν ε_c lam = ν⁻¹ * ε_c lam := by rfl
theorem bctAbsorpG_nonneg {ν : ℝ} {ε_c : ℝ → ℝ} {lam : ℝ} (hν : 0 ≤ ν) (hε : 0 ≤ ε_c lam) :
    0 ≤ bctAbsorpG ν ε_c lam := mul_nonneg (inv_nonneg.mpr hν) hε
/-- At $\nu = 1/4$, proportional sulfate absorptivity is $\varepsilon_g = 4 \varepsilon_c$. -/
theorem bctAbsorpG_bctNu (ε_c : ℝ → ℝ) (lam : ℝ) :
    bctAbsorpG (1 / 4) ε_c lam = 4 * ε_c lam := by rw [bctAbsorpG_def]; norm_num
theorem adimAbsorpDiff_bctAbsorpG (ν : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff ν ε_c (bctAbsorpG ν ε_c) lam = (ν - ν⁻¹) * ε_c lam := by
  rw [adimAbsorpDiff_def, bctAbsorpG_def]; ring
theorem bctAbsorpG_anti_nu {ν₁ ν₂ : ℝ} {ε_c : ℝ → ℝ} {lam : ℝ}
    (hν₂ : 0 < ν₂) (hν : ν₂ ≤ ν₁) (hε : 0 ≤ ε_c lam) :
    bctAbsorpG ν₁ ε_c lam ≤ bctAbsorpG ν₂ ε_c lam :=
  mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hν₂.trans_le hν) hν₂).mpr hν) hε

/-- Under dimensional proportionality $\varepsilon_g^{\mathrm{dim}}(\lambda) = \nu^{-1}
\varepsilon_c^{\mathrm{dim}}(\lambda)$ with $\nu = \varepsilon_c^{\mathrm{ref}} /
\varepsilon_g^{\mathrm{ref}}$, the normalized dimensionless sulfate absorptivity equals
`adimAbsorpC`. -/
theorem adimAbsorpG_of_proportional_dim {lam_m lam_M ε_c_ref ε_g_ref : ℝ}
    (hεc : ε_c_ref ≠ 0) (hεg : ε_g_ref ≠ 0) (ε_c_dim : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpG lam_m lam_M ε_g_ref
        (fun x ↦ (adimNu ε_c_ref ε_g_ref)⁻¹ * ε_c_dim x) lam =
      adimAbsorpC lam_m lam_M ε_c_ref ε_c_dim lam := by
  rw [adimAbsorpG_def, adimAbsorpC_def, adimNu_def]
  field_simp [hεc, hεg]

/-- Under dimensional proportionality $\varepsilon_g^{\mathrm{dim}} = \nu^{-1}
\varepsilon_c^{\mathrm{dim}}$ and reference scaling $\varepsilon_g^{\mathrm{ref}} = \nu^{-1}
\varepsilon_c^{\mathrm{ref}}$, `adimAbsorpDiff` evaluates to $(\nu - 1) \tilde{\varepsilon}_c$
(compare `adimAbsorpDiff_bctAbsorpG`, which substitutes the literal tilde-dropped Section 4
relation $\varepsilon_g = \nu^{-1} \varepsilon_c$ into dimensionless `adimAbsorpDiff`). -/
theorem adimAbsorpDiff_of_proportional_dim {lam_m lam_M ε_c_ref ε_g_ref : ℝ}
    (hεc : ε_c_ref ≠ 0) (hεg : ε_g_ref ≠ 0) (ε_c_dim : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c_dim)
        (adimAbsorpG lam_m lam_M ε_g_ref
          (fun x ↦ (adimNu ε_c_ref ε_g_ref)⁻¹ * ε_c_dim x)) lam =
      (adimNu ε_c_ref ε_g_ref - 1) * adimAbsorpC lam_m lam_M ε_c_ref ε_c_dim lam := by
  rw [adimAbsorpDiff_def, adimAbsorpG_of_proportional_dim hεc hεg]; ring

/-- Under equal normalized absorptivities $\tilde{\varepsilon}_g = \tilde{\varepsilon}_c$,
`adimAbsorpDiff` simplifies to $(\nu - 1) \tilde{\varepsilon}_c$. -/
theorem adimAbsorpDiff_self (ν : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff ν ε_c ε_c lam = (ν - 1) * ε_c lam := by
  rw [adimAbsorpDiff_def]; ring

/-- At $\nu = 1/4$, equal normalized absorptivities give $\varepsilon_\nu = -\frac{3}{4}
\tilde{\varepsilon}_c$, whereas literal `bctAbsorpG` gives $-\frac{15}{4} \tilde{\varepsilon}_c$.
-/
theorem adimAbsorpDiff_bctNu_self (ε_c : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff (1 / 4) ε_c ε_c lam = -(3 / 4) * ε_c lam := by
  rw [adimAbsorpDiff_self]; norm_num

theorem adimAbsorpDiff_bctNu_bctAbsorpG (ε_c : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff (1 / 4) ε_c (bctAbsorpG (1 / 4) ε_c) lam = -(15 / 4) * ε_c lam := by
  rw [adimAbsorpDiff_bctAbsorpG]; norm_num

/-- BCT ratio $\nu = \varepsilon_c^{\mathrm{ref}} / \varepsilon_g^{\mathrm{ref}} = 0.25$. -/
theorem bctNu_eq : adimNu 1.64e5 6.56e5 = 0.25 := by rw [adimNu_def]; norm_num
/-- BCT optical attenuation $\mu \in (153.37, 153.38)$, rounding to $1.53 \cdot 10^2$. -/
theorem bctMu_bounds :
    153.37 < adimMu 7.00e-3 3.34e-2 6.56e5 ∧ adimMu 7.00e-3 3.34e-2 6.56e5 < 153.38 := by
  rw [adimMu_def]; norm_num
private lemma bct_arrhenius_bounds :
    1 - (7.78e-19 : ℝ) / (8.31 * 298) ≤ Real.exp (-(7.78e-19 : ℝ) / (8.31 * 298)) ∧
      Real.exp (-(7.78e-19 : ℝ) / (8.31 * 298)) < 1 :=
  ⟨by linarith [Real.add_one_le_exp (-(7.78e-19 : ℝ) / (8.31 * 298))],
    Real.exp_lt_one_iff.mpr (by norm_num)⟩
/-- Literal $\xi$ evaluation with $\lambda_m = 380\,\mathrm{nm}$ and $\lambda_M = 512\,\mathrm{nm}$
in $(3.70 \cdot 10^{10}, 3.71 \cdot 10^{10})$. -/
theorem bctXi_nm_bounds :
    3.70e10 < adimXi 380 512 1.22e-6 2.30e6 1e8 7.78e-19 8.31 298 ∧
      adimXi 380 512 1.22e-6 2.30e6 1e8 7.78e-19 8.31 298 < 3.71e10 := by
  rw [adimXi_def]; have ⟨hlo, hhi⟩ := bct_arrhenius_bounds
  rw [show (512 - 380 : ℝ) * 1.22e-6 * 2.30e6 * 1e8 = 37039200000 by norm_num]
  constructor <;> nlinarith
/-- Unit-consistent $\xi$ evaluation with $\mathrm{cm}$-converted wavelengths in $(3703, 3704)$. -/
theorem bctXi_cm_bounds :
    3703 < adimXi 3.80e-5 5.12e-5 1.22e-6 2.30e6 1e8 7.78e-19 8.31 298 ∧
      adimXi 3.80e-5 5.12e-5 1.22e-6 2.30e6 1e8 7.78e-19 8.31 298 < 3704 := by
  rw [adimXi_def]; have ⟨hlo, hhi⟩ := bct_arrhenius_bounds
  rw [show (5.12e-5 - 3.80e-5 : ℝ) * 1.22e-6 * 2.30e6 * 1e8 = 3703.92 by norm_num]
  constructor <;> nlinarith

/-- Depth-dependent humidity profile $w(z) = (1 - w_b / w^{\mathrm{ref}})(1 - z)$. -/
def bctWaterProfile (w_b w_ref z : ℝ) : ℝ := (1 - w_b / w_ref) * (1 - z)
theorem bctWaterProfile_def (w_b w_ref z : ℝ) :
    bctWaterProfile w_b w_ref z = (1 - w_b / w_ref) * (1 - z) := by rfl
@[simp, grind =] theorem bctWaterProfile_zero (w_b w_ref : ℝ) :
    bctWaterProfile w_b w_ref 0 = 1 - w_b / w_ref := by simp [bctWaterProfile_def]
@[simp, grind =] theorem bctWaterProfile_one (w_b w_ref : ℝ) :
    bctWaterProfile w_b w_ref 1 = 0 := by simp [bctWaterProfile_def]
theorem bctWaterProfile_nonneg {w_b w_ref z : ℝ} (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref)
    (hz : z ≤ 1) : 0 ≤ bctWaterProfile w_b w_ref z :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one hw_ref).mpr hwb)) (sub_nonneg.mpr hz)
theorem bctWaterProfile_antitone {w_b w_ref : ℝ} (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref) :
    Antitone (bctWaterProfile w_b w_ref) := fun _ _ hz ↦
  mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1) (sub_nonneg.mpr ((div_le_one hw_ref).mpr hwb))
theorem contDiff_bctWaterProfile {w_b w_ref : ℝ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (bctWaterProfile w_b w_ref) := contDiff_const.mul (contDiff_const.sub contDiff_id)
/-- The BCT humidity threshold factor $1 - w_b / w^{\mathrm{ref}}$ lies strictly in $(0, 1)$. -/
theorem bctWaterCoeff_mem_Ioo : (1 - (5.77e-7 : ℝ) / 1.22e-6) ∈ Ioo 0 1 := by
  constructor <;> norm_num
/-- For any Volterra solution with `bctWaterProfile`, $c(1, t) = 1$ for all $t \in [0, 1]$. -/
theorem bct_conc_at_one_eq_one {ξ μ w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g c)
    {t : ℝ} (ht : t ∈ Icc 0 1) : c 1 t = 1 :=
  hc.eq_one_of_water_eq_zero ⟨zero_le_one, le_rfl⟩ ht (bctWaterProfile_one w_b w_ref)

/-- Separation front $\Sigma_\psi(t) = \inf \{z \in [0, 1] \mid c(z, t) \ge \psi\}$. -/
def separationFront (c : ℝ → ℝ → ℝ) (ψ t : ℝ) : ℝ := sInf {z ∈ Icc (0 : ℝ) 1 | ψ ≤ c z t}
theorem separationFront_def (c : ℝ → ℝ → ℝ) (ψ t : ℝ) :
    separationFront c ψ t = sInf {z ∈ Icc (0 : ℝ) 1 | ψ ≤ c z t} := by rfl
/-- When $z \mapsto c(z, t)$ is continuous on $[0, 1]$ and $\psi \le c(1, t)$, the separation front
attains the minimum of $\{z \in [0, 1] \mid \psi \le c(z, t)\}$. -/
theorem isLeast_separationFront {c : ℝ → ℝ → ℝ} {ψ t : ℝ}
    (hc_cont : ContinuousOn (fun z ↦ c z t) (Icc 0 1)) (h_one : ψ ≤ c 1 t) :
    IsLeast {z ∈ Icc (0 : ℝ) 1 | ψ ≤ c z t} (separationFront c ψ t) :=
  (hc_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).isLeast_csInf
    ⟨1, right_mem_Icc.mpr zero_le_one, h_one⟩ ⟨0, fun _ hz ↦ hz.1.1⟩
theorem separationFront_mem_Icc {c : ℝ → ℝ → ℝ} {ψ t : ℝ}
    (hc_cont : ContinuousOn (fun z ↦ c z t) (Icc 0 1)) (h_one : ψ ≤ c 1 t) :
    separationFront c ψ t ∈ Icc 0 1 := (isLeast_separationFront hc_cont h_one).1.1
theorem le_conc_separationFront {c : ℝ → ℝ → ℝ} {ψ t : ℝ}
    (hc_cont : ContinuousOn (fun z ↦ c z t) (Icc 0 1)) (h_one : ψ ≤ c 1 t) :
    ψ ≤ c (separationFront c ψ t) t := (isLeast_separationFront hc_cont h_one).1.2
theorem separationFront_le_of_le {c : ℝ → ℝ → ℝ} {ψ t z : ℝ}
    (hc_cont : ContinuousOn (fun ζ ↦ c ζ t) (Icc 0 1)) (h_one : ψ ≤ c 1 t)
    (hz : z ∈ Icc 0 1) (hcz : ψ ≤ c z t) : separationFront c ψ t ≤ z :=
  (isLeast_separationFront hc_cont h_one).2 ⟨hz, hcz⟩
theorem conc_lt_of_lt_separationFront {c : ℝ → ℝ → ℝ} {ψ t z : ℝ}
    (hc_cont : ContinuousOn (fun ζ ↦ c ζ t) (Icc 0 1)) (h_one : ψ ≤ c 1 t)
    (hz : z ∈ Icc 0 1) (hzs : z < separationFront c ψ t) : c z t < ψ := by
  by_contra hle; push Not at hle
  exact absurd (separationFront_le_of_le hc_cont h_one hz hle) (not_le_of_gt hzs)
/-- For any Volterra solution with `bctWaterProfile` and $\psi \le 1$, $\Sigma_\psi(t)$ attains
the minimum on $[0, 1]$ for all $t \in [0, 1]$. -/
theorem isLeast_separationFront_bct {ξ μ w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g c)
    {ψ t : ℝ} (hψ : ψ ≤ 1) (ht : t ∈ Icc 0 1) :
    IsLeast {z ∈ Icc (0 : ℝ) 1 | ψ ≤ c z t} (separationFront c ψ t) :=
  isLeast_separationFront
    (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht⟩)
    (hψ.trans_eq (bct_conc_at_one_eq_one hc ht).symm)
/-- At initial time $t = 0$, the separation front lies at $z = 0$ for any $\psi \le 1$. -/
theorem separationFront_zero_time {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {ψ : ℝ} (hψ : ψ ≤ 1) :
    separationFront c ψ 0 = 0 := by
  rw [separationFront_def]
  have h0 : (0 : ℝ) ∈ {z ∈ Icc (0 : ℝ) 1 | ψ ≤ c z 0} :=
    ⟨left_mem_Icc.mpr zero_le_one, hψ.trans_eq (hc.init (left_mem_Icc.mpr zero_le_one)).symm⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ h0) (le_csInf ⟨0, h0⟩ fun _ hz ↦ hz.1.1)
/-- Higher concentration thresholds shift the separation front deeper into the paint layer. -/
theorem separationFront_mono_threshold {c : ℝ → ℝ → ℝ} {ψ₁ ψ₂ t : ℝ}
    (h_one : ψ₂ ≤ c 1 t) (hψ : ψ₁ ≤ ψ₂) :
    separationFront c ψ₁ t ≤ separationFront c ψ₂ t :=
  csInf_le_csInf ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h_one⟩
    fun _ hz ↦ ⟨hz.1, hψ.trans hz.2⟩
/-- Pointwise time-monotonicity of `separationFront` when $c(z, \cdot)$ is non-increasing. -/
theorem separationFront_mono_time {c : ℝ → ℝ → ℝ} {ψ t₁ t₂ : ℝ}
    (hc_cont₂ : ContinuousOn (fun z ↦ c z t₂) (Icc 0 1)) (h_one₂ : ψ ≤ c 1 t₂)
    (hc_anti : ∀ z ∈ Icc 0 1, c z t₂ ≤ c z t₁) :
    separationFront c ψ t₁ ≤ separationFront c ψ t₂ := by
  have hs₂ := isLeast_separationFront hc_cont₂ h_one₂
  exact csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨hs₂.1.1, hs₂.1.2.trans (hc_anti _ hs₂.1.1)⟩
/-- Time monotonicity of `separationFront` on $[0, 1]$ for Volterra solutions with $w(1) = 0$. -/
theorem separationFront_monoOn_time {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hI_cont : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (hξw : ∀ z ∈ Icc 0 1, 0 ≤ ξ * w z) (hw₁ : w 1 = 0) {ψ : ℝ} (hψ : ψ ≤ 1) :
    MonotoneOn (separationFront c ψ) (Icc 0 1) := fun _ ht₁ _ ht₂ htt ↦
  separationFront_mono_time
    (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht₂⟩)
    (hψ.trans_eq (hc.eq_one_of_water_eq_zero (right_mem_Icc.mpr zero_le_one) ht₂ hw₁).symm)
    fun z hz ↦ hc.anti_time hI_cont hε_ν hε_g hI_nn hz ht₁ ht₂ (hξw z hz) htt
/-- Non-vacuity witness for `separationFront`: $0 < \Sigma_{3/4}(1) < 1$ on $\exp(-(1 - z) t)$. -/
theorem separationFront_exp_witness_pos :
    0 < separationFront (fun z t ↦ Real.exp (-(1 - z) * t)) (3 / 4) 1 ∧
      separationFront (fun z t ↦ Real.exp (-(1 - z) * t)) (3 / 4) 1 < 1 := by
  let c : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (-(1 - z) * t)
  have hc_cont : ContinuousOn (fun z : ℝ ↦ c z 1) (Icc 0 1) :=
    (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).neg.mul continuous_const)).continuousOn
  have h_one : (3 / 4 : ℝ) ≤ c 1 1 := by dsimp only [c]; norm_num
  have hmem := separationFront_mem_Icc hc_cont h_one
  have hle := le_conc_separationFront hc_cont h_one
  refine ⟨lt_of_le_of_ne hmem.1 (fun h0 ↦ ?_), lt_of_le_of_ne hmem.2 (fun h1 ↦ ?_)⟩
  · rw [← h0] at hle; simp only [c, sub_zero, mul_one, Real.exp_neg] at hle
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith [show (Real.exp 1)⁻¹ < 1 / 2 by rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith]
  · have hz34 : (3 / 4 : ℝ) ≤ c (3 / 4) 1 := by
      dsimp only [c]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    linarith [separationFront_le_of_le hc_cont h_one ⟨by norm_num, by norm_num⟩ hz34]

/-- Logarithmic separation front regression $S_\psi(t) = a + b \log t$. -/
def logSeparationFit (a b t : ℝ) : ℝ := a + b * Real.log t
theorem logSeparationFit_def (a b t : ℝ) : logSeparationFit a b t = a + b * Real.log t := by rfl
@[simp, grind =] theorem logSeparationFit_one (a b : ℝ) : logSeparationFit a b 1 = a := by
  simp [logSeparationFit_def]
theorem hasDerivAt_logSeparationFit (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (logSeparationFit a b) (b / t) t := by
  refine ((hasDerivAt_const t a).add ((Real.hasDerivAt_log ht).const_mul b)).congr_deriv ?_
  rw [zero_add, div_eq_mul_inv]
/-- First derivative $S_\psi'(t) = b / t$ of `logSeparationFit` for $t \ne 0$. -/
theorem deriv_logSeparationFit (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    deriv (logSeparationFit a b) t = b / t := (hasDerivAt_logSeparationFit a b ht).deriv
theorem hasDerivAt_deriv_logSeparationFit (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (deriv (logSeparationFit a b)) (-b / t ^ 2) t :=
  (((hasDerivAt_const t b).div (hasDerivAt_id' t) ht).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds ht)
      fun s hs ↦ deriv_logSeparationFit a b hs)
theorem deriv_deriv_logSeparationFit (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (logSeparationFit a b)) t = -b / t ^ 2 :=
  (hasDerivAt_deriv_logSeparationFit a b ht).deriv
/-- Strict concavity $S_\psi''(t) < 0$ of `logSeparationFit` for $b > 0$ and $t > 0$. -/
theorem deriv_deriv_logSeparationFit_neg {a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    deriv (deriv (logSeparationFit a b)) t < 0 := by
  rw [deriv_deriv_logSeparationFit a b ht.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hb) (sq_pos_of_pos ht)

/-! ### 3. Absorptivity Proportionality, UVT Cumulative Concentration, and Water Penetration -/

/-- Sulfate absorptivity monotonicity: in $I \in [0, 1]$ with $0 \le \xi, \mu, w, \varepsilon_\nu$
and $0 \le \varepsilon_{g,1} \le \varepsilon_{g,2}$, solutions satisfy $c_1 \le c_2$. -/
theorem IsVIESolution.mono_absorpG {ξ μ : ℝ} {w I ε_ν ε_g₁ ε_g₂ : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ) (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hν : ContinuousOn ε_ν (Icc 0 1)) (hg₁ : ContinuousOn ε_g₁ (Icc 0 1))
    (hg₂ : ContinuousOn ε_g₂ (Icc 0 1)) (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z) (hν_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν l)
    (hg₁_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g₁ l) (hg_le : ∀ l ∈ Icc 0 1, ε_g₁ l ≤ ε_g₂ l)
    (hc₁ : IsVIESolution ξ μ w I ε_ν ε_g₁ c₁) (hc₂ : IsVIESolution ξ μ w I ε_ν ε_g₂ c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : c₁ z t ≤ c₂ z t :=
  hc₂.comparison hw hw hI hν hν hg₂ hg₁ hI_mem
    (fun ζ hζ ↦ mul_nonneg hξ (hw_nn ζ hζ)) (fun _ _ ↦ le_rfl)
    hμ le_rfl hν_nn (fun _ _ ↦ le_rfl) hg₁_nn hg_le hc₁ hz ht
/-- Exact proportionality ratios $\nu \in \{1, 1/2, 1/4, 1/8, 1/16\}$ for
$\varepsilon_c^{\mathrm{ref}} = 1.64 \cdot 10^5$, using the exact unrounded multiples
$\varepsilon_g^{\mathrm{ref}} = 1.312 \cdot 10^6$ and $2.624 \cdot 10^6$ for $\nu = 1/8, 1/16$.
Table 4 (`Ceseri_Natalini_Pezzella_Preprint.tex:454-465`) prints the 3-significant-digit rounded
entries $1.32 \cdot 10^6$ and $2.64 \cdot 10^6$, whose exact ratios `41 / 330` and `41 / 660` are
recorded in `apt_nu_table_printed_checks`. -/
theorem apt_nu_table_checks :
    adimNu 1.64e5 1.64e5 = 1 ∧ adimNu 1.64e5 3.28e5 = 1 / 2 ∧
      adimNu 1.64e5 6.56e5 = 1 / 4 ∧ adimNu 1.64e5 1.312e6 = 1 / 8 ∧
      adimNu 1.64e5 2.624e6 = 1 / 16 := by simp only [adimNu_def]; norm_num
/-- Rational ratios `adimNu` for the printed Table 4 entries `1.32e6` and `2.64e6`
(`Ceseri_Natalini_Pezzella_Preprint.tex:454-465`), which differ slightly from `1 / 8` and `1 / 16`
due to 3-significant-digit rounding. -/
theorem apt_nu_table_printed_checks :
    adimNu 1.64e5 1.32e6 = 41 / 330 ∧ adimNu 1.64e5 2.64e6 = 41 / 660 ∧
      adimNu 1.64e5 1.32e6 ≠ 1 / 8 ∧ adimNu 1.64e5 2.64e6 ≠ 1 / 16 := by
  simp only [adimNu_def]; norm_num

/-- Discrete cumulative $CdS$ concentration $C_L^n = \Delta z \sum_{j=0}^{N_z} u_n^j$. -/
def discreteCumulativeConc (N_z : ℕ) (u : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  meshStep N_z * ∑ j ∈ Finset.range (N_z + 1), u n j
theorem discreteCumulativeConc_def (N_z : ℕ) (u : ℕ → ℕ → ℝ) (n : ℕ) :
    discreteCumulativeConc N_z u n = meshStep N_z * ∑ j ∈ Finset.range (N_z + 1), u n j := by rfl
@[simp, grind =] theorem discreteCumulativeConc_zero_steps (u : ℕ → ℕ → ℝ) (n : ℕ) :
    discreteCumulativeConc 0 u n = 0 := by simp [discreteCumulativeConc_def]
theorem discreteCumulativeConc_pos {N_z : ℕ} (hNz : 0 < N_z) {u : ℕ → ℕ → ℝ} {n : ℕ}
    (hu : ∀ j ≤ N_z, 0 < u n j) : 0 < discreteCumulativeConc N_z u n :=
  mul_pos (meshStep_pos hNz) (Finset.sum_pos
    (fun j hj ↦ hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_z)⟩)
/-- Strict positivity of `discreteCumulativeConc` for `pcSol` when $N_z > 0$. -/
theorem discreteCumulativeConc_pcSol_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ)
    {N_z : ℕ} (hNz : 0 < N_z) (N_t N_lam n : ℕ) :
    0 < discreteCumulativeConc N_z (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam) n :=
  discreteCumulativeConc_pos hNz fun j _ ↦ pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j
theorem discreteCumulativeConc_antitone {N_z : ℕ} {u : ℕ → ℕ → ℝ}
    (hu : ∀ j ≤ N_z, Antitone (fun n ↦ u n j)) : Antitone (discreteCumulativeConc N_z u) :=
  fun _ _ hn ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j hj ↦ hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hn)
    (meshStep_nonneg N_z)
/-- Time antitonicity of `discreteCumulativeConc` for the Predictor–Corrector solution. -/
theorem discreteCumulativeConc_pcSol_antitone {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    {N_z N_t N_lam : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : ∀ j ≤ N_z, 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (discreteCumulativeConc N_z (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam)) :=
  discreteCumulativeConc_antitone fun j hj ↦ pcSol_antitone hI (hξw j hj)

/-- Continuous cumulative $CdS$ concentration $C(t) = \int_0^L c(\zeta, t)\,d\zeta$. -/
def continuousCumulativeConc (L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ ζ in (0 : ℝ)..L, c ζ t
theorem continuousCumulativeConc_def (L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) :
    continuousCumulativeConc L c t = ∫ ζ in (0 : ℝ)..L, c ζ t := by rfl
@[simp, grind =] theorem continuousCumulativeConc_zero (c : ℝ → ℝ → ℝ) (t : ℝ) :
    continuousCumulativeConc 0 c t = 0 := by simp [continuousCumulativeConc_def]
theorem continuousCumulativeConc_pos {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ → ℝ} {t : ℝ}
    (hc_cont : ContinuousOn (fun ζ ↦ c ζ t) (Icc 0 L)) (hc_pos : ∀ ζ ∈ Icc 0 L, 0 < c ζ t) :
    0 < continuousCumulativeConc L c t :=
  intervalIntegral.integral_pos hL hc_cont (fun ζ hζ ↦ (hc_pos ζ (Ioc_subset_Icc_self hζ)).le)
    ⟨0, left_mem_Icc.mpr hL.le, hc_pos 0 (left_mem_Icc.mpr hL.le)⟩
/-- Strict positivity of `continuousCumulativeConc` for any `IsVIESolution` at $t \in [0, 1]$. -/
theorem IsVIESolution.continuousCumulativeConc_pos {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < continuousCumulativeConc 1 c t :=
  Papers.arxiv_2411_06997.continuousCumulativeConc_pos zero_lt_one
    (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht⟩)
    fun _ hz ↦ hc.pos hz ht
theorem continuousCumulativeConc_anti_of_le {L : ℝ} (hL : 0 ≤ L) {c : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hc₁ : ContinuousOn (fun ζ ↦ c ζ t₁) (Icc 0 L))
    (hc₂ : ContinuousOn (fun ζ ↦ c ζ t₂) (Icc 0 L))
    (hle : ∀ ζ ∈ Icc 0 L, c ζ t₂ ≤ c ζ t₁) :
    continuousCumulativeConc L c t₂ ≤ continuousCumulativeConc L c t₁ :=
  intervalIntegral.integral_mono_on hL (hc₂.intervalIntegrable_of_Icc hL)
    (hc₁.intervalIntegrable_of_Icc hL) hle
/-- Time antitonicity of `continuousCumulativeConc` on $[0, 1]$ for any `IsVIESolution`. -/
theorem IsVIESolution.continuousCumulativeConc_antitoneOn {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hI_cont : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (hξw : ∀ z ∈ Icc 0 1, 0 ≤ ξ * w z) :
    AntitoneOn (continuousCumulativeConc 1 c) (Icc 0 1) := fun _ ht₁ _ ht₂ htt ↦
  continuousCumulativeConc_anti_of_le zero_le_one
    (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht₁⟩)
    (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht₂⟩)
    fun z hz ↦ hc.anti_time hI_cont hε_ν hε_g hI_nn hz ht₁ ht₂ (hξw z hz) htt

/-- Surface-barrier humidity profile $w_s(z) = \chi_{[0, L_s]}(z)(1 - w_b / w^{\mathrm{ref}})(1
- z)$. -/
def wptBarrierWater (L_s w_b w_ref z : ℝ) : ℝ :=
  if z ∈ Icc 0 L_s then (1 - w_b / w_ref) * (1 - z) else 0
theorem wptBarrierWater_def (L_s w_b w_ref z : ℝ) :
    wptBarrierWater L_s w_b w_ref z =
      if z ∈ Icc 0 L_s then (1 - w_b / w_ref) * (1 - z) else 0 := by rfl
@[simp, grind =] theorem wptBarrierWater_of_mem {L_s w_b w_ref z : ℝ} (hz : z ∈ Icc 0 L_s) :
    wptBarrierWater L_s w_b w_ref z = bctWaterProfile w_b w_ref z := by
  simp [wptBarrierWater_def, bctWaterProfile_def, hz]
@[simp, grind =] theorem wptBarrierWater_of_not_mem {L_s w_b w_ref z : ℝ} (hz : z ∉ Icc 0 L_s) :
    wptBarrierWater L_s w_b w_ref z = 0 := by simp [wptBarrierWater_def, hz]
theorem wptBarrierWater_of_gt {L_s w_b w_ref z : ℝ} (hz : L_s < z) :
    wptBarrierWater L_s w_b w_ref z = 0 := wptBarrierWater_of_not_mem fun h ↦ not_le_of_gt hz h.2
theorem wptBarrierWater_nonneg {L_s w_b w_ref z : ℝ} (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref)
    (hz : z ≤ 1) : 0 ≤ wptBarrierWater L_s w_b w_ref z := by
  by_cases hmem : z ∈ Icc 0 L_s
  · rw [wptBarrierWater_of_mem hmem]; exact bctWaterProfile_nonneg hw_ref hwb hz
  · rw [wptBarrierWater_of_not_mem hmem]
/-- Exact discrete stationarity beyond the surface barrier: `pcSol` remains $1$ at $z_j > L_s$. -/
theorem wptBarrierWater_pcSol_eq_one_of_gt {ξ μ L_s w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    {N_z N_t N_lam n j : ℕ} (hj : L_s < meshNode N_z j) :
    pcSol ξ μ (wptBarrierWater L_s w_b w_ref) I ε_ν ε_g N_z N_t N_lam n j = 1 :=
  pcSol_eq_one_of_water_eq_zero (wptBarrierWater_of_gt hj) n
/-- Exact discrete prefix agreement: for $z_j \le L_s$, barrier PC equals BCT PC. -/
theorem wptBarrierWater_pcSol_eq_bct {ξ μ L_s w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    {N_z N_t N_lam n j : ℕ} (hj : meshNode N_z j ≤ L_s) :
    pcSol ξ μ (wptBarrierWater L_s w_b w_ref) I ε_ν ε_g N_z N_t N_lam n j =
      pcSol ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g N_z N_t N_lam n j :=
  pcSol_eq_of_eq_le (fun r hr ↦ wptBarrierWater_of_mem
    ⟨meshNode_nonneg N_z r, (meshNode_mono N_z hr).trans hj⟩) n le_rfl
/-- Exact continuous barrier Volterra solution theorem for `wptBarrierWater`. -/
theorem wptBarrierWater_barrierConc_vie {L_s ξ μ w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (hc : IsVIESolution ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g c)
    (hL : L_s ≤ 1) :
    IsVIESolutionOn L_s ξ μ (wptBarrierWater L_s w_b w_ref) I ε_ν ε_g (barrierConc L_s c) ∧
      ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        barrierConc L_s c z t = Real.exp (-ξ * wptBarrierWater L_s w_b w_ref z * ∫ τ in (0 : ℝ)..t,
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, barrierConc L_s c ζ τ)) :=
  hc.barrierConc_vie hL (fun _ hz ↦ wptBarrierWater_of_mem hz) fun _ hz ↦
    wptBarrierWater_of_gt hz.1

/-- Uniform constant humidity profile $w_c(z) = 1 - w_b / w^{\mathrm{ref}}$. -/
def wptConstWater (w_b w_ref _z : ℝ) : ℝ := 1 - w_b / w_ref
theorem wptConstWater_def (w_b w_ref z : ℝ) : wptConstWater w_b w_ref z = 1 - w_b / w_ref := by rfl
theorem bctWaterProfile_le_wptConstWater {w_b w_ref z : ℝ} (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref)
    (hz : z ∈ Icc 0 1) :
    0 ≤ bctWaterProfile w_b w_ref z ∧ bctWaterProfile w_b w_ref z ≤ wptConstWater w_b w_ref z :=
  ⟨bctWaterProfile_nonneg hw_ref hwb hz.2, mul_le_of_le_one_right
    (sub_nonneg.mpr ((div_le_one hw_ref).mpr hwb)) (by linarith [hz.1])⟩
/-- Constant-water degradation dominates BCT degradation ($c_{w_c} \le c_{\mathrm{BCT}}$). -/
theorem wptConstWater_conc_le_bct {ξ μ w_b w_ref : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    {c_bct c_const : ℝ → ℝ → ℝ} (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ) (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref)
    (hI : ContinuousOn I (Icc 0 1)) (hν : ContinuousOn ε_ν (Icc 0 1))
    (hg : ContinuousOn ε_g (Icc 0 1)) (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hν_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν l) (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    (hc_bct : IsVIESolution ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g c_bct)
    (hc_const : IsVIESolution ξ μ (wptConstWater w_b w_ref) I ε_ν ε_g c_const)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : c_const z t ≤ c_bct z t :=
  hc_bct.anti_water hξ hμ (contDiff_bctWaterProfile (n := ⊤)).continuous.continuousOn
    continuousOn_const hI hν hg hI_mem
    (fun _ hζ ↦ (bctWaterProfile_le_wptConstWater hw_ref hwb hζ).1)
    (fun _ hζ ↦ (bctWaterProfile_le_wptConstWater hw_ref hwb hζ).2) hν_nn hg_nn hc_const hz ht

private lemma continuousOn_vieRate_slice {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hI : ContinuousOn I (Icc 0 1)) (hν : ContinuousOn ε_ν (Icc 0 1))
    (hg : ContinuousOn ε_g (Icc 0 1)) {z : ℝ} (hz : z ∈ Icc 0 1) :
    ContinuousOn (fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
      (Icc 0 1) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hc_ext : Continuous (fun p : ℝ × ℝ ↦ c (clamp p.2) (clamp p.1)) :=
    hc.continuousOn.comp_continuous
      ((hclamp.comp continuous_snd).prodMk (hclamp.comp continuous_fst))
      fun _ ↦ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hM_cont : Continuous (fun τ : ℝ ↦ ∫ ζ in (0 : ℝ)..z, c (clamp ζ) (clamp τ)) :=
    contDiff_zero.mp ((contDiff_zero.mpr hc_ext).parametric_intervalIntegral :
      ContDiff ℝ (0 : ℕ∞) (fun τ : ℝ ↦ ∫ ζ in (0 : ℝ)..z, c (clamp ζ) (clamp τ)))
  refine ((continuous_wavelengthRate μ hI hν hg).comp
    ((continuous_const (y := z)).prodMk hM_cont)).continuousOn.congr fun τ hτ ↦ ?_
  dsimp only [Function.comp_apply, Function.uncurry]; congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le hz.1] at hζ
  simp only [clamp, min_eq_right (hζ.2.trans hz.2), max_eq_right hζ.1,
    min_eq_right hτ.2, max_eq_right hτ.1]

/-- Non-quasimonotone constant-water WPT dominance (`c_const ≤ c_bct`) without requiring
$0 \le \varepsilon_\nu$ (covering BCT $\nu = 1/4$ where $\varepsilon_\nu < 0$): holds whenever the
uniform Lipschitz rate bound $L_m = 2 M_I e^{\mu (M_\nu + M_g)} \mu M_\nu$ is dominated by a
lower bound `r_min` on `wavelengthRate z m` over $0 \le z \le 1$ and $0 \le m \le z$. -/
theorem wptConstWater_conc_le_bct_of_rate_bound {ξ μ w_b w_ref M_I M_ν M_g r_min : ℝ}
    {I ε_ν ε_g : ℝ → ℝ} {c_bct c_const : ℝ → ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ) (hw_ref : 0 < w_ref) (hwb : w_b ≤ w_ref)
    (hI : ContinuousOn I (Icc 0 1)) (hν : ContinuousOn ε_ν (Icc 0 1))
    (hg : ContinuousOn ε_g (Icc 0 1)) (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (hI_b : ∀ l ∈ Icc 0 1, |I l| ≤ M_I) (hν_b : ∀ l ∈ Icc 0 1, |ε_ν l| ≤ M_ν)
    (hg_b : ∀ l ∈ Icc 0 1, |ε_g l| ≤ M_g)
    (hr_min : ∀ z ∈ Icc 0 1, ∀ m ∈ Icc 0 z, r_min ≤ wavelengthRate μ I ε_ν ε_g z m)
    (hgap : 2 * M_I * Real.exp (μ * (M_ν + M_g)) * μ * M_ν ≤ r_min)
    (hc_bct : IsVIESolution ξ μ (bctWaterProfile w_b w_ref) I ε_ν ε_g c_bct)
    (hc_const : IsVIESolution ξ μ (wptConstWater w_b w_ref) I ε_ν ε_g c_const)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : c_const z t ≤ c_bct z t := by
  let R_bct : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c_bct ζ τ)
  let R_con : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c_const ζ τ)
  have hint_bct : IntervalIntegrable R_bct volume 0 t :=
    ((continuousOn_vieRate_slice hc_bct hI hν hg hz).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint_con : IntervalIntegrable R_con volume 0 t :=
    ((continuousOn_vieRate_slice hc_const hI hν hg hz).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hM_I : 0 ≤ M_I := (abs_nonneg _).trans (hI_b 0 ⟨le_rfl, zero_le_one⟩)
  have hM_ν : 0 ≤ M_ν := (abs_nonneg _).trans (hν_b 0 ⟨le_rfl, zero_le_one⟩)
  have hM_g : 0 ≤ M_g := (abs_nonneg _).trans (hg_b 0 ⟨le_rfl, zero_le_one⟩)
  have hcoeff : 0 ≤ 1 - w_b / w_ref := sub_nonneg.mpr ((div_le_one hw_ref).mpr hwb)
  have hpt : ∀ τ ∈ Icc 0 t,
      bctWaterProfile w_b w_ref z * R_bct τ ≤ wptConstWater w_b w_ref z * R_con τ := by
    intro τ hτ
    have hτ1 : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hc_bct_sub : ContinuousOn (fun ζ ↦ c_bct ζ τ) (Icc 0 z) :=
      (hc_bct.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun ζ hζ ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ1⟩)
    have hc_con_sub : ContinuousOn (fun ζ ↦ c_const ζ τ) (Icc 0 z) :=
      (hc_const.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun ζ hζ ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ1⟩)
    have hm_bct_mem : (∫ ζ in (0 : ℝ)..z, c_bct ζ τ) ∈ Icc 0 1 := by
      refine ⟨intervalIntegral.integral_nonneg hz.1 fun ζ hζ ↦
        (hc_bct.pos ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1).le, ?_⟩
      calc ∫ ζ in (0 : ℝ)..z, c_bct ζ τ
          ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hz.1 (hc_bct_sub.intervalIntegrable_of_Icc hz.1)
              intervalIntegrable_const fun ζ hζ ↦ hc_bct.le_one ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1
                (mul_nonneg hξ (bctWaterProfile_nonneg hw_ref hwb (hζ.2.trans hz.2))) hI_nn
        _ = z := by simp
        _ ≤ 1 := hz.2
    have hm_con_mem : (∫ ζ in (0 : ℝ)..z, c_const ζ τ) ∈ Icc 0 z := by
      refine ⟨intervalIntegral.integral_nonneg hz.1 fun ζ hζ ↦
        (hc_const.pos ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1).le, ?_⟩
      calc ∫ ζ in (0 : ℝ)..z, c_const ζ τ
          ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hz.1 (hc_con_sub.intervalIntegrable_of_Icc hz.1)
              intervalIntegrable_const fun ζ hζ ↦ hc_const.le_one ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1
                (mul_nonneg hξ hcoeff) hI_nn
        _ = z := by simp
    have hm_diff :
        |(∫ ζ in (0 : ℝ)..z, c_bct ζ τ) - (∫ ζ in (0 : ℝ)..z, c_const ζ τ)| ≤ z := by
      rw [← intervalIntegral.integral_sub (hc_bct_sub.intervalIntegrable_of_Icc hz.1)
        (hc_con_sub.intervalIntegrable_of_Icc hz.1)]
      have hsub1 : ∀ ζ ∈ uIoc (0 : ℝ) z, ‖c_bct ζ τ - c_const ζ τ‖ ≤ (1 : ℝ) := by
        intro ζ hζ
        rw [uIoc_of_le hz.1] at hζ
        have hζ1 : ζ ∈ Icc 0 1 := ⟨hζ.1.le, hζ.2.trans hz.2⟩
        have hb1 := hc_bct.mem_Ioc hζ1 hτ1
          (mul_nonneg hξ (bctWaterProfile_nonneg hw_ref hwb hζ1.2)) hI_nn
        have hc1 := hc_const.mem_Ioc hζ1 hτ1 (mul_nonneg hξ hcoeff) hI_nn
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb1.1, hb1.2, hc1.1, hc1.2]
      simpa [abs_of_nonneg hz.1] using intervalIntegral.norm_integral_le_of_norm_le_const hsub1
    have hrate_diff := abs_wavelengthRate_sub_le_of_bounds (μ := μ) (M_I := M_I) (M_ν := M_ν)
      (M_g := M_g) (Z := 1) (R := 1) hI hν hg hI_b hν_b hg_b
      (by rw [abs_of_nonneg hz.1]; exact hz.2)
      (by rw [abs_of_nonneg hm_bct_mem.1]; exact hm_bct_mem.2)
      (by rw [abs_of_nonneg hm_con_mem.1]; exact hm_con_mem.2.trans hz.2)
    have hLm_bound : R_bct τ - R_con τ ≤
        2 * M_I * Real.exp (μ * (M_ν + M_g)) * μ * M_ν * z := by
      have h1 : R_bct τ - R_con τ ≤ |R_bct τ - R_con τ| := le_abs_self _
      have h2 := hrate_diff.trans (mul_le_mul_of_nonneg_left hm_diff (by positivity))
      simpa only [abs_of_nonneg hμ, one_mul, mul_one] using h1.trans h2
    have hr_con : r_min ≤ R_con τ := hr_min z hz _ hm_con_mem
    have hL_le : (1 - z) * (R_bct τ - R_con τ) ≤ r_min * z := by
      have hprod : (1 - z) * (R_bct τ - R_con τ) ≤
          1 * (2 * M_I * Real.exp (μ * (M_ν + M_g)) * μ * M_ν * z) := by
        by_cases hsign : 0 ≤ R_bct τ - R_con τ
        · exact mul_le_mul (by linarith [hz.1]) hLm_bound hsign zero_le_one
        · push Not at hsign
          exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2) hsign.le).trans
            (mul_nonneg zero_le_one (mul_nonneg (by positivity) hz.1))
      exact hprod.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap hz.1)
    rw [bctWaterProfile_def, wptConstWater_def]
    have key : (1 - w_b / w_ref) * (1 - z) * R_bct τ ≤ (1 - w_b / w_ref) * R_con τ ↔
        0 ≤ (1 - w_b / w_ref) * (z * R_con τ - (1 - z) * (R_bct τ - R_con τ)) := by
      constructor <;> intro h <;> linarith
    rw [key]
    exact mul_nonneg hcoeff (by nlinarith [hz.1, hr_con, hL_le])
  have hint_le : ∫ τ in (0 : ℝ)..t, bctWaterProfile w_b w_ref z * R_bct τ ≤
      ∫ τ in (0 : ℝ)..t, wptConstWater w_b w_ref z * R_con τ :=
    intervalIntegral.integral_mono_on ht.1 (hint_bct.const_mul _) (hint_con.const_mul _) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  rw [hc_const.eq_exp hz ht, hc_bct.eq_exp hz ht, Real.exp_le_exp]
  change -ξ * wptConstWater w_b w_ref z * ∫ τ in (0 : ℝ)..t, R_con τ ≤
    -ξ * bctWaterProfile w_b w_ref z * ∫ τ in (0 : ℝ)..t, R_bct τ
  have := mul_le_mul_of_nonneg_left hint_le hξ
  linarith

/-- Active non-vacuity witness for `wptConstWater_conc_le_bct_of_rate_bound` at BCT $\nu = 1/4$
with `bctAbsorpG` (where `adimAbsorpDiff (1/4) _ _ = -15/4 < 0`). -/
theorem wptConstWater_conc_le_bct_nu_quarter_witness :
    let I : ℝ → ℝ := fun _ ↦ 1
    let ε_c : ℝ → ℝ := fun _ ↦ 1
    let ε_g : ℝ → ℝ := bctAbsorpG (1 / 4) ε_c
    let ε_ν : ℝ → ℝ := adimAbsorpDiff (1 / 4) ε_c ε_g
    (∀ l ∈ Icc (0 : ℝ) 1, ε_ν l < 0) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        continuousSol 1 (1 / 32) (wptConstWater 0 1) I ε_ν ε_g z t ≤
          continuousSol 1 (1 / 32) (bctWaterProfile 0 1) I ε_ν ε_g z t := by
  intro I ε_c ε_g ε_ν
  have hε_ν_eq : ∀ l : ℝ, ε_ν l = -(15 / 4) := fun l ↦ by
    dsimp only [ε_ν, ε_g, ε_c]; rw [adimAbsorpDiff_bctNu_bctAbsorpG]; ring
  have hε_g_eq : ∀ l : ℝ, ε_g l = 4 := fun l ↦ by
    dsimp only [ε_g, ε_c]; rw [bctAbsorpG_bctNu]; ring
  have hεg_cont : ContinuousOn ε_g (Icc 0 1) :=
    (continuousOn_const (c := (4 : ℝ))).congr fun l _ ↦ hε_g_eq l
  have hεν_cont : ContinuousOn ε_ν (Icc 0 1) :=
    (continuousOn_const (c := -(15 / 4 : ℝ))).congr fun l _ ↦ hε_ν_eq l
  refine ⟨fun l _ ↦ by rw [hε_ν_eq]; norm_num, fun z hz t ht ↦ ?_⟩
  have hr_min : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) ζ,
      (24 / 25 : ℝ) ≤ wavelengthRate (1 / 32) I ε_ν ε_g ζ m := by
    intro ζ hζ m hm
    have hadim_ge : (3 / 4 : ℝ) ≤ adimIntensity (1 / 32) I ε_ν ε_g 0 ζ m := by
      rw [adimIntensity_def, hε_ν_eq, hε_g_eq]; dsimp only [I]; rw [one_mul]
      have hexp_arg : -(1 / 4 : ℝ) ≤ -(1 / 32) * (-(15 / 4) * m + ζ * 4) := by
        nlinarith [hm.1, hm.2, hζ.1, hζ.2]
      have hlin : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      exact hlin.trans (Real.exp_le_exp.mpr hexp_arg)
    have hadim_le : adimIntensity (1 / 32) I ε_ν ε_g 0 ζ m ≤ 1 := by
      rw [adimIntensity_def, hε_ν_eq, hε_g_eq]; dsimp only [I]; rw [one_mul, Real.exp_le_one_iff]
      nlinarith [hm.1, hm.2, hζ.1, hζ.2]
    have hmono := monotoneOn_eilersPeeters_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hadim_le⟩
      hadim_ge
    have h34 : eilersPeeters (3 / 4) = 24 / 25 := by rw [eilersPeeters_def]; norm_num
    rw [wavelengthRate_def]
    have hconst : ∀ l : ℝ, eilersPeeters (adimIntensity (1 / 32) I ε_ν ε_g l ζ m) =
        eilersPeeters (adimIntensity (1 / 32) I ε_ν ε_g 0 ζ m) := fun l ↦ by
      simp only [adimIntensity_def, hε_ν_eq, hε_g_eq, I]
    simp_rw [hconst]; simp only [intervalIntegral.integral_const, sub_zero, one_smul]; linarith
  have hexp_lt : Real.exp ((1 / 32 : ℝ) * ((15 / 4) + 4)) < 2 := by
    have hlt : (1 / 32 : ℝ) * ((15 / 4) + 4) < 1 / 4 := by norm_num
    have he1 : Real.exp (1 / 4 : ℝ) < 2 := by
      have hlo : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [← inv_inv (Real.exp (1 / 4 : ℝ)), ← Real.exp_neg]
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]; linarith
    exact (Real.exp_lt_exp.mpr hlt).trans he1
  have hgap : 2 * (1 : ℝ) * Real.exp ((1 / 32 : ℝ) * ((15 / 4) + 4)) * (1 / 32) * (15 / 4) ≤
      24 / 25 := by
    nlinarith [Real.exp_pos ((1 / 32 : ℝ) * ((15 / 4) + 4))]
  exact wptConstWater_conc_le_bct_of_rate_bound (M_I := 1) (M_ν := 15 / 4) (M_g := 4)
    (r_min := 24 / 25) zero_le_one (by norm_num) zero_lt_one zero_le_one continuousOn_const
    hεν_cont hεg_cont (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ by norm_num) (fun l _ ↦ by rw [hε_ν_eq]; norm_num)
    (fun l _ ↦ by rw [hε_g_eq]; norm_num) hr_min hgap
    (isVIESolution_continuousSol (contDiff_bctWaterProfile (n := ⊤)).continuous.continuousOn
      continuousOn_const hεν_cont hεg_cont)
    (isVIESolution_continuousSol continuousOn_const continuousOn_const
      hεν_cont hεg_cont) hz ht

/-! ### 4. Relative Overall Concentration and OAT Sensitivity Analysis -/

/-- Discrete space-time overall $CdS$ concentration on $[0, 1]^2$. -/
def discreteOverallConc (N_z N_t : ℕ) (u : ℕ → ℕ → ℝ) : ℝ :=
  meshStep N_t * meshStep N_z * ∑ n ∈ Finset.range (N_t + 1), ∑ j ∈ Finset.range (N_z + 1), u n j
theorem discreteOverallConc_def (N_z N_t : ℕ) (u : ℕ → ℕ → ℝ) :
    discreteOverallConc N_z N_t u = meshStep N_t * meshStep N_z *
      ∑ n ∈ Finset.range (N_t + 1), ∑ j ∈ Finset.range (N_z + 1), u n j := by rfl
@[simp, grind =] theorem discreteOverallConc_zero_space (N_t : ℕ) (u : ℕ → ℕ → ℝ) :
    discreteOverallConc 0 N_t u = 0 := by simp [discreteOverallConc_def]
@[simp, grind =] theorem discreteOverallConc_zero_time (N_z : ℕ) (u : ℕ → ℕ → ℝ) :
    discreteOverallConc N_z 0 u = 0 := by simp [discreteOverallConc_def]
theorem discreteOverallConc_pos {N_z N_t : ℕ} (hNz : 0 < N_z) (hNt : 0 < N_t) {u : ℕ → ℕ → ℝ}
    (hu : ∀ n ≤ N_t, ∀ j ≤ N_z, 0 < u n j) : 0 < discreteOverallConc N_z N_t u :=
  mul_pos (mul_pos (meshStep_pos hNt) (meshStep_pos hNz)) (Finset.sum_pos
    (fun n hn ↦ Finset.sum_pos (fun j hj ↦ hu n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_z)⟩)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_t)⟩)
/-- Strict positivity of `discreteOverallConc` for `pcSol` when $N_z, N_t > 0$. -/
theorem discreteOverallConc_pcSol_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ)
    {N_z N_t : ℕ} (hNz : 0 < N_z) (hNt : 0 < N_t) (N_lam : ℕ) :
    0 < discreteOverallConc N_z N_t (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam) :=
  discreteOverallConc_pos hNz hNt fun n _ j _ ↦ pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j

/-- Discrete relative overall $CdS$ concentration $\mathcal{C}(\nu, \mu, \xi)$. -/
def discreteRelOverallConc (w I ε_c ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) : ℝ :=
  discreteOverallConc N_z N_t (pcSol ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g N_z N_t N_lam) /
    discreteOverallConc N_z N_t (pcSol ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g N_z N_t N_lam)
theorem discreteRelOverallConc_def (w I ε_c ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) :
    discreteRelOverallConc w I ε_c ε_g N_z N_t N_lam ν₀ μ₀ ξ₀ ν μ ξ =
      discreteOverallConc N_z N_t (pcSol ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g N_z N_t N_lam) /
        discreteOverallConc N_z N_t
          (pcSol ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g N_z N_t N_lam) := by rfl
@[simp, grind =] theorem discreteRelOverallConc_base (w I ε_c ε_g : ℝ → ℝ) {N_z N_t : ℕ}
    (hNz : 0 < N_z) (hNt : 0 < N_t) (N_lam : ℕ) (ν₀ μ₀ ξ₀ : ℝ) :
    discreteRelOverallConc w I ε_c ε_g N_z N_t N_lam ν₀ μ₀ ξ₀ ν₀ μ₀ ξ₀ = 1 :=
  div_self
    (discreteOverallConc_pcSol_pos ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g hNz hNt N_lam).ne'
theorem discreteRelOverallConc_pos (w I ε_c ε_g : ℝ → ℝ) {N_z N_t : ℕ}
    (hNz : 0 < N_z) (hNt : 0 < N_t) (N_lam : ℕ) (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) :
    0 < discreteRelOverallConc w I ε_c ε_g N_z N_t N_lam ν₀ μ₀ ξ₀ ν μ ξ :=
  div_pos (discreteOverallConc_pcSol_pos ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g hNz hNt N_lam)
    (discreteOverallConc_pcSol_pos ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g hNz hNt N_lam)

/-- Continuous space-time overall $CdS$ concentration $\int_0^1 \int_0^1 c(z, t)\,dz\,dt$. -/
def continuousOverallConc (c : ℝ → ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, c z t
theorem continuousOverallConc_def (c : ℝ → ℝ → ℝ) :
    continuousOverallConc c = ∫ t in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, c z t := by rfl
private lemma continuousOn_spatialIntegral {c : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ z in (0 : ℝ)..1, c z t) (Icc 0 1) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hc_ext : Continuous (fun p : ℝ × ℝ ↦ c (clamp p.2) (clamp p.1)) :=
    hc.comp_continuous ((hclamp.comp continuous_snd).prodMk (hclamp.comp continuous_fst))
      fun _ ↦ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  refine (contDiff_zero.mp ((contDiff_zero.mpr hc_ext).parametric_intervalIntegral :
    ContDiff ℝ (0 : ℕ∞) (fun t : ℝ ↦ ∫ z in (0 : ℝ)..1, c (clamp z) (clamp t)))).continuousOn.congr
    fun t ht ↦ intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at hz
      simp only [clamp, min_eq_right hz.2, max_eq_right hz.1, min_eq_right ht.2, max_eq_right ht.1]
/-- Strict positivity of `continuousOverallConc` for strictly positive continuous profiles. -/
theorem continuousOverallConc_pos {c : ℝ → ℝ → ℝ}
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1))
    (hc_pos : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, 0 < c z t) : 0 < continuousOverallConc c := by
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ∫ z in (0 : ℝ)..1, c z t := fun t ht ↦
    intervalIntegral.integral_pos zero_lt_one
      (hc_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht⟩)
      (fun z hz ↦ (hc_pos z (Ioc_subset_Icc_self hz) t ht).le)
      ⟨0, left_mem_Icc.mpr zero_le_one, hc_pos 0 (left_mem_Icc.mpr zero_le_one) t ht⟩
  exact intervalIntegral.integral_pos zero_lt_one (continuousOn_spatialIntegral hc_cont)
    (fun t ht ↦ (hslice t (Ioc_subset_Icc_self ht)).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, hslice 0 (left_mem_Icc.mpr zero_le_one)⟩
theorem IsVIESolution.continuousOverallConc_pos {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (hc : IsVIESolution ξ μ w I ε_ν ε_g c) : 0 < continuousOverallConc c :=
  Papers.arxiv_2411_06997.continuousOverallConc_pos hc.continuousOn fun _ hz _ ht ↦ hc.pos hz ht
theorem continuousOverallConc_mono {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry c₁) (Icc 0 1 ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn (Function.uncurry c₂) (Icc 0 1 ×ˢ Icc 0 1))
    (hle : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, c₁ z t ≤ c₂ z t) :
    continuousOverallConc c₁ ≤ continuousOverallConc c₂ :=
  intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_spatialIntegral hc₁).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_spatialIntegral hc₂).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
      intervalIntegral.integral_mono_on zero_le_one
        ((hc₁.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ ⟨hz, ht⟩).intervalIntegrable_of_Icc zero_le_one)
        ((hc₂.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ ⟨hz, ht⟩).intervalIntegrable_of_Icc zero_le_one) fun z hz ↦ hle z hz t ht
private lemma continuousOn_adimAbsorpDiff (ν : ℝ) {ε_c ε_g : ℝ → ℝ}
    (hεc : ContinuousOn ε_c (Icc 0 1)) (hεg : ContinuousOn ε_g (Icc 0 1)) :
    ContinuousOn (adimAbsorpDiff ν ε_c ε_g) (Icc 0 1) := by
  simp_rw [funext (adimAbsorpDiff_def ν ε_c ε_g)]
  exact (continuousOn_const.mul hεc).sub hεg
private lemma adimAbsorpDiff_mono_nu {ε_c ε_g : ℝ → ℝ} {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂)
    (hc : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l) {l : ℝ} (hl : l ∈ Icc 0 1) :
    adimAbsorpDiff ν₁ ε_c ε_g l ≤ adimAbsorpDiff ν₂ ε_c ε_g l := by
  rw [adimAbsorpDiff_def, adimAbsorpDiff_def]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hν (hc l hl)) _
private lemma isVIE_adim {w I ε_c ε_g : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hI : ContinuousOn I (Icc 0 1)) (hεc : ContinuousOn ε_c (Icc 0 1))
    (hεg : ContinuousOn ε_g (Icc 0 1)) (ν μ ξ : ℝ) :
    IsVIESolution ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g
      (continuousSol ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g) :=
  isVIESolution_continuousSol hw hI (continuousOn_adimAbsorpDiff ν hεc hεg) hεg
theorem continuousOverallConc_continuousSol_pos (ξ μ : ℝ) {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hν : ContinuousOn ε_ν (Icc 0 1)) (hg : ContinuousOn ε_g (Icc 0 1)) :
    0 < continuousOverallConc (continuousSol ξ μ w I ε_ν ε_g) :=
  (isVIESolution_continuousSol hw hI hν hg).continuousOverallConc_pos

/-- Continuous relative overall $CdS$ concentration $\mathcal{C}(\nu, \mu, \xi)$. -/
def continuousRelOverallConc (w I ε_c ε_g : ℝ → ℝ) (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) : ℝ :=
  continuousOverallConc (continuousSol ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g) /
    continuousOverallConc (continuousSol ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g)
theorem continuousRelOverallConc_def (w I ε_c ε_g : ℝ → ℝ) (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) :
    continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ =
      continuousOverallConc (continuousSol ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g) /
        continuousOverallConc (continuousSol ξ₀ μ₀ w I (adimAbsorpDiff ν₀ ε_c ε_g) ε_g) := by rfl

/-- One-factor-At-a-Time (OAT) perturbation step $\delta_\theta^k = \frac{k \theta_0}{100}$. -/
def oatStep (θ₀ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * θ₀ / 100
theorem oatStep_def (θ₀ : ℝ) (k : ℕ) : oatStep θ₀ k = (k : ℝ) * θ₀ / 100 := by rfl
@[simp, grind =] theorem oatStep_zero (θ₀ : ℝ) : oatStep θ₀ 0 = 0 := by simp [oatStep_def]
theorem oatStep_succ_sub (θ₀ : ℝ) (k : ℕ) : oatStep θ₀ (k + 1) - oatStep θ₀ k = θ₀ / 100 := by
  rw [oatStep_def, oatStep_def, Nat.cast_add, Nat.cast_one]; ring
theorem oatStep_nonneg {θ₀ : ℝ} (hθ : 0 ≤ θ₀) (k : ℕ) : 0 ≤ oatStep θ₀ k := by
  rw [oatStep_def]; positivity
theorem oatStep_pos {θ₀ : ℝ} {k : ℕ} (hθ : 0 < θ₀) (hk : 0 < k) : 0 < oatStep θ₀ k := by
  rw [oatStep_def]; positivity
theorem oatStep_le_self {θ₀ : ℝ} {k : ℕ} (hθ : 0 ≤ θ₀) (hk : k ≤ 100) : oatStep θ₀ k ≤ θ₀ := by
  rw [oatStep_def, div_le_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hθ).trans_eq (mul_comm _ _)

/-- Forward OAT finite-difference quotient of $F$ at $\theta_0 + \delta_{\theta_0}^k$. -/
def oatFiniteDiffPlus (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) : ℝ :=
  (F (θ₀ + oatStep θ₀ (k + 1)) - F (θ₀ + oatStep θ₀ k)) /
    ((θ₀ + oatStep θ₀ (k + 1)) - (θ₀ + oatStep θ₀ k))
theorem oatFiniteDiffPlus_def (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) :
    oatFiniteDiffPlus F θ₀ k = (F (θ₀ + oatStep θ₀ (k + 1)) - F (θ₀ + oatStep θ₀ k)) /
      ((θ₀ + oatStep θ₀ (k + 1)) - (θ₀ + oatStep θ₀ k)) := by rfl
theorem oatFiniteDiffPlus_eq (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) :
    oatFiniteDiffPlus F θ₀ k =
      (F (θ₀ + oatStep θ₀ (k + 1)) - F (θ₀ + oatStep θ₀ k)) / (θ₀ / 100) := by
  rw [oatFiniteDiffPlus_def, show (θ₀ + oatStep θ₀ (k + 1)) - (θ₀ + oatStep θ₀ k) =
    oatStep θ₀ (k + 1) - oatStep θ₀ k by ring, oatStep_succ_sub]
/-- Backward OAT finite-difference quotient using signed increment $-(\delta_{\theta_0}^{k+1} -
\delta_{\theta_0}^k)$. -/
def oatFiniteDiffMinus (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) : ℝ :=
  (F (θ₀ - oatStep θ₀ (k + 1)) - F (θ₀ - oatStep θ₀ k)) /
    ((θ₀ - oatStep θ₀ (k + 1)) - (θ₀ - oatStep θ₀ k))
theorem oatFiniteDiffMinus_def (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) :
    oatFiniteDiffMinus F θ₀ k = (F (θ₀ - oatStep θ₀ (k + 1)) - F (θ₀ - oatStep θ₀ k)) /
      ((θ₀ - oatStep θ₀ (k + 1)) - (θ₀ - oatStep θ₀ k)) := by rfl
theorem oatFiniteDiffMinus_eq (F : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) :
    oatFiniteDiffMinus F θ₀ k =
      (F (θ₀ - oatStep θ₀ k) - F (θ₀ - oatStep θ₀ (k + 1))) / (θ₀ / 100) := by
  rw [oatFiniteDiffMinus_def, show (θ₀ - oatStep θ₀ (k + 1)) - (θ₀ - oatStep θ₀ k) =
    -(oatStep θ₀ (k + 1) - oatStep θ₀ k) by ring, oatStep_succ_sub, div_neg, ← neg_div, neg_sub]
theorem oatFiniteDiffPlus_nonneg_of_monotoneOn {F : ℝ → ℝ} {S : Set ℝ} {θ₀ : ℝ} {k : ℕ}
    (hθ : 0 < θ₀) (hF : MonotoneOn F S) (hk : θ₀ + oatStep θ₀ k ∈ S)
    (hk1 : θ₀ + oatStep θ₀ (k + 1) ∈ S) : 0 ≤ oatFiniteDiffPlus F θ₀ k := by
  rw [oatFiniteDiffPlus_eq]
  exact div_nonneg (sub_nonneg.mpr (hF hk hk1 (by linarith [oatStep_succ_sub θ₀ k])))
    (by positivity)
theorem oatFiniteDiffMinus_nonneg_of_monotoneOn {F : ℝ → ℝ} {S : Set ℝ} {θ₀ : ℝ} {k : ℕ}
    (hθ : 0 < θ₀) (hF : MonotoneOn F S) (hk1 : θ₀ - oatStep θ₀ (k + 1) ∈ S)
    (hk : θ₀ - oatStep θ₀ k ∈ S) : 0 ≤ oatFiniteDiffMinus F θ₀ k := by
  rw [oatFiniteDiffMinus_eq]
  exact div_nonneg (sub_nonneg.mpr (hF hk1 hk (by linarith [oatStep_succ_sub θ₀ k])))
    (by positivity)
theorem oatFiniteDiffPlus_nonpos_of_antitoneOn {F : ℝ → ℝ} {S : Set ℝ} {θ₀ : ℝ} {k : ℕ}
    (hθ : 0 < θ₀) (hF : AntitoneOn F S) (hk : θ₀ + oatStep θ₀ k ∈ S)
    (hk1 : θ₀ + oatStep θ₀ (k + 1) ∈ S) : oatFiniteDiffPlus F θ₀ k ≤ 0 := by
  rw [oatFiniteDiffPlus_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hF hk hk1 (by linarith [oatStep_succ_sub θ₀ k]))) (by positivity)
theorem oatFiniteDiffMinus_nonpos_of_antitoneOn {F : ℝ → ℝ} {S : Set ℝ} {θ₀ : ℝ} {k : ℕ}
    (hθ : 0 < θ₀) (hF : AntitoneOn F S) (hk1 : θ₀ - oatStep θ₀ (k + 1) ∈ S)
    (hk : θ₀ - oatStep θ₀ k ∈ S) : oatFiniteDiffMinus F θ₀ k ≤ 0 := by
  rw [oatFiniteDiffMinus_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hF hk1 hk (by linarith [oatStep_succ_sub θ₀ k]))) (by positivity)

section SensitivityOAT
variable {w I ε_c ε_g : ℝ → ℝ}
  (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
  (hεc : ContinuousOn ε_c (Icc 0 1)) (hεg : ContinuousOn ε_g (Icc 0 1))
include hw hI hεc hεg
/-- Base-point normalization $\mathcal{C}(\nu_0, \mu_0, \xi_0) = 1$ for continuous profiles. -/
theorem continuousRelOverallConc_base (ν₀ μ₀ ξ₀ : ℝ) :
    continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₀ μ₀ ξ₀ = 1 :=
  div_self (isVIE_adim hw hI hεc hεg ν₀ μ₀ ξ₀).continuousOverallConc_pos.ne'
/-- Strict positivity of `continuousRelOverallConc` for continuous profiles. -/
theorem continuousRelOverallConc_pos (ν₀ μ₀ ξ₀ ν μ ξ : ℝ) :
    0 < continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ :=
  div_pos (isVIE_adim hw hI hεc hεg ν μ ξ).continuousOverallConc_pos
    (isVIE_adim hw hI hεc hεg ν₀ μ₀ ξ₀).continuousOverallConc_pos
private lemma continuousRelOverallConc_le_of_sol_le {ν₀ μ₀ ξ₀ ν₁ μ₁ ξ₁ ν₂ μ₂ ξ₂ : ℝ}
    (hle : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      continuousSol ξ₁ μ₁ w I (adimAbsorpDiff ν₁ ε_c ε_g) ε_g z t ≤
        continuousSol ξ₂ μ₂ w I (adimAbsorpDiff ν₂ ε_c ε_g) ε_g z t) :
    continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₁ μ₁ ξ₁ ≤
      continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₂ μ₂ ξ₂ :=
  div_le_div_of_nonneg_right
    (continuousOverallConc_mono (isVIE_adim hw hI hεc hεg ν₁ μ₁ ξ₁).continuousOn
      (isVIE_adim hw hI hεc hεg ν₂ μ₂ ξ₂).continuousOn hle)
    (isVIE_adim hw hI hεc hεg ν₀ μ₀ ξ₀).continuousOverallConc_pos.le

section Monotonicity
variable (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z)
include hw_nn
/-- For continuous $w \ge 0$ and $I \ge 0$, `continuousRelOverallConc` is antitone in $\xi \in
[0, \infty)$. -/
theorem continuousRelOverallConc_antitoneOn_xi (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (ν₀ μ₀ ξ₀ ν μ : ℝ) :
    AntitoneOn (fun ξ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ) (Ici 0) :=
  fun ξ₁ hξ₁ _ _ hξ ↦ continuousRelOverallConc_le_of_sol_le hw hI hεc hεg fun _ hz _ ht ↦
    (isVIE_adim hw hI hεc hεg ν μ ξ₁).anti_xi hξ₁ hξ hw hI (continuousOn_adimAbsorpDiff ν hεc hεg)
      hεg hw_nn hI_nn (isVIE_adim hw hI hεc hεg ν μ _) hz ht
/-- Forward OAT finite difference in $\xi$ is nonpositive for $\xi_0 > 0$. -/
theorem continuousRelOverallConc_oatFiniteDiffPlus_xi_nonpos (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    {ν₀ μ₀ ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (k : ℕ) :
    oatFiniteDiffPlus (fun ξ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₀ μ₀ ξ) ξ₀ k ≤ 0 :=
  oatFiniteDiffPlus_nonpos_of_antitoneOn hξ₀
    (continuousRelOverallConc_antitoneOn_xi hw hI hεc hεg hw_nn hI_nn ν₀ μ₀ ξ₀ ν₀ μ₀)
    (add_nonneg hξ₀.le (oatStep_nonneg hξ₀.le k))
    (add_nonneg hξ₀.le (oatStep_nonneg hξ₀.le (k + 1)))
/-- Backward OAT finite difference in $\xi$ is nonpositive for $\xi_0 > 0$ and $k + 1 \le 100$. -/
theorem continuousRelOverallConc_oatFiniteDiffMinus_xi_nonpos (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    {ν₀ μ₀ ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {k : ℕ} (hk : k + 1 ≤ 100) :
    oatFiniteDiffMinus (fun ξ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₀ μ₀ ξ) ξ₀ k ≤ 0 :=
  oatFiniteDiffMinus_nonpos_of_antitoneOn hξ₀
    (continuousRelOverallConc_antitoneOn_xi hw hI hεc hεg hw_nn hI_nn ν₀ μ₀ ξ₀ ν₀ μ₀)
    (sub_nonneg.mpr (oatStep_le_self hξ₀.le hk))
    (sub_nonneg.mpr (oatStep_le_self hξ₀.le (Nat.le_of_succ_le hk)))

section NonPhotoinhibiting
variable (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1) (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
include hI_mem hg_nn
/-- In $I \in [0, 1]$ with $0 \le \xi, w, \varepsilon_\nu, \varepsilon_g$,
`continuousRelOverallConc` is monotone in $\mu \in [0, \infty)$. -/
theorem continuousRelOverallConc_monotoneOn_mu {ν₀ μ₀ ξ₀ ν ξ : ℝ} (hξ : 0 ≤ ξ)
    (hν_nn : ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff ν ε_c ε_g l) :
    MonotoneOn (fun μ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ) (Ici 0) :=
  fun μ₁ hμ₁ _ _ hμ ↦ continuousRelOverallConc_le_of_sol_le hw hI hεc hεg fun _ hz _ ht ↦
    (isVIE_adim hw hI hεc hεg ν μ₁ ξ).mono_mu hξ hμ₁ hμ hw hI
      (continuousOn_adimAbsorpDiff ν hεc hεg) hεg hI_mem hw_nn hν_nn hg_nn
      (isVIE_adim hw hI hεc hεg ν _ ξ) hz ht
/-- Forward OAT finite difference in $\mu$ is nonnegative for $\mu_0 > 0$. -/
theorem continuousRelOverallConc_oatFiniteDiffPlus_mu_nonneg {ν₀ μ₀ ξ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hξ₀ : 0 ≤ ξ₀) (hν₀ : ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff ν₀ ε_c ε_g l) (k : ℕ) :
    0 ≤ oatFiniteDiffPlus (fun μ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₀ μ ξ₀) μ₀ k :=
  oatFiniteDiffPlus_nonneg_of_monotoneOn hμ₀
    (continuousRelOverallConc_monotoneOn_mu hw hI hεc hεg hw_nn hI_mem hg_nn hξ₀ hν₀)
    (add_nonneg hμ₀.le (oatStep_nonneg hμ₀.le k))
    (add_nonneg hμ₀.le (oatStep_nonneg hμ₀.le (k + 1)))
/-- Backward OAT finite difference in $\mu$ is nonnegative for $\mu_0 > 0$ and $k + 1 \le 100$. -/
theorem continuousRelOverallConc_oatFiniteDiffMinus_mu_nonneg {ν₀ μ₀ ξ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hξ₀ : 0 ≤ ξ₀) (hν₀ : ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff ν₀ ε_c ε_g l)
    {k : ℕ} (hk : k + 1 ≤ 100) :
    0 ≤ oatFiniteDiffMinus
      (fun μ ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν₀ μ ξ₀) μ₀ k :=
  oatFiniteDiffMinus_nonneg_of_monotoneOn hμ₀
    (continuousRelOverallConc_monotoneOn_mu hw hI hεc hεg hw_nn hI_mem hg_nn hξ₀ hν₀)
    (sub_nonneg.mpr (oatStep_le_self hμ₀.le hk))
    (sub_nonneg.mpr (oatStep_le_self hμ₀.le (Nat.le_of_succ_le hk)))
/-- In $I \in [0, 1]$ with $0 \le \xi, \mu, w, \varepsilon_c, \varepsilon_g$,
`continuousRelOverallConc` is monotone in $\nu$ on the region where `adimAbsorpDiff ≥ 0`. -/
theorem continuousRelOverallConc_monotoneOn_nu (hc_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l)
    {ν₀ μ₀ ξ₀ μ ξ : ℝ} (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ) :
    MonotoneOn (fun ν ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ)
      {ν : ℝ | ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff ν ε_c ε_g l} :=
  fun ν₁ hν₁ _ _ hν ↦ continuousRelOverallConc_le_of_sol_le hw hI hεc hεg fun _ hz _ ht ↦
    (isVIE_adim hw hI hεc hεg ν₁ μ ξ).mono_absorpDiff hξ hμ hw hI
      (continuousOn_adimAbsorpDiff ν₁ hεc hεg) (continuousOn_adimAbsorpDiff _ hεc hεg) hεg
      hI_mem hw_nn hν₁ (fun _ hl ↦ adimAbsorpDiff_mono_nu hν hc_nn hl) hg_nn
      (isVIE_adim hw hI hεc hεg _ μ ξ) hz ht
/-- Forward OAT finite difference in $\nu$ is nonnegative for $\nu_0 > 0$. -/
theorem continuousRelOverallConc_oatFiniteDiffPlus_nu_nonneg (hc_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l)
    {ν₀ μ₀ ξ₀ : ℝ} (hν₀_pos : 0 < ν₀) (hμ₀ : 0 ≤ μ₀) (hξ₀ : 0 ≤ ξ₀)
    (hν₀ : ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff ν₀ ε_c ε_g l) (k : ℕ) :
    0 ≤ oatFiniteDiffPlus (fun ν ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ₀ ξ₀) ν₀ k :=
  oatFiniteDiffPlus_nonneg_of_monotoneOn hν₀_pos
    (continuousRelOverallConc_monotoneOn_nu hw hI hεc hεg hw_nn hI_mem hg_nn hc_nn hξ₀ hμ₀)
    (fun l hl ↦ (hν₀ l hl).trans (adimAbsorpDiff_mono_nu (ν₁ := ν₀)
      (le_add_of_nonneg_right (oatStep_nonneg hν₀_pos.le k)) hc_nn hl))
    (fun l hl ↦ (hν₀ l hl).trans (adimAbsorpDiff_mono_nu (ν₁ := ν₀)
      (le_add_of_nonneg_right (oatStep_nonneg hν₀_pos.le (k + 1))) hc_nn hl))
/-- Backward OAT finite difference in $\nu$ is nonnegative for $\nu_0 > 0$. -/
theorem continuousRelOverallConc_oatFiniteDiffMinus_nu_nonneg (hc_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l)
    {ν₀ μ₀ ξ₀ : ℝ} (hν₀_pos : 0 < ν₀) (hμ₀ : 0 ≤ μ₀) (hξ₀ : 0 ≤ ξ₀) (k : ℕ)
    (hν_step : ∀ l ∈ Icc 0 1, 0 ≤ adimAbsorpDiff (ν₀ - oatStep ν₀ (k + 1)) ε_c ε_g l) :
    0 ≤ oatFiniteDiffMinus
      (fun ν ↦ continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ₀ ξ₀) ν₀ k :=
  oatFiniteDiffMinus_nonneg_of_monotoneOn hν₀_pos
    (continuousRelOverallConc_monotoneOn_nu hw hI hεc hεg hw_nn hI_mem hg_nn hc_nn hξ₀ hμ₀)
    hν_step (fun l hl ↦ (hν_step l hl).trans (adimAbsorpDiff_mono_nu
      (ν₁ := ν₀ - oatStep ν₀ (k + 1)) (by linarith [oatStep_succ_sub ν₀ k]) hc_nn hl))
end NonPhotoinhibiting
end Monotonicity
end SensitivityOAT

/-- Active non-vacuity witness instantiating the OAT finite-difference sign theorems at unit
parameters and unit constant profiles. -/
theorem continuousRelOverallConc_oat_witness :
    let u : ℝ → ℝ := fun _ ↦ 1
    0 ≤ oatFiniteDiffPlus (fun ν ↦ continuousRelOverallConc u u u u 1 1 1 ν 1 1) 1 0 ∧
      0 ≤ oatFiniteDiffPlus (fun μ ↦ continuousRelOverallConc u u u u 1 1 1 1 μ 1) 1 0 ∧
      oatFiniteDiffPlus (fun ξ ↦ continuousRelOverallConc u u u u 1 1 1 1 1 ξ) 1 0 ≤ 0 :=
  have hν : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ adimAbsorpDiff 1 (fun _ ↦ 1) (fun _ ↦ 1) l := fun _ _ ↦ by
    rw [adimAbsorpDiff_def]; norm_num
  ⟨continuousRelOverallConc_oatFiniteDiffPlus_nu_nonneg continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      zero_lt_one zero_le_one zero_le_one hν 0,
    continuousRelOverallConc_oatFiniteDiffPlus_mu_nonneg continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ zero_le_one) zero_lt_one zero_le_one hν 0,
    continuousRelOverallConc_oatFiniteDiffPlus_xi_nonpos continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      zero_lt_one 0⟩

/-- For all $\nu \ge 0$ and nonnegative absorptivities $\varepsilon_c, \varepsilon_g \ge 0$, the
physical optical depth $\varepsilon_\nu(\lambda) m + z \varepsilon_g(\lambda) =
\nu \varepsilon_c(\lambda) m + (z - m) \varepsilon_g(\lambda)$ is nonnegative whenever
$0 \le m \le z$, even when $\varepsilon_\nu(\lambda) < 0$ (such as BCT $\nu = 1/4$). -/
theorem adimAbsorpDiff_optical_depth_nonneg {ν : ℝ} {ε_c ε_g : ℝ → ℝ} {l z m : ℝ}
    (hν : 0 ≤ ν) (hc : 0 ≤ ε_c l) (hg : 0 ≤ ε_g l) (hm : 0 ≤ m) (hmz : m ≤ z) :
    0 ≤ adimAbsorpDiff ν ε_c ε_g l * m + z * ε_g l := by
  rw [adimAbsorpDiff_def]
  nlinarith [mul_nonneg (mul_nonneg hν hc) hm, mul_nonneg (sub_nonneg.mpr hmz) hg]

/-- Zero-attenuation comparison valid for **all** $\nu \ge 0$ (including the BCT ratio $\nu = 1/4$
where `adimAbsorpDiff < 0`): whenever $I \in [0, 1]$ and $0 \le \xi, \mu, w, \varepsilon_c,
\varepsilon_g$, optical attenuation $\mu \ge 0$ preserves at least as much $CdS$ as $\mu = 0$. -/
theorem IsVIESolution.zero_mu_le_of_adimAbsorpDiff {ξ μ ν : ℝ} {w I ε_c ε_g : ℝ → ℝ}
    {c₀ c : ℝ → ℝ → ℝ} (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hI : ContinuousOn I (Icc 0 1)) (hεc : ContinuousOn ε_c (Icc 0 1))
    (hεg : ContinuousOn ε_g (Icc 0 1)) (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z) (hc_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l)
    (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    (hc₀ : IsVIESolution ξ 0 w I (adimAbsorpDiff ν ε_c ε_g) ε_g c₀)
    (hc : IsVIESolution ξ μ w I (adimAbsorpDiff ν ε_c ε_g) ε_g c)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : c₀ z t ≤ c z t := by
  have hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l := fun l hl ↦ (hI_mem l hl).1
  let R : ℝ → ℝ := fun τ ↦
    wavelengthRate μ I (adimAbsorpDiff ν ε_c ε_g) ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  let R₀ : ℝ → ℝ := fun τ ↦
    wavelengthRate 0 I (adimAbsorpDiff ν ε_c ε_g) ε_g z (∫ ζ in (0 : ℝ)..z, c₀ ζ τ)
  have hint : IntervalIntegrable R volume 0 t :=
    ((continuousOn_vieRate_slice hc hI (continuousOn_adimAbsorpDiff ν hεc hεg) hεg hz).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint₀ : IntervalIntegrable R₀ volume 0 t :=
    ((continuousOn_vieRate_slice hc₀ hI (continuousOn_adimAbsorpDiff ν hεc hεg) hεg hz).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hR_le : ∀ τ ∈ Icc 0 t, R τ ≤ R₀ τ := by
    intro τ hτ
    have hτ1 : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hc_sub : ContinuousOn (fun ζ ↦ c ζ τ) (Icc 0 z) :=
      hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun ζ hζ ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ1⟩
    have hm_nn : 0 ≤ ∫ ζ in (0 : ℝ)..z, c ζ τ :=
      intervalIntegral.integral_nonneg hz.1 fun ζ hζ ↦
        (hc.pos ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1).le
    have hm_le : ∫ ζ in (0 : ℝ)..z, c ζ τ ≤ z := by
      calc ∫ ζ in (0 : ℝ)..z, c ζ τ
          ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hz.1 (hc_sub.intervalIntegrable_of_Icc hz.1)
              intervalIntegrable_const fun ζ hζ ↦ hc.le_one ⟨hζ.1, hζ.2.trans hz.2⟩ hτ1
                (mul_nonneg hξ (hw_nn _ ⟨hζ.1, hζ.2.trans hz.2⟩)) hI_nn
        _ = z := by simp
    have hcont_l : ContinuousOn (fun l ↦ eilersPeeters (adimIntensity μ I
        (adimAbsorpDiff ν ε_c ε_g) ε_g l z (∫ ζ in (0 : ℝ)..z, c ζ τ))) (Icc 0 1) := by
      simp_rw [adimIntensity_def]
      exact continuous_eilersPeeters.comp_continuousOn
        (hI.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (((continuousOn_adimAbsorpDiff ν hεc hεg).mul
            continuousOn_const).add (continuousOn_const.mul hεg)))))
    dsimp only [R, R₀]; rw [wavelengthRate_zero_mu, wavelengthRate_def]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_l.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_eilersPeeters.comp_continuousOn hI).intervalIntegrable_of_Icc zero_le_one)
      fun l hl ↦ monotoneOn_eilersPeeters_Icc ?_ (hI_mem l hl) ?_
    · refine ⟨adimIntensity_nonneg (hI_nn l hl), ?_⟩
      rw [adimIntensity_def]
      calc I l * Real.exp (-μ * (adimAbsorpDiff ν ε_c ε_g l * (∫ ζ in (0 : ℝ)..z, c ζ τ) +
            z * ε_g l))
          ≤ I l * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
            have hopt := adimAbsorpDiff_optical_depth_nonneg hν (hc_nn l hl) (hg_nn l hl)
              hm_nn hm_le
            nlinarith)) (hI_nn l hl)
        _ = I l := mul_one _
        _ ≤ 1 := (hI_mem l hl).2
    · rw [adimIntensity_def]
      calc I l * Real.exp (-μ * (adimAbsorpDiff ν ε_c ε_g l * (∫ ζ in (0 : ℝ)..z, c ζ τ) +
            z * ε_g l))
          ≤ I l * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
            have hopt := adimAbsorpDiff_optical_depth_nonneg hν (hc_nn l hl) (hg_nn l hl)
              hm_nn hm_le
            nlinarith)) (hI_nn l hl)
        _ = I l := mul_one _
  have hint_le : ∫ τ in (0 : ℝ)..t, R τ ≤ ∫ τ in (0 : ℝ)..t, R₀ τ :=
    intervalIntegral.integral_mono_on ht.1 hint hint₀ hR_le
  rw [hc₀.eq_exp hz ht, hc.eq_exp hz ht, Real.exp_le_exp]
  change -ξ * w z * ∫ τ in (0 : ℝ)..t, R₀ τ ≤ -ξ * w z * ∫ τ in (0 : ℝ)..t, R τ
  have hξw : 0 ≤ ξ * w z := mul_nonneg hξ (hw_nn z hz)
  nlinarith

/-- For all $\nu \ge 0$ (including BCT $\nu = 1/4$) and $I \in [0, 1]$ with $0 \le \xi, \mu, w,
\varepsilon_c, \varepsilon_g$, `continuousRelOverallConc` at $\mu = 0$ bounds the attenuated
relative overall concentration from below. -/
theorem continuousRelOverallConc_zero_mu_le {w I ε_c ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hεc : ContinuousOn ε_c (Icc 0 1)) (hεg : ContinuousOn ε_g (Icc 0 1))
    (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z) (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hc_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_c l) (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    {ν₀ μ₀ ξ₀ ν μ ξ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ) :
    continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν 0 ξ ≤
      continuousRelOverallConc w I ε_c ε_g ν₀ μ₀ ξ₀ ν μ ξ :=
  continuousRelOverallConc_le_of_sol_le hw hI hεc hεg fun _ hz _ ht ↦
    (isVIE_adim hw hI hεc hεg ν 0 ξ).zero_mu_le_of_adimAbsorpDiff hξ hμ hν hI hεc hεg
      hI_mem hw_nn hc_nn hg_nn (isVIE_adim hw hI hεc hεg ν μ ξ) hz ht

/-- Active BCT ($\nu_0 = 1/4$, $\mu_0 = 153$, $\xi_0 = 3700$) non-vacuity witness in the
non-quasimonotone regime `adimAbsorpDiff < 0`, instantiating unconditional $\xi$-OAT antitonicity
and the zero-attenuation $\mu = 0 \le \mu$ bound. -/
theorem continuousRelOverallConc_oat_bct_xi_witness :
    let w : ℝ → ℝ := bctWaterProfile 5.77e-7 1.22e-6
    let I : ℝ → ℝ := fun _ ↦ 1
    let ε_c : ℝ → ℝ := fun _ ↦ 1
    let ε_g : ℝ → ℝ := bctAbsorpG (1 / 4) ε_c
    (∀ l ∈ Icc (0 : ℝ) 1, adimAbsorpDiff (1 / 4) ε_c ε_g l < 0) ∧
      oatFiniteDiffPlus
        (fun ξ ↦ continuousRelOverallConc w I ε_c ε_g (1 / 4) 153 3700 (1 / 4) 153 ξ) 3700 0 ≤ 0 ∧
      oatFiniteDiffMinus
        (fun ξ ↦ continuousRelOverallConc w I ε_c ε_g (1 / 4) 153 3700 (1 / 4) 153 ξ) 3700 0 ≤ 0 ∧
      continuousRelOverallConc w I ε_c ε_g (1 / 4) 153 3700 (1 / 4) 0 3700 ≤
        continuousRelOverallConc w I ε_c ε_g (1 / 4) 153 3700 (1 / 4) 153 3700 := by
  intro w I ε_c ε_g
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    (contDiff_bctWaterProfile (n := ⊤)).continuous.continuousOn
  have hw_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ w z := fun z hz ↦
    bctWaterProfile_nonneg (by norm_num) (by norm_num) hz.2
  have hεg_cont : ContinuousOn ε_g (Icc 0 1) :=
    (continuousOn_const (c := (4 : ℝ))).congr fun l _ ↦ by
      dsimp only [ε_g, ε_c]; rw [bctAbsorpG_bctNu]; ring
  refine ⟨fun l _ ↦ by dsimp only [ε_g, ε_c]; rw [adimAbsorpDiff_bctNu_bctAbsorpG]; norm_num,
    continuousRelOverallConc_oatFiniteDiffPlus_xi_nonpos hw_cont continuousOn_const
      continuousOn_const hεg_cont hw_nn (fun _ _ ↦ zero_le_one) (ν₀ := 1 / 4) (μ₀ := 153)
      (by norm_num) 0,
    continuousRelOverallConc_oatFiniteDiffMinus_xi_nonpos hw_cont continuousOn_const
      continuousOn_const hεg_cont hw_nn (fun _ _ ↦ zero_le_one) (ν₀ := 1 / 4) (μ₀ := 153)
      (k := 0) (by norm_num) (by norm_num),
    continuousRelOverallConc_zero_mu_le hw_cont continuousOn_const continuousOn_const
      hεg_cont hw_nn (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ zero_le_one)
      (fun l _ ↦ by dsimp only [ε_g, ε_c]; rw [bctAbsorpG_bctNu]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

end
end Papers.arxiv_2411_06997
