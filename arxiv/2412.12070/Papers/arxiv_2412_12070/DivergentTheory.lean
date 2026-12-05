module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.ExpectationTransference
public import Papers.arxiv_2412_12070.VarianceTransference
public import Papers.arxiv_2412_12070.VarianceTransferenceConclusion
public import Papers.arxiv_2412_12070.OverlapLemmas
public import Papers.arxiv_2412_12070.LebesgueSecondMoment
public import Papers.arxiv_2412_12070.PowerLawFullMeasure
public import Papers.arxiv_2412_12070.ConvergentTheory

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergent Khinchin Theory and Shared Divergence Bridge (§5.2)

This module formalizes the shared ETP/VTP divergence bridge for admissible systems and the
inhomogeneous divergent Khinchin half of Theorem 1.13 (`\label{thm: divergence}`, Section 5.2) of
Chow–Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The inhomogeneous divergent Gallagher half, combined Theorem 1.8, and joint
non-vacuity witnesses live in
`Papers/arxiv_2412_12070/MainTheorem.lean`.

## Main declarations

- `Papers.arxiv_2412_12070.satisfiesETP_admissibleFunc_of_mainAssumption`,
  `Papers.arxiv_2412_12070.admissibleSet_limsup_measure_eq_one`.
- `Papers.arxiv_2412_12070.isInhomDivergentKhinchin_of_mainAssumption`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 689–696 (Theorem 1.13
`\label{thm: divergence}`) and lines 1756–1790 (§5.2 proof of Theorem 1.13, Khinchin half).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Elementary analytic, measure-theoretic, and dyadic helpers -/

/-- The main $\ell^1$ Fourier dimension assumption forces $k \ge 2$. -/
theorem two_le_of_mainAssumption {k : ℕ} (hk : 1 ≤ k) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) : 2 ≤ k := by
  have hμ_pos : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  have hdim_le : fourierL1Dim μ ≤ (1 : ℝ) := by
    rw [fourierL1Dim_def]; simpa using fourierLtDim_le_dim zero_le_one μ hμ_pos
  norm_num at hmain; linarith

/-- The main assumption $\dim_{\ell^1}(\mu) > k - (k - 1)/(k + 1)$ implies the weak assumption
$\dim_{\ell^1}(\mu) > k - k/(k + 1)$. -/
theorem weakAssumption_of_mainAssumption {k : ℕ} (μ : Measure (Fin k → ℝ))
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim μ := by
  have hlt : ((k : ℝ) - 1) / ((k : ℝ) + 1) < (k : ℝ) / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

/-- The main assumption implies $\dim_{\ell^1}(\mu) > k - 1$. -/
theorem dim_gt_sub_one_of_mainAssumption {k : ℕ} (μ : Measure (Fin k → ℝ))
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    (k : ℝ) - 1 < fourierL1Dim μ := by
  have hlt : ((k : ℝ) - 1) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Strict positivity of the ETP exponent gap $(1 + 1/k)\dim_{\ell^1}(\mu) - k$ under the main
assumption. -/
theorem main_etp_gap_pos {k : ℕ} (hk : 1 ≤ k) (μ : Measure (Fin k → ℝ))
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    0 < (1 + 1 / (k : ℝ)) * fourierL1Dim μ - (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hweak := weakAssumption_of_mainAssumption μ hmain
  have h1 : (k : ℝ) ^ 2 < fourierL1Dim μ * ((k : ℝ) + 1) := by
    have h2 : ((k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = (k : ℝ) ^ 2 := by
      field_simp; ring
    nlinarith [mul_lt_mul_of_pos_right hweak (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have hrew : (1 + 1 / (k : ℝ)) * fourierL1Dim μ - (k : ℝ) =
      (fourierL1Dim μ * ((k : ℝ) + 1) - (k : ℝ) ^ 2) / (k : ℝ) := by field_simp [hk_pos.ne']
  rw [hrew]; exact div_pos (by linarith) hk_pos

private lemma one_lt_log_three' : (1 : ℝ) < Real.log 3 := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

/-- Explicit uniform upper bound on $(r + 1)^d 2^{-c r}$ for $c > 0$. -/
theorem poly_mul_two_rpow_neg_le (d : ℕ) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    (r + 1 : ℝ) ^ d * (2 : ℝ) ^ (-c * (r : ℝ)) ≤
      (2 : ℝ) ^ c * (((d + 1 : ℝ) / (c * Real.log 2)) ^ (d + 1)) := by
  have hcL : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos one_lt_two)
  have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  let x : ℝ := c * Real.log 2 * (r + 1 : ℝ)
  have hexp_ge : (x / (d + 1 : ℝ)) ^ (d + 1) ≤ Real.exp x := by
    have h2 := pow_le_pow_left₀ (div_nonneg (by dsimp [x]; positivity) hd1.le)
      (show x / (d + 1 : ℝ) ≤ Real.exp (x / (d + 1 : ℝ)) by
        linarith [Real.add_one_le_exp (x / (d + 1 : ℝ))]) (d + 1)
    rw [← Real.exp_nat_mul] at h2; push_cast at h2; rwa [mul_div_cancel₀ _ hd1.ne'] at h2
  have h2_eq : (2 : ℝ) ^ (-c * (r : ℝ)) = (2 : ℝ) ^ c * (Real.exp x)⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_neg, ← Real.exp_add]
    congr 1; dsimp only [x]; ring
  have hinv_le : (Real.exp x)⁻¹ ≤ ((d + 1 : ℝ) / (c * Real.log 2)) ^ (d + 1) *
      ((r + 1 : ℝ) ^ (d + 1))⁻¹ := by
    refine (inv_anti₀ (pow_pos (div_pos (by dsimp [x]; positivity) hd1) _) hexp_ge).trans_eq ?_
    dsimp only [x]; rw [← inv_pow, ← inv_pow, ← mul_pow]; congr 1
    field_simp [hcL.ne', hd1.ne', (by positivity : (r + 1 : ℝ) ≠ 0)]
  rw [h2_eq]
  calc (r + 1 : ℝ) ^ d * ((2 : ℝ) ^ c * (Real.exp x)⁻¹)
      ≤ (r + 1 : ℝ) ^ d * ((2 : ℝ) ^ c *
          (((d + 1 : ℝ) / (c * Real.log 2)) ^ (d + 1) * ((r + 1 : ℝ) ^ (d + 1))⁻¹)) := by gcongr
    _ = (2 : ℝ) ^ c * (((d + 1 : ℝ) / (c * Real.log 2)) ^ (d + 1)) * (r + 1 : ℝ)⁻¹ := by
        rw [pow_succ]; field_simp [(by positivity : (r + 1 : ℝ) ≠ 0)]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))

private lemma summable_two_rpow_neg {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ (-c * (m : ℝ)) := by
  refine (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc))).congr fun m ↦ ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) m, ← Real.rpow_mul two_pos.le]

private lemma summable_poly_mul_two_rpow_neg (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-c * (m : ℝ)) := by
  let C : ℝ := (2 : ℝ) ^ d *
    ((2 : ℝ) ^ (c / 2) * (((d + 1 : ℝ) / ((c / 2) * Real.log 2)) ^ (d + 1)))
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_two_rpow_neg (half_pos hc)).mul_left C)
  have hpow : ((m + 2 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * (m + 1 : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
  have hsplit : (2 : ℝ) ^ (-c * (m : ℝ)) =
      (2 : ℝ) ^ (-(c / 2) * (m : ℝ)) * (2 : ℝ) ^ (-(c / 2) * (m : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hpoly := poly_mul_two_rpow_neg_le d (half_pos hc) m
  calc ((m + 2 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-c * (m : ℝ))
      ≤ ((2 : ℝ) ^ d * (m + 1 : ℝ) ^ d) *
          ((2 : ℝ) ^ (-(c / 2) * (m : ℝ)) * (2 : ℝ) ^ (-(c / 2) * (m : ℝ))) := by
        rw [hsplit]; gcongr
    _ = (2 : ℝ) ^ d * ((m + 1 : ℝ) ^ d * (2 : ℝ) ^ (-(c / 2) * (m : ℝ))) *
          (2 : ℝ) ^ (-(c / 2) * (m : ℝ)) := by ring
    _ ≤ C * (2 : ℝ) ^ (-(c / 2) * (m : ℝ)) := by dsimp only [C]; gcongr

private lemma exists_annulus_margin {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 1 < C) :
    ∃ (η : ℝ) (_ : 0 < η) (_ : η < 1 / 4), ((1 - 4 * η) ^ k) ^ (-2 : ℤ) < C := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hCpos : 0 < C := zero_lt_one.trans hC
  let r : ℝ := C ^ (-(1 : ℝ) / (2 * (k : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hCpos _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hC (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let η : ℝ := min (1 / 8) ((1 - r) / 8)
  refine ⟨η, lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have hgt_r : r < 1 - 4 * η := by linarith [min_le_right (1 / 8 : ℝ) ((1 - r) / 8)]
  have hpow_gt : C⁻¹ < ((1 - 4 * η) ^ k) ^ 2 := by
    have hr_pow : r ^ (2 * k) = C⁻¹ := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le, Nat.cast_mul, Nat.cast_ofNat,
        show -(1 : ℝ) / (2 * (k : ℝ)) * (2 * (k : ℝ)) = -1 by field_simp [hkR.ne'],
        Real.rpow_neg_one]
    have hlt := pow_lt_pow_left₀ hgt_r hr_pos.le (by omega : 2 * k ≠ 0)
    rwa [hr_pow, pow_mul'] at hlt
  rw [zpow_neg, zpow_ofNat]
  calc (((1 - 4 * η) ^ k) ^ 2)⁻¹ < (C⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hCpos) hpow_gt
    _ = C := inv_inv C

private lemma measure_eq_one_of_forall_gt_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {W : Set α}
    (h : ∀ C : ℝ, 1 < C → ENNReal.ofReal (1 / C) ≤ μ W) : μ W = 1 := by
  refine le_antisymm prob_le_one ?_
  have htoReal : (1 : ℝ) ≤ (μ W).toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle : 1 / (1 + δ) ≤ (μ W).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ W)).mp (h (1 + δ) (by linarith))
    have h1 : 1 - δ ≤ 1 / (1 + δ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]; nlinarith
    linarith
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (μ W).toReal := ENNReal.ofReal_le_ofReal htoReal
    _ = μ W := ENNReal.ofReal_toReal (measure_ne_top μ W)

private lemma measure_le_inter_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {U S : Set α} (hU_meas : MeasurableSet U)
    (hU : μ U = 1) : μ S ≤ μ (U ∩ S) := by
  have hcompl : μ Uᶜ = 0 := (prob_compl_eq_zero_iff hU_meas).mpr hU
  calc μ S ≤ μ ((U ∩ S) ∪ Uᶜ) := measure_mono fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxU, hx⟩
        · exact Or.inr hxU
    _ ≤ μ (U ∩ S) + μ Uᶜ := measure_union_le _ _
    _ = μ (U ∩ S) := by rw [hcompl, add_zero]

private lemma lebesgueCubeIntegral_nonneg {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ lebesgueCubeIntegral f := by
  rw [lebesgueCubeIntegral_def]; exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf x

private lemma memLp_admissibleFunc {k : ℕ} {ι : Type*} {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ)
    (hd_pos : ∀ r ≥ 1, ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j)
    (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] (n : ℕ) :
    MemLp (admissibleFunc w y I d n) 2 ν := by
  by_cases hn : n = 0
  · subst hn
    have h0 : admissibleFunc w y I d 0 = 0 := funext fun x ↦ by simp [admissibleFunc_def]
    rw [h0]; exact MemLp.zero
  · have hfun : admissibleFunc w y I d n =
        fun x ↦ ∑ i ∈ I (Nat.log 2 n + 1), periodizedRectBump w y n (d (Nat.log 2 n + 1) i) x :=
      funext fun x ↦ by simp [admissibleFunc_def, hn]
    rw [hfun]
    exact memLp_finsetSum (I (Nat.log 2 n + 1)) fun i hi ↦
      memLp_periodizedRectBump hw_cont hw_supp (by omega) (hd_pos _ (by omega) i hi) y ν

private lemma measurable_admissibleFunc {k : ℕ} {ι : Type*} {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ)
    (hd_pos : ∀ r ≥ 1, ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j) (n : ℕ) :
    Measurable (admissibleFunc w y I d n) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : admissibleFunc w y I d 0 = 0 := funext fun x ↦ by simp [admissibleFunc_def]
    rw [h0]; exact measurable_const
  · have hfun : admissibleFunc w y I d n =
        fun x ↦ ∑ i ∈ I (Nat.log 2 n + 1), periodizedRectBump w y n (d (Nat.log 2 n + 1) i) x :=
      funext fun x ↦ by simp [admissibleFunc_def, hn]
    rw [hfun]
    exact Finset.measurable_sum _ fun i hi ↦
      (continuous_periodizedRectBump hw_cont hw_supp (by omega) (hd_pos _ (by omega) i hi)
        y).measurable

private lemma lebesgue_qia_of_cube_indicator_bound {k : ℕ}
    {A : ℕ → Set (Fin k → ℝ)} (hA_meas : ∀ n, MeasurableSet (A n))
    {f : ℕ → (Fin k → ℝ) → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf_nn : ∀ n x, 0 ≤ f n x)
    (hf_le_cube : ∀ n, ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1, f n x ≤ (A n).indicator 1 x)
    {α C_err : ℝ} (hα0 : 0 < α)
    (hf_int_ge : ∀ n, 1 ≤ n →
      α * lebesgueCubeIntegral (fun x ↦ (A n).indicator 1 x) ≤ lebesgueCubeIntegral (f n))
    (hA_qia : ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N ≤
        momentEN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N ^ 2 +
          C_err * momentEN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N)
    {C : ℝ} (hC_gt : α ^ (-2 : ℤ) < C) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) f N ≤ C * momentEN (unitCubeLebesgue k) f N ^ 2 + B₀ := by
  let g : ℕ → (Fin k → ℝ) → ℝ := fun n ↦ (Set.Icc (0 : Fin k → ℝ) 1).indicator (f n)
  have hg_int : ∀ n, lebesgueCubeIntegral (g n) = lebesgueCubeIntegral (f n) := fun n ↦ by
    rw [lebesgueCubeIntegral_def, lebesgueCubeIntegral_def]
    exact setIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ Set.indicator_of_mem hx _
  have hg_EN : ∀ N, momentEN (unitCubeLebesgue k) g N = momentEN (unitCubeLebesgue k) f N :=
    fun N ↦ by
      rw [momentEN_def, momentEN_def]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [cubeIntegral_unitCubeLebesgue, cubeIntegral_unitCubeLebesgue, hg_int n]
  have hg_MN : ∀ N, secondMomentMN (unitCubeLebesgue k) g N =
      secondMomentMN (unitCubeLebesgue k) f N := fun N ↦ by
    rw [secondMomentMN_def, secondMomentMN_def, cubeIntegral_unitCubeLebesgue,
      cubeIntegral_unitCubeLebesgue, lebesgueCubeIntegral_def, lebesgueCubeIntegral_def]
    refine setIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ Set.indicator_of_mem hx _
  obtain ⟨B₀, hB₀, hbound⟩ := lebesgue_qia_of_indicator_bound (f := g) hA_meas
    (fun n ↦ (hf_meas n).indicator isClosed_Icc.measurableSet)
    (fun n x ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn n _) x)
    (fun n x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : Fin k → ℝ) 1
      · change (Set.Icc (0 : Fin k → ℝ) 1).indicator (f n) x ≤ _
        rw [Set.indicator_of_mem hx]; exact hf_le_cube n x hx
      · change (Set.Icc (0 : Fin k → ℝ) 1).indicator (f n) x ≤ _
        rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    hα0 (fun n hn ↦ (hf_int_ge n hn).trans_eq (hg_int n).symm) hA_qia hC_gt
  exact ⟨B₀, hB₀, fun N ↦ by rw [← hg_MN N, ← hg_EN N]; exact hbound N⟩

private lemma summable_shift_iff_dyadic_blocks {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    (Summable fun n : ℕ ↦ g (n + 1)) ↔
      Summable fun m : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n := by
  have hdisj : ∀ K : ℕ, Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := fun K a _ b _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2; rw [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ a ≤ 2 ^ b := by
        rw [show 2 * 2 ^ a = 2 ^ (a + 1) by ring]; exact Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : 2 * 2 ^ b ≤ 2 ^ a := by
        rw [show 2 * 2 ^ b = 2 ^ (b + 1) by ring]; exact Nat.pow_le_pow_right (by omega) hgt
      omega
  have hbiUnion : ∀ K : ℕ, Finset.Icc 1 (2 ^ K - 1) =
      (Finset.range K).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m) := fun K ↦ by
    ext n; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hn1, hnK⟩
      let m := Nat.log 2 n
      have hlo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hhi : n < 2 * 2 ^ m := by
        simpa [m, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two n
      have hmK : m < K := by
        by_contra hge; push Not at hge
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hge; omega
      exact ⟨m, hmK, hlo, hhi⟩
    · rintro ⟨m, hmK, hlo, hhi⟩
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 * 2 ^ m ≤ 2 ^ K := by
        rw [show 2 * 2 ^ m = 2 ^ (m + 1) by ring]; exact Nat.pow_le_pow_right (by omega) hmK
      omega
  have hshift : ∀ N : ℕ, ∑ n ∈ Finset.range N, g (n + 1) = ∑ n ∈ Finset.Icc 1 N, g n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]
  constructor
  · intro hsum
    refine summable_of_sum_range_le (c := ∑' n : ℕ, g (n + 1))
      (fun m ↦ Finset.sum_nonneg fun _ _ ↦ hg _) fun K ↦ ?_
    calc ∑ m ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n
        = ∑ n ∈ Finset.Icc 1 (2 ^ K - 1), g n := by
          rw [hbiUnion K, Finset.sum_biUnion (hdisj K)]
      _ = ∑ n ∈ Finset.range (2 ^ K - 1), g (n + 1) := (hshift _).symm
      _ ≤ ∑' n : ℕ, g (n + 1) := hsum.sum_le_tsum _ fun _ _ ↦ hg _
  · intro hdyad
    refine summable_of_sum_range_le
      (c := ∑' m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n)
      (fun n ↦ hg (n + 1)) fun N ↦ ?_
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (2 ^ (N + 1) - 1) :=
      Finset.Icc_subset_Icc_right (by
        have := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self (n := N + 1)); omega)
    calc ∑ n ∈ Finset.range N, g (n + 1) = ∑ n ∈ Finset.Icc 1 N, g n := hshift N
      _ ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (N + 1) - 1), g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
      _ = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n := by
          rw [hbiUnion (N + 1), Finset.sum_biUnion (hdisj (N + 1))]
      _ ≤ ∑' m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n :=
          hdyad.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _

private lemma not_summable_dyadic_khinchin {k : ℕ} {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ) (hdiv : ¬Summable fun n : ℕ ↦ ψ (n + 1) ^ k) :
    ¬Summable fun r : ℕ ↦ (2 : ℝ) ^ r * ψ (2 ^ r) ^ k := by
  intro hsum; apply hdiv
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ψ n ^ k
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs with hn
    · exact le_rfl
    · exact pow_nonneg (hψ.nonneg (by omega)) k
  have hg_mono : ∀ ⦃m n⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n hm hmn ↦ by
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact pow_le_pow_left₀ (hψ.nonneg (by omega))
      (hψ.antitoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hmn) k
  have hg_sum : Summable g :=
    (summable_condensed_iff_of_nonneg hg_nn hg_mono).mp (hsum.congr fun m ↦ by simp [g])
  exact ((summable_nat_add_iff 1).mpr hg_sum).congr fun n ↦ by simp [g]

/-- Dyadic condensation of the Gallagher divergence condition
$\sum_n \psi(n)(\log n)^{k-1} = \infty$. -/
theorem not_summable_dyadic_gallagher {k : ℕ} (hk : 2 ≤ k) {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ)
    (hdiv : ¬Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) :
    ¬Summable fun r : ℕ ↦ (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * ψ (2 ^ r) := by
  intro hsum; apply hdiv
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ψ n * Real.log (n : ℝ) ^ (k - 1)
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (hψ.nonneg (by omega))
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _)
  let C : ℝ := (2 * Real.log 2) ^ (k - 1)
  have hdyad : Summable fun m : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n := by
    refine Summable.of_nonneg_of_le (fun m ↦ Finset.sum_nonneg fun _ _ ↦ hg_nn _) (fun m ↦ ?_)
      (hsum.mul_left C)
    by_cases hm0 : m = 0
    · subst hm0
      have hIco : Finset.Ico (2 ^ 0) (2 * 2 ^ 0) = {1} := by decide
      rw [hIco, Finset.sum_singleton]; simp [g, zero_pow (by omega : k - 1 ≠ 0)]
    · have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          g n ≤ C * ((m : ℝ) ^ (k - 1) * ψ (2 ^ m)) := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans hn.1
        have hlog_le : Real.log (n : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
          have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            have : n ≤ 2 ^ (m + 1) := by rw [pow_succ, mul_comm]; omega
            exact_mod_cast this
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
                Real.log_le_log (by exact_mod_cast hn1) h1
            _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m + 1)
            _ ≤ (2 * (m : ℝ)) * Real.log 2 := by gcongr
            _ = (2 * Real.log 2) * (m : ℝ) := by ring
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        have hpow_le : Real.log (n : ℝ) ^ (k - 1) ≤ C * (m : ℝ) ^ (k - 1) := by
          dsimp only [C]; rw [← mul_pow]; exact pow_le_pow_left₀ hlog_nn hlog_le (k - 1)
        simp only [g, show n ≠ 0 by omega, ↓reduceIte]
        calc ψ n * Real.log (n : ℝ) ^ (k - 1)
            ≤ ψ (2 ^ m) * (C * (m : ℝ) ^ (k - 1)) :=
              mul_le_mul (hψ.antitoneOn Nat.one_le_two_pow hn1 hn.1) hpow_le
                (pow_nonneg hlog_nn _) (hψ.nonneg Nat.one_le_two_pow)
          _ = C * ((m : ℝ) ^ (k - 1) * ψ (2 ^ m)) := by ring
      have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
        rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
      calc ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n
          ≤ ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), (C * ((m : ℝ) ^ (k - 1) * ψ (2 ^ m))) :=
            Finset.sum_le_sum hterm
        _ = C * ((2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ (2 ^ m)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  exact ((summable_shift_iff_dyadic_blocks hg_nn).mpr hdyad).congr fun n ↦ by simp [g]

/-- Every positive integer $n \ge 1$ lies in its dyadic block $[2^{\mathrm{dyadicBlockOf}(n)-1},
2^{\mathrm{dyadicBlockOf}(n)})$. -/
theorem mem_Ico_of_dyadicBlockOf {n : ℕ} (hn : 1 ≤ n) :
    n ∈ Finset.Ico (2 ^ (dyadicBlockOf n - 1)) (2 ^ dyadicBlockOf n) := by
  simp only [dyadicBlockOf_def, Nat.add_sub_cancel, Finset.mem_Ico]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two n⟩

/-- Membership in $\limsup_n A_{n+1}$ implies infinitely many indices $n$ with $x \in A_{n+1}$. -/
theorem infinite_of_mem_limsup {α : Type*} {A : ℕ → Set α} {x : α}
    (hlim : x ∈ Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) :
    {n : ℕ | x ∈ A (n + 1)}.Infinite := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim
  rw [Set.infinite_iff_exists_gt]; intro K
  obtain ⟨n, hnK, hxn⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hlim (K + 1))
  exact ⟨n, hxn, by omega⟩

/-- A product of $1$-dimensional probability measures supported on $[0, 1]$ is supported on
$[0, 1]^k$. -/
theorem pi_compl_Icc_eq_zero_of_marginals {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Measure.pi ν (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff isClosed_Icc.measurableSet]
  have hpi : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hpi, Measure.pi_pi]
  exact Finset.prod_eq_one fun j _ ↦ (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp (hν j)

/-- Each marginal of a product probability measure supported on $[0, 1]^k$ is supported on
$[0, 1]$. -/
theorem marginals_compl_Icc_eq_zero_of_pi {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)]
    (hpi : Measure.pi ν (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) (j : Fin k) :
    ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff isClosed_Icc.measurableSet] at hpi ⊢
  have hcube : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hcube, Measure.pi_pi] at hpi
  refine le_antisymm prob_le_one ?_
  have hprod_le : (∏ i : Fin k, ν i (Set.Icc (0 : ℝ) 1)) ≤ ν j (Set.Icc (0 : ℝ) 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    exact (mul_le_mul_right (Finset.prod_le_one fun _ _ ↦ prob_le_one) _).trans_eq (mul_one _)
  exact hpi.symm.le.trans hprod_le

/-! ### Shared ETP criterion and admissible-system divergence bridge -/

/-- Under the main $\ell^1$ Fourier dimension assumption, any smooth admissible function system
with polynomial dyadic box count and controlled aspect ratio satisfies the ETP. -/
theorem satisfiesETP_admissibleFunc_of_mainAssumption {k : ℕ} (hk : 2 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ)
    {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ) (I : ℕ → Finset ι)
    (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ) {τ c₁ C₂ : ℝ} (hτ : 0 ≤ τ)
    (hτ_ETP : (2 * (k : ℝ) + 1) * τ ≤
      ((1 + 1 / (k : ℝ)) * fourierL1Dim μ - (k : ℝ)) / 4)
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hI_empty : ∀ r, r ∉ M → I r = ∅)
    (hI_card : ∀ r ∈ M, ((I r).card : ℝ) ≤ (r + 1 : ℝ) ^ (k - 1))
    (hfd_pos : ∀ r ≥ 1, 0 < fd r)
    (hfd_ub : ∀ r ≥ 1, fd r ≤ (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)))
    (hd_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      c₁ * ((2 : ℝ) ^ (r - 1)) ^ (-τ) * fd r ≤ d r i j ∧
        d r i j ≤ C₂ * ((2 : ℝ) ^ (r - 1)) ^ τ * fd r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    SatisfiesETP μ (admissibleFunc (annulusBump η hη0 hη1) y I d) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let κ : ℝ := fourierL1Dim μ
  have hκ_pos : 0 < κ := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [dim_gt_sub_one_of_mainAssumption μ hmain]
  let Δ : ℝ := (1 + 1 / (k : ℝ)) * κ - (k : ℝ)
  have hΔ_pos : 0 < Δ := main_etp_gap_pos (by omega) μ hmain
  let ε : ℝ := min (min (1 / 2) (κ / 2)) (Δ / (4 * (2 + 1 / (k : ℝ))))
  have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (half_pos hκ_pos)) (by positivity)
  have hε_le1 : ε ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)
  have hε_le_κ : ε ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκε_pos : 0 < κ - ε := by linarith
  have hexp_le : (k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε - (1 + 1 / (k : ℝ)) * (κ - ε) ≤
      -(Δ / 2) := by
    have hε_le : ε ≤ Δ / (4 * (2 + 1 / (k : ℝ))) := min_le_right _ _
    have hε_Δ : (2 + 1 / (k : ℝ)) * ε ≤ Δ / 4 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 + 1 / (k : ℝ)))).mp hε_le
      linarith
    have hτ_le : (2 * (k : ℝ) + ε) * τ ≤ (2 * (k : ℝ) + 1) * τ := by gcongr
    dsimp only [Δ] at hτ_ETP hε_Δ ⊢; linarith
  obtain ⟨Cetp, hCetp, hETP_bound⟩ := dyadic_general_ETP_subset
    (contDiff_annulusBump η hη0 hη1) (hasCompactSupport_annulusBump η hη0 hη1) μ hμ_supp
    hτ hc₁ hC₂ hε_pos
  refine satisfiesETP_of_summable_dyadic_error
    (a := fun m ↦ Cetp * ((m + 2 : ℕ) : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ)))
    (fun m ↦ by positivity)
    (((summable_poly_mul_two_rpow_neg (k - 1) (half_pos hΔ_pos)).mul_left Cetp).congr
      fun m ↦ by ring) (m₀ := 0) fun m _ S hS ↦ ?_
  let r := m + 1
  by_cases hrM : r ∈ M
  · have hd_pos_r : ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j := fun i hi j ↦
      lt_of_lt_of_le (mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _))
        (hfd_pos r (Nat.succ_pos m))) (hd_bounds r hrM i hi j).1
    have hswap : (∑ n ∈ S,
          (cubeIntegral μ (admissibleFunc (annulusBump η hη0 hη1) y I d n) -
            lebesgueCubeIntegral (admissibleFunc (annulusBump η hη0 hη1) y I d n))) =
        ∑ i ∈ I r, dyadicETPErrorSubset μ (annulusBump η hη0 hη1) y (d r i) S := by
      have hterm : ∀ n ∈ S,
          cubeIntegral μ (admissibleFunc (annulusBump η hη0 hη1) y I d n) -
            lebesgueCubeIntegral (admissibleFunc (annulusBump η hη0 hη1) y I d n) =
          ∑ i ∈ I r, (cubeIntegral μ (periodizedRectBump (annulusBump η hη0 hη1) y n (d r i)) -
            lebesgueCubeIntegral (periodizedRectBump (annulusBump η hη0 hη1) y n (d r i))) :=
        fun n hn ↦ by
          have hnI := hS hn
          have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hnI).1
          have hIco : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := by
            simpa [r, pow_succ, mul_comm] using hnI
          have hfn : admissibleFunc (annulusBump η hη0 hη1) y I d n =
              fun x ↦ ∑ i ∈ I r, periodizedRectBump (annulusBump η hη0 hη1) y n (d r i) x :=
            funext fun x ↦ admissibleFunc_eq_sum_of_mem_Ico _ y I d (Nat.succ_pos m) hIco x
          have hint_vol : ∀ i ∈ I r,
              IntegrableOn (periodizedRectBump (annulusBump η hη0 hη1) y n (d r i))
                (Set.Icc (0 : Fin k → ℝ) 1) volume := fun i hi ↦ by
            have h1 := (memLp_periodizedRectBump (continuous_annulusBump η hη0 hη1)
              (hasCompactSupport_annulusBump η hη0 hη1) hn1 (hd_pos_r i hi) y
              (unitCubeLebesgue k)).integrable one_le_two
            rwa [unitCubeLebesgue_def] at h1
          rw [hfn, cubeIntegral_def, lebesgueCubeIntegral_def,
            integral_finsetSum _ fun i hi ↦
              ((memLp_periodizedRectBump (continuous_annulusBump η hη0 hη1)
                (hasCompactSupport_annulusBump η hη0 hη1) hn1 (hd_pos_r i hi) y
                μ).integrable one_le_two).integrableOn,
            integral_finsetSum _ hint_vol, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [cubeIntegral_def, lebesgueCubeIntegral_def]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (dyadicETPErrorSubset_def _ _ _ _ _).symm
    rw [hswap]
    have hfd_le : fd r ≤ ((2 : ℝ) ^ m) ^ (-(1 + 1 / (k : ℝ))) := by
      have h1 := hfd_ub r (Nat.succ_pos m)
      have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ r := by
        dsimp only [r]; rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
      have h3 : (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) =
          ((2 : ℝ) ^ r) ^ (-(1 + 1 / (k : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul two_pos.le, mul_comm (r : ℝ)]
      rw [h3] at h1
      exact h1.trans (Real.rpow_le_rpow_of_nonpos (by positivity) h2
        (neg_nonpos.mpr (by positivity)))
    have hfd_half : fd r ≤ 1 / 2 := by
      refine (hfd_ub r (Nat.succ_pos m)).trans ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h1k : 1 ≤ 1 + 1 / (k : ℝ) := by linarith [div_nonneg zero_le_one hk_pos.le]
      have hexp : -(1 + 1 / (k : ℝ)) * (r : ℝ) ≤ (-1 : ℝ) := by nlinarith
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
        (by rw [Real.rpow_neg_one]; norm_num)
    have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have hsingle : ∀ i ∈ I r,
        |dyadicETPErrorSubset μ (annulusBump η hη0 hη1) y (d r i) S| ≤
          Cetp * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ)) := fun i hi ↦ by
      have hbd := hETP_bound (2 ^ m) Nat.one_le_two_pow S hS y (fd r) (hfd_pos r (Nat.succ_pos m))
        hfd_half (d r i) (fun j ↦ by simpa [r] using hd_bounds r hrM i hi j)
      rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m by norm_cast] at hbd
      calc |dyadicETPErrorSubset μ (annulusBump η hη0 hη1) y (d r i) S|
          ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) *
              (fd r) ^ (κ - ε) := hbd
        _ ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) *
              (((2 : ℝ) ^ m) ^ (-(1 + 1 / (k : ℝ)))) ^ (κ - ε) := by
            have := hfd_pos r (Nat.succ_pos m); gcongr
        _ = Cetp * ((2 : ℝ) ^ m) ^
              ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε - (1 + 1 / (k : ℝ)) * (κ - ε)) := by
            rw [← Real.rpow_mul (by positivity), mul_assoc, ← Real.rpow_add (by positivity)]
            congr 2; ring
        _ ≤ Cetp * ((2 : ℝ) ^ m) ^ (-(Δ / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2m_ge1 hexp_le) hCetp.le
        _ = Cetp * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ)]
    have hcard_le : ((I r).card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (k - 1) := by
      have hmr : (r + 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by dsimp only [r]; push_cast; ring
      rw [← hmr]; exact hI_card r hrM
    calc |∑ i ∈ I r, dyadicETPErrorSubset μ (annulusBump η hη0 hη1) y (d r i) S|
        ≤ ∑ i ∈ I r, |dyadicETPErrorSubset μ (annulusBump η hη0 hη1) y (d r i) S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I r, (Cetp * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ))) := Finset.sum_le_sum hsingle
      _ = ((I r).card : ℝ) * (Cetp * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m + 2 : ℕ) : ℝ) ^ (k - 1) * (Cetp * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ))) := by gcongr
      _ = Cetp * ((m + 2 : ℕ) : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(Δ / 2) * (m : ℝ)) := by ring
  · have hsum0 : (∑ n ∈ S,
          (cubeIntegral μ (admissibleFunc (annulusBump η hη0 hη1) y I d n) -
            lebesgueCubeIntegral (admissibleFunc (annulusBump η hη0 hη1) y I d n))) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hIco : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := by
        simpa [r, pow_succ, mul_comm] using hS hn
      have hfn0 : admissibleFunc (annulusBump η hη0 hη1) y I d n = 0 := funext fun x ↦ by
        rw [admissibleFunc_eq_sum_of_mem_Ico _ y I d (Nat.succ_pos m) hIco x, hI_empty r hrM,
          Finset.sum_empty]; rfl
      rw [hfn0, cubeIntegral_def, lebesgueCubeIntegral_def]; simp
    rw [hsum0, abs_zero]; positivity

/-- General admissible-system divergence bridge: if an admissible system has Lebesgue QIA,
divergent dyadic volume sum, and satisfies ETP and VTP for every smoothed annulus bump, then
any set containing $[0, 1)^k \cap \limsup_n A_{n+1}$ has full $\mu$-measure. -/
theorem admissibleSet_limsup_measure_eq_one {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hhalf_one : μ (unitHalfOpenCube k) = 1)
    {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ) (I : ℕ → Finset ι)
    (d : ℕ → ι → Fin k → ℝ) (V : ℕ → ℝ)
    (hI_empty : ∀ r, r ∉ M → I r = ∅)
    (hd_pos : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j)
    (hd_half : ∀ r ∈ M, ∀ n : ℕ, n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) →
      ∀ i ∈ I r, ∀ j : Fin k, (n : ℝ) * d r i j ≤ 1 / 2)
    (hV_eq : ∀ r ∈ M, ∀ i ∈ I r, ∏ j : Fin k, d r i j = V r)
    (hV_nn : ∀ r ≥ 1, 0 ≤ V r)
    (hdisj : ∀ r ∈ M, ∀ n : ℕ, n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) →
      (I r : Set ι).PairwiseDisjoint (fun i ↦ approxAnnulus y n (d r i)))
    (hA_qia : ∃ C_err : ℝ, ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k)
          (fun n x ↦ (admissibleSet y M I d n).indicator 1 x) N ≤
        momentEN (unitCubeLebesgue k)
            (fun n x ↦ (admissibleSet y M I d n).indicator 1 x) N ^ 2 +
          C_err * momentEN (unitCubeLebesgue k)
            (fun n x ↦ (admissibleSet y M I d n).indicator 1 x) N)
    (hdiv_V : ¬Summable fun m : ℕ ↦
      ((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k * (m + 1)) * V (m + 1))
    (hetp_all : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4),
      SatisfiesETP μ (admissibleFunc (annulusBump η hη0 hη1) y I d))
    (hvtp_all : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4),
      SatisfiesETP μ (admissibleFunc (annulusBump η hη0 hη1) y I d) →
      SatisfiesVTP μ (admissibleFunc (annulusBump η hη0 hη1) y I d))
    {W : Set (Fin k → ℝ)}
    (hsub : unitHalfOpenCube k ∩
      Filter.limsup (fun n ↦ admissibleSet y M I d (n + 1)) Filter.atTop ⊆ W) :
    μ W = 1 := by
  let A : ℕ → Set (Fin k → ℝ) := admissibleSet y M I d
  have hA_meas : ∀ n, MeasurableSet (A n) := measurableSet_admissibleSet y M I d
  have hd_pos' : ∀ r ≥ 1, ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j := fun r _ i hi j ↦ by
    have hrM : r ∈ M := by
      by_contra hnot; rw [hI_empty r hnot] at hi; exact Finset.notMem_empty i hi
    exact hd_pos r hrM i hi j
  obtain ⟨C_err, hqia_A⟩ := hA_qia
  refine measure_eq_one_of_forall_gt_one μ fun C hC ↦ ?_
  obtain ⟨η, hη0, hη1, hηC⟩ := exists_annulus_margin hk hC
  let w : ℝ → ℝ := annulusBump η hη0 hη1
  let f : ℕ → (Fin k → ℝ) → ℝ := admissibleFunc w y I d
  have hf_nn : ∀ n x, 0 ≤ f n x :=
    admissibleFunc_nonneg (annulusBump_nonneg η hη0 hη1) y I d
  have hf_le_cube : ∀ n, ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1, f n x ≤ (A n).indicator 1 x := by
    intro n x hx_cube
    by_cases hn : n = 0
    · subst hn; simp only [f, admissibleFunc_def, ↓reduceIte]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · have hn1 : 1 ≤ n := by omega
      let r := dyadicBlockOf n
      have hr1 : 1 ≤ r := by dsimp only [r]; rw [dyadicBlockOf_def]; omega
      have hmem : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := mem_Ico_of_dyadicBlockOf hn1
      by_cases hrM : r ∈ M
      · have hfn_eq : f n x = ∑ i ∈ I r, periodizedRectBump w y n (d r i) x :=
          admissibleFunc_eq_sum_of_mem_Ico w y I d hr1 hmem x
        have hAn_eq : A n = ⋃ i ∈ I r, approxAnnulus y n (d r i) :=
          admissibleSet_of_mem y M I d hn1 hrM
        have hzero_of_not : ∀ i ∈ I r, x ∉ approxAnnulus y n (d r i) →
            periodizedRectBump w y n (d r i) x = 0 := fun i hi hxnot ↦ by
          have hnot_ann : ∃ j : Fin k, ¬((n : ℝ) * d r i j / 2 <
              Real.distInt ((n : ℝ) * x j - y j) ∧
              Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) * d r i j) := by
            by_contra hall; push Not at hall; exact hxnot ⟨hx_cube, hall⟩
          exact periodizedRectBump_annulusBump_eq_zero_of_not_annulus hη0 hη1 y hn1
            (hd_pos r hrM i hi) (hd_half r hrM n hmem i hi) hnot_ann
        rw [hfn_eq, hAn_eq]
        by_cases hxA : x ∈ ⋃ i ∈ I r, approxAnnulus y n (d r i)
        · rw [Set.indicator_of_mem hxA, Pi.one_apply]
          obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp hxA
          rw [Finset.sum_eq_single i₀
            (fun i hi hne ↦ hzero_of_not i hi fun hxi ↦
              Set.disjoint_left.mp (hdisj r hrM n hmem hi hi₀ hne) hxi hxi₀)
            (fun hnot ↦ absurd hi₀ hnot)]
          exact periodizedRectBump_annulusBump_le_one hη0 hη1 y hn1
            (hd_pos r hrM i₀ hi₀) (hd_half r hrM n hmem i₀ hi₀) x
        · rw [Set.indicator_of_notMem hxA]
          exact (Finset.sum_eq_zero fun i hi ↦ hzero_of_not i hi fun hxi ↦
            hxA (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)).le
      · have hfn_eq : f n x = 0 := by
          dsimp only [f]
          rw [admissibleFunc_eq_sum_of_mem_Ico w y I d hr1 hmem x, hI_empty r hrM, Finset.sum_empty]
        rw [hfn_eq]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_supp : ∀ n ≥ 1, ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1, x ∉ A n → f n x = 0 :=
    fun n _ x hx hxA ↦ le_antisymm
      ((hf_le_cube n x hx).trans_eq (Set.indicator_of_notMem hxA _)) (hf_nn n x)
  have hf_int_ge : ∀ n, 1 ≤ n →
      (1 - 4 * η) ^ k * lebesgueCubeIntegral (fun x ↦ (A n).indicator 1 x) ≤
        lebesgueCubeIntegral (f n) := by
    intro n hn1
    let r := dyadicBlockOf n
    have hr1 : 1 ≤ r := by dsimp only [r]; rw [dyadicBlockOf_def]; omega
    have hmem : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := mem_Ico_of_dyadicBlockOf hn1
    by_cases hrM : r ∈ M
    · have hAn_eq : A n = ⋃ i ∈ I r, approxAnnulus y n (d r i) :=
        admissibleSet_of_mem y M I d hn1 hrM
      have hvol_A : lebesgueCubeIntegral (fun x ↦ (A n).indicator 1 x) =
          ((I r).card : ℝ) * (n : ℝ) ^ k * V r := by
        rw [lebesgueCubeIntegral_eq_integral_unitCubeLebesgue, integral_indicator_one (hA_meas n),
          Measure.real, hAn_eq, measure_biUnion_finset (hdisj r hrM n hmem)
            (fun i _ ↦ measurableSet_approxAnnulus y n (d r i))]
        have hterm : ∀ i ∈ I r, unitCubeLebesgue k (approxAnnulus y n (d r i)) =
            ENNReal.ofReal ((n : ℝ) ^ k * V r) := fun i hi ↦ by
          rw [unitCubeLebesgue_approxAnnulus y hn1 (hd_pos r hrM i hi)
            (hd_half r hrM n hmem i hi)]
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            hV_eq r hrM i hi]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hV_nn r hr1))]
        ring
      have hvol_f : lebesgueCubeIntegral (f n) =
          ((I r).card : ℝ) * (n : ℝ) ^ k * V r * (∫ t : ℝ, w t) ^ k :=
        lebesgueCubeIntegral_admissibleFunc_of_mem_Ico (continuous_annulusBump η hη0 hη1)
          (hasCompactSupport_annulusBump η hη0 hη1) y I d hr1 hmem (hd_pos r hrM) (hV_eq r hrM)
      rw [hvol_A, hvol_f]
      have hw_ge : (1 - 4 * η) ^ k ≤ (∫ t : ℝ, w t) ^ k :=
        pow_le_pow_left₀ (by linarith) (le_integral_annulusBump hη0 hη1) k
      have hnn : 0 ≤ ((I r).card : ℝ) * (n : ℝ) ^ k * V r :=
        mul_nonneg (by positivity) (hV_nn r hr1)
      nlinarith
    · have hAn0 : A n = ∅ := admissibleSet_of_not_mem y M I d (fun h ↦ hrM h.2)
      have hfn0 : f n = 0 := funext fun x ↦ by
        dsimp only [f]
        rw [admissibleFunc_eq_sum_of_mem_Ico w y I d hr1 hmem x, hI_empty r hrM, Finset.sum_empty]
        rfl
      rw [hAn0, hfn0, lebesgueCubeIntegral_def, lebesgueCubeIntegral_def]; simp
  have hdiv_f : ¬Summable fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1)) := by
    rw [summable_shift_iff_dyadic_blocks (fun n ↦ lebesgueCubeIntegral_nonneg (hf_nn n))]
    intro hsum; apply hdiv_V
    let c_div : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 4 * η) ^ k
    have hc_div : 0 < c_div := by
      have h14 : 0 < 1 - 4 * η := by linarith
      dsimp only [c_div]; positivity
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (hV_nn (m + 1) (Nat.succ_pos m))) (fun m ↦ ?_)
      (hsum.mul_left c_div⁻¹)
    by_cases hm : m + 1 ∈ M
    · have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          (1 / 2 : ℝ) ^ k * (1 - 4 * η) ^ k *
            (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (k * (m + 1)) * V (m + 1)) ≤
          lebesgueCubeIntegral (f n) := fun n hn ↦ by
        have hIco : n ∈ Finset.Ico (2 ^ ((m + 1) - 1)) (2 ^ (m + 1)) := by
          simpa [pow_succ, mul_comm] using hn
        rw [show f n = admissibleFunc w y I d n from rfl,
          lebesgueCubeIntegral_admissibleFunc_of_mem_Ico (continuous_annulusBump η hη0 hη1)
            (hasCompactSupport_annulusBump η hη0 hη1) y I d (Nat.succ_pos m) hIco
            (hd_pos (m + 1) hm) (hV_eq (m + 1) hm)]
        have hn_ge : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        have hw_ge : (1 - 4 * η) ^ k ≤ (∫ t : ℝ, w t) ^ k :=
          pow_le_pow_left₀ (by linarith) (le_integral_annulusBump hη0 hη1) k
        have hpow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (k * (m + 1)) = ((2 : ℝ) ^ m) ^ k := by
          rw [mul_comm k (m + 1), pow_mul, pow_succ', mul_pow, one_div, inv_pow]
          field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
        have hVnn := hV_nn (m + 1) (Nat.succ_pos m)
        have h14 : 0 ≤ (1 - 4 * η) ^ k := pow_nonneg (by linarith) k
        calc (1 / 2 : ℝ) ^ k * (1 - 4 * η) ^ k *
                (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (k * (m + 1)) * V (m + 1))
            = ((I (m + 1)).card : ℝ) * (((2 : ℝ) ^ m) ^ k) * V (m + 1) * (1 - 4 * η) ^ k := by
              rw [← hpow]; ring
          _ ≤ ((I (m + 1)).card : ℝ) * (n : ℝ) ^ k * V (m + 1) * (∫ t : ℝ, w t) ^ k := by gcongr
      have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
        rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
      have hsum_ge : c_div * (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) *
            (2 : ℝ) ^ (k * (m + 1)) * V (m + 1)) ≤
          ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n) := by
        calc c_div * (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) *
                (2 : ℝ) ^ (k * (m + 1)) * V (m + 1))
            = (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ k * (1 - 4 * η) ^ k *
                (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (k * (m + 1)) * V (m + 1))) := by
              dsimp only [c_div]; rw [pow_succ']; ring
          _ = ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
                ((1 / 2 : ℝ) ^ k * (1 - 4 * η) ^ k *
                  (((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (k * (m + 1)) * V (m + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n) :=
              Finset.sum_le_sum hterm
      exact (le_inv_mul_iff₀ hc_div).mpr hsum_ge
    · rw [hI_empty _ hm, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr hc_div.le)
        (Finset.sum_nonneg fun n _ ↦ lebesgueCubeIntegral_nonneg (hf_nn n))
  have hetp : SatisfiesETP μ f := hetp_all η hη0 hη1
  have hvtp : SatisfiesVTP μ f := hvtp_all η hη0 hη1 hetp
  obtain ⟨B₀, _, hqia⟩ := lebesgue_qia_of_cube_indicator_bound hA_meas
    (measurable_admissibleFunc (continuous_annulusBump η hη0 hη1)
      (hasCompactSupport_annulusBump η hη0 hη1) y I d hd_pos')
    hf_nn hf_le_cube (pow_pos (by linarith : 0 < 1 - 4 * η) k) hf_int_ge hqia_A hηC
  calc ENNReal.ofReal (1 / C)
      ≤ μ (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) :=
        le_measure_limsup_of_ETP_VTP μ hμ_supp A hA_meas f hf_nn
          (memLp_admissibleFunc (continuous_annulusBump η hη0 hη1)
            (hasCompactSupport_annulusBump η hη0 hη1) y I d hd_pos' μ)
          (memLp_admissibleFunc (continuous_annulusBump η hη0 hη1)
            (hasCompactSupport_annulusBump η hη0 hη1) y I d hd_pos' (unitCubeLebesgue k))
          hf_supp hdiv_f hetp hvtp hC.le hqia
    _ ≤ μ (unitHalfOpenCube k ∩ Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) :=
        measure_le_inter_of_measure_eq_one μ (measurableSet_unitHalfOpenCube k) hhalf_one
    _ ≤ μ W := measure_mono hsub

/-! ### Theorem 1.13: Part 1 — Inhomogeneous divergent Khinchin -/

/-- **Theorem 1.13 (`\label{thm: divergence}`, Khinchin part)**: every Borel probability measure
$\mu$ supported on $[0, 1]^k$ ($k \ge 1$) satisfying
$\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ is inhomogeneous divergent Khinchin. -/
theorem isInhomDivergentKhinchin_of_mainAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsInhomDivergentKhinchin μ := by
  have hk2 : 2 ≤ k := two_le_of_mainAssumption hk μ hμ_supp hmain
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hweak := weakAssumption_of_mainAssumption μ hmain
  have hhalf_one : μ (unitHalfOpenCube k) = 1 :=
    measure_unitHalfOpenCube_eq_one_of_fourierL1Dim_gt μ hμ_supp
      (dim_gt_sub_one_of_mainAssumption μ hmain)
  have hconv : IsInhomConvergentKhinchin μ :=
    isInhomConvergentKhinchin_of_weakAssumption hk μ hμ_supp hweak
  obtain ⟨τ₀, hτ₀_pos, hVTP_all⟩ := variance_transference_principle_exists_tau hk μ hμ_supp hmain
  let τ : ℝ := min (τ₀ / 2) (1 / (4 * (k : ℝ)))
  have hτ_pos : 0 < τ := lt_min (half_pos hτ₀_pos) (by positivity)
  have hτ_lt_τ₀ : τ < τ₀ := (min_le_left _ _).trans_lt (half_lt_self hτ₀_pos)
  have hτ_lt_halfk : τ < 1 / (2 * (k : ℝ)) :=
    (min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  rw [isInhomDivergentKhinchin_def]
  intro ψ hψ hdiv y
  obtain ⟨ψ₁, hψ₁, hψ₁_le, hψ₁_ub, hdiv₁⟩ := exists_antitone_le_khinchin hk hψ hdiv
  let ψL : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) *
      (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ))
  have hbase_gt1 : ∀ n : ℕ, (1 : ℝ) < ((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2 := by
    intro n
    have h3 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
    have hl : (1 : ℝ) < Real.log ((max 3 n : ℕ) : ℝ) :=
      one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3)
    have hl2 : (1 : ℝ) < Real.log ((max 3 n : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hψL_pos : ∀ n : ℕ, 0 < ψL n := fun n ↦
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans (hbase_gt1 n)) _)
  have hneg_invk : -(1 : ℝ) / (k : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num : (-(1 : ℝ)) ≤ 0) hk_pos.le
  have hψL_ub : ∀ n, 1 ≤ n → ψL n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := fun n hn ↦ by
    have h3 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
    have hl : (1 : ℝ) ≤ Real.log ((max 3 n : ℕ) : ℝ) :=
      (one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3)).le
    have hl2 : (1 : ℝ) ≤ Real.log ((max 3 n : ℕ) : ℝ) ^ 2 := by nlinarith
    have hmax : (n : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_right 3 n
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by nlinarith) hneg_invk) (by norm_num)
  have hψL_anti : Antitone ψL := fun m n hmn ↦ by
    have h3m : (3 : ℝ) ≤ ((max 3 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 m
    have hle : ((max 3 m : ℕ) : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast max_le_max_left 3 hmn
    have hlogm : 0 < Real.log ((max 3 m : ℕ) : ℝ) :=
      zero_lt_one.trans (one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3m))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hbase_gt1 m))
        (mul_le_mul hle (pow_le_pow_left₀ hlogm.le (Real.log_le_log (by positivity) hle) 2)
          (by positivity) (by positivity)) hneg_invk)
      (by norm_num)
  have hψL_app : IsApproximationFunction ψL := by
    rw [isApproximationFunction_def]
    refine ⟨fun n _ ↦ ⟨(hψL_pos n).le, ?_⟩, fun m _ n _ hmn ↦ hψL_anti hmn⟩
    have hlt1 : (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2) ^
        (-(1 : ℝ) / (k : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (hbase_gt1 n) (div_neg_of_neg_of_pos (by norm_num) hk_pos)
    dsimp only [ψL]; linarith
  have hμ_ψL : μ (inhomSimulApproxSet k ψL y) = 0 :=
    (isInhomConvergentKhinchin_def μ).mp hconv ψL hψL_app
      (((summable_lower_khinchin hk).mul_left ((1 / 2 : ℝ) ^ k)).congr fun n ↦ by
        dsimp only [ψL]; rw [mul_pow]) y
  let ψ₂ : ℕ → ℝ := fun n ↦ max (ψ₁ n) (ψL n)
  have hψ₂_app : IsApproximationFunction ψ₂ := by
    rw [isApproximationFunction_def]
    exact ⟨fun n hn ↦ ⟨(hψL_pos n).le.trans (le_max_right _ _),
        max_lt (hψ₁.lt_one hn) (hψL_app.lt_one hn)⟩,
      fun m hm n hn hmn ↦ max_le_max (hψ₁.antitoneOn hm hn hmn) (hψL_anti hmn)⟩
  have hψ₂_pos : ∀ n : ℕ, 0 < ψ₂ n := fun n ↦ (hψL_pos n).trans_le (le_max_right _ _)
  have hψ₂_ub : ∀ n, 1 ≤ n → ψ₂ n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := fun n hn ↦
    max_le (hψ₁_ub n hn) (hψL_ub n hn)
  have hdiv₂_dyad : ¬Summable fun r : ℕ ↦ (2 : ℝ) ^ r * ψ₂ (2 ^ r) ^ k :=
    not_summable_dyadic_khinchin hψ₂_app fun hsum ↦
      hdiv₁ (Summable.of_nonneg_of_le (fun n ↦ pow_nonneg (hψ₁.nonneg (Nat.succ_pos n)) k)
        (fun n ↦ pow_le_pow_left₀ (hψ₁.nonneg (Nat.succ_pos n)) (le_max_left _ _) k) hsum)
  have hμ_ψ₂_le : μ (inhomSimulApproxSet k ψ₂ y) ≤ μ (inhomSimulApproxSet k ψ y) := by
    have hsub_u : inhomSimulApproxSet k ψ₂ y ⊆
        inhomSimulApproxSet k ψ₁ y ∪ inhomSimulApproxSet k ψL y := by
      intro x hx
      obtain ⟨hxc, hinf⟩ := mem_inhomSimulApproxSet.mp hx
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      have hfin₁ := Set.not_infinite.mp fun h ↦ hnot.1 (mem_inhomSimulApproxSet.mpr ⟨hxc, h⟩)
      have hfinL := Set.not_infinite.mp fun h ↦ hnot.2 (mem_inhomSimulApproxSet.mpr ⟨hxc, h⟩)
      refine hinf ((hfin₁.union hfinL).subset fun n ⟨hn1, hj⟩ ↦ ?_)
      rcases le_total (ψ₁ n) (ψL n) with hle | hle
      · exact Or.inr ⟨hn1, fun j ↦ by simpa [ψ₂, max_eq_right hle] using hj j⟩
      · exact Or.inl ⟨hn1, fun j ↦ by simpa [ψ₂, max_eq_left hle] using hj j⟩
    calc μ (inhomSimulApproxSet k ψ₂ y)
        ≤ μ (inhomSimulApproxSet k ψ₁ y ∪ inhomSimulApproxSet k ψL y) := measure_mono hsub_u
      _ ≤ μ (inhomSimulApproxSet k ψ₁ y) + μ (inhomSimulApproxSet k ψL y) := measure_union_le _ _
      _ = μ (inhomSimulApproxSet k ψ₁ y) := by rw [hμ_ψL, add_zero]
      _ ≤ μ (inhomSimulApproxSet k ψ y) := measure_mono (inhomSimulApproxSet_mono hψ₁_le y)
  let Cpoly : ℝ := (2 : ℝ) ^ (τ / (k : ℝ)) * (((1 + 1 : ℝ) / ((τ / (k : ℝ)) * Real.log 2)) ^ 2)
  have hCpoly_pos : 0 < Cpoly := by have := Real.log_pos one_lt_two; positivity
  let c₀ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) * Cpoly⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hd_lo : ∀ r : ℕ, 1 ≤ r →
      c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ ψ₂ (2 ^ r) / (2 : ℝ) ^ r := by
    intro r hr
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmax_le : ((max 3 (2 ^ r) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
      have : max 3 (2 ^ r) ≤ 2 * 2 ^ r := by
        rcases eq_or_lt_of_le hr with rfl | hr2
        · norm_num
        · have : 4 ≤ 2 ^ r := by
            rw [show 4 = 2 ^ 2 by norm_num]; exact Nat.pow_le_pow_right (by omega) hr2
          omega
      exact_mod_cast this
    have hlog_le : Real.log ((max 3 (2 ^ r) : ℕ) : ℝ) ≤ (r + 1 : ℝ) := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      calc Real.log ((max 3 (2 ^ r) : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (r + 1)) :=
            Real.log_le_log (by positivity) (by rw [pow_succ']; exact hmax_le)
        _ = ((r + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (r + 1)
        _ ≤ (r + 1 : ℝ) * 1 := by push_cast; gcongr
        _ = r + 1 := mul_one _
    have hbase_le : ((max 3 (2 ^ r) : ℕ) : ℝ) * Real.log ((max 3 (2 ^ r) : ℕ) : ℝ) ^ 2 ≤
        (2 : ℝ) * (2 : ℝ) ^ r * (r + 1 : ℝ) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log ((max 3 (2 ^ r) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 3 (2 ^ r) by omega))
      calc ((max 3 (2 ^ r) : ℕ) : ℝ) * Real.log ((max 3 (2 ^ r) : ℕ) : ℝ) ^ 2
          ≤ (2 * (2 : ℝ) ^ r) * (r + 1 : ℝ) ^ 2 :=
            mul_le_mul hmax_le (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity) (by positivity)
        _ = 2 * (2 : ℝ) ^ r * (r + 1 : ℝ) ^ 2 := by ring
    have hψL_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
        ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) *
        (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) ≤ ψL (2 ^ r) / (2 : ℝ) ^ r := by
      have hrpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hbase_gt1 (2 ^ r))) hbase_le
        hneg_invk
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow two_pos.le h2r_pos.le] at hrpow
      have h2_comb : ((2 : ℝ) ^ r) ^ (-(1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r =
          (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
        congr 1; ring
      dsimp only [ψL]
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
              ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) *
              (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ))
          = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
              ((2 : ℝ) ^ r) ^ (-(1 : ℝ) / (k : ℝ)) *
              ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ))) / (2 : ℝ) ^ r := by
            rw [← h2_comb]; ring
        _ ≤ (1 / 2 : ℝ) * (((max 3 (2 ^ r) : ℕ) : ℝ) *
              Real.log ((max 3 (2 ^ r) : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num)) h2r_pos.le
    have hr1_ge : Cpoly⁻¹ * (2 : ℝ) ^ (-(τ / (k : ℝ)) * (r : ℝ)) ≤
        ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) := by
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hpow_ge : (r + 1 : ℝ)⁻¹ ≤ ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast (r + 1 : ℝ) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          show (2 : ℝ) * (-(1 : ℝ) / (k : ℝ)) = -(2 : ℝ) / (k : ℝ) by ring]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r])
          ((le_div_iff₀ hk_pos).mpr (by linarith))
      have hinv : Cpoly⁻¹ * (2 : ℝ) ^ (-(τ / (k : ℝ)) * (r : ℝ)) ≤ (r + 1 : ℝ)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (by positivity), mul_inv, inv_inv, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
        simpa [Cpoly] using poly_mul_two_rpow_neg_le 1 (div_pos hτ_pos hk_pos) r
      exact hinv.trans hpow_ge
    have hexp_add : (2 : ℝ) ^ (-(τ / (k : ℝ)) * (r : ℝ)) *
        (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) =
        (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ))
        = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
            (Cpoly⁻¹ * (2 : ℝ) ^ (-(τ / (k : ℝ)) * (r : ℝ))) *
            (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
          dsimp only [c₀]; rw [← hexp_add]; ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
            ((r + 1 : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) *
            (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by gcongr
      _ ≤ ψL (2 ^ r) / (2 : ℝ) ^ r := hψL_ge
      _ ≤ ψ₂ (2 ^ r) / (2 : ℝ) ^ r := by gcongr; exact le_max_right _ _
  let M : Set ℕ := Set.Ici 1
  let I : ℕ → Finset Unit := fun r ↦ if 1 ≤ r then Finset.univ else ∅
  let d : ℕ → Unit → Fin k → ℝ := fun r _ _ ↦ ψ₂ (2 ^ r) / (2 : ℝ) ^ r
  let fd : ℕ → ℝ := fun r ↦ ψ₂ (2 ^ r) / (2 : ℝ) ^ r
  let V : ℕ → ℝ := fun r ↦ (ψ₂ (2 ^ r) / (2 : ℝ) ^ r) ^ k
  have hAdm_eq : admissibleSet y M I d = simulAdmissibleSet y ψ₂ := by
    funext n
    by_cases hn : 1 ≤ n
    · have hr1 : dyadicBlockOf n ∈ M := by simp [M, dyadicBlockOf_def]
      rw [admissibleSet_of_mem y M I d hn hr1, simulAdmissibleSet_of_pos y ψ₂ hn (hψ₂_pos _)]
      have hI : I (dyadicBlockOf n) = Finset.univ := by
        simp [I, show 1 ≤ dyadicBlockOf n from hr1]
      rw [hI]; simp [d, Set.iUnion_const]
    · rw [admissibleSet_of_not_mem y M I d (fun h ↦ hn h.1),
        simulAdmissibleSet_of_not_pos y ψ₂ (fun h ↦ hn h.1)]
  obtain ⟨C_err, _, hA_qia_sim⟩ := lebesgue_secondMoment_simultaneous hk2 y hψ₂_app hψ₂_ub hτ_pos
    hτ_lt_halfk hc₀_pos (fun r hr _ ↦ hd_lo r hr)
  have hfd_ub : ∀ r ≥ 1, fd r ≤ (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := fun r _ ↦ by
    dsimp only [fd]
    calc ψ₂ (2 ^ r) / (2 : ℝ) ^ r
        ≤ ((1 / 2 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) / (2 : ℝ) ^ r := by
          gcongr; exact hψ₂_ub (2 ^ r) Nat.one_le_two_pow
      _ ≤ (1 * ((2 : ℝ) ^ r) ^ (-(1 : ℝ) / (k : ℝ))) / (2 : ℝ) ^ r := by
          push_cast; gcongr; norm_num
      _ = (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
          rw [one_mul, div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
          congr 1; ring
  have hlimsup_sub : unitHalfOpenCube k ∩
      Filter.limsup (fun n ↦ admissibleSet y M I d (n + 1)) Filter.atTop ⊆
      inhomSimulApproxSet k ψ₂ y := by
    rw [hAdm_eq]; rintro x ⟨hxc, hlim⟩
    refine mem_inhomSimulApproxSet.mpr ⟨hxc, ((infinite_of_mem_limsup hlim).image
      (add_left_injective 1).injOn).mono ?_⟩
    rintro _ ⟨n, hxn, rfl⟩
    change x ∈ simulAdmissibleSet y ψ₂ (n + 1) at hxn
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [simulAdmissibleSet_of_pos y ψ₂ hn1 (hψ₂_pos _)] at hxn
    refine ⟨hn1, fun j ↦ ?_⟩
    have hmem_Ico := mem_Ico_of_dyadicBlockOf hn1
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ dyadicBlockOf (n + 1) := by
      exact_mod_cast (Finset.mem_Ico.mp hmem_Ico).2.le
    calc Real.distInt (((n + 1 : ℕ) : ℝ) * x j - y j)
        < ((n + 1 : ℕ) : ℝ) * (ψ₂ (2 ^ dyadicBlockOf (n + 1)) /
            (2 : ℝ) ^ dyadicBlockOf (n + 1)) := (hxn.2 j).2
      _ ≤ (2 : ℝ) ^ dyadicBlockOf (n + 1) * (ψ₂ (2 ^ dyadicBlockOf (n + 1)) /
            (2 : ℝ) ^ dyadicBlockOf (n + 1)) := by gcongr
      _ = ψ₂ (2 ^ dyadicBlockOf (n + 1)) := by field_simp
      _ ≤ ψ₂ (n + 1) := hψ₂_app.antitoneOn hn1 Nat.one_le_two_pow (Finset.mem_Ico.mp hmem_Ico).2.le
  have hμ_ψ₂_eq : μ (inhomSimulApproxSet k ψ₂ y) = 1 := by
    refine admissibleSet_limsup_measure_eq_one hk μ hμ_supp hhalf_one y M I d V
      (fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr)
      (fun r _ _ _ _ ↦ div_pos (hψ₂_pos _) (by positivity))
      (fun r _ n hn _ _ _ ↦ by
        have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
        have hψ_half : ψ₂ (2 ^ r) ≤ 1 / 2 := by
          have hr1 : ((2 ^ r : ℕ) : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_two_pow (n := r))
              hneg_invk
          nlinarith [hψ₂_ub (2 ^ r) Nat.one_le_two_pow]
        dsimp only [d]
        calc (n : ℝ) * (ψ₂ (2 ^ r) / (2 : ℝ) ^ r)
            ≤ (2 : ℝ) ^ r * (ψ₂ (2 ^ r) / (2 : ℝ) ^ r) := by gcongr
          _ = ψ₂ (2 ^ r) := by field_simp
          _ ≤ 1 / 2 := hψ_half)
      (fun r _ _ _ ↦ by simp [d, V, div_pow])
      (fun r _ ↦ pow_nonneg (div_nonneg (hψ₂_pos _).le (by positivity)) k)
      (fun _ _ _ _ _ _ _ _ hne ↦ absurd (Subsingleton.elim _ _) hne)
      ⟨C_err, fun N ↦ by simpa only [hAdm_eq] using hA_qia_sim N⟩
      (by
        intro hsum; apply hdiv₂_dyad
        refine (summable_nat_add_iff 1).mp (hsum.congr fun m ↦ ?_)
        have hIcard : ((I (m + 1)).card : ℝ) = 1 := by simp [I]
        rw [hIcard, one_mul]
        dsimp only [V]
        rw [div_pow, ← pow_mul, mul_comm (m + 1) k]
        have h2ne : (2 : ℝ) ^ (k * (m + 1)) ≠ 0 := by positivity
        rw [mul_assoc, mul_div_cancel₀ _ h2ne])
      (fun η hη0 hη1 ↦ satisfiesETP_admissibleFunc_of_mainAssumption hk2 μ hμ_supp hmain y M I d fd
        (τ := 0) (c₁ := 1) (C₂ := 1) le_rfl
        (by rw [mul_zero]; exact div_nonneg (main_etp_gap_pos hk μ hmain).le (by norm_num))
        zero_lt_one zero_lt_one (fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr)
        (fun r hr ↦ by
          have hr1 : 1 ≤ r := hr
          simp only [I, hr1, ↓reduceIte, Finset.card_univ, Fintype.card_unique, Nat.cast_one]
          exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (fun r _ ↦ div_pos (hψ₂_pos _) (by positivity)) hfd_ub
        (fun r _ _ _ _ ↦ by simp [d, fd]) hη0 hη1)
      (fun η hη0 hη1 _ ↦
        (hVTP_all τ hτ_pos hτ_lt_τ₀ 1 1 c₀ zero_lt_one zero_lt_one hc₀_pos (annulusBump η hη0 hη1)
          (contDiff_annulusBump η hη0 hη1) (hasCompactSupport_annulusBump η hη0 hη1)
          (annulusBump_nonneg η hη0 hη1) (integral_annulusBump_pos hη0 hη1) y I d fd hd_lo
          (fun r hr ↦ by
            refine (hfd_ub r hr).trans ?_
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have h1k : 1 ≤ 1 + 1 / (k : ℝ) := by linarith [div_nonneg zero_le_one hk_pos.le]
            have hexp : -(1 + 1 / (k : ℝ)) * (r : ℝ) ≤ (-1 : ℝ) := by nlinarith
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
              (by rw [Real.rpow_neg_one]; norm_num))
          (fun r _ _ _ _ ↦ by
            have h1 : (2 : ℝ) ^ (-τ * (r : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ_pos.le) (Nat.cast_nonneg r))
            have hnn : 0 ≤ ψ₂ (2 ^ r) / (2 : ℝ) ^ r := div_nonneg (hψ₂_pos _).le (by positivity)
            dsimp only [d, fd]; nlinarith)
          (fun r _ _ _ _ ↦ by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (τ * (r : ℝ)) :=
              Real.one_le_rpow one_le_two (mul_nonneg hτ_pos.le (Nat.cast_nonneg r))
            have hnn : 0 ≤ ψ₂ (2 ^ r) / (2 : ℝ) ^ r := div_nonneg (hψ₂_pos _).le (by positivity)
            dsimp only [d, fd]; nlinarith)
          (fun r _ ↦ ⟨(fd r) ^ k, fun _ _ ↦ by simp [d, fd, div_pow]⟩)).2)
      hlimsup_sub
  exact le_antisymm prob_le_one (hμ_ψ₂_eq.symm.le.trans hμ_ψ₂_le)

end Papers.arxiv_2412_12070
