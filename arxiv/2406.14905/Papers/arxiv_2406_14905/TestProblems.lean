module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14905.GlobalConvergence
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# SUMOPT Parameter Schedules, Pareto Front Uniformity Metrics, and Multiobjective Test Problems

Parameter schedules and strict backtracking step-count bounds for the `SUMOPT` algorithm, the
`HAS` and `HRS` Pareto-front uniformity indicators, the three concrete multiobjective optimization
models analyzed in Section 6 under standard Lean axioms — bi-objective problem `P1` (`Crescent` and
`LQ`), the disconnected-Pareto smooth periodic `Flower` problem `FL` and its weighted-sum
scalarization, and the nonsmooth convex $\ell_1$–$\ell_2^2$ sparse underdetermined linear system
model `F_MOP` — together with end-to-end instantiations of Theorems 4.3 and 4.4.

## Main declarations

- `sumoptBacktracks`, `sumoptBacktracks_bounds`, `sumoptBacktracks_strict_bounds`, `sumoptEps`,
  `sumoptDelta`, `sumoptTBar`, `p1Eps`, `p1Delta`, `p1TBar`: backtracking step-count formula
  $\tau = \lceil (\ln \bar t - \ln t_0)/\ln r - 1 \rceil$ and strict two-sided `LBLS` bounds
  $r^{\tau+1} t_0 < \bar t < r^\tau t_0$ for both Section 6 parameter schedules.
- `consecutiveGap`, `hasIndicator`, `meanConsecutiveGap`, `hrsIndicator`,
  `hasIndicator_nonneg`, `meanConsecutiveGap_le_hasIndicator`, `one_le_hrsIndicator`: Hole
  Absolute Size (`HAS`) and Hole Relative Size (`HRS`) uniformity indicators.
- `crescentObj`, `lqObj`, `problemP1`, `p1Start`, `not_convexOn_crescentObj`, `convexOn_lqObj`,
  `p1Start_mem_nonsmooth_locus`, `not_differentiableAt_crescentObj_p1Start`,
  `contDiffAt_crescentObj_of_ne`, `contDiffAt_lqObj_of_ne`, `standingAssumption_problemP1`.
- `flowerScalar1`, `flowerScalar2`, `flowerMOP`, `flowerWeightedSum`, `periodic_flowerScalar1`,
  `periodic_flowerScalar2`, `contDiff_flowerMOP`, `isWeaklyUpperSemismooth_flowerMOP`,
  `isClarkeSubstationary_flowerMOP_iff`.
- `l1NormObj`, `leastSquaresObj`, `sparseLinearSystemMOP`, `convexOn_l1NormObj`,
  `convexOn_leastSquaresObj`, `norm_le_l1NormObj`, `standingAssumption_sparseLinearSystemMOP`.
- `problemP1_dssp_spec`, `problemP1_alg4_convergence`, `sparseLinearSystemMOP_alg4_convergence`:
  end-to-end instantiations of Theorems 4.3 and 4.4 on Problem `P1` and `F_MOP`.

## Source correspondence

Anchored to `Paper4.tex` (`arXiv:2406.14905`): Section 6
(`\label{Sec6}`, lines 661–888).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

/-! ### SUMOPT Parameter Schedules and Backtracking Step-Count Bounds -/

/-- Number of backtracking steps $\tau = \lceil (\ln \bar t - \ln t_0)/\ln r - 1 \rceil$ used by
`SUMOPT` in `LBLS`. -/
noncomputable def sumoptBacktracks (tBar t0 r : ℝ) : ℕ :=
  (⌈(Real.log tBar - Real.log t0) / Real.log r - 1⌉).toNat

/-- Definitional unfolding of `sumoptBacktracks`. -/
theorem sumoptBacktracks_def (tBar t0 r : ℝ) :
    sumoptBacktracks tBar t0 r = (⌈(Real.log tBar - Real.log t0) / Real.log r - 1⌉).toNat := by
  rfl

/-- For $r \in (0, 1)$ and $0 < \bar t < t_0$, $\tau = \mathrm{sumoptBacktracks}(\bar t, t_0, r)$
satisfies $r^{\tau+1} t_0 \le \bar t < r^\tau t_0$. -/
theorem sumoptBacktracks_bounds {tBar t0 r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (htBar : 0 < tBar)
    (hlt : tBar < t0) :
    r ^ (sumoptBacktracks tBar t0 r + 1) * t0 ≤ tBar ∧
      tBar < r ^ (sumoptBacktracks tBar t0 r) * t0 := by
  have ht0 : 0 < t0 := htBar.trans hlt
  have hlog_r : Real.log r < 0 := Real.log_neg hr.1 hr.2
  set x : ℝ := (Real.log tBar - Real.log t0) / Real.log r
  have hx_pos : 0 < x := div_pos_of_neg_of_neg (sub_neg.2 (Real.log_lt_log htBar hlt)) hlog_r
  set k : ℤ := ⌈x - 1⌉
  have hk_gt : (-1 : ℤ) < k := Int.lt_ceil.2 (by push_cast; linarith)
  have hk_nonneg : 0 ≤ k := by omega
  set τ : ℕ := sumoptBacktracks tBar t0 r
  have hτ_cast : (τ : ℝ) = (k : ℝ) := by
    have hτ_int : (τ : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
    exact_mod_cast hτ_int
  have hx_le : x ≤ ((τ + 1 : ℕ) : ℝ) := by
    have h1 : x - 1 ≤ (k : ℝ) := Int.le_ceil (x - 1)
    push_cast; linarith [hτ_cast]
  have hτ_lt_x : (τ : ℝ) < x := by
    have h1 : (k : ℝ) < (x - 1) + 1 := Int.ceil_lt_add_one (x - 1)
    linarith [hτ_cast]
  have hx_mul : x * Real.log r = Real.log tBar - Real.log t0 := div_mul_cancel₀ _ hlog_r.ne
  refine ⟨?_, ?_⟩
  · have hlog_le : Real.log (r ^ (τ + 1) * t0) ≤ Real.log tBar := by
      rw [Real.log_mul (pow_pos hr.1 _).ne' ht0.ne', Real.log_pow]
      have hm := mul_le_mul_of_nonpos_right hx_le hlog_r.le
      linarith [hx_mul]
    exact (Real.log_le_log_iff (mul_pos (pow_pos hr.1 _) ht0) htBar).1 hlog_le
  · have hlog_lt : Real.log tBar < Real.log (r ^ τ * t0) := by
      rw [Real.log_mul (pow_pos hr.1 _).ne' ht0.ne', Real.log_pow]
      have hm := mul_lt_mul_of_neg_right hτ_lt_x hlog_r
      linarith [hx_mul]
    exact (Real.log_lt_log_iff htBar (mul_pos (pow_pos hr.1 _) ht0)).1 hlog_lt

/-- When $\bar t$ is not an exact power multiple $r^m t_0$, `sumoptBacktracks` satisfies the
strict two-sided `LBLS` condition $r^{\tau+1} t_0 < \bar t < r^\tau t_0$. -/
theorem sumoptBacktracks_strict_bounds {tBar t0 r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (htBar : 0 < tBar) (hlt : tBar < t0) (hne : ∀ m : ℕ, r ^ m * t0 ≠ tBar) :
    r ^ (sumoptBacktracks tBar t0 r + 1) * t0 < tBar ∧
      tBar < r ^ (sumoptBacktracks tBar t0 r) * t0 := by
  obtain ⟨hle, hgt⟩ := sumoptBacktracks_bounds hr htBar hlt
  exact ⟨lt_of_le_of_ne hle (hne _), hgt⟩

/-- Main `SUMOPT` smoothing-radius schedule $\varepsilon_\nu = (1/10)^{\nu+1}$. -/
noncomputable def sumoptEps (ν : ℕ) : ℝ := (1 / 10 : ℝ) ^ (ν + 1)

/-- Definitional unfolding of `sumoptEps`. -/
theorem sumoptEps_def (ν : ℕ) : sumoptEps ν = (1 / 10 : ℝ) ^ (ν + 1) := by rfl

/-- Main `SUMOPT` substationarity-tolerance schedule $\delta_\nu = (1/10)^{\nu+1}$. -/
noncomputable def sumoptDelta (ν : ℕ) : ℝ := (1 / 10 : ℝ) ^ (ν + 1)

/-- Definitional unfolding of `sumoptDelta`. -/
theorem sumoptDelta_def (ν : ℕ) : sumoptDelta ν = (1 / 10 : ℝ) ^ (ν + 1) := by rfl

/-- Main `SUMOPT` step-size lower-bound schedule $\bar t_\nu = \varepsilon_\nu / 10$. -/
noncomputable def sumoptTBar (ν : ℕ) : ℝ := sumoptEps ν / 10

/-- Definitional unfolding of `sumoptTBar`. -/
theorem sumoptTBar_def (ν : ℕ) : sumoptTBar ν = sumoptEps ν / 10 := by rfl

private lemma five_not_dvd_two_pow (k : ℕ) : ¬ (5 ∣ 2 ^ k) := fun hdvd ↦ by
  have h5 : (5 : ℕ) ∣ 2 := (by decide : Nat.Prime 5).dvd_of_dvd_pow hdvd
  omega

/-- Schedule properties and strict two-sided `LBLS` backtrack bounds for the main `SUMOPT`
parameter schedule ($r = 1/2$, $t_0 = 2$). -/
theorem sumoptMainSchedule_properties :
    (∀ ν, sumoptEps ν ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ ν, sumoptTBar ν ∈ Set.Ioo (0 : ℝ) (sumoptEps ν)) ∧
      Antitone sumoptEps ∧ Tendsto sumoptEps atTop (𝓝 0) ∧
      Antitone sumoptDelta ∧ Tendsto sumoptDelta atTop (𝓝 0) ∧
      ∀ ν, (1 / 2 : ℝ) ^ (sumoptBacktracks (sumoptTBar ν) 2 (1 / 2) + 1) * 2 < sumoptTBar ν ∧
        sumoptTBar ν < (1 / 2 : ℝ) ^ (sumoptBacktracks (sumoptTBar ν) 2 (1 / 2)) * 2 := by
  have heps_Ioo : ∀ ν, sumoptEps ν ∈ Set.Ioo (0 : ℝ) 1 := fun ν ↦ by
    rw [sumoptEps_def]
    refine ⟨pow_pos (by norm_num) _, (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_left 1 ν)).trans_lt (by norm_num)⟩
  have htbar_Ioo : ∀ ν, sumoptTBar ν ∈ Set.Ioo (0 : ℝ) (sumoptEps ν) := fun ν ↦ by
    rw [sumoptTBar_def]; have hpos := (heps_Ioo ν).1; exact ⟨by positivity, by linarith⟩
  have hanti : Antitone sumoptEps := antitone_nat_of_succ_le fun ν ↦ by
    have hpos : (0 : ℝ) < (1 / 10 : ℝ) ^ ν := by positivity
    simp only [sumoptEps_def, pow_succ]
    linarith
  have htend : Tendsto sumoptEps atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hdelta_eq : sumoptDelta = sumoptEps := rfl
  refine ⟨heps_Ioo, htbar_Ioo, hanti, htend, hdelta_eq ▸ hanti, hdelta_eq ▸ htend, fun ν ↦ ?_⟩
  refine sumoptBacktracks_strict_bounds ⟨by norm_num, by norm_num⟩ (htbar_Ioo ν).1
    ((htbar_Ioo ν).2.trans ((heps_Ioo ν).2.trans (by norm_num))) fun m hm ↦ ?_
  have hmul : (2 : ℝ) * (10 : ℝ) ^ (ν + 2) = (2 : ℝ) ^ m := by
    rw [sumoptTBar_def, sumoptEps_def] at hm
    simp only [one_div, inv_pow] at hm
    have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h10 : (10 : ℝ) ^ (ν + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp at hm
    have hpow : (10 : ℝ) ^ (ν + 2) = (10 : ℝ) ^ (ν + 1) * 10 := by ring
    linarith
  have hnat : 2 * 10 ^ (ν + 2) = 2 ^ m := by exact_mod_cast hmul
  exact five_not_dvd_two_pow m ⟨4 * 10 ^ (ν + 1), by rw [← hnat, pow_succ']; ring⟩

/-- Problem `P1` tracking smoothing-radius schedule $\varepsilon_\nu = \frac{1}{10}(1/2)^\nu$. -/
noncomputable def p1Eps (ν : ℕ) : ℝ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν

/-- Definitional unfolding of `p1Eps`. -/
theorem p1Eps_def (ν : ℕ) : p1Eps ν = (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν := by rfl

/-- Problem `P1` tracking substationarity-tolerance schedule $\delta_\nu = \frac{3}{10}(1/2)^\nu$.
-/
noncomputable def p1Delta (ν : ℕ) : ℝ := (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν

/-- Definitional unfolding of `p1Delta`. -/
theorem p1Delta_def (ν : ℕ) : p1Delta ν = (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν := by rfl

/-- Problem `P1` tracking step-size lower-bound schedule $\bar t_\nu = \varepsilon_\nu / 2$. -/
noncomputable def p1TBar (ν : ℕ) : ℝ := p1Eps ν / 2

/-- Definitional unfolding of `p1TBar`. -/
theorem p1TBar_def (ν : ℕ) : p1TBar ν = p1Eps ν / 2 := by rfl

/-- Schedule properties and strict two-sided `LBLS` backtrack bounds for the Problem `P1` tracking
experiment ($r = 1/2$, $t_0 = 1/4$). -/
theorem p1Schedule_properties :
    (∀ ν, p1Eps ν ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ ν, p1TBar ν ∈ Set.Ioo (0 : ℝ) (p1Eps ν)) ∧
      Antitone p1Eps ∧ Tendsto p1Eps atTop (𝓝 0) ∧
      Antitone p1Delta ∧ Tendsto p1Delta atTop (𝓝 0) ∧
      ∀ ν, (1 / 2 : ℝ) ^ (sumoptBacktracks (p1TBar ν) (1 / 4) (1 / 2) + 1) * (1 / 4) < p1TBar ν ∧
        p1TBar ν < (1 / 2 : ℝ) ^ (sumoptBacktracks (p1TBar ν) (1 / 4) (1 / 2)) * (1 / 4) := by
  have hpow_le : ∀ ν : ℕ, (1 / 2 : ℝ) ^ ν ≤ 1 := fun ν ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have heps_Ioo : ∀ ν, p1Eps ν ∈ Set.Ioo (0 : ℝ) 1 := fun ν ↦ by
    rw [p1Eps_def]; exact ⟨mul_pos (by norm_num) (pow_pos (by norm_num) _), by linarith [hpow_le ν]⟩
  have htbar_Ioo : ∀ ν, p1TBar ν ∈ Set.Ioo (0 : ℝ) (p1Eps ν) := fun ν ↦ by
    rw [p1TBar_def]; have hpos := (heps_Ioo ν).1; exact ⟨by positivity, by linarith⟩
  have hpow_tend : Tendsto (fun ν : ℕ ↦ (1 / 2 : ℝ) ^ ν) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp1Eps : p1Eps = fun ν ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν := funext p1Eps_def
  have hp1Delta : p1Delta = fun ν ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ ν := funext p1Delta_def
  refine ⟨heps_Ioo, htbar_Ioo,
    antitone_nat_of_succ_le fun ν ↦ by
      simp only [p1Eps_def, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) ν],
    by rw [hp1Eps]; simpa using hpow_tend.const_mul (1 / 10 : ℝ),
    antitone_nat_of_succ_le fun ν ↦ by
      simp only [p1Delta_def, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) ν],
    by rw [hp1Delta]; simpa using hpow_tend.const_mul (3 / 10 : ℝ), fun ν ↦ ?_⟩
  have htbar_lt : p1TBar ν < 1 / 4 := by
    rw [p1TBar_def, p1Eps_def]; linarith [hpow_le ν]
  refine sumoptBacktracks_strict_bounds ⟨by norm_num, by norm_num⟩ (htbar_Ioo ν).1 htbar_lt
    fun m hm ↦ ?_
  have hmul : (20 : ℝ) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (m + 2) := by
    rw [p1TBar_def, p1Eps_def] at hm
    simp only [one_div, inv_pow] at hm
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := pow_ne_zero ν (by norm_num)
    field_simp at hm
    have hpow : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ m * 4 := by ring
    linarith
  have hnat : 20 * 2 ^ ν = 2 ^ (m + 2) := by exact_mod_cast hmul
  exact five_not_dvd_two_pow (m + 2) ⟨4 * 2 ^ ν, by linarith⟩

/-! ### HAS and HRS Pareto-Front Uniformity Indicators -/

/-- Euclidean distance $d_j = \|y_j - y_{j+1}\|$ between consecutive points of an ordered
approximate Pareto front $y_0, \ldots, y_{m+1} \in \mathbb{R}^p$. -/
noncomputable def consecutiveGap {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p))
    (j : Fin (m + 1)) : ℝ := ‖y j.castSucc - y j.succ‖

/-- Definitional unfolding of `consecutiveGap`. -/
theorem consecutiveGap_def {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p))
    (j : Fin (m + 1)) : consecutiveGap y j = ‖y j.castSucc - y j.succ‖ := by rfl

/-- Hole Absolute Size (`HAS`) indicator $\max_j \|y_j - y_{j+1}\|$. -/
noncomputable def hasIndicator {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (consecutiveGap y)

/-- Definitional unfolding of `hasIndicator`. -/
theorem hasIndicator_def {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) :
    hasIndicator y = Finset.univ.sup' Finset.univ_nonempty (consecutiveGap y) := by rfl

/-- Mean consecutive Euclidean gap $\bar D = \frac{1}{m+1} \sum_{j=0}^m \|y_j - y_{j+1}\|$. -/
noncomputable def meanConsecutiveGap {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ j : Fin (m + 1), consecutiveGap y j) / ((m + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `meanConsecutiveGap`. -/
theorem meanConsecutiveGap_def {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) :
    meanConsecutiveGap y = (∑ j : Fin (m + 1), consecutiveGap y j) / ((m + 1 : ℕ) : ℝ) := by rfl

/-- Hole Relative Size (`HRS`) indicator $\mathrm{HAS}(y) / \bar D$. -/
noncomputable def hrsIndicator {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) : ℝ :=
  hasIndicator y / meanConsecutiveGap y

/-- Definitional unfolding of `hrsIndicator`. -/
theorem hrsIndicator_def {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) :
    hrsIndicator y = hasIndicator y / meanConsecutiveGap y := by rfl

/-- The `HAS` indicator is nonnegative. -/
theorem hasIndicator_nonneg {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) :
    0 ≤ hasIndicator y :=
  (norm_nonneg _).trans (Finset.le_sup' (consecutiveGap y) (Finset.mem_univ (0 : Fin (m + 1))))

/-- The mean consecutive gap never exceeds the `HAS` indicator. -/
theorem meanConsecutiveGap_le_hasIndicator {m p : ℕ} (y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)) :
    meanConsecutiveGap y ≤ hasIndicator y := by
  rw [meanConsecutiveGap_def, div_le_iff₀ (by positivity)]
  have hsum : ∑ j : Fin (m + 1), consecutiveGap y j ≤ ∑ _ : Fin (m + 1), hasIndicator y :=
    Finset.sum_le_sum fun j _ ↦ Finset.le_sup' (consecutiveGap y) (Finset.mem_univ j)
  simpa [mul_comm] using hsum

/-- Whenever the mean consecutive gap is strictly positive, $\mathrm{HRS}(y) \ge 1$. -/
theorem one_le_hrsIndicator {m p : ℕ} {y : Fin (m + 2) → EuclideanSpace ℝ (Fin p)}
    (hpos : 0 < meanConsecutiveGap y) : 1 ≤ hrsIndicator y :=
  (one_le_div hpos).2 (meanConsecutiveGap_le_hasIndicator y)

/-! ### Bi-Objective Test Problem `P1` (`Crescent` and `LQ`) -/

/-- The `Crescent` objective $f_1(x) = \max\{x_0^2 + (x_1 - 1)^2 + x_1 - 1,\;
-x_0^2 - (x_1 - 1)^2 + x_1 + 1\}$ on $\mathbb{R}^2$. -/
def crescentObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (x 0 ^ 2 + (x 1 - 1) ^ 2 + x 1 - 1) (-x 0 ^ 2 - (x 1 - 1) ^ 2 + x 1 + 1)

/-- Definitional unfolding of `crescentObj`. -/
theorem crescentObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    crescentObj x =
      max (x 0 ^ 2 + (x 1 - 1) ^ 2 + x 1 - 1) (-x 0 ^ 2 - (x 1 - 1) ^ 2 + x 1 + 1) := by rfl

/-- The `LQ` objective $f_2(x) = \max\{-x_0 - x_1,\; -x_0 - x_1 + x_0^2 + x_1^2 - 1\}$ on
$\mathbb{R}^2$. -/
def lqObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (-x 0 - x 1) (-x 0 - x 1 + x 0 ^ 2 + x 1 ^ 2 - 1)

/-- Definitional unfolding of `lqObj`. -/
theorem lqObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    lqObj x = max (-x 0 - x 1) (-x 0 - x 1 + x 0 ^ 2 + x 1 ^ 2 - 1) := by rfl

/-- Bi-objective test problem `P1` pairing `crescentObj` and `lqObj`. -/
def problemP1 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![crescentObj, lqObj]

/-- Definitional unfolding of `problemP1`. -/
theorem problemP1_def : problemP1 = ![crescentObj, lqObj] := by rfl

/-- Tracking starting point $x_0 = (-3/5, 1/5)^T \in \mathcal{M}_1$ for `problemP1`. -/
noncomputable def p1Start : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 5, 1 / 5]

/-- Definitional unfolding of `p1Start`. -/
theorem p1Start_def : p1Start = WithLp.toLp 2 ![-3 / 5, 1 / 5] := by rfl

/-- `crescentObj` is nonconvex on $\mathbb{R}^2$. -/
theorem not_convexOn_crescentObj : ¬ ConvexOn ℝ Set.univ crescentObj := fun hconv ↦ by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmid := hconv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx : crescentObj x = 1 := by norm_num [crescentObj_def, x]
  have hy : crescentObj y = 1 := by norm_num [crescentObj_def, y]
  have hxy : crescentObj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 2 := by
    have h0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 0 := by simp [x, y]
    have h1 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 = 1 := by simp [x, y]; norm_num
    rw [crescentObj_def, h0, h1]; norm_num
  norm_num [hx, hy, hxy] at hmid

/-- `lqObj` is globally convex on $\mathbb{R}^2$. -/
theorem convexOn_lqObj : ConvexOn ℝ Set.univ lqObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [lqObj_def (a • x + b • y)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : -x 0 - x 1 ≤ lqObj x := by rw [lqObj_def]; exact le_max_left _ _
  have h2 : -y 0 - y 1 ≤ lqObj y := by rw [lqObj_def]; exact le_max_left _ _
  have h3 : -x 0 - x 1 + x 0 ^ 2 + x 1 ^ 2 - 1 ≤ lqObj x := by
    rw [lqObj_def]; exact le_max_right _ _
  have h4 : -y 0 - y 1 + y 0 ^ 2 + y 1 ^ 2 - 1 ≤ lqObj y := by
    rw [lqObj_def]; exact le_max_right _ _
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have ha3 := mul_le_mul_of_nonneg_left h3 ha
  have hb4 := mul_le_mul_of_nonneg_left h4 hb
  refine max_le (by linarith) ?_
  have hsq0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by
      linear_combination (-(a * x 0 ^ 2 + b * y 0 ^ 2)) * hab
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  have hsq1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 := by
      linear_combination (-(a * x 1 ^ 2 + b * y 1 ^ 2)) * hab
    nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha hb]
  linarith

/-- The starting point `p1Start` lies on the nonsmooth circle
$\mathcal{M}_1 = \{x \in \mathbb{R}^2 : x_0^2 + (x_1 - 1)^2 = 1\}$. -/
theorem p1Start_mem_nonsmooth_locus : p1Start 0 ^ 2 + (p1Start 1 - 1) ^ 2 = 1 := by
  norm_num [p1Start_def]

/-- `crescentObj` is not Fréchet differentiable at `p1Start`. -/
theorem not_differentiableAt_crescentObj_p1Start : ¬ DifferentiableAt ℝ crescentObj p1Start := by
  intro hd
  let L := fderiv ℝ crescentObj p1Start
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd.hasFDerivAt).bound
    (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ho
  let t : ℝ := min (r / 2) (1 / 10)
  have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (by linarith)
  have ht_le : t ≤ 1 / 10 := min_le_right _ _
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  have hp0 : crescentObj p1Start = 1 / 5 := by norm_num [crescentObj_def, p1Start_def]
  have hmem_pos : t • e0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm,
      mul_one]; exact ht_lt_r
  have hmem_neg : (-t) • e0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos, he0_norm, mul_one]; exact ht_lt_r
  have hb_pos : ‖crescentObj (p1Start + t • e0) - crescentObj p1Start - L (t • e0)‖ ≤
      (1 / 5 : ℝ) * ‖t • e0‖ := hball hmem_pos
  have hb_neg : ‖crescentObj (p1Start + (-t) • e0) - crescentObj p1Start - L ((-t) • e0)‖ ≤
      (1 / 5 : ℝ) * ‖(-t) • e0‖ := hball hmem_neg
  have hval_pos : crescentObj (p1Start + t • e0) = 1 / 5 + (6 / 5) * t - t ^ 2 := by
    have hc0 : (p1Start + t • e0) 0 = -3 / 5 + t := by simp [p1Start_def, e0]
    have hc1 : (p1Start + t • e0) 1 = 1 / 5 := by simp [p1Start_def, e0]
    rw [crescentObj_def, hc0, hc1, max_eq_right (by nlinarith)]; ring
  have hval_neg : crescentObj (p1Start + (-t) • e0) = 1 / 5 + (6 / 5) * t + t ^ 2 := by
    have hc0 : (p1Start + (-t) • e0) 0 = -3 / 5 - t := by simp [p1Start_def, e0]; ring
    have hc1 : (p1Start + (-t) • e0) 1 = 1 / 5 := by simp [p1Start_def, e0]
    rw [crescentObj_def, hc0, hc1, max_eq_left (by nlinarith)]; ring
  change ‖crescentObj (p1Start + t • e0) - crescentObj p1Start - L (t • e0)‖ ≤
      (1 / 5 : ℝ) * ‖t • e0‖ at hb_pos
  change ‖crescentObj (p1Start + (-t) • e0) - crescentObj p1Start - L ((-t) • e0)‖ ≤
      (1 / 5 : ℝ) * ‖(-t) • e0‖ at hb_neg
  rw [hp0, hval_pos, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one] at hb_pos
  rw [hp0, hval_neg, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos ht_pos, he0_norm, mul_one] at hb_neg
  rw [abs_le] at hb_pos hb_neg
  nlinarith

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma contDiffAt_max_of_ne {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) {x : EuclideanSpace ℝ (Fin n)}
    (hne : g₁ x ≠ g₂ x) : ContDiffAt ℝ 1 (fun z ↦ max (g₁ z) (g₂ z)) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hg₂.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hg₁.continuous hg₂.continuous).mem_nhds hlt] with z hz
    exact max_eq_right hz.le
  · refine hg₁.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hg₂.continuous hg₁.continuous).mem_nhds hgt] with z hz
    exact max_eq_left hz.le

private lemma contDiff_crescentBranches :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + (x 1 - 1) ^ 2 + x 1 - 1) ∧
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 ^ 2 - (x 1 - 1) ^ 2 + x 1 + 1) :=
  ⟨(((contDiff_coord 0).pow 2).add (((contDiff_coord 1).sub contDiff_const).pow 2)
      |>.add (contDiff_coord 1)).sub contDiff_const,
    ((((contDiff_coord 0).pow 2).neg.sub (((contDiff_coord 1).sub contDiff_const).pow 2))
      |>.add (contDiff_coord 1)).add contDiff_const⟩

private lemma contDiff_lqBranches :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 - x 1) ∧
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 - x 1 + x 0 ^ 2 + x 1 ^ 2 - 1) :=
  ⟨(contDiff_coord 0).neg.sub (contDiff_coord 1),
    ((((contDiff_coord 0).neg.sub (contDiff_coord 1)).add ((contDiff_coord 0).pow 2)).add
      ((contDiff_coord 1).pow 2)).sub contDiff_const⟩

/-- Outside $\mathcal{M}_1 = \{x : x_0^2 + (x_1 - 1)^2 = 1\}$, `crescentObj` is $C^1$. -/
theorem contDiffAt_crescentObj_of_ne {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ^ 2 + (x 1 - 1) ^ 2 ≠ 1) : ContDiffAt ℝ 1 crescentObj x :=
  contDiffAt_max_of_ne contDiff_crescentBranches.1 contDiff_crescentBranches.2
    fun heq ↦ hx (by linarith)

/-- Outside $\mathcal{M}_2 = \{x : x_0^2 + x_1^2 = 1\}$, `lqObj` is $C^1$. -/
theorem contDiffAt_lqObj_of_ne {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 1) : ContDiffAt ℝ 1 lqObj x :=
  contDiffAt_max_of_ne contDiff_lqBranches.1 contDiff_lqBranches.2 fun heq ↦ hx (by linarith)

/-- `problemP1` satisfies `StandingAssumption` from every starting point $x_0 \in \mathbb{R}^2$. -/
theorem standingAssumption_problemP1 (x0 : EuclideanSpace ℝ (Fin 2)) :
    StandingAssumption problemP1 x0 := by
  rw [standingAssumption_iff]
  refine ⟨fun i ↦ ?_, 1, ?_⟩
  · fin_cases i
    · exact IsWeaklyUpperSemismooth.max_of_contDiff
        contDiff_crescentBranches.1 contDiff_crescentBranches.2
    · exact IsWeaklyUpperSemismooth.max_of_contDiff contDiff_lqBranches.1 contDiff_lqBranches.2
  · let R : ℝ := max 1 (2 * lqObj x0 + 4)
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : lqObj x ≤ lqObj x0 := by simpa [problemP1_def] using mem_sublevelSet_iff.1 hx
    have hbr : -x 0 - x 1 + x 0 ^ 2 + x 1 ^ 2 - 1 ≤ lqObj x := by
      rw [lqObj_def]; exact le_max_right _ _
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hcoerc : ‖x‖ ^ 2 ≤ 2 * lqObj x0 + 4 := by
      nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
    rcases le_or_gt ‖x‖ 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · have hlt : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      exact (hlt.trans hcoerc).trans (le_max_right _ _)

/-! ### Smooth Periodic `Flower` Bi-Objective Problem (`FL`) and Weighted-Sum Scalarization -/

/-- First scalar objective of the `Flower` problem `FL`. -/
noncomputable def flowerScalar1 (t : ℝ) : ℝ :=
  (1 + (1 / 10 : ℝ) * Real.sin (8 * t)) *
    (Real.cos t * Real.cos (3 / 5) - Real.sin (-(3 / 5)) * Real.sin t)

/-- Definitional unfolding of `flowerScalar1`. -/
theorem flowerScalar1_def (t : ℝ) : flowerScalar1 t =
    (1 + (1 / 10 : ℝ) * Real.sin (8 * t)) *
      (Real.cos t * Real.cos (3 / 5) - Real.sin (-(3 / 5)) * Real.sin t) := by rfl

/-- Second scalar objective of the `Flower` problem `FL`. -/
noncomputable def flowerScalar2 (t : ℝ) : ℝ :=
  (1 + (1 / 10 : ℝ) * Real.sin (8 * t)) *
    (Real.cos t * Real.sin (-(3 / 5)) + Real.sin t * Real.cos (3 / 5))

/-- Definitional unfolding of `flowerScalar2`. -/
theorem flowerScalar2_def (t : ℝ) : flowerScalar2 t =
    (1 + (1 / 10 : ℝ) * Real.sin (8 * t)) *
      (Real.cos t * Real.sin (-(3 / 5)) + Real.sin t * Real.cos (3 / 5)) := by rfl

/-- Bi-objective `Flower` problem `FL` on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
noncomputable def flowerMOP : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x ↦ flowerScalar1 (x 0), fun x ↦ flowerScalar2 (x 0)]

/-- Definitional unfolding of `flowerMOP`. -/
theorem flowerMOP_def :
    flowerMOP = ![fun x ↦ flowerScalar1 (x 0), fun x ↦ flowerScalar2 (x 0)] := by rfl

/-- Weighted-sum scalarization $\lambda f_1(t) + (1 - \lambda) f_2(t)$ of `FL`. -/
noncomputable def flowerWeightedSum (lam t : ℝ) : ℝ :=
  lam * flowerScalar1 t + (1 - lam) * flowerScalar2 t

/-- Definitional unfolding of `flowerWeightedSum`. -/
theorem flowerWeightedSum_def (lam t : ℝ) :
    flowerWeightedSum lam t = lam * flowerScalar1 t + (1 - lam) * flowerScalar2 t := by rfl

/-- `flowerScalar1` is $2\pi$-periodic. -/
theorem periodic_flowerScalar1 : Function.Periodic flowerScalar1 (2 * Real.pi) := fun t ↦ by
  simp only [flowerScalar1_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h8 : 8 * (t + 2 * Real.pi) = 8 * t + (8 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h8, Real.sin_add_nat_mul_two_pi]

/-- `flowerScalar2` is $2\pi$-periodic. -/
theorem periodic_flowerScalar2 : Function.Periodic flowerScalar2 (2 * Real.pi) := fun t ↦ by
  simp only [flowerScalar2_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h8 : 8 * (t + 2 * Real.pi) = 8 * t + (8 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h8, Real.sin_add_nat_mul_two_pi]

private lemma contDiff_flowerScalar1 : ContDiff ℝ 1 flowerScalar1 :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id)))).mul
    ((Real.contDiff_cos.mul contDiff_const).sub (contDiff_const.mul Real.contDiff_sin))

private lemma contDiff_flowerScalar2 : ContDiff ℝ 1 flowerScalar2 :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id)))).mul
    ((Real.contDiff_cos.mul contDiff_const).add (Real.contDiff_sin.mul contDiff_const))

/-- Both objectives of `flowerMOP` are $C^1$ on $\mathbb{R}^1$. -/
theorem contDiff_flowerMOP (i : Fin 2) : ContDiff ℝ 1 (flowerMOP i) := by
  fin_cases i
  · exact contDiff_flowerScalar1.comp (contDiff_coord 0)
  · exact contDiff_flowerScalar2.comp (contDiff_coord 0)

/-- Both objectives of `flowerMOP` are weakly upper semismooth. -/
theorem isWeaklyUpperSemismooth_flowerMOP (i : Fin 2) : IsWeaklyUpperSemismooth (flowerMOP i) :=
  IsWeaklyUpperSemismooth.of_contDiff (contDiff_flowerMOP i)

private lemma gradient_comp_coord_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) (EuclideanSpace.single 0 t) =
      EuclideanSpace.single 0 (deriv g t) := by
  let x := EuclideanSpace.single (0 : Fin 1) t
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hx0 : p x = t := by simp [p, x]
  have hproj : HasFDerivAt p p x := p.hasFDerivAt
  have hg_deriv : HasDerivAt g (deriv g t) (p x) :=
    hx0 ▸ (hg.differentiable one_ne_zero t).hasDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (p y)) (deriv g t • p) x :=
    hg_deriv.comp_hasFDerivAt x hproj
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hinner : ⟪gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (p y)) x, e0⟫_ℝ = deriv g t := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hcomp.fderiv]
    simp [p, e0]
  rw [EuclideanSpace.inner_single_right, one_mul] at hinner
  ext i; fin_cases i; simpa [x, p] using hinner

/-- Exact Clarke substationarity characterization for `flowerMOP`: $x = (t) \in \mathbb{R}^1$ is
Clarke substationary if and only if $f_1'(t) f_2'(t) \le 0$. -/
theorem isClarkeSubstationary_flowerMOP_iff (t : ℝ) :
    IsClarkeSubstationary flowerMOP (EuclideanSpace.single 0 t) ↔
      deriv flowerScalar1 t * deriv flowerScalar2 t ≤ 0 := by
  let x := EuclideanSpace.single (0 : Fin 1) t
  rw [isClarkeSubstationary_iff_exists_weights (by omega)
    (fun i ↦ (isWeaklyUpperSemismooth_flowerMOP i).locallyLipschitz)]
  have hsub0 : clarkeGradSubdiff (flowerMOP 0) x =
      {EuclideanSpace.single 0 (deriv flowerScalar1 t)} := by
    rw [clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt (contDiff_flowerMOP 0).contDiffAt]
    exact congrArg singleton (gradient_comp_coord_zero contDiff_flowerScalar1 t)
  have hsub1 : clarkeGradSubdiff (flowerMOP 1) x =
      {EuclideanSpace.single 0 (deriv flowerScalar2 t)} := by
    rw [clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt (contDiff_flowerMOP 1).contDiffAt]
    exact congrArg singleton (gradient_comp_coord_zero contDiff_flowerScalar2 t)
  set a := deriv flowerScalar1 t
  set b := deriv flowerScalar2 t
  constructor
  · rintro ⟨w, ξ, hw, hsum, hξ, hcomb⟩
    rw [Fin.sum_univ_two] at hsum hcomb
    have hξ0 : ξ 0 = EuclideanSpace.single 0 a := mem_singleton_iff.1 (hsub0 ▸ hξ 0)
    have hξ1 : ξ 1 = EuclideanSpace.single 0 b := mem_singleton_iff.1 (hsub1 ▸ hξ 1)
    have hlin : w 0 * a + w 1 * b = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcomb
      simpa [hξ0, hξ1, smul_eq_mul] using hc
    have hw0 := hw 0; have hw1 := hw 1
    rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
    · have hw1_eq : w 1 = 1 := by linarith
      have hb0 : b = 0 := by rw [← hw0_eq, hw1_eq] at hlin; linarith
      simp [hb0]
    · have ha_eq : a = -(w 1 / w 0) * b := by
        field_simp [hw0_pos.ne']; linarith
      rw [ha_eq]
      have hnonneg : 0 ≤ (w 1 / w 0) * b ^ 2 :=
        mul_nonneg (div_nonneg hw1 hw0_pos.le) (sq_nonneg b)
      linarith [show -(w 1 / w 0) * b * b = -((w 1 / w 0) * b ^ 2) by ring]
  · intro hab
    by_cases hsum_ab : |a| + |b| = 0
    · have ha0 : a = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
      have hb0 : b = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
      refine ⟨![1, 0], ![EuclideanSpace.single 0 a, EuclideanSpace.single 0 b],
        fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change EuclideanSpace.single 0 a ∈ clarkeGradSubdiff (flowerMOP 0) x
          rw [hsub0]; exact mem_singleton _
        · change EuclideanSpace.single 0 b ∈ clarkeGradSubdiff (flowerMOP 1) x
          rw [hsub1]; exact mem_singleton _
      · ext j; fin_cases j; simp [Fin.sum_univ_two, ha0, hb0]
    · have hpos : 0 < |a| + |b| := lt_of_le_of_ne (by positivity) (Ne.symm hsum_ab)
      refine ⟨![|b| / (|a| + |b|), |a| / (|a| + |b|)],
        ![EuclideanSpace.single 0 a, EuclideanSpace.single 0 b],
        fun i ↦ by fin_cases i <;> exact div_nonneg (abs_nonneg _) hpos.le,
        by simp [Fin.sum_univ_two, ← add_div, add_comm |b| |a|, div_self hpos.ne'], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change EuclideanSpace.single 0 a ∈ clarkeGradSubdiff (flowerMOP 0) x
          rw [hsub0]; exact mem_singleton _
        · change EuclideanSpace.single 0 b ∈ clarkeGradSubdiff (flowerMOP 1) x
          rw [hsub1]; exact mem_singleton _
      · have hnum : |b| * a + |a| * b = 0 := by
          rcases mul_nonpos_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [abs_of_nonneg ha, abs_of_nonpos hb]; ring
          · rw [abs_of_nonpos ha, abs_of_nonneg hb]; ring
        ext j; fin_cases j
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, PiLp.single_apply, Fin.isValue]
        change |b| / (|a| + |b|) * a + |a| / (|a| + |b|) * b = 0
        field_simp [hpos.ne']; linarith

/-! ### Sparse Underdetermined Linear System Bi-Objective Problem (`F_MOP`) -/

/-- $\ell_1$-norm sparsity objective $\|x\|_1 = \sum_{j=0}^{n-1} |x_j|$ on $\mathbb{R}^n$. -/
def l1NormObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ j : Fin n, |x j|

/-- Definitional unfolding of `l1NormObj`. -/
theorem l1NormObj_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1NormObj x = ∑ j : Fin n, |x j| := by rfl

/-- Squared Euclidean residual objective $\|A x - b\|_2^2$ for $A \in \mathbb{R}^{m \times n}$ and
$b \in \mathbb{R}^m$. -/
noncomputable def leastSquaresObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.toLp 2 (A.mulVec x.ofLp) : EuclideanSpace ℝ (Fin m)) - b‖ ^ 2

/-- Definitional unfolding of `leastSquaresObj`. -/
theorem leastSquaresObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj A b x =
      ‖(WithLp.toLp 2 (A.mulVec x.ofLp) : EuclideanSpace ℝ (Fin m)) - b‖ ^ 2 := by rfl

/-- Bi-objective sparse linear system model `F_MOP` minimizing $(\|x\|_1, \|A x - b\|_2^2)$. -/
noncomputable def sparseLinearSystemMOP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ :=
  ![l1NormObj, leastSquaresObj A b]

/-- Definitional unfolding of `sparseLinearSystemMOP`. -/
theorem sparseLinearSystemMOP_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    sparseLinearSystemMOP A b = ![l1NormObj, leastSquaresObj A b] := by rfl

/-- `l1NormObj` is globally convex on $\mathbb{R}^n$. -/
theorem convexOn_l1NormObj {n : ℕ} : ConvexOn ℝ Set.univ (l1NormObj (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1NormObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc |(a • x + b • y) j| = |a * x j + b * y j| := by simp [smul_eq_mul]
    _ ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `leastSquaresObj A b` is globally convex on $\mathbb{R}^n$. -/
theorem convexOn_leastSquaresObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ Set.univ (leastSquaresObj A b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [leastSquaresObj_def, smul_eq_mul]
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A.mulVec x.ofLp) - b
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A.mulVec y.ofLp) - b
  have haff : (WithLp.toLp 2 (A.mulVec (a • x + c • y).ofLp) : EuclideanSpace ℝ (Fin m)) - b =
      a • u + c • v := by
    ext i
    simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination b i * hac
  rw [haff]
  have hexp1 : ‖a • u + c • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * c * ⟪u, v⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hexp2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hdiff : a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - ‖a • u + c • v‖ ^ 2 = a * c * ‖u - v‖ ^ 2 := by
    rw [hexp1, hexp2]; linear_combination -(a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) * hac
  nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg ‖u - v‖)]

/-- The Euclidean norm is bounded above by the $\ell_1$ norm: $\|x\|_2 \le \|x\|_1$. -/
theorem norm_le_l1NormObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ l1NormObj x := by
  have hl1_nonneg : 0 ≤ l1NormObj x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨hl1_nonneg, ?_⟩
  rw [l1NormObj_def]
  have hsum_sq : ∀ s : Finset (Fin n), ∑ j ∈ s, ‖x j‖ ^ 2 ≤ (∑ j ∈ s, |x j|) ^ 2 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j₀ t hj₀ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Real.norm_eq_abs, sq_abs]
      have hnonneg : 0 ≤ ∑ j ∈ t, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [abs_nonneg (x j₀), sq_abs (x j₀)]
  exact hsum_sq Finset.univ

/-- `sparseLinearSystemMOP A b` satisfies `StandingAssumption` for every matrix $A$, right-hand
side $b$, and starting point $x_0 \in \mathbb{R}^n$. -/
theorem standingAssumption_sparseLinearSystemMOP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x0 : EuclideanSpace ℝ (Fin n)) :
    StandingAssumption (sparseLinearSystemMOP A b) x0 := by
  rw [standingAssumption_iff]
  refine ⟨fun i ↦ ?_, 0, ?_⟩
  · fin_cases i
    · exact IsWeaklyUpperSemismooth.of_convexOn convexOn_l1NormObj
    · exact IsWeaklyUpperSemismooth.of_convexOn (convexOn_leastSquaresObj A b)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := l1NormObj x0)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : l1NormObj x ≤ l1NormObj x0 := by
      simpa [sparseLinearSystemMOP_def] using mem_sublevelSet_iff.1 hx
    exact (norm_le_l1NormObj x).trans hle

/-! ### End-to-End Instantiations of Theorems 4.3 and 4.4 -/

/-- End-to-end instantiation of Theorem 4.3 (`dssp_spec`) on the nonsmooth nonconvex bi-objective
Problem `P1` at `p1Start` with the Section 6.1 initial parameters ($\nu = 0$). -/
theorem problemP1_dssp_spec :
    let out := dssp problemP1 p1Start (p1Eps 0) (p1Delta 0) (10⁻¹ ^ 6) (p1TBar 0) (1 / 2)
      (1 / 4) (sumoptBacktracks (p1TBar 0) (1 / 4) (1 / 2)) (1 / 100) (1 / 4)
    IsDeltaSubstationary problemP1 (p1Eps 0) (p1Delta 0) out.1 out.2 ∧
      ∀ i, problemP1 i out.1 ≤ problemP1 i p1Start := by
  obtain ⟨_, htbar, _, _, _, _, hbt⟩ := p1Schedule_properties
  have hδ0 : 0 < p1Delta 0 := by rw [p1Delta_def]; norm_num
  exact dssp_spec (standingAssumption_problemP1 p1Start) hδ0 (by norm_num) (htbar 0).1 (htbar 0).2
    (by norm_num) (by norm_num) (hbt 0).2.le (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩

/-- End-to-end instantiation of Theorem 4.4 on Problem `P1` starting at `p1Start` under the
Section 6.1 `SUMOPT` parameter schedule: `alg4Seq` admits an accumulation point, and every
accumulation point is Clarke substationary. -/
theorem problemP1_alg4_convergence :
    let seq := alg4Seq problemP1 p1Start p1Eps p1Delta p1TBar (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4)
      (fun ν ↦ sumoptBacktracks (p1TBar ν) (1 / 4) (1 / 2)) (10⁻¹ ^ 6) (1 / 100) (1 / 4)
    (∃ xStar : EuclideanSpace ℝ (Fin 2), MapClusterPt xStar atTop seq) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin 2), MapClusterPt xStar atTop seq →
        IsClarkeSubstationary problemP1 xStar := by
  obtain ⟨_, htbar, _, heps_tend, _, hdel_tend, hbt⟩ := p1Schedule_properties
  have hδ : ∀ ν, 0 < p1Delta ν := fun ν ↦ by rw [p1Delta_def]; positivity
  refine ⟨alg4Seq_exists_clusterPt (standingAssumption_problemP1 p1Start) hδ (by norm_num)
      (fun ν ↦ (htbar ν).1) (fun ν ↦ (htbar ν).2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun ν ↦ (hbt ν).2.le) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩,
    fun xStar hclust ↦ alg4Seq_clusterPt_isClarkeSubstationary
      (standingAssumption_problemP1 p1Start) hδ (by norm_num) (fun ν ↦ (htbar ν).1)
      (fun ν ↦ (htbar ν).2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun ν ↦ (hbt ν).2.le)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ heps_tend hdel_tend hclust⟩

/-- End-to-end instantiation of Theorem 4.4 on the sparse underdetermined linear system model
`F_MOP` for arbitrary $A \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, and starting point
$x_0 \in \mathbb{R}^n$ under the main Section 6 `SUMOPT` parameter schedule. -/
theorem sparseLinearSystemMOP_alg4_convergence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x0 : EuclideanSpace ℝ (Fin n)) :
    let seq := alg4Seq (sparseLinearSystemMOP A b) x0 sumoptEps sumoptDelta sumoptTBar
      (fun _ ↦ 1 / 2) (fun _ ↦ 2) (fun ν ↦ sumoptBacktracks (sumoptTBar ν) 2 (1 / 2))
      (10⁻¹ ^ 6) (1 / 100) (1 / 4)
    (∃ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop seq) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop seq →
        IsClarkeSubstationary (sparseLinearSystemMOP A b) xStar := by
  obtain ⟨_, htbar, _, heps_tend, _, hdel_tend, hbt⟩ := sumoptMainSchedule_properties
  have hδ : ∀ ν, 0 < sumoptDelta ν := fun ν ↦ by rw [sumoptDelta_def]; positivity
  refine ⟨alg4Seq_exists_clusterPt (standingAssumption_sparseLinearSystemMOP A b x0) hδ
      (by norm_num) (fun ν ↦ (htbar ν).1) (fun ν ↦ (htbar ν).2) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun ν ↦ (hbt ν).2.le) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩,
    fun xStar hclust ↦ alg4Seq_clusterPt_isClarkeSubstationary
      (standingAssumption_sparseLinearSystemMOP A b x0) hδ (by norm_num) (fun ν ↦ (htbar ν).1)
      (fun ν ↦ (htbar ν).2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun ν ↦ (hbt ν).2.le)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ heps_tend hdel_tend hclust⟩

end Papers.arxiv_2406_14905
