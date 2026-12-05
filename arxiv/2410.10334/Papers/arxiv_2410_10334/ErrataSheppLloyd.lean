module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_10334.LargestComponentLimit
public import Papers.arxiv_2410_10334.SheppLloydAnalytic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Machine-Checked Counterexamples for Shepp–Lloyd Errata (`arXiv:2410.10334v1`)

Formalizes compiling, genuine-carrier counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the Section 3 largest-component and Shepp–Lloyd errata in
Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`main.tex`, `arXiv:2410.10334v1`):

5. **`main.tex` L512 ($\sqrt{e}$ instead of $\sqrt{\pi}$ prefactor in $\mathcal{L}$ moments)**:
   `printedMomentL512`, `erratum_L512_moment_ne_limit`, and `erratum_L512_no_prob_measure_on_Ioo`
   show that `printedMomentL512 1` disagrees with the true first moment of
   `largestComponentLimitMeasure`, and that no probability measure on `(0, 1)` realizes
   `printedMomentL512 m` for all $m \ge 1$.
6. **`main.tex` L532–534 & L563 ($j = 1$ summand in `\label{express}` and upper squeeze)**:
   `erratum_L534_j_eq_one_false`, `erratum_L534_j_eq_one_false_at_half`, and
   `erratum_L563_false_at_exp_neg_four` show that the actual $j = 1$ term $(1 - x)(e^x - 1)$
   strictly exceeds $(1 - x)(e^x - e^{x/2})$ for every $x \in (0, 1)$ and that the unadjusted
   upper squeeze bound fails at `m = 1`, `x = exp (-4)`.

## Main declarations

* `Papers.arxiv_2410_10334.printedMomentL512`,
  `Papers.arxiv_2410_10334.erratum_L512_moment_lt_limit`,
  `Papers.arxiv_2410_10334.erratum_L512_moment_ne_limit`,
  `Papers.arxiv_2410_10334.erratum_L512_no_prob_measure_on_Ioo`.
* `Papers.arxiv_2410_10334.erratum_L534_j_eq_one_false`,
  `Papers.arxiv_2410_10334.erratum_L534_j_eq_one_false_at_half`,
  `Papers.arxiv_2410_10334.erratum_L563_false_at_exp_neg_four`.

## Source correspondence

Disproves literal compiled statements in `main.tex`
(`arXiv:2410.10334v1`) at lines L512, L532–534, and L563; companion repaired theorems are listed
in `README.md#formalization-notes`.

## Formalization Notes

See items 5 and 6 in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat Papers.arxiv_2410_10334 Topology

namespace Papers.arxiv_2410_10334

/-! ### 5. Erratum `main.tex` L512: $\sqrt{e}$ Prefactor in Largest-Component Moments -/

section ErratumL512

/-- Printed moment RHS from `main.tex` L512 with $\sqrt{e}$ in place of $\sqrt{\pi}$. -/
noncomputable def printedMomentL512 (m : ℕ) : ℝ :=
  (Real.sqrt (Real.exp 1) / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1)

/-- Definitional unfolding of `printedMomentL512`. -/
theorem printedMomentL512_def (m : ℕ) :
    printedMomentL512 m =
      (Real.sqrt (Real.exp 1) / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) := by
  rfl

private lemma integral_exp_neg_expIntegralE1_mul_pow_pos (m : ℕ) :
    0 < ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) := by
  have hγ := sheppLloydGamma_pos m
  rw [sheppLloydGamma_def] at hγ
  have hpre : 0 < Real.sqrt (Real.exp 1) / 2 := by positivity
  exact (mul_pos_iff.mp hγ).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hpre.not_gt)

private lemma printedMomentL512_eq_ratio_mul (m : ℕ) :
    printedMomentL512 m =
      (Real.sqrt (Real.exp 1 / Real.pi)) *
        ((Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1)) := by
  rw [printedMomentL512_def, Real.sqrt_div (Real.exp_pos 1).le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hpi, hG]

/-- For every `1 ≤ m`, `printedMomentL512 m` is strictly less than the true `m`-th moment of
`largestComponentLimitMeasure` on `(0, 1)`. -/
theorem erratum_L512_moment_lt_limit {m : ℕ} (hm : 1 ≤ m) :
    printedMomentL512 m < ∫ u in Set.Ioo (0 : ℝ) 1, u ^ m ∂largestComponentLimitMeasure := by
  rw [setIntegral_Ioo_pow_largestComponentLimitMeasure hm, printedMomentL512_def]
  have hsqrt_lt : Real.sqrt (Real.exp 1) < Real.sqrt Real.pi :=
    Real.sqrt_lt_sqrt (Real.exp_pos 1).le (Real.exp_one_lt_three.trans Real.pi_gt_three)
  have hG_pos : 0 < 2 * Real.Gamma ((m : ℝ) + 1 / 2) := by positivity
  have hint_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) :=
    integral_exp_neg_expIntegralE1_mul_pow_pos m
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsqrt_lt hG_pos) hint_pos

/-- **Counterexample to `main.tex` L512 (first moment)**: at `m = 1`, the printed RHS with
$\sqrt{e}$ disagrees with $\int_{(0, 1)} u^1 \, d\mathcal{L}(u)$. -/
theorem erratum_L512_moment_ne_limit :
    printedMomentL512 1 ≠ ∫ u in Set.Ioo (0 : ℝ) 1, u ^ 1 ∂largestComponentLimitMeasure :=
  (erratum_L512_moment_lt_limit le_rfl).ne

private lemma integral_pow_of_ae_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hcompl : ν (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (m : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ m) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_iff.mpr hcompl] with u hu
  rw [Real.norm_eq_abs, abs_pow, abs_of_pos hu.1]
  exact pow_le_one₀ hu.1.le hu.2.le

private lemma integral_exp_neg_mul_eq_tsum_of_ae_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hcompl : ν (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ u, Real.exp (-lam * u) ∂ν =
      ∑' m : ℕ, ((-lam) ^ m / (m ! : ℝ)) * ∫ u, u ^ m ∂ν := by
  let F : ℕ → ℝ → ℝ := fun m u ↦ ((-lam) ^ m / (m ! : ℝ)) * u ^ m
  have hF_sum (u : ℝ) : HasSum (fun m : ℕ ↦ F m u) (Real.exp (-lam * u)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-lam * u)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun m ↦ ?_
    dsimp only [F]
    rw [mul_pow]
    ring
  have hF_int (m : ℕ) : Integrable (F m) ν :=
    (integral_pow_of_ae_Ioo hcompl m).const_mul _
  have hF_norm : Summable fun m : ℕ ↦ ∫ u, ‖F m u‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial lam)
    calc ∫ u, ‖F m u‖ ∂ν
      _ ≤ ∫ _u : ℝ, lam ^ m / (m ! : ℝ) ∂ν := by
          refine integral_mono_ae (hF_int m).norm (integrable_const _) ?_
          filter_upwards [ae_iff.mpr hcompl] with u hu
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hlam,
            abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_pos hu.1]
          exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hlam m) (Nat.cast_nonneg _))
            (pow_le_one₀ hu.1.le hu.2.le)
      _ = lam ^ m / (m ! : ℝ) := by simp
  have hts := (integral_tsum_of_summable_integral_norm hF_int hF_norm).symm
  have hpt : (fun u : ℝ ↦ ∑' m : ℕ, F m u) = fun u : ℝ ↦ Real.exp (-lam * u) :=
    funext fun u ↦ (hF_sum u).tsum_eq
  rw [hpt] at hts
  rw [hts]
  exact tsum_congr fun m ↦ integral_const_mul _ _

private lemma summable_exp_series_moment_of_ae_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hcompl : ν (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable fun m : ℕ ↦ ((-lam) ^ m / (m ! : ℝ)) * ∫ u, u ^ m ∂ν := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial lam) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hlam,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hle : |∫ u, u ^ m ∂ν| ≤ 1 := by
    calc |∫ u, u ^ m ∂ν|
      _ ≤ ∫ u, |u ^ m| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u : ℝ ↦ u ^ m)
      _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂ν := by
          refine integral_mono_ae (integral_pow_of_ae_Ioo hcompl m).abs (integrable_const _) ?_
          filter_upwards [ae_iff.mpr hcompl] with u hu
          rw [abs_pow, abs_of_pos hu.1]
          exact pow_le_one₀ hu.1.le hu.2.le
      _ = 1 := by simp
  exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hlam m) (Nat.cast_nonneg _)) hle

/-- **Non-existence counterexample to `main.tex` L512**: no probability measure `μ` on `ℝ` with
`μ (Set.Ioo 0 1) = 1` has `m`-th moments equal to `printedMomentL512 m` for all `1 ≤ m`. -/
theorem erratum_L512_no_prob_measure_on_Ioo :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ (Set.Ioo (0 : ℝ) 1) = 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ m ∂μ = printedMomentL512 m := by
  rintro ⟨μ, hprob, hsupp, hmom⟩
  have hμ_compl : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := μ) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [hsupp, measure_univ] at hadd
    have hadd' : (1 : ℝ≥0∞) + μ (Set.Ioo (0 : ℝ) 1)ᶜ = 1 + 0 := by
      simpa only [add_zero] using hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'
  have hL_compl : largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := largestComponentLimitMeasure)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [largestComponentLimitMeasure_Ioo_eq_one, measure_univ] at hadd
    have hadd' : (1 : ℝ≥0∞) + largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 1 + 0 := by
      simpa only [add_zero] using hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'
  let c : ℝ := Real.sqrt (Real.exp 1 / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
  have hc_lt_one : c < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]
    exact Real.exp_one_lt_three.trans Real.pi_gt_three
  have hmom_all : ∀ m : ℕ, 1 ≤ m →
      ∫ u, u ^ m ∂μ = c * ∫ u, u ^ m ∂largestComponentLimitMeasure := fun m hm ↦ by
    have hae_μ : ∀ᵐ u ∂μ, u ∉ Set.Ioo (0 : ℝ) 1 → u ^ m = 0 := by
      filter_upwards [ae_iff.mpr hμ_compl] with u hu hnot
      exact absurd hu hnot
    have hae_L : ∀ᵐ u ∂largestComponentLimitMeasure, u ∉ Set.Ioo (0 : ℝ) 1 → u ^ m = 0 := by
      filter_upwards [ae_iff.mpr hL_compl] with u hu hnot
      exact absurd hu hnot
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hae_μ, hmom m hm,
      printedMomentL512_eq_ratio_mul m,
      ← setIntegral_Ioo_pow_largestComponentLimitMeasure hm,
      setIntegral_eq_integral_of_ae_compl_eq_zero hae_L]
  have hge : ∀ lam : ℝ, 0 ≤ lam → 1 - c ≤ ∫ u, Real.exp (-lam * u) ∂μ := fun lam hlam ↦ by
    have hsμ := summable_exp_series_moment_of_ae_Ioo hμ_compl hlam
    have hsL := summable_exp_series_moment_of_ae_Ioo hL_compl hlam
    have hzero_μ : ((-lam) ^ 0 / (0 ! : ℝ)) * ∫ u, u ^ 0 ∂μ = 1 := by
      simp [probReal_univ]
    have hzero_L : ((-lam) ^ 0 / (0 ! : ℝ)) * ∫ u, u ^ 0 ∂largestComponentLimitMeasure = 1 := by
      simp [probReal_univ]
    have hL_eq : 1 + ∑' k : ℕ, ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) *
          ∫ u, u ^ (k + 1) ∂largestComponentLimitMeasure =
        ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure := by
      rw [← hzero_L, ← hsL.tsum_eq_zero_add,
        ← integral_exp_neg_mul_eq_tsum_of_ae_Ioo hL_compl hlam]
    rw [integral_exp_neg_mul_eq_tsum_of_ae_Ioo hμ_compl hlam, hsμ.tsum_eq_zero_add]
    have htail :
        (∑' k : ℕ, ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) * ∫ u, u ^ (k + 1) ∂μ) =
          c * ∑' k : ℕ, ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) *
            ∫ u, u ^ (k + 1) ∂largestComponentLimitMeasure := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [hmom_all (k + 1) (Nat.succ_pos k)]
      ring
    rw [hzero_μ, htail]
    have heq_rhs :
        1 + c * ∑' k : ℕ, ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) *
            ∫ u, u ^ (k + 1) ∂largestComponentLimitMeasure =
          (1 - c) + c * (1 + ∑' k : ℕ, ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) *
            ∫ u, u ^ (k + 1) ∂largestComponentLimitMeasure) := by ring
    rw [heq_rhs, hL_eq]
    have hnn : 0 ≤ c * ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure :=
      mul_nonneg hc_pos.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    linarith
  have htend_zero : Tendsto (fun lam : ℝ ↦ ∫ u, Real.exp (-lam * u) ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦ by fun_prop)
      ((eventually_ge_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_) (integrable_const (1 : ℝ)) ?_
    · filter_upwards [ae_iff.mpr hμ_compl] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [hu.1]
    · filter_upwards [ae_iff.mpr hμ_compl] with u hu
      have hneg : Tendsto (fun lam : ℝ ↦ -lam * u) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hu.1
      exact Real.tendsto_exp_atBot.comp hneg
  have hle0 : 1 - c ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero
      ((eventually_ge_atTop (0 : ℝ)).mono fun lam hlam ↦ hge lam hlam)
  linarith

end ErratumL512

/-! ### 6. Erratum `main.tex` L532–534 & L563: `j = 1` Summand and Upper Squeeze -/

section ErratumL534

private lemma printed_express_j1_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (x / 2) * Real.exp (-(∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) - x / 2) *
        (1 - Real.exp (-x / 2)) =
      (1 - x) * (Real.exp x - Real.exp (x / 2)) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hlog : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
    simpa [one_div] using Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  have htail : (∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) = -Real.log (1 - x) - x := by
    have hsplit := hlog.summable.tsum_eq_zero_add
    rw [hlog.tsum_eq] at hsplit
    simp only [zero_add, pow_one, Nat.cast_one, div_one] at hsplit
    have htail' : (∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) =
        ∑' k : ℕ, x ^ (k + 1 + 1) / ((k + 1 + 1 : ℕ) : ℝ) := by
      refine tsum_congr fun k ↦ ?_
      ring_nf
    linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [htail, show -(-Real.log (1 - x) - x) - x / 2 = Real.log (1 - x) + x / 2 by ring,
    Real.exp_add, Real.exp_log h1x]
  have hsq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
    rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
  calc Real.exp (x / 2) * ((1 - x) * Real.exp (x / 2)) * (1 - Real.exp (-x / 2))
    _ = (1 - x) * (Real.exp (x / 2) * Real.exp (x / 2)) -
          (1 - x) * Real.exp (x / 2) * (Real.exp (x / 2) * Real.exp (-x / 2)) := by ring
    _ = (1 - x) * Real.exp x - (1 - x) * Real.exp (x / 2) * 1 := by rw [hsq, hinv]
    _ = (1 - x) * (Real.exp x - Real.exp (x / 2)) := by ring

/-- **Counterexample to `main.tex` L532–534 (general $x \in (0, 1)$)**: for every $m \ge 1$ and
$x \in (0, 1)$, the actual $j = 1$ contribution to `\label{express}` equals $(1 - x)(e^x - 1)$,
which strictly exceeds the printed $j = 1$ summand $(1 - x)(e^x - e^{x/2})$ (and hence the printed
series on L534 is strictly smaller than the left-hand side of `\label{express}`). -/
theorem erratum_L534_j_eq_one_false {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let actualTerm : ℝ :=
      ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
        ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x
    let printedTerm : ℝ :=
      ((1 : ℝ) ^ m) * Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) - x / 2) *
        (1 - Real.exp (-x / 2))
    let printedSeries : ℝ :=
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
          (∑ k ∈ Finset.Icc 1 (j + 1), x ^ k / (k : ℝ)) / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))
    actualTerm = (1 - x) * (Real.exp x - 1) ∧
      printedTerm = (1 - x) * (Real.exp x - Real.exp (x / 2)) ∧
      printedTerm < actualTerm ∧
      printedSeries < ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) *
        (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x := by
  have hmeas : MeasurableSet {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1} :=
    MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial
  have hact :
      ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
          ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
            ∂geomPermMeasure x =
        (1 - x) * (Real.exp x - 1) := by
    calc ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
          ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
            ∂geomPermMeasure x
      _ = ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
            (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x := by
          refine setIntegral_congr_fun hmeas fun p hp ↦ ?_
          rw [Set.mem_ofPred_eq] at hp
          rw [hp, Nat.cast_one, one_pow, one_mul]
      _ = (1 - x) * (Real.exp x - 1) := setIntegral_largestCycle_eq_one_geomPermMeasure hx
  have hpr :
      ((1 : ℝ) ^ m) * Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) - x / 2) *
          (1 - Real.exp (-x / 2)) =
        (1 - x) * (Real.exp x - Real.exp (x / 2)) := by
    rw [one_pow, one_mul, printed_express_j1_eq hx]
  have hlt_term : (1 - x) * (Real.exp x - Real.exp (x / 2)) < (1 - x) * (Real.exp x - 1) := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hexp : 1 < Real.exp (x / 2) := Real.one_lt_exp_iff.mpr (by linarith [hx.1])
    exact mul_lt_mul_of_pos_left (by linarith) h1x
  have hrem_pos : 0 < (1 - x) * (Real.exp (x / 2) - 1) :=
    mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hx.1])))
  have hlt_series :
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
            (∑ k ∈ Finset.Icc 1 (j + 1), x ^ k / (k : ℝ)) / 2) *
          (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) <
        ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x := by
    rw [integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express hm hx]
    have hcongr :
        (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
            (∑ k ∈ Finset.Icc 1 (j + 1), x ^ k / (k : ℝ)) / 2) *
          (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) =
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
            lambdaPartial (j + 1) x / 2) *
          (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) := by
      refine tsum_congr fun j ↦ ?_
      rw [lambdaPartial_def]
    rw [hcongr]
    linarith
  refine ⟨hact, hpr, ?_, hlt_series⟩
  rw [hact, hpr]
  exact hlt_term

/-- **Counterexample to `main.tex` L532–534 at `x = 1 / 2`**: specialization of
`erratum_L534_j_eq_one_false` to `x = 1 / 2`. -/
theorem erratum_L534_j_eq_one_false_at_half (m : ℕ) (hm : 1 ≤ m) :
    let x : ℝ := 1 / 2
    let actualTerm : ℝ :=
      ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
        ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x
    let printedTerm : ℝ :=
      ((1 : ℝ) ^ m) * Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) - x / 2) *
        (1 - Real.exp (-x / 2))
    actualTerm = (1 - x) * (Real.exp x - 1) ∧
      printedTerm = (1 - x) * (Real.exp x - Real.exp (x / 2)) ∧
      printedTerm < actualTerm := by
  have h := erratum_L534_j_eq_one_false hm (x := 1 / 2) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma expIntegralE1_seven_le : expIntegralE1 7 ≤ Real.exp (-7) / 7 := by
  rw [expIntegralE1_def,
    show Real.exp (-7) / 7 = 7⁻¹ * ∫ z in Set.Ioi (7 : ℝ), Real.exp (-z) by
      rw [integral_exp_neg_Ioi 7]; ring,
    ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_expIntegralE1 (by norm_num))
    ((integrableOn_exp_neg_Ioi 7).const_mul _) measurableSet_Ioi fun z hz ↦ ?_
  have hz7 : (7 : ℝ) < z := Set.mem_Ioi.mp hz
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hz7.le) (Real.exp_pos _).le

private lemma sheppLloydNode_one_lt_seven : sheppLloydNode 1 (Real.exp (-4)) < 7 := by
  let x : ℝ := Real.exp (-4)
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have h1 : expIntegralE1 7 < x ^ 2 / 2 := by
    have hexp8 : x ^ 2 = Real.exp (-8) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; norm_num
    have hexp7 : Real.exp (-7) = Real.exp 1 * Real.exp (-8) := by
      rw [← Real.exp_add]; norm_num
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h37 : Real.exp 1 / 7 < 1 / 2 := by linarith
    have he8_pos : 0 < Real.exp (-8) := Real.exp_pos _
    calc expIntegralE1 7 ≤ Real.exp (-7) / 7 := expIntegralE1_seven_le
      _ = (Real.exp 1 / 7) * Real.exp (-8) := by rw [hexp7]; ring
      _ < (1 / 2 : ℝ) * Real.exp (-8) := mul_lt_mul_of_pos_right h37 he8_pos
      _ = x ^ 2 / 2 := by rw [hexp8]; ring
  have h2 : x ^ 2 / 2 ≤ expIntegralE1 (sheppLloydNode 1 x) := by
    rw [expIntegralE1_sheppLloydNode hx, lambdaInf_sub_lambdaPartial 1 hx_abs]
    have hsumm := summable_pow_div_nat_add 1 hx_abs
    have hterm := hsumm.le_tsum 0 fun k _ ↦
      div_nonneg (pow_nonneg hx.1.le _) (Nat.cast_nonneg _)
    simpa [Nat.cast_ofNat] using hterm
  by_contra hge
  have hle : 7 ≤ sheppLloydNode 1 x := not_lt.mp hge
  have hanti := strictAntiOn_expIntegralE1.antitoneOn (by norm_num : (0 : ℝ) < 7)
    (sheppLloydNode_pos hx) hle
  linarith

private lemma sheppLloydPiece_eq (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ =
      2 * Real.exp (-(lambdaInf x - lambdaPartial (j + 1) x) / 2) -
        2 * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2) := by
  have hlt : sheppLloydNode j x < sheppLloydNode (j + 1) x := sheppLloydNode_lt_succ hx
  have hpos : 0 < sheppLloydNode j x := sheppLloydNode_pos hx
  have hderiv : ∀ v ∈ Set.uIcc (sheppLloydNode j x) (sheppLloydNode (j + 1) x),
      HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-expIntegralE1 t / 2))
        (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) v := fun v hv ↦ by
    rw [Set.uIcc_of_le hlt.le] at hv
    have hv_pos : 0 < v := hpos.trans_le hv.1
    have hf := (hasDerivAt_expIntegralE1 hv_pos).neg.div_const 2
    refine (hf.exp.const_mul 2).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hcont : ContinuousOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)
      (Set.uIcc (sheppLloydNode j x) (sheppLloydNode (j + 1) x)) := by
    rw [Set.uIcc_of_le hlt.le]
    have hcont_f : ContinuousOn expIntegralE1
        (Set.Icc (sheppLloydNode j x) (sheppLloydNode (j + 1) x)) := fun v hv ↦
      (hasDerivAt_expIntegralE1 (hpos.trans_le hv.1)).continuousAt.continuousWithinAt
    refine ((hcont_f.neg.div_const 2 |>.sub continuousOn_id).rexp).mul ?_
    exact continuousOn_inv₀.mono fun v hv ↦ (hpos.trans_le (Set.mem_Icc.mp hv).1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    expIntegralE1_sheppLloydNode hx, expIntegralE1_sheppLloydNode hx]

private lemma sum_range_pow_div_eq_lambdaPartial (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) = lambdaPartial N x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, lambdaPartial_succ]
    push_cast
    ring

private lemma hasSum_sheppLloydPiece_succ {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦
        ∫ v in sheppLloydNode (j + 1) x..sheppLloydNode (j + 2) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)
      (2 * (1 - Real.sqrt (1 - x) * Real.exp (x / 2))) := by
  let P : ℕ → ℝ := fun j ↦ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
    Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹
  let a : ℕ → ℝ := fun j ↦ 2 * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2)
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hlog : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (lambdaInf x) := by
    rw [lambdaInf_def]
    simpa [one_div] using Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  have hlam : Tendsto (fun N : ℕ ↦ lambdaPartial N x) atTop (𝓝 (lambdaInf x)) := by
    simpa [sum_range_pow_div_eq_lambdaPartial] using hlog.tendsto_sum_nat
  have ha_lim : Tendsto a atTop (𝓝 2) := by
    have hsub : Tendsto (fun N : ℕ ↦ lambdaInf x - lambdaPartial N x) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := lambdaInf x)).sub hlam
    have hinner : Tendsto (fun N : ℕ ↦ -(lambdaInf x - lambdaPartial N x) / 2)
        atTop (𝓝 0) := by
      simpa only [neg_zero, zero_div] using hsub.neg.div_const 2
    simpa [a] using ((Real.continuous_exp.tendsto 0).comp hinner).const_mul 2
  have hsum_P : HasSum P (2 - a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sheppLloydPieceIntegral_nonneg j hx)]
    have hfin (N : ℕ) : ∑ j ∈ Finset.range N, P j = a N - a 0 := by
      have hcongr : ∑ j ∈ Finset.range N, P j = ∑ j ∈ Finset.range N, (a (j + 1) - a j) :=
        Finset.sum_congr rfl fun j _ ↦ sheppLloydPiece_eq j hx
      rw [hcongr, Finset.sum_range_sub a N]
    exact (ha_lim.sub_const (a 0)).congr fun N ↦ (hfin N).symm
  have hsucc := (hasSum_nat_add_iff' 1).mpr hsum_P
  rw [Finset.sum_range_one] at hsucc
  have hP0 : P 0 = a 1 - a 0 := sheppLloydPiece_eq 0 hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have ha1 : a 1 = 2 * Real.sqrt (1 - x) * Real.exp (x / 2) := by
    dsimp only [a]
    rw [lambdaPartial_succ, lambdaPartial_zero, zero_add, pow_one, Nat.cast_one, div_one,
      lambdaInf_def,
      show -(-Real.log (1 - x) - x) / 2 = Real.log (1 - x) * (1 / 2) + x / 2 by ring,
      Real.exp_add, ← Real.rpow_def_of_pos h1x, ← Real.sqrt_eq_rpow]
    ring
  rw [hP0, show 2 - a 0 - (a 1 - a 0) = 2 * (1 - Real.sqrt (1 - x) * Real.exp (x / 2)) by
    rw [ha1]; ring] at hsucc
  exact hsucc

private lemma erratum_L563_lt_of_bounds {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hlogx : -Real.log x = 4) (hx_lt_16 : x < 1 / 16)
    (hexp_half_lb : 1 + x / 2 ≤ Real.exp (x / 2))
    (hexp_half_ub : Real.exp (x / 2) ≤ 32 / 31)
    (hsqrt_gt : (3 / 4 : ℝ) < Real.sqrt (1 - x))
    (hu1_lt : sheppLloydNode 1 x < 7) :
    sheppLloydUpper 1 x <
      (-Real.log x) ^ 1 * (1 - x) ^ (-(1 / 2 : ℝ)) *
        ∫ p, ((largestCycleLength p.2 : ℝ) ^ 1) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  let P : ℕ → ℝ := fun j ↦ ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
    Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹
  have hexp3 :=
    integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express3 (le_rfl : 1 ≤ 1) hx
  have hsqrt_cancel : (1 - x) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - x) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero]
  have h1x_pow : (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) = Real.sqrt (1 - x) := by
    rw [Real.sqrt_eq_rpow]
    calc (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x)
      _ = (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 - x) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add h1x _ _).symm
      _ = (1 - x) ^ (1 / 2 : ℝ) := by norm_num
  let rem : ℝ := 4 * Real.sqrt (1 - x) * (Real.exp (x / 2) - 1)
  have hval_eq :
      (-Real.log x) ^ 1 * (1 - x) ^ (-(1 / 2 : ℝ)) *
          ∫ p, ((largestCycleLength p.2 : ℝ) ^ 1) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
            ∂geomPermMeasure x =
        rem + (Real.exp (x / 2) / 2) * ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) * 4) * P j := by
    rw [hexp3, pow_one, hlogx, mul_add, ← tsum_mul_left, ← tsum_mul_left]
    have hrem : 4 * (1 - x) ^ (-(1 / 2 : ℝ)) * ((1 - x) * (Real.exp (x / 2) - 1)) = rem := by
      dsimp only [rem]
      calc 4 * (1 - x) ^ (-(1 / 2 : ℝ)) * ((1 - x) * (Real.exp (x / 2) - 1))
        _ = 4 * ((1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x)) * (Real.exp (x / 2) - 1) := by ring
        _ = 4 * Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) := by rw [h1x_pow]
    have hterm_eq : ∀ j : ℕ,
        4 * (1 - x) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (x / 2) * Real.sqrt (1 - x) / 2 *
              (((j + 1 : ℕ) : ℝ) ^ 1 * P j)) =
          (Real.exp (x / 2) / 2) * ((((j + 1 : ℕ) : ℝ) * 4) * P j) := fun j ↦ by
      calc 4 * (1 - x) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (x / 2) * Real.sqrt (1 - x) / 2 * (((j + 1 : ℕ) : ℝ) ^ 1 * P j))
        _ = (Real.exp (x / 2) / 2) * ((1 - x) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - x)) *
              ((((j + 1 : ℕ) : ℝ) * 4) * P j) := by rw [pow_one]; ring
        _ = (Real.exp (x / 2) / 2) * ((((j + 1 : ℕ) : ℝ) * 4) * P j) := by
            rw [hsqrt_cancel, mul_one]
    rw [hrem, tsum_congr hterm_eq, tsum_mul_left]
  have hU_summ : Summable (fun j : ℕ ↦ (sheppLloydNode (j + 1) x) ^ 1 * P j) :=
    summable_sheppLloydUpper (le_rfl : 1 ≤ 1) hx
  have hV_summ : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * 4) * P j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity)
      (sheppLloydPieceIntegral_nonneg j hx)) (fun j ↦ ?_) hU_summ
    have hhi := (sheppLloydNode_le_node_succ (j := j) hx).2
    have hneg : -((j + 1 : ℕ) : ℝ) * Real.log x = ((j + 1 : ℕ) : ℝ) * (-Real.log x) := by ring
    rw [hneg, hlogx] at hhi
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right hhi (sheppLloydPieceIntegral_nonneg j hx)
  have hV_split := hV_summ.tsum_eq_zero_add
  have hU_split := hU_summ.tsum_eq_zero_add
  have hU_tail_summ : Summable (fun j : ℕ ↦ sheppLloydNode (j + 2) x * P (j + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hU_summ
    simpa only [pow_one] using h
  have hV_tail_summ : Summable (fun j : ℕ ↦ (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1)) :=
    (summable_nat_add_iff 1).mpr hV_summ
  have hP0_eq : P 0 = 2 * Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) := by
    dsimp only [P]
    rw [sheppLloydPiece_eq 0 hx, lambdaPartial_zero, lambdaPartial_succ, lambdaPartial_zero,
      zero_add, pow_one, Nat.cast_one, div_one, sub_zero, lambdaInf_def]
    have hsq1 : Real.exp (-(-Real.log (1 - x)) / 2) = Real.sqrt (1 - x) := by
      rw [neg_neg, show Real.log (1 - x) / 2 = Real.log (1 - x) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos h1x, ← Real.sqrt_eq_rpow]
    have hsq2 :
        Real.exp (-(-Real.log (1 - x) - x) / 2) = Real.sqrt (1 - x) * Real.exp (x / 2) := by
      rw [show -(-Real.log (1 - x) - x) / 2 = Real.log (1 - x) * (1 / 2) + x / 2 by ring,
        Real.exp_add, ← Real.rpow_def_of_pos h1x, ← Real.sqrt_eq_rpow]
    rw [hsq1, hsq2]; ring
  have hhead : (21 / 62 : ℝ) * x <
      (rem + (Real.exp (x / 2) / 2) * ((((0 + 1 : ℕ) : ℝ) * 4) * P 0)) -
        (Real.exp (x / 2) / 2) * ((sheppLloydNode 1 x) ^ 1 * P 0) := by
    have hfac :
        (rem + (Real.exp (x / 2) / 2) * ((((0 + 1 : ℕ) : ℝ) * 4) * P 0)) -
            (Real.exp (x / 2) / 2) * ((sheppLloydNode 1 x) ^ 1 * P 0) =
          Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) *
            (4 + (4 - sheppLloydNode 1 x) * Real.exp (x / 2)) := by
      dsimp only [rem]
      rw [hP0_eq]
      simp only [zero_add, Nat.cast_one, one_mul, pow_one]
      ring
    rw [hfac]
    have hexp_pos : 0 < Real.exp (x / 2) - 1 := by linarith [hx.1]
    have h4_gt : (28 / 31 : ℝ) < 4 + (4 - sheppLloydNode 1 x) * Real.exp (x / 2) := by
      have hu_diff : (-3 : ℝ) < 4 - sheppLloydNode 1 x := by linarith
      have h1 : (-3 : ℝ) * Real.exp (x / 2) < (4 - sheppLloydNode 1 x) * Real.exp (x / 2) :=
        mul_lt_mul_of_pos_right hu_diff (Real.exp_pos _)
      have h2 : (-3 : ℝ) * (32 / 31) ≤ (-3 : ℝ) * Real.exp (x / 2) := by linarith
      linarith
    calc (21 / 62 : ℝ) * x = (3 / 4 : ℝ) * (x / 2) * (28 / 31) := by ring
      _ ≤ (3 / 4 : ℝ) * (Real.exp (x / 2) - 1) * (28 / 31) := by
          gcongr; linarith
      _ < Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) *
            (4 + (4 - sheppLloydNode 1 x) * Real.exp (x / 2)) := by
          have hstep1 : (3 / 4 : ℝ) * (Real.exp (x / 2) - 1) * (28 / 31) <
              Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) * (28 / 31) := by
            have hc1 : (0 : ℝ) < (Real.exp (x / 2) - 1) * (28 / 31) := by positivity
            calc (3 / 4 : ℝ) * (Real.exp (x / 2) - 1) * (28 / 31)
              _ = (3 / 4 : ℝ) * ((Real.exp (x / 2) - 1) * (28 / 31)) := by ring
              _ < Real.sqrt (1 - x) * ((Real.exp (x / 2) - 1) * (28 / 31)) :=
                  mul_lt_mul_of_pos_right hsqrt_gt hc1
              _ = Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) * (28 / 31) := by ring
          have hstep2 : Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) * (28 / 31) <
              Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) *
                (4 + (4 - sheppLloydNode 1 x) * Real.exp (x / 2)) := by
            have hc2 : 0 < Real.sqrt (1 - x) * (Real.exp (x / 2) - 1) := by positivity
            exact mul_lt_mul_of_pos_left h4_gt hc2
          exact hstep1.trans hstep2
  have hP_succ_sum := hasSum_sheppLloydPiece_succ hx
  have htail_le : (Real.exp (x / 2) / 2) *
        (∑' j : ℕ, sheppLloydNode (j + 2) x * P (j + 1) -
          ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1)) ≤ (8 / 31 : ℝ) * x := by
    have hsub_tsum : ∑' j : ℕ, sheppLloydNode (j + 2) x * P (j + 1) -
          ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1) =
        ∑' j : ℕ, (sheppLloydNode (j + 2) x - ((j + 2 : ℕ) : ℝ) * 4) * P (j + 1) := by
      rw [← hU_tail_summ.tsum_sub hV_tail_summ]
      refine tsum_congr fun j ↦ by ring
    have h4_summ : Summable (fun j : ℕ ↦ 4 * P (j + 1)) :=
      (hP_succ_sum.summable.mul_left 4)
    have hterm_le : ∑' j : ℕ, (sheppLloydNode (j + 2) x - ((j + 2 : ℕ) : ℝ) * 4) * P (j + 1) ≤
        ∑' j : ℕ, 4 * P (j + 1) := by
      refine ((hU_tail_summ.sub hV_tail_summ).tsum_le_tsum (fun j ↦ ?_) h4_summ).trans_eq' ?_
      · rw [← sub_mul]
        have hdiff : sheppLloydNode (j + 2) x - ((j + 2 : ℕ) : ℝ) * 4 ≤ 4 := by
          have hup := sheppLloydNode_le_neg_succ_mul_log (j := j + 2) hx
          have hneg : -((j + 2 + 1 : ℕ) : ℝ) * Real.log x =
              ((j + 2 + 1 : ℕ) : ℝ) * (-Real.log x) := by ring
          rw [hneg, hlogx] at hup
          push_cast at hup ⊢
          linarith
        exact mul_le_mul_of_nonneg_right hdiff (sheppLloydPieceIntegral_nonneg (j + 1) hx)
      · refine tsum_congr fun j ↦ by ring
    have h4_eq : ∑' j : ℕ, 4 * P (j + 1) = 8 * (1 - Real.sqrt (1 - x) * Real.exp (x / 2)) := by
      rw [tsum_mul_left, hP_succ_sum.tsum_eq]
      ring
    have hsqrt_lb : 1 - x ^ 2 ≤ Real.sqrt (1 - x) * Real.exp (x / 2) := by
      have hexpx : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hprod : 1 - x ^ 2 ≤ (1 - x) * Real.exp x := by
        calc 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
          _ ≤ (1 - x) * Real.exp x := mul_le_mul_of_nonneg_left hexpx h1x.le
      have h1x2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1x2_le1 : 1 - x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hsq_self : (1 - x ^ 2) ^ 2 ≤ 1 - x ^ 2 := by nlinarith
      have hsq_le : (1 - x ^ 2) ^ 2 ≤ (1 - x) * Real.exp x := hsq_self.trans hprod
      have hrt : 1 - x ^ 2 ≤ Real.sqrt ((1 - x) * Real.exp x) := by
        rw [← Real.sqrt_sq h1x2_nn]
        exact Real.sqrt_le_sqrt hsq_le
      have hsq_split :
          Real.sqrt ((1 - x) * Real.exp x) = Real.sqrt (1 - x) * Real.exp (x / 2) := by
        rw [Real.sqrt_mul h1x.le, Real.sqrt_eq_rpow (Real.exp x), ← Real.exp_mul,
          show x * (1 / 2 : ℝ) = x / 2 by ring]
      linarith
    calc (Real.exp (x / 2) / 2) *
          (∑' j : ℕ, sheppLloydNode (j + 2) x * P (j + 1) -
            ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1))
      _ = (Real.exp (x / 2) / 2) *
            ∑' j : ℕ, (sheppLloydNode (j + 2) x - ((j + 2 : ℕ) : ℝ) * 4) * P (j + 1) := by
          rw [hsub_tsum]
      _ ≤ (Real.exp (x / 2) / 2) * ∑' j : ℕ, 4 * P (j + 1) :=
          mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = 4 * Real.exp (x / 2) * (1 - Real.sqrt (1 - x) * Real.exp (x / 2)) := by
          rw [h4_eq]; ring
      _ ≤ 4 * Real.exp (x / 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hsqrt_lb]) (by positivity)
      _ ≤ 4 * (32 / 31) * ((1 / 16) * x) := by
          have hxsq : x ^ 2 ≤ (1 / 16 : ℝ) * x := by nlinarith [hx.1]
          gcongr
      _ = (8 / 31 : ℝ) * x := by ring
  rw [hval_eq, sheppLloydUpper_def, hV_split, hU_split]
  have hsplit1 :
      (rem + (Real.exp (x / 2) / 2) * ((((0 + 1 : ℕ) : ℝ) * 4) * P 0 +
        ∑' j : ℕ, (((j + 1 + 1 : ℕ) : ℝ) * 4) * P (j + 1))) -
      (Real.exp (x / 2) / 2) * ((sheppLloydNode (0 + 1) x) ^ 1 * P 0 +
        ∑' j : ℕ, (sheppLloydNode (j + 1 + 1) x) ^ 1 * P (j + 1)) =
      ((rem + (Real.exp (x / 2) / 2) * ((((0 + 1 : ℕ) : ℝ) * 4) * P 0)) -
        (Real.exp (x / 2) / 2) * ((sheppLloydNode 1 x) ^ 1 * P 0)) -
      (Real.exp (x / 2) / 2) *
        (∑' j : ℕ, sheppLloydNode (j + 2) x * P (j + 1) -
          ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1)) := by
    have hcongr1 : ∑' j : ℕ, (sheppLloydNode (j + 1 + 1) x) ^ 1 * P (j + 1) =
        ∑' j : ℕ, sheppLloydNode (j + 2) x * P (j + 1) :=
      tsum_congr fun j ↦ by rw [pow_one]
    have hcongr2 : ∑' j : ℕ, ((((j + 1 + 1 : ℕ) : ℝ) * 4) * P (j + 1)) =
        ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) * 4) * P (j + 1) := rfl
    rw [hcongr1, hcongr2]
    ring
  have hdiff_pos : 0 <
      (rem + (Real.exp (x / 2) / 2) * ((((0 + 1 : ℕ) : ℝ) * 4) * P 0 +
        ∑' j : ℕ, (((j + 1 + 1 : ℕ) : ℝ) * 4) * P (j + 1))) -
      (Real.exp (x / 2) / 2) * ((sheppLloydNode (0 + 1) x) ^ 1 * P 0 +
        ∑' j : ℕ, (sheppLloydNode (j + 1 + 1) x) ^ 1 * P (j + 1)) := by
    rw [hsplit1]
    linarith [hx.1]
  linarith

/-- **Counterexample to `main.tex` L563**: at `m = 1` and `x = Real.exp (-4)`, the unadjusted
upper squeeze inequality `(-Real.log x)^m * (1 - x)^(-1/2) * E[L(Π_x)^m 2^{-c_{-1}}]
≤ sheppLloydUpper m x` fails (`sheppLloydUpper 1 (exp (-4))` is strictly smaller). -/
theorem erratum_L563_false_at_exp_neg_four :
    let x : ℝ := Real.exp (-4)
    let val : ℝ := (-Real.log x) ^ 1 * (1 - x) ^ (-(1 / 2 : ℝ)) *
      ∫ p, ((largestCycleLength p.2 : ℝ) ^ 1) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x
    ¬ val ≤ sheppLloydUpper 1 x ∧ sheppLloydUpper 1 x < val := by
  let x : ℝ := Real.exp (-4)
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hlogx : -Real.log x = 4 := by dsimp only [x]; simp
  have hx_lt_16 : x < 1 / 16 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have he4 : (16 : ℝ) < Real.exp 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he2 zero_le_two (by decide)
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    dsimp only [x]
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 4) (by norm_num)]
    linarith
  have hexp_half_lb : 1 + x / 2 ≤ Real.exp (x / 2) := by
    have h := Real.add_one_le_exp (x / 2)
    linarith
  have hexp_half_ub : Real.exp (x / 2) ≤ 32 / 31 := by
    have hneg : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
      have h := Real.add_one_le_exp (-(x / 2))
      linarith
    have hpos_lhs : (31 / 32 : ℝ) < 1 - x / 2 := by linarith
    have hexp_inv : Real.exp (x / 2) = (Real.exp (-(x / 2)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hexp_inv]
    calc (Real.exp (-(x / 2)))⁻¹ ≤ (1 - x / 2)⁻¹ := inv_anti₀ (by linarith) hneg
      _ ≤ (31 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos_lhs.le
      _ = 32 / 31 := by norm_num
  have hsqrt_gt : (3 / 4 : ℝ) < Real.sqrt (1 - x) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hlt_val := erratum_L563_lt_of_bounds hx hlogx hx_lt_16 hexp_half_lb hexp_half_ub
    hsqrt_gt sheppLloydNode_one_lt_seven
  exact ⟨not_le.mpr hlt_val, hlt_val⟩

end ErratumL534

end Papers.arxiv_2410_10334
