module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Median Bridges

Formalization of the concentration inequalities stated in Section 2 and Appendices A–B of
Caragiannis and Homrighausen, *"Estimating the Expected Social Welfare and Cost of Random Serial
Dictatorship"* (`arXiv:2405.14316`), together with majority-count lemmas for `Cslib.median`.
The reverse Chernoff bound (`lem:reverse-chernoff`) is proved in
`Papers.arxiv_2405_14316.ReverseChernoff`.

## Main results

* `Papers.arxiv_2405_14316.bernstein_inequality`: Bernstein inequality
  (`lem:bernstein_inequality`, `main.tex:177-183`).
* `Papers.arxiv_2405_14316.bhatia_davis_inequality`: Bhatia–Davis variance bound
  (`lem:bhatia_davis_inequality`, `main.tex:187-192`), recalling
  `ProbabilityTheory.variance_le_sub_mul_sub`.
* `Papers.arxiv_2405_14316.chebyshev_cantelli_sq` and `chebyshev_cantelli`: Chebyshev–Cantelli
  one-sided inequality (`lem:chebyshev-cantelli`, `main.tex:196-202`), together with
  `chebyshev_cantelli_counterexample_zero_var` showing that `0 < variance X μ` is necessary for the
  `t * σ` formulation.
* `Papers.arxiv_2405_14316.chernoff_upper_bound` and `chernoff_upper_bound_le`: multiplicative
  Chernoff bound (`lem:chernoff`, `main.tex:204-210`).
* `Papers.arxiv_2405_14316.hoeffding_inequality`: Hoeffding inequality
  (`lem:hoeffding`, `main.tex:573-576`).
* `Papers.arxiv_2405_14316.chebyshev_inequality`: Chebyshev inequality
  (`lem:chebyshev`, `main.tex:636-642`), recalling `ProbabilityTheory.meas_ge_le_variance_div_sq`.
* `Papers.arxiv_2405_14316.median_ge_card_ge` and `median_le_card_ge`: majority-count bridges
  for `Cslib.median`.
-/

public section

namespace Papers.arxiv_2405_14316

open Finset MeasureTheory ProbabilityTheory

/-! ### Elementary Exponential Bound for Bernstein -/

private lemma two_mul_three_pow_le_factorial (m : ℕ) : 2 * 3 ^ m ≤ (m + 2).factorial := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc 2 * 3 ^ (m + 1) = 3 * (2 * 3 ^ m) := by ring
      _ ≤ (m + 3) * (m + 2).factorial := Nat.mul_le_mul (by omega) ih
      _ = (m + 3).factorial := (Nat.factorial_succ (m + 2)).symm

private lemma exp_le_one_add_add_sq_div {u c : ℝ} (hu : |u| ≤ c) (hc : c < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c / 3)) := by
  have hc0 : 0 ≤ c := (abs_nonneg u).trans hu
  have h1c : 0 < 1 - c / 3 := by linarith
  have hexp : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
  have htail :
      HasSum (fun m : ℕ ↦ u ^ (m + 2) / ((m + 2).factorial : ℝ)) (Real.exp u - (1 + u)) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) 2).mpr hexp
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] using hshift
  have hgeom : HasSum (fun m : ℕ ↦ (u ^ 2 / 2) * (c / 3) ^ m)
      ((u ^ 2 / 2) * (1 - c / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left (u ^ 2 / 2)
  have hle : Real.exp u - (1 + u) ≤ (u ^ 2 / 2) * (1 - c / 3)⁻¹ := by
    refine hasSum_le (fun m ↦ ?_) htail hgeom
    have hfac : (0 : ℝ) < ((m + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_ge : (2 : ℝ) * 3 ^ m ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial m
    calc u ^ (m + 2) / ((m + 2).factorial : ℝ)
        ≤ |u ^ (m + 2)| / ((m + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) hfac.le
      _ = u ^ 2 * |u| ^ m / ((m + 2).factorial : ℝ) := by
          rw [abs_pow, pow_add, sq_abs, mul_comm (|u| ^ m)]
      _ ≤ u ^ 2 * c ^ m / ((2 : ℝ) * 3 ^ m) := by
          refine div_le_div₀ (by positivity) (by gcongr) (by positivity) hfac_ge
      _ = (u ^ 2 / 2) * (c / 3) ^ m := by
          rw [div_pow]
          ring
  have heq : (u ^ 2 / 2) * (1 - c / 3)⁻¹ = u ^ 2 / (2 * (1 - c / 3)) := by
    field_simp
  linarith

/-! ### Lemma 1: Bernstein Inequality (`lem:bernstein_inequality`) -/

private lemma bernstein_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {α t : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ α)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hα : 0 ≤ α) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i : Fin k, X i ω} ≤
      Real.exp (-(3 * t ^ 2 / (6 * ∑ i : Fin k, variance (X i) μ + 2 * α * t))) := by
  set V := ∑ i : Fin k, variance (X i) μ
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [measureReal_le_one]
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · have hzero : ∀ i : Fin k, X i =ᵐ[μ] 0 := by
      intro i
      have hvi : variance (X i) μ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ variance_nonneg (X j) μ).mp hV0.symm i
          (Finset.mem_univ i)
      have hmem : MemLp (X i) 2 μ :=
        memLp_of_bounded (hbound i |>.mono fun ω hω ↦ abs_le.mp hω)
          (hmeas i).aestronglyMeasurable 2
      have hsq : ∫ ω, (X i ω) ^ 2 ∂μ = 0 := by
        have hveq := variance_eq_sub hmem
        rw [hvi, hmean i] at hveq
        simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hveq
        exact hveq.symm
      have hae : (fun ω ↦ (X i ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg _) hmem.integrable_sq).mp
          hsq
      filter_upwards [hae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hsum_ae : (fun ω ↦ ∑ i : Fin k, X i ω) =ᵐ[μ] 0 := by
      filter_upwards [ae_all_iff.mpr hzero] with ω hω
      exact Finset.sum_eq_zero fun i _ ↦ hω i
    have hnull : μ {ω | t ≤ ∑ i : Fin k, X i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hsum_ae
      change ∑ i : Fin k, X i ω ≠ 0
      exact ne_of_gt (ht_pos.trans_le hω)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · set lam := t / (V + α * t / 3)
    have hden_pos : 0 < V + α * t / 3 := by positivity
    have hlam_pos : 0 < lam := div_pos ht_pos hden_pos
    have hlam_alpha_lt : lam * α < 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      linarith
    have hmgf_le : ∀ i : Fin k,
        mgf (X i) μ lam ≤ Real.exp (lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3))) := by
      intro i
      have hmem : MemLp (X i) 2 μ :=
        memLp_of_bounded (hbound i |>.mono fun ω hω ↦ abs_le.mp hω)
          (hmeas i).aestronglyMeasurable 2
      have hIntExp : Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ := by
        refine (integrable_const (Real.exp (lam * α))).mono'
          ((hmeas i).const_mul lam |>.exp.aestronglyMeasurable) ?_
        filter_upwards [hbound i] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hω) hlam_pos.le)
      have hInt1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
      have hIntX : Integrable (fun ω ↦ lam * X i ω) μ := (hmem.integrable one_le_two).const_mul lam
      have hInt1X : Integrable (fun ω ↦ (1 : ℝ) + lam * X i ω) μ := hInt1.add hIntX
      have hIntSq : Integrable (fun ω ↦ (lam * X i ω) ^ 2 / (2 * (1 - lam * α / 3))) μ := by
        have : (fun ω ↦ (lam * X i ω) ^ 2 / (2 * (1 - lam * α / 3))) =
            fun ω ↦ (lam ^ 2 / (2 * (1 - lam * α / 3))) * (X i ω) ^ 2 := by
          ext ω; ring
        rw [this]
        exact hmem.integrable_sq.const_mul _
      have hpt : ∀ᵐ ω ∂μ, Real.exp (lam * X i ω) ≤
          1 + lam * X i ω + (lam * X i ω) ^ 2 / (2 * (1 - lam * α / 3)) := by
        filter_upwards [hbound i] with ω hω
        refine exp_le_one_add_add_sq_div ?_ hlam_alpha_lt
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_left hω hlam_pos.le
      have hvar_eq : ∫ ω, (X i ω) ^ 2 ∂μ = variance (X i) μ := by
        rw [variance_eq_sub hmem, hmean i]
        simp
      have hint_le : mgf (X i) μ lam ≤
          1 + lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3)) := by
        unfold mgf
        calc ∫ ω, Real.exp (lam * X i ω) ∂μ
            ≤ ∫ ω, (1 + lam * X i ω + (lam * X i ω) ^ 2 / (2 * (1 - lam * α / 3))) ∂μ :=
              integral_mono_ae hIntExp (hInt1X.add hIntSq) hpt
          _ = (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ ω, lam * X i ω ∂μ) +
                ∫ ω, (lam ^ 2 / (2 * (1 - lam * α / 3))) * (X i ω) ^ 2 ∂μ := by
              rw [integral_add hInt1X hIntSq, integral_add hInt1 hIntX]
              congr 1
              refine integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
          _ = 1 + lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3)) := by
              rw [integral_const, probReal_univ, one_smul, integral_const_mul, hmean i, mul_zero,
                add_zero, integral_const_mul, hvar_eq]
              ring
      have hadd := Real.add_one_le_exp (lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3)))
      linarith
    have hIntSum : Integrable (fun ω ↦ Real.exp (lam * ∑ i : Fin k, X i ω)) μ := by
      refine (integrable_const (Real.exp (lam * (k * α)))).mono' ?_ ?_
      · exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i).const_mul
          lam).exp.aestronglyMeasurable
      · filter_upwards [ae_all_iff.mpr hbound] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam_pos.le)
        calc ∑ i : Fin k, X i ω ≤ ∑ i : Fin k, |X i ω| :=
              Finset.sum_le_sum fun i _ ↦ le_abs_self _
          _ ≤ ∑ _i : Fin k, α := Finset.sum_le_sum fun i _ ↦ hω i
          _ = k * α := by simp
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i : Fin k, X i ω)
      t hlam_pos.le hIntSum
    have hsum_eq : (fun ω ↦ ∑ i : Fin k, X i ω) = ∑ i : Fin k, X i := by
      ext ω; simp
    have hprod : mgf (fun ω ↦ ∑ i : Fin k, X i ω) μ lam = ∏ i : Fin k, mgf (X i) μ lam := by
      rw [hsum_eq]
      exact hindep.mgf_sum hmeas Finset.univ
    have hprod_le : ∏ i : Fin k, mgf (X i) μ lam ≤
        Real.exp (lam ^ 2 * V / (2 * (1 - lam * α / 3))) := by
      calc ∏ i : Fin k, mgf (X i) μ lam
          ≤ ∏ i : Fin k, Real.exp (lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3))) := by
            gcongr with i
            · exact fun i _ ↦ mgf_nonneg
            · exact hmgf_le i
        _ = Real.exp (∑ i : Fin k, lam ^ 2 * variance (X i) μ / (2 * (1 - lam * α / 3))) := by
            rw [Real.exp_sum]
        _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * α / 3))) := by
            congr 1
            rw [← Finset.sum_div, ← Finset.mul_sum]
    have halg : -lam * t + lam ^ 2 * V / (2 * (1 - lam * α / 3)) =
        -(3 * t ^ 2 / (6 * V + 2 * α * t)) := by
      have h1 : 1 - lam * α / 3 ≠ 0 := by linarith
      have h2 : 6 * V + 2 * α * t ≠ 0 := by positivity
      dsimp only [lam] at h1 ⊢
      field_simp
      ring
    calc μ.real {ω | t ≤ ∑ i : Fin k, X i ω}
        ≤ Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i : Fin k, X i ω) μ lam := hmarkov
      _ ≤ Real.exp (-lam * t) * Real.exp (lam ^ 2 * V / (2 * (1 - lam * α / 3))) := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-lam * t + lam ^ 2 * V / (2 * (1 - lam * α / 3))) := (Real.exp_add _ _).symm
      _ = Real.exp (-(3 * t ^ 2 / (6 * V + 2 * α * t))) := by rw [halg]

/-- **Bernstein inequality** (`lem:bernstein_inequality`, `main.tex:177-183`): for independent
mean-zero random variables `X₁, …, Xₖ` with `|Xᵢ| ≤ α` a.e. and `t ≥ 0`,
`Pr[|∑ Xᵢ| ≥ t] ≤ 2 exp(-3 t² / (6 ∑ Var(Xᵢ) + 2 α t))`. -/
theorem bernstein_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {α t : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ α)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hα : 0 ≤ α) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i : Fin k, X i ω|} ≤
      2 * Real.exp (-(3 * t ^ 2 / (6 * ∑ i : Fin k, variance (X i) μ + 2 * α * t))) := by
  have hsub : {ω | t ≤ |∑ i : Fin k, X i ω|} ⊆
      {ω | t ≤ ∑ i : Fin k, X i ω} ∪ {ω | t ≤ ∑ i : Fin k, -X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2)
  have h1 := bernstein_upper_tail hindep hmeas hbound hmean hα ht
  have hindep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hmeas_neg : ∀ i, Measurable (fun ω ↦ -X i ω) := fun i ↦ (hmeas i).neg
  have hbound_neg : ∀ i, ∀ᵐ ω ∂μ, |-X i ω| ≤ α := fun i ↦
    (hbound i).mono fun ω hω ↦ by simpa only [abs_neg] using hω
  have hmean_neg : ∀ i, ∫ ω, -X i ω ∂μ = 0 := fun i ↦ by rw [integral_neg, hmean i, neg_zero]
  have h2 := bernstein_upper_tail hindep_neg hmeas_neg hbound_neg hmean_neg hα ht
  have hvar_neg : ∀ i, variance (fun ω ↦ -X i ω) μ = variance (X i) μ := fun i ↦ by
    change variance (-X i) μ = variance (X i) μ
    exact variance_neg
  simp only [hvar_neg] at h2
  calc μ.real {ω | t ≤ |∑ i : Fin k, X i ω|}
      ≤ μ.real ({ω | t ≤ ∑ i : Fin k, X i ω} ∪ {ω | t ≤ ∑ i : Fin k, -X i ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i : Fin k, X i ω} + μ.real {ω | t ≤ ∑ i : Fin k, -X i ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(3 * t ^ 2 / (6 * ∑ i : Fin k, variance (X i) μ + 2 * α * t))) := by
        linarith

/-! ### Lemma 2: Bhatia–Davis Inequality (`lem:bhatia_davis_inequality`) -/

/-- **Bhatia–Davis inequality** (`lem:bhatia_davis_inequality`, `main.tex:187-192`), directly
recalling Mathlib's `ProbabilityTheory.variance_le_sub_mul_sub`. -/
theorem bhatia_davis_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {X : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    variance X μ ≤ (b - μ[X]) * (μ[X] - a) :=
  ProbabilityTheory.variance_le_sub_mul_sub h hX

/-! ### Lemma 3: Chebyshev–Cantelli Inequality (`lem:chebyshev-cantelli`) -/

/-- Unconditional Chebyshev–Cantelli inequality in additive threshold form: valid for all
`a > 0` regardless of whether `variance X μ = 0`. -/
theorem chebyshev_cantelli_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ X ω - μ[X]} ≤ variance X μ / (variance X μ + a ^ 2) := by
  set v := variance X μ
  have hv_nn : 0 ≤ v := variance_nonneg X μ
  set u := v / a
  have hu_nn : 0 ≤ u := div_nonneg hv_nn ha.le
  have hau_pos : 0 < a + u := by linarith
  have hY_mem : MemLp (fun ω ↦ X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
  have hY_int : Integrable (fun ω ↦ X ω - μ[X]) μ := hY_mem.integrable one_le_two
  have hY_mean : ∫ ω, (X ω - μ[X]) ∂μ = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hY_sq : ∫ ω, (X ω - μ[X]) ^ 2 ∂μ = v := by
    dsimp only [v]
    exact (variance_eq_integral hX.aemeasurable).symm
  have hYu_sq_int : Integrable (fun ω ↦ (X ω - μ[X] + u) ^ 2) μ :=
    (hY_mem.add (memLp_const u)).integrable_sq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all μ fun ω ↦ sq_nonneg (X ω - μ[X] + u)) hYu_sq_int ((a + u) ^ 2)
  have hsub : {ω | a ≤ X ω - μ[X]} ⊆ {ω | (a + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ hau_pos.le (by linarith) 2
  have hmean_sq : ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ = v + u ^ 2 := by
    have hexp : (fun ω ↦ (X ω - μ[X] + u) ^ 2) =
        fun ω ↦ ((X ω - μ[X]) ^ 2 + (2 * u) * (X ω - μ[X])) + u ^ 2 := by
      ext ω; ring
    have hInt12 : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2 + (2 * u) * (X ω - μ[X])) μ :=
      hY_mem.integrable_sq.add (hY_int.const_mul (2 * u))
    rw [hexp, integral_add hInt12 (integrable_const _),
      integral_add hY_mem.integrable_sq (hY_int.const_mul (2 * u)),
      integral_const_mul, hY_mean, mul_zero, add_zero, hY_sq, integral_const, probReal_univ,
      one_smul]
  have hmul : (a + u) ^ 2 * μ.real {ω | a ≤ X ω - μ[X]} ≤ v + u ^ 2 := by
    calc (a + u) ^ 2 * μ.real {ω | a ≤ X ω - μ[X]}
        ≤ (a + u) ^ 2 * μ.real {ω | (a + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
      _ ≤ ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ := hmarkov
      _ = v + u ^ 2 := hmean_sq
  have hdiv : μ.real {ω | a ≤ X ω - μ[X]} ≤ (v + u ^ 2) / (a + u) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hau_pos)).mpr hmul
  have halg : (v + u ^ 2) / (a + u) ^ 2 = v / (v + a ^ 2) := by
    have h1 : a + u ≠ 0 := hau_pos.ne'
    have h2 : v + a ^ 2 ≠ 0 := by positivity
    dsimp only [u] at h1 ⊢
    field_simp
    ring
  rwa [halg] at hdiv

/-- **Chebyshev–Cantelli inequality** (`lem:chebyshev-cantelli`, `main.tex:196-202`):
for a square-integrable random variable with strictly positive variance `σ² = variance X μ > 0`
and `t > 0`, `Pr[X - μ ≥ t σ] ≤ 1 / (1 + t²)`. -/
theorem chebyshev_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hvar : 0 < variance X μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t * Real.sqrt (variance X μ) ≤ X ω - μ[X]} ≤ 1 / (1 + t ^ 2) := by
  have hσ : 0 < Real.sqrt (variance X μ) := Real.sqrt_pos.mpr hvar
  have h := chebyshev_cantelli_sq hX (mul_pos ht hσ)
  have halg : variance X μ / (variance X μ + (t * Real.sqrt (variance X μ)) ^ 2) =
      1 / (1 + t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hvar.le]
    have hv : variance X μ ≠ 0 := hvar.ne'
    have ht1 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  rwa [halg] at h

/-- Counterexample showing that `0 < variance X μ` is necessary in the `t * σ` form of
`lem:chebyshev-cantelli` (`main.tex:196-202`): for the constant random variable `X ≡ 0` on a
1-point probability space and `t = 1 > 0`, `Pr[X - μ ≥ t * σ] = 1 > 1 / (1 + t²) = 1/2`. -/
theorem chebyshev_cantelli_counterexample_zero_var :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → ℝ) (t : ℝ),
      MemLp X 2 μ ∧ 0 < t ∧
      1 / (1 + t ^ 2) < μ.real {ω | t * Real.sqrt (variance X μ) ≤ X ω - μ[X]} := by
  let _ : MeasurableSpace Unit := ⊤
  refine ⟨Unit, ⊤, Measure.dirac (), Measure.dirac.isProbabilityMeasure, fun _ ↦ 0, 1,
    memLp_const 0, zero_lt_one, ?_⟩
  have hvar : variance (fun _ : Unit ↦ (0 : ℝ)) (Measure.dirac ()) = 0 := by
    rw [variance_eq_integral (aemeasurable_const)]
    simp
  have hint : (Measure.dirac ())[fun _ : Unit ↦ (0 : ℝ)] = 0 := integral_zero _ _
  rw [hvar, hint]
  simp only [Real.sqrt_zero, mul_zero, sub_self, le_refl, Set.ofPred_true, probReal_univ]
  norm_num

/-! ### Lemma 4: Chernoff Bound (`lem:chernoff`) -/

/-- Multiplicative Chernoff upper bound for independent `[0, 1]`-valued random variables whose total
expectation is at most `m` (`main.tex` Lemma 4 and Section 5.3). -/
theorem chernoff_upper_bound_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {m η : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i : Fin k, ∫ ω, X i ω ∂μ ≤ m) (hη : 0 < η) :
    μ.real {ω | (1 + η) * m ≤ ∑ i : Fin k, X i ω} ≤
      (Real.exp η / (1 + η) ^ (1 + η)) ^ m := by
  have h1η : 0 < 1 + η := by linarith
  have hbase_pos : 0 < Real.exp η / (1 + η) ^ (1 + η) :=
    div_pos (Real.exp_pos η) (Real.rpow_pos_of_pos h1η _)
  have hmean_nn : 0 ≤ ∑ i : Fin k, ∫ ω, X i ω ∂μ :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg_of_ae ((hbound i).mono fun ω hω ↦ hω.1)
  have hm_nn : 0 ≤ m := hmean_nn.trans hm
  set t := Real.log (1 + η)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexp_t : Real.exp t = 1 + η := Real.exp_log h1η
  have hmgf_le : ∀ i : Fin k, mgf (X i) μ t ≤ Real.exp ((∫ ω, X i ω ∂μ) * η) := by
    intro i
    have hIntX : Integrable (X i) μ :=
      (memLp_of_bounded (hbound i) (hmeas i).aestronglyMeasurable 2).integrable one_le_two
    have hIntExp : Integrable (fun ω ↦ Real.exp (t * X i ω)) μ := by
      refine (integrable_const (Real.exp t)).mono'
        (((hmeas i).const_mul t).exp.aestronglyMeasurable) ?_
      filter_upwards [hbound i] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hω.2])
    have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X i ω) ≤ 1 + X i ω * η := by
      filter_upwards [hbound i] with ω hω
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
        (sub_nonneg.mpr hω.2) hω.1 (sub_add_cancel 1 (X i ω))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hexp_t] at hconv
      rw [mul_comm t (X i ω)]
      linarith [hconv]
    have h1 : mgf (X i) μ t ≤ 1 + (∫ ω, X i ω ∂μ) * η := by
      unfold mgf
      calc ∫ ω, Real.exp (t * X i ω) ∂μ
          ≤ ∫ ω, (1 + X i ω * η) ∂μ :=
            integral_mono_ae hIntExp ((integrable_const 1).add (hIntX.mul_const η)) hpt
        _ = 1 + (∫ ω, X i ω ∂μ) * η := by
            rw [integral_add (integrable_const 1) (hIntX.mul_const η), integral_const,
              probReal_univ, one_smul, integral_mul_const]
    have hadd := Real.add_one_le_exp ((∫ ω, X i ω ∂μ) * η)
    linarith
  have hIntSum : Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin k, X i ω)) μ := by
    refine (integrable_const (Real.exp (t * k))).mono'
      (((Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i).const_mul
        t).exp.aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht_nn)
    calc ∑ i : Fin k, X i ω ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hω i).2
      _ = k := by simp
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i : Fin k, X i ω)
    ((1 + η) * m) ht_nn hIntSum
  have hsum_eq : (fun ω ↦ ∑ i : Fin k, X i ω) = ∑ i : Fin k, X i := by ext ω; simp
  have hprod : mgf (fun ω ↦ ∑ i : Fin k, X i ω) μ t = ∏ i : Fin k, mgf (X i) μ t := by
    rw [hsum_eq]
    exact hindep.mgf_sum hmeas Finset.univ
  have hprod_le : ∏ i : Fin k, mgf (X i) μ t ≤ Real.exp (m * η) := by
    calc ∏ i : Fin k, mgf (X i) μ t
        ≤ ∏ i : Fin k, Real.exp ((∫ ω, X i ω ∂μ) * η) := by
          gcongr with i
          · exact fun i _ ↦ mgf_nonneg
          · exact hmgf_le i
      _ = Real.exp ((∑ i : Fin k, ∫ ω, X i ω ∂μ) * η) := by
          rw [← Real.exp_sum, Finset.sum_mul]
      _ ≤ Real.exp (m * η) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm hη.le)
  have hrhs_eq : Real.exp (-t * ((1 + η) * m) + m * η) =
      (Real.exp η / (1 + η) ^ (1 + η)) ^ m := by
    rw [Real.rpow_def_of_pos hbase_pos, Real.log_div (Real.exp_pos η).ne'
      (Real.rpow_pos_of_pos h1η _).ne', Real.log_exp, Real.log_rpow h1η]
    congr 1
    dsimp only [t]
    ring
  calc μ.real {ω | (1 + η) * m ≤ ∑ i : Fin k, X i ω}
      ≤ Real.exp (-t * ((1 + η) * m)) * mgf (fun ω ↦ ∑ i : Fin k, X i ω) μ t := hmarkov
    _ ≤ Real.exp (-t * ((1 + η) * m)) * Real.exp (m * η) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (-t * ((1 + η) * m) + m * η) := (Real.exp_add _ _).symm
    _ = (Real.exp η / (1 + η) ^ (1 + η)) ^ m := hrhs_eq

/-- **Chernoff bound** (`lem:chernoff`, `main.tex:204-210`): for independent `{0, 1}`-valued
random variables `X₁, …, Xₖ` with sum expectation `m = ∑ E[Xᵢ]` and `η > 0`,
`Pr[∑ Xᵢ ≥ (1 + η) m] ≤ (e^η / (1 + η)^(1 + η))^m`. -/
theorem chernoff_upper_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {η : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbool : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hη : 0 < η) :
    μ.real {ω | (1 + η) * (∑ i : Fin k, ∫ ω', X i ω' ∂μ) ≤ ∑ i : Fin k, X i ω} ≤
      (Real.exp η / (1 + η) ^ (1 + η)) ^ (∑ i : Fin k, ∫ ω', X i ω' ∂μ) :=
  chernoff_upper_bound_le hindep hmeas
    (fun i ↦ (hbool i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]) le_rfl hη

/-! ### Lemma 8: Hoeffding Inequality (`lem:hoeffding`) -/

/-- **Hoeffding inequality** (`lem:hoeffding`, `main.tex:573-576`): for independent random variables
`X₁, …, Xₖ` with `Xᵢ ∈ [aᵢ, bᵢ]` a.e. and `t > 0`,
`Pr[|∑ Xᵢ - ∑ E[Xᵢ]| ≥ t] ≤ 2 exp(-2 t² / ∑ (bᵢ - aᵢ)²)`. -/
theorem hoeffding_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {a b : Fin k → ℝ} {t : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hab : ∀ i, a i ≤ b i) (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i : Fin k, X i ω - ∑ i : Fin k, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp (-(2 * t ^ 2 / ∑ i : Fin k, (b i - a i) ^ 2)) := by
  let Y : Fin k → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  let c : Fin k → NNReal := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hsubG : ∀ i : Fin k, HasSubgaussianMGF (Y i) (c i) μ := fun i ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hbound i)
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ measurable_id.sub_const _)
  have hindepNegY : iIndepFun (fun i ω ↦ -Y i ω) μ :=
    hindepY.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsubGNeg : ∀ i : Fin k, HasSubgaussianMGF (fun ω ↦ -Y i ω) (c i) μ := fun i ↦
    (hsubG i).neg
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    hindepY (fun i _ ↦ hsubG i) ht.le
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    hindepNegY (fun i _ ↦ hsubGNeg i) ht.le
  have hcsum : (2 * (∑ i : Fin k, c i : NNReal) : ℝ) = (∑ i : Fin k, (b i - a i) ^ 2) / 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hab i))]
    ring
  have hexp_eq : -t ^ 2 / (2 * (∑ i : Fin k, c i : NNReal) : ℝ) =
      -(2 * t ^ 2 / ∑ i : Fin k, (b i - a i) ^ 2) := by
    rw [hcsum]
    ring
  rw [hexp_eq] at hupper hlower
  have hsub : {ω | t ≤ |∑ i : Fin k, X i ω - ∑ i : Fin k, ∫ ω', X i ω' ∂μ|} ⊆
      {ω | t ≤ ∑ i : Fin k, Y i ω} ∪ {ω | t ≤ ∑ i : Fin k, -Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hdiff : ∑ i : Fin k, X i ω - ∑ i : Fin k, ∫ ω', X i ω' ∂μ = ∑ i : Fin k, Y i ω := by
      simp [Y, Finset.sum_sub_distrib]
    rw [hdiff] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2)
  calc μ.real {ω | t ≤ |∑ i : Fin k, X i ω - ∑ i : Fin k, ∫ ω', X i ω' ∂μ|}
      ≤ μ.real ({ω | t ≤ ∑ i : Fin k, Y i ω} ∪ {ω | t ≤ ∑ i : Fin k, -Y i ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i : Fin k, Y i ω} + μ.real {ω | t ≤ ∑ i : Fin k, -Y i ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(2 * t ^ 2 / ∑ i : Fin k, (b i - a i) ^ 2)) := by
        linarith

/-! ### Lemma 9: Chebyshev Inequality (`lem:chebyshev`) -/

/-- **Chebyshev inequality** (`lem:chebyshev`, `main.tex:636-642`), directly recalling Mathlib's
`ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
theorem chebyshev_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ variance X μ / t ^ 2 := by
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq hX ht
  rw [measureReal_def]
  have hfin : μ {ω | t ≤ |X ω - μ[X]|} ≠ ⊤ := measure_ne_top μ _
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr h |>.trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg t)))

/-! ### Majority-Count Bridges for `Cslib.median` -/

/-- If `b ≤ Cslib.median v`, then at least half of the coordinates satisfy `b ≤ v j`. -/
theorem median_ge_card_ge {ι : Type*} [Fintype ι] (v : ι → ℝ) {b : ℝ}
    (hb : b ≤ Cslib.median v) :
    (Fintype.card ι : ℝ) / 2 ≤ ((Finset.univ.filter fun j : ι ↦ b ≤ v j).card : ℝ) := by
  classical
  suffices hnat : Fintype.card ι ≤ 2 * (Finset.univ.filter fun j : ι ↦ b ≤ v j).card by
    have hcast : (Fintype.card ι : ℝ) ≤
        2 * ((Finset.univ.filter fun j : ι ↦ b ≤ v j).card : ℝ) := by exact_mod_cast hnat
    linarith
  by_contra hlt
  push Not at hlt
  have hcompl : (Finset.univ.filter fun j : ι ↦ v j < b).card +
      (Finset.univ.filter fun j : ι ↦ b ≤ v j).card = Fintype.card ι := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : ι ↦ v j < b)
    simpa [not_lt] using this
  have hlt_ne : (Finset.univ.filter fun j : ι ↦ v j < b).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ v hlt_ne
  have hi₀_lt : v i₀ < b := (Finset.mem_filter.mp hi₀).2
  have hle_cnt : (Finset.univ.filter fun j : ι ↦ v j < b).card ≤
      (Finset.univ.filter fun j : ι ↦ v j ≤ v i₀).card :=
    Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax j hj⟩
  have hmed_le : Cslib.median v ≤ v i₀ := Cslib.median_le (by omega)
  linarith

/-- If `Cslib.median v ≤ a`, then at least half of the coordinates satisfy `v j ≤ a`. -/
theorem median_le_card_ge {ι : Type*} [Fintype ι] (v : ι → ℝ) {a : ℝ}
    (ha : Cslib.median v ≤ a) :
    (Fintype.card ι : ℝ) / 2 ≤ ((Finset.univ.filter fun j : ι ↦ v j ≤ a).card : ℝ) := by
  classical
  suffices hnat : Fintype.card ι ≤ 2 * (Finset.univ.filter fun j : ι ↦ v j ≤ a).card by
    have hcast : (Fintype.card ι : ℝ) ≤
        2 * ((Finset.univ.filter fun j : ι ↦ v j ≤ a).card : ℝ) := by exact_mod_cast hnat
    linarith
  by_contra hlt
  push Not at hlt
  have hcompl : (Finset.univ.filter fun j : ι ↦ a < v j).card +
      (Finset.univ.filter fun j : ι ↦ v j ≤ a).card = Fintype.card ι := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : ι ↦ v j ≤ a)
    simpa [not_le, add_comm] using this
  have hgt_ne : (Finset.univ.filter fun j : ι ↦ a < v j).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ v hgt_ne
  have hi₀_gt : a < v i₀ := (Finset.mem_filter.mp hi₀).2
  have hge_cnt : (Finset.univ.filter fun j : ι ↦ a < v j).card ≤
      (Finset.univ.filter fun j : ι ↦ v i₀ ≤ v j).card :=
    Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin j hj⟩
  have hle_med : v i₀ ≤ Cslib.median v := Cslib.le_median (by omega)
  linarith

end Papers.arxiv_2405_14316
