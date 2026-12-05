module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08240.GaussianInequalities.SudakovDudley

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Pisier's Theorem and Borell–TIS Concentration Inequality

This module formalizes Theorems 4 and 5 (`\label{Pisier}` and `\label{des-Bor}`) from the Appendix
of `arXiv:2408.08240`:

1. **Pisier's theorem (`\label{Pisier}`)**: explicit `Fin 100` counterexample showing that the
   log-entropy bound fails for general centered `L²` processes, together with the repaired `L²`
   Pisier inequality (`4 * ∫_0^σ √(N(ε)) dε`) and sub-Gaussian Pisier/Dudley repair.
2. **Borell–TIS inequality (`\label{des-Bor}`)**: multivariate Gaussian representation
   `hasLaw_toLp_multivariateGaussian_zero_fintype`, finite-set sub-Gaussian concentration and
   Gaussian tails (`borell_tis_finset`), and continuous-path `[0, T]` integrability and
   exponential tail bounds (`borell_tis_Icc`, `borell_tis_Icc_sSup`).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Pisier's Theorem: Counterexample and Sharp Repairs (`\label{Pisier}`) -/

section PisierTheorem

/-- **Counterexample to Pisier's `L²`-entropy inequality for general centered `L²` processes**:
on `Fin 100` with the uniform probability measure, `X i ω = 99 / 10` if `ω = i` and `-1 / 10`
otherwise is centered with `E[X_i^2] = 99 / 100`, finite `L²`-entropy integral, and
`4 * ∫_0^σ √(log N(ε)) dε < E[sup_i X_i]`. -/
theorem exists_centered_L2_not_pisier_log :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 100 → Ω → ℝ) (σ : ℝ),
      0 < σ ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∫ ω, (X i ω) ^ 2 ∂P = σ ^ 2) ∧
      IntervalIntegrable
        (fun ε ↦ √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ)))
        volume 0 σ ∧
      4 * ∫ ε in (0 : ℝ)..σ, √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ)) <
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  let P : Measure (Fin 100) := ((1 / 100 : ℝ≥0∞) • Measure.count)
  have hP : IsProbabilityMeasure P := ⟨by
    rw [smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    norm_num [ENNReal.inv_mul_cancel]⟩
  let X : Fin 100 → Fin 100 → ℝ := fun i ω ↦ if ω = i then (99 / 10 : ℝ) else (-1 / 10 : ℝ)
  let σ : ℝ := √(99 / 100)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hint_eq (f : Fin 100 → ℝ) : ∫ ω, f ω ∂P = (1 / 100 : ℝ) * ∑ ω : Fin 100, f ω := by
    rw [integral_smul_measure, integral_count]; simp
  have hmean (i : Fin 100) : ∫ ω, X i ω ∂P = 0 := by
    rw [hint_eq]
    have hsum : ∑ ω : Fin 100, X i ω = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ ω ∈ Finset.univ.erase i, X i ω = (99 : ℝ) * (-1 / 10 : ℝ) := by
        rw [Finset.sum_congr rfl fun ω hω ↦ ite_eq_right (Finset.ne_of_mem_erase hω)]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hdiag : X i i = 99 / 10 := ite_eq_left rfl
      linarith
    rw [hsum, mul_zero]
  have hvar (i : Fin 100) : ∫ ω, (X i ω) ^ 2 ∂P = σ ^ 2 := by
    rw [hint_eq, Real.sq_sqrt (by norm_num)]
    have hsum : ∑ ω : Fin 100, (X i ω) ^ 2 = 99 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ ω ∈ Finset.univ.erase i, (X i ω) ^ 2 = (99 : ℝ) * (-1 / 10 : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl fun ω hω ↦ by
          rw [show X i ω = (-1 / 10 : ℝ) from ite_eq_right (Finset.ne_of_mem_erase hω)]]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hdiag : (X i i) ^ 2 = (99 / 10 : ℝ) ^ 2 := by
        rw [show X i i = (99 / 10 : ℝ) from ite_eq_left rfl]
      linarith
    rw [hsum]; norm_num
  have hcov (ε : ℝ) (hε : 0 ≤ ε) :
      HasFiniteDiamCover Set.univ (processL2Dist X P) ε ∧
        diamCoveringNumber Set.univ (processL2Dist X P) ε ≤ 100 := by
    have hle := diamCoveringNumber_le_card_finset (S := Set.univ) (d := processL2Dist X P)
      (ε := ε) Finset.univ (by simp) fun x _ ↦ by simpa using hε
    refine ⟨⟨100, fun x ↦ {(x : Fin 100)}, ?_⟩, ?_⟩
    · exact ⟨fun x _ ↦ mem_iUnion.mpr ⟨x, by simp⟩, fun i x hx y hy ↦ by
        rw [mem_singleton_iff.mp hx.1, mem_singleton_iff.mp hy.1]; simpa using hε⟩
    · simpa using hle
  have hanti : AntitoneOn
      (fun ε ↦ √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ)))
      (uIcc 0 σ) := by
    rw [uIcc_of_le hσ_pos.le]
    exact antitoneOn_sqrt_log_diamCoveringNumber fun ε hε ↦ (hcov ε hε.1).1
  have hint_cov : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ))) volume 0 σ :=
    hanti.intervalIntegrable
  have hsup_eq : ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P = 99 / 10 := by
    have hpt (ω : Fin 100) : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) = 99 / 10 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by dsimp [X]; split_ifs <;> norm_num)
        ((Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ ω)).trans_eq' (by simp [X]))
    simp_rw [hpt, integral_const]; norm_num
  have hlog_lt : Real.log 100 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hI_le : ∫ ε in (0 : ℝ)..σ,
      √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ)) ≤
        σ * √(Real.log 100) := by
    calc ∫ ε in (0 : ℝ)..σ, √(Real.log (diamCoveringNumber Set.univ (processL2Dist X P) ε : ℝ))
        ≤ ∫ _ε in (0 : ℝ)..σ, √(Real.log 100) := by
          refine intervalIntegral.integral_mono_on hσ_pos.le hint_cov intervalIntegrable_const
            fun ε hε ↦ Real.sqrt_le_sqrt ?_
          rcases Nat.eq_zero_or_pos (diamCoveringNumber Set.univ (processL2Dist X P) ε) with
            h0 | hpos
          · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
          · exact Real.log_le_log (by exact_mod_cast hpos)
              (by exact_mod_cast (hcov ε hε.1).2)
      _ = σ * √(Real.log 100) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hσ_lt : σ < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt_lt : √(Real.log 100) < √5 := Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) hlog_lt
  have h4_lt : 4 * (σ * √(Real.log 100)) < 9 := by
    have h1 : σ * √(Real.log 100) < 1 * √5 :=
      mul_lt_mul' hσ_lt.le hsqrt_lt (Real.sqrt_nonneg _) zero_lt_one
    have h5 : (4 * √5 : ℝ) < 9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9),
        ← Real.sqrt_sq (by positivity : 0 ≤ 4 * √5)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  exact ⟨Fin 100, inferInstance, P, hP, X, σ, hσ_pos, hmean, hvar, hint_cov, by linarith⟩

private lemma integral_sup'_le_sqrt_card_mul {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Finset ι} (hR : R.Nonempty) {Y : ι → Ω → ℝ}
    (hY : ∀ i ∈ R, MemLp (Y i) 2 P) {r : ℝ} (hr : 0 ≤ r)
    (hvar : ∀ i ∈ R, ∫ ω, (Y i ω) ^ 2 ∂P ≤ r ^ 2) :
    ∫ ω, R.sup' hR (fun i ↦ Y i ω) ∂P ≤ r * √(R.card : ℝ) := by
  let Z : Ω → ℝ := fun ω ↦ √(∑ i ∈ R, (Y i ω) ^ 2)
  have hZ2_int : Integrable (fun ω ↦ ∑ i ∈ R, (Y i ω) ^ 2) P :=
    integrable_finsetSum R fun i hi ↦ (hY i hi).integrable_sq
  have hZ_mem : MemLp Z 2 P := by
    refine memLp_two_iff_integrable_sq ?_ |>.mpr ?_
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((Finset.aestronglyMeasurable_sum R fun i hi ↦
          (hY i hi).aestronglyMeasurable.pow 2).congr (.of_forall fun ω ↦ by simp))
    · simpa only [Z, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hZ2_int
  have hpt (ω : Ω) : R.sup' hR (fun i ↦ Y i ω) ≤ Z ω := by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hR (fun i ↦ Y i ω)
    rw [heq]
    calc Y i₀ ω ≤ |Y i₀ ω| := le_abs_self _
      _ = √((Y i₀ ω) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Z ω := Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (Y i ω)) hi₀)
  have hint_sup := integrable_sup'_of_integrable hR fun i hi ↦ (hY i hi).integrable one_le_two
  have hle_Z : ∫ ω, R.sup' hR (fun i ↦ Y i ω) ∂P ≤ ∫ ω, Z ω ∂P :=
    integral_mono hint_sup (hZ_mem.integrable one_le_two) hpt
  have hcs : (∫ ω, Z ω ∂P) ^ 2 ≤ R.card * r ^ 2 := by
    have hv := variance_nonneg Z P
    rw [variance_eq_sub hZ_mem] at hv
    simp only [Pi.pow_apply] at hv
    have hsq_Z : ∫ ω, Z ω ^ 2 ∂P = ∑ i ∈ R, ∫ ω, (Y i ω) ^ 2 ∂P := by
      simp_rw [Z, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact integral_finsetSum R fun i hi ↦ (hY i hi).integrable_sq
    have hsum_le : ∑ i ∈ R, ∫ ω, (Y i ω) ^ 2 ∂P ≤ R.card * r ^ 2 := by
      calc ∑ i ∈ R, ∫ ω, (Y i ω) ^ 2 ∂P ≤ ∑ _i ∈ R, r ^ 2 := Finset.sum_le_sum hvar
        _ = R.card * r ^ 2 := by simp [nsmul_eq_mul]
    linarith
  have hZ_le : ∫ ω, Z ω ∂P ≤ r * √(R.card : ℝ) := by
    calc ∫ ω, Z ω ∂P ≤ |∫ ω, Z ω ∂P| := le_abs_self _
      _ = √((∫ ω, Z ω ∂P) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(r ^ 2 * R.card) := Real.sqrt_le_sqrt (by linarith)
      _ = r * √(R.card : ℝ) := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  exact hle_Z.trans hZ_le

/-- **Repaired `L²` Pisier inequality on finite sets**: for any centered `L²`
process `(X_t)_{t ∈ S}` with `E[X_t^2] ≤ σ^2`, every nonempty finite `F ⊆ S` satisfies
`E[sup_{t ∈ F} X_t] ≤ 4 * ∫_0^σ √(N(ε)) dε`. -/
theorem pisier_l2_bound {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set T} {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : ∀ t ∈ S, MemLp (X t) 2 P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable (fun ε ↦ √(diamCoveringNumber S (processL2Dist X P) ε : ℝ))
      volume 0 σ)
    {F : Finset T} (hF : F.Nonempty) (hFS : (F : Set T) ⊆ S) :
    ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
      4 * ∫ ε in (0 : ℝ)..σ, √(diamCoveringNumber S (processL2Dist X P) ε : ℝ) := by
  have hint_half : IntervalIntegrable
      (fun ε ↦ √(diamCoveringNumber S (processL2Dist X P) ε : ℝ)) volume 0 (σ / 2) :=
    hint.mono_set (uIcc_subset_uIcc (by simp [hσ]) (by simp [hσ]; linarith))
  have hchain := integral_sup'_le_of_chaining
    (fun _ _ _ _ ↦ processL2Dist_nonneg X P _ _) hσ
    (fun t ht ↦ (hX t ht).integrable one_le_two) hmean
    (fun s hs t ht hd0 ↦ ae_eq_of_processL2Dist_eq_zero (hX s hs) (hX t ht) hd0)
    (fun n ↦ √(n : ℝ)) (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ _ hmn ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn))
    (fun R hR hRS ↦ integral_sup'_le_sqrt_card_mul hR (fun t ht ↦ hX t (hRS ht)) hσ
      fun t ht ↦ hvar t (hRS ht))
    (fun r hr R hR proj hRS hπ ↦
      integral_sup'_le_sqrt_card_mul hR (fun x hx ↦ (hX x (hRS hx)).sub (hX _ (hπ x hx).1)) hr
        fun x hx ↦ by
          change ∫ ω, (X x ω - X (proj x) ω) ^ 2 ∂P ≤ r ^ 2
          have hsq : ∫ ω, (X x ω - X (proj x) ω) ^ 2 ∂P =
              (processL2Dist X P (proj x) x) ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
          rw [hsq, processL2Dist_symm]
          exact pow_le_pow_left₀ (processL2Dist_nonneg _ _ _ _) (hπ x hx).2 2)
    hcov hint_half hF hFS
  have hmono : ∫ ε in (0 : ℝ)..(σ / 2), √(diamCoveringNumber S (processL2Dist X P) ε : ℝ) ≤
      ∫ ε in (0 : ℝ)..σ, √(diamCoveringNumber S (processL2Dist X P) ε : ℝ) :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall fun _ ↦ Real.sqrt_nonneg _) hint
  linarith

/-- **Repaired `L²` Pisier inequality on `[0, T]`**. -/
theorem pisier_l2_bound_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : ∀ t ∈ Icc (0 : ℝ≥0) T, MemLp (X t) 2 P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ ε > 0, HasFiniteDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)) volume 0 σ) :
    Integrable (processRunningMax X T) P ∧
      ∫ ω, processRunningMax X T ω ∂P ≤
        4 * ∫ ε in (0 : ℝ)..σ,
          √(diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ) := by
  let B : ℝ := 4 * ∫ ε in (0 : ℝ)..σ,
    √(diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)
  have hB_nn : 0 ≤ B := mul_nonneg zero_le_four (intervalIntegral.integral_nonneg hσ
    fun _ _ ↦ Real.sqrt_nonneg _)
  have h := tendsto_integral_processRunningMax_of_bdd
    (fun t ht ↦ (hX t ht).aestronglyMeasurable.aemeasurable)
    ((hX 0 ⟨le_rfl, zero_le⟩).integrable one_le_two) (hmean 0 ⟨le_rfl, zero_le⟩) hcont hB_nn
    (fun n ↦ pisier_l2_bound hσ hX hmean hvar hcov hint (dyadicGrid_nonempty T n)
      (dyadicGrid_subset_Icc n))
    (fun n ↦ integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
      fun t ht ↦ (hX t (dyadicGrid_subset_Icc n ht)).integrable one_le_two)
  exact ⟨h.1, h.2.2⟩

/-- **Repaired sub-Gaussian Pisier/Dudley inequality on finite sets**: for any centered
`1`-sub-Gaussian process with respect to `d` and marginal variance proxy `σ²`,
`E[sup_{t ∈ F} X_t] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem pisier_subgaussian_bound {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set T} {d : T → T → ℝ}
    (hd_nonneg : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ d s t) (hd_symm : ∀ s ∈ S, ∀ t ∈ S, d s t = d t s)
    {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_sub : ∀ t ∈ S, HasSubgaussianMGF (X t) (σ ^ 2).toNNReal P)
    (hX_inc : ∀ s ∈ S, ∀ t ∈ S,
      HasSubgaussianMGF (fun ω ↦ X t ω - X s ω) ((d s t) ^ 2).toNNReal P)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S d ε)
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (diamCoveringNumber S d ε : ℝ)))
      volume 0 (σ / 2))
    {F : Finset T} (hF : F.Nonempty) (hFS : (F : Set T) ⊆ S) :
    ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
      4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2), √(Real.log (diamCoveringNumber S d ε : ℝ)) :=
  sudakov_dudley_finset_of_hasSubgaussianMGF hd_nonneg hd_symm hσ hX_sub hX_inc hcov hint hF hFS

/-- **Repaired sub-Gaussian Pisier/Dudley inequality on `[0, T]`**: for any centered process on
`[0, T]` with `σ²`-sub-Gaussian marginals, `(d s t)²`-sub-Gaussian increments, and almost-surely
continuous paths on `[0, T]`, `processRunningMax X T` is integrable and satisfies
`E[sup_{t ∈ [0, T]} X_t] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem pisier_subgaussian_bound_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {d : ℝ≥0 → ℝ≥0 → ℝ}
    (hd_nonneg : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T, 0 ≤ d s t)
    (hd_symm : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T, d s t = d t s)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_sub : ∀ t ∈ Icc (0 : ℝ≥0) T, HasSubgaussianMGF (X t) (σ ^ 2).toNNReal P)
    (hX_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      HasSubgaussianMGF (fun ω ↦ X t ω - X s ω) ((d s t) ^ 2).toNNReal P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (hcov : ∀ ε > 0, HasFiniteDiamCover (Icc (0 : ℝ≥0) T) d ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) d ε : ℝ))) volume 0 (σ / 2)) :
    Integrable (processRunningMax X T) P ∧
      ∫ ω, processRunningMax X T ω ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
          √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) d ε : ℝ)) := by
  let B : ℝ := 4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
    √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) d ε : ℝ))
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
    (by positivity) fun _ _ ↦ Real.sqrt_nonneg _)
  have h := tendsto_integral_processRunningMax_of_bdd
    (fun t ht ↦ (hX_sub t ht).integrable.aemeasurable)
    (hX_sub 0 ⟨le_rfl, zero_le⟩).integrable (hX_sub 0 ⟨le_rfl, zero_le⟩).integral_eq_zero
    hcont hB_nn
    (fun n ↦ pisier_subgaussian_bound hd_nonneg hd_symm hσ hX_sub hX_inc hcov hint
      (dyadicGrid_nonempty T n) (dyadicGrid_subset_Icc n))
    (fun n ↦ integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
      fun t ht ↦ (hX_sub t (dyadicGrid_subset_Icc n ht)).integrable)
  exact ⟨h.1, h.2.2⟩

end PisierTheorem

/-! ### 2. Borell–TIS Inequality (`\label{des-Bor}`) -/

section BorellTIS

/-- Representation of a centered finite-dimensional Gaussian family as
`multivariateGaussian 0 covMat`. -/
theorem hasLaw_toLp_multivariateGaussian_zero_fintype {κ Ω : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω i ↦ Z i ω) P) (hmean : ∀ i : κ, ∫ ω, Z i ω ∂P = 0) :
    (Matrix.of fun i j : κ ↦ cov[Z i, Z j; P]).PosSemidef ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : κ ↦ Z i ω))
        (multivariateGaussian 0 (Matrix.of fun i j : κ ↦ cov[Z i, Z j; P])) P := by
  have := isProbabilityMeasure_of_hasGaussianLaw hZ
  let covMat : Matrix κ κ ℝ := Matrix.of fun i j ↦ cov[Z i, Z j; P]
  have hcovMat : covMat.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by simp [covMat, covariance_comm]) fun c ↦ ?_
    have hZ2 (i : κ) : MemLp (Z i) 2 P := (hZ.eval i).memLp_two
    have hvar_sum : Var[∑ i : κ, fun ω ↦ c i * Z i ω; P] =
        ∑ i : κ, ∑ j : κ, cov[fun ω ↦ c i * Z i ω, fun ω ↦ c j * Z j ω; P] :=
      variance_sum fun i ↦ (hZ2 i).const_mul (c i)
    have hsum_fun : (∑ i : κ, fun ω ↦ c i * Z i ω) = fun ω ↦ ∑ i : κ, c i * Z i ω := by
      ext ω; simp
    rw [hsum_fun] at hvar_sum
    have hdot : dotProduct (star c) (covMat.mulVec c) =
        ∑ i : κ, ∑ j : κ, c i * c j * cov[Z i, Z j; P] := by
      simp only [covMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial,
        mul_comm, mul_assoc]
    have hcov_eq : ∑ i : κ, ∑ j : κ, cov[fun ω ↦ c i * Z i ω, fun ω ↦ c j * Z j ω; P] =
        ∑ i : κ, ∑ j : κ, c i * c j * cov[Z i, Z j; P] := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    rw [hdot, ← hcov_eq, ← hvar_sum]
    exact variance_nonneg _ P
  let Y : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)
  have hY : HasGaussianLaw Y P :=
    hZ.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm
  have := hY.isGaussian_map
  refine ⟨hcovMat, hY.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · change ∫ x, x ∂(P.map Y) = ∫ x, x ∂multivariateGaussian 0 covMat
    rw [integral_id_multivariateGaussian]
    ext i
    have hproj : (∫ x, x ∂(P.map Y)) i =
        ∫ x, (EuclideanSpace.proj i : EuclideanSpace ℝ κ →L[ℝ] ℝ) x ∂(P.map Y) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ κ →L[ℝ] ℝ).integral_comp_id_comm
        IsGaussian.integrable_id).symm
    rw [hproj, integral_map hY.aemeasurable (by fun_prop)]
    simpa [Y] using hmean i
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hcovMat,
      covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
    have hproj (k : κ) :
        (fun u : EuclideanSpace ℝ κ ↦ ⟪(EuclideanSpace.basisFun κ ℝ).toBasis k, u⟫) ∘ Y = Z k := by
      ext ω
      exact EuclideanSpace.basisFun_inner κ ℝ (Y ω) k
    rw [hproj i, hproj j]; simp [covMat]

private lemma continuous_finset_sup'_euclideanSpace {F : Type*}
    (s : Finset F) (hs : s.Nonempty) :
    Continuous (fun z : EuclideanSpace ℝ F ↦ s.sup' hs (fun i ↦ z i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) i
  | cons i s' hi hs' ih =>
    have heq : (fun z : EuclideanSpace ℝ F ↦
        (Finset.cons i s' hi).sup' (Finset.cons_nonempty _) (fun j ↦ z j)) =
        fun z ↦ max (z i) (s'.sup' hs' (fun j ↦ z j)) := funext fun z ↦ Finset.sup'_cons _ _
    rw [heq]
    exact (PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) i).max ih

/-- **Borell–TIS inequality on finite index sets**: for any centered Gaussian family
`X` and nonempty `F : Finset ι` with `∀ i ∈ F, E[X_i^2] ≤ σ^2`, `M_F - E[M_F]` is `σ²`-sub-Gaussian
and satisfies both upper and lower Gaussian tail concentration bounds. -/
theorem borell_tis_finset {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) {F : Finset ι} (hF : F.Nonempty)
    (hmean : ∀ i ∈ F, ∫ ω, X i ω ∂P = 0)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i ∈ F, ∫ ω, (X i ω) ^ 2 ∂P ≤ σ ^ 2) :
    HasSubgaussianMGF (fun ω ↦ F.sup' hF (fun i ↦ X i ω) -
        ∫ ω', F.sup' hF (fun i ↦ X i ω') ∂P) (σ.toNNReal ^ 2) P ∧
      (∀ ε ≥ 0, P.real {ω | ε ≤ F.sup' hF (fun i ↦ X i ω) -
        ∫ ω', F.sup' hF (fun i ↦ X i ω') ∂P} ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2))) ∧
      (∀ ε ≥ 0, P.real {ω | F.sup' hF (fun i ↦ X i ω) ≤
        ∫ ω', F.sup' hF (fun i ↦ X i ω') ∂P - ε} ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2))) := by
  classical
  have := hX.isProbabilityMeasure
  let Z : F → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hZ_gauss : HasGaussianLaw (fun ω i ↦ Z i ω) P := hX.hasGaussianLaw F
  obtain ⟨hcovMat, hlawY⟩ := hasLaw_toLp_multivariateGaussian_zero_fintype hZ_gauss
    fun i ↦ hmean i.1 i.2
  let covMat := Matrix.of fun i j : F ↦ cov[Z i, Z j; P]
  let A : EuclideanSpace ℝ F →L[ℝ] EuclideanSpace ℝ F :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt covMat)
  have : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  let gsup : EuclideanSpace ℝ F → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : F ↦ z i)
  let f : EuclideanSpace ℝ F → ℝ := gsup ∘ A
  have hg_cont : Continuous gsup :=
    continuous_finset_sup'_euclideanSpace Finset.univ Finset.univ_nonempty
  have hA_sa : IsSelfAdjoint A := (CFC.sqrt_nonneg covMat).isSelfAdjoint.map _
  have hcoord_lip (z₁ z₂ : EuclideanSpace ℝ F) (i : F) :
      |A z₁ i - A z₂ i| ≤ σ * ‖z₁ - z₂‖ := by
    let e_i := EuclideanSpace.basisFun F ℝ i
    have hi_eq : A z₁ i - A z₂ i = ⟪A.adjoint e_i, z₁ - z₂⟫ := by
      have hsub : A z₁ i - A z₂ i = (A (z₁ - z₂)) i := by rw [map_sub]; rfl
      rw [hsub, ← EuclideanSpace.basisFun_inner F ℝ (A (z₁ - z₂)) i,
        ContinuousLinearMap.adjoint_inner_left]
    have hnorm_sq : ‖A.adjoint e_i‖ ^ 2 ≤ σ ^ 2 := by
      have hsq : ‖A.adjoint e_i‖ ^ 2 = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) covMat) e_i, e_i⟫ := by
        rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
          hA_sa.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← map_mul, CFC.sqrt_mul_sqrt_self covMat hcovMat.nonneg]
      have hdiag : ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) covMat) e_i, e_i⟫ = covMat i i := by
        rw [EuclideanSpace.inner_basisFun_real]
        simp [e_i, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hsq, hdiag]
      have hvar : covMat i i = ∫ ω, (X i.1 ω) ^ 2 ∂P := by
        simp only [covMat, Matrix.of_apply,
          covariance_self (hX.hasGaussianLaw_eval i.1).aemeasurable, Z]
        rw [variance_eq_integral (hX.hasGaussianLaw_eval i.1).aemeasurable]
        simp [hmean i.1 i.2]
      rw [hvar]
      exact hσ i.1 i.2
    have hnorm : ‖A.adjoint e_i‖ ≤ σ := by
      rw [← Real.sqrt_sq hσ0, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hnorm_sq
    rw [hi_eq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hlip : LipschitzWith σ.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal σ hσ0, abs_sub_le_iff]
    change f z₁ - f z₂ ≤ σ * ‖z₁ - z₂‖ ∧ f z₂ - f z₁ ≤ σ * ‖z₁ - z₂‖
    have hf1 (z : EuclideanSpace ℝ F) :
        f z = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A z i) := rfl
    rw [hf1 z₁, hf1 z₂]
    constructor
    · refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      have h1 := (abs_sub_le_iff.mp (hcoord_lip z₁ z₂ i)).1
      have h2 := Finset.le_sup' (fun j : F ↦ A z₂ j) (Finset.mem_univ i)
      linarith
    · refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      have h1 := (abs_sub_le_iff.mp (hcoord_lip z₁ z₂ i)).2
      have h2 := Finset.le_sup' (fun j : F ↦ A z₁ j) (Finset.mem_univ i)
      linarith
  let M_F : Ω → ℝ := fun ω ↦ F.sup' hF (fun i ↦ X i ω)
  have hM_meas : AEMeasurable M_F P :=
    aemeasurable_sup' hF fun i _ ↦ (hX.hasGaussianLaw_eval i).aemeasurable
  have hmap_f : P.map M_F = (stdGaussian (EuclideanSpace ℝ F)).map f := by
    have hsup_eq : M_F = gsup ∘ fun ω ↦ WithLp.toLp 2 (fun i : F ↦ Z i ω) := by
      ext ω
      refine le_antisymm (Finset.sup'_le hF _ fun i hi ↦
          Finset.le_sup' (fun j : F ↦ (WithLp.toLp 2 (fun k : F ↦ Z k ω)) j)
            (Finset.mem_univ ⟨i, hi⟩))
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ Finset.le_sup' (fun j ↦ X j ω) i.2)
    rw [hsup_eq, ← AEMeasurable.map_map_of_aemeasurable hg_cont.measurable.aemeasurable
        hlawY.aemeasurable, hlawY.map_eq]
    simp only [multivariateGaussian, zero_add]
    exact Measure.map_map hg_cont.measurable (by fun_prop)
  have hmean_eq : ∫ ω, M_F ω ∂P = ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ F) := by
    have h1 := integral_map hM_meas measurable_id.aestronglyMeasurable (f := id)
    have h2 := integral_map hlip.continuous.measurable.aemeasurable
      measurable_id.aestronglyMeasurable (μ := stdGaussian (EuclideanSpace ℝ F)) (f := id)
    exact h1.symm.trans (by simpa [hmap_f] using h2)
  have hsubG_f := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hlip
  have hsubG : HasSubgaussianMGF (fun ω ↦ M_F ω - ∫ ω', M_F ω' ∂P) (σ.toNNReal ^ 2) P := by
    rw [← HasSubgaussianMGF.id_map_iff (hM_meas.sub_const _)]
    have hcomp : P.map (fun ω ↦ M_F ω - ∫ ω', M_F ω' ∂P) =
        (stdGaussian (EuclideanSpace ℝ F)).map (fun z ↦ f z - ∫ z', f z' ∂stdGaussian _) := by
      have hid_eq : (fun ω ↦ M_F ω - ∫ ω', M_F ω' ∂P) = (fun x ↦ x - ∫ ω', M_F ω' ∂P) ∘ M_F :=
        rfl
      rw [hid_eq, ← AEMeasurable.map_map_of_aemeasurable
          (measurable_sub_const (∫ ω', M_F ω' ∂P)).aemeasurable hM_meas,
        hmap_f, Measure.map_map (measurable_sub_const _) hlip.continuous.measurable, hmean_eq]
      rfl
    rw [hcomp, HasSubgaussianMGF.id_map_iff (hlip.continuous.measurable.sub_const _).aemeasurable]
    exact hsubG_f
  refine ⟨hsubG, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · simpa [Real.coe_toNNReal σ hσ0] using hsubG.measure_ge_le hε
  · have hset : {ω | M_F ω ≤ ∫ ω', M_F ω' ∂P - ε} =
        {ω | ε ≤ -(M_F ω - ∫ ω', M_F ω' ∂P)} := by
      ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hset]
    simpa [Real.coe_toNNReal σ hσ0] using hsubG.neg.measure_ge_le hε

private lemma borell_tis_core_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (processRunningMax X T) P ∧
      HasSubgaussianMGF
        (fun ω ↦ processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P)
        (σ.toNNReal ^ 2) P := by
  have := hX.isProbabilityMeasure
  let M_n : ℕ → Ω → ℝ := fun n ω ↦
    (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)
  have hM_ae_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_n n ω) atTop (𝓝 (processRunningMax X T ω)) := by
    filter_upwards [hcont] with ω hω
    exact tendsto_sup'_dyadicGrid_processRunningMax hω
  have hM_meas : AEMeasurable (processRunningMax X T) P :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t _ ↦
        (hX.hasGaussianLaw_eval t).aemeasurable) hM_ae_tend
  have hA_tend : Tendsto (fun k : ℕ ↦ P {ω | processRunningMax X T ω ≤ (k : ℝ)})
      atTop (𝓝 (P (⋃ k : ℕ, {ω | processRunningMax X T ω ≤ (k : ℝ)}))) :=
    tendsto_measure_iUnion_atTop fun m n hmn ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans (Nat.cast_le.mpr hmn)
  have hA_univ : (⋃ k : ℕ, {ω | processRunningMax X T ω ≤ (k : ℝ)}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge _
  rw [hA_univ, measure_univ] at hA_tend
  have hA_real : Tendsto (fun k : ℕ ↦ P.real {ω | processRunningMax X T ω ≤ (k : ℝ)})
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hA_tend
  obtain ⟨k₀, hk₀⟩ := (hA_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  let B : ℝ := (k₀ : ℝ) + √(2 * σ ^ 2 * Real.log 4)
  have hB_nn : 0 ≤ B := add_nonneg (Nat.cast_nonneg k₀) (Real.sqrt_nonneg _)
  have hbdd (n : ℕ) : ∫ ω, M_n n ω ∂P ≤ B := by
    rcases hσ0.eq_or_lt with rfl | hσ_pos
    · have hae : M_n n =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ t ∈ dyadicGrid T n, X t ω = 0 :=
          (ae_ball_iff (dyadicGrid T n).countable_toSet).mpr fun t ht ↦ by
            have h0 : (∫ ω, (X t ω) ^ 2 ∂P).toNNReal = 0 :=
              Real.toNNReal_of_nonpos (by simpa using hσ t (dyadicGrid_subset_Icc n ht))
            exact (h0 ▸ hasSubgaussianMGF_of_centered_hasGaussianLaw (hX.hasGaussianLaw_eval t)
              (hmean t (dyadicGrid_subset_Icc n ht))).ae_eq_zero_of_hasSubgaussianMGF_zero
        filter_upwards [hall] with ω hω
        obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)
        change ((dyadicGrid T n).sup' (dyadicGrid_nonempty T n) fun t ↦ X t ω) = 0
        rw [heq, hω t ht]
      change ∫ ω, M_n n ω ∂P ≤ B
      rw [integral_congr_ae hae]
      change ∫ _ω, (0 : ℝ) ∂P ≤ B
      rw [integral_zero]
      exact hB_nn
    · have hmn_le : P.real {ω | processRunningMax X T ω ≤ (k₀ : ℝ)} ≤
          P.real {ω | M_n n ω ≤ (k₀ : ℝ)} := by
        refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
        filter_upwards [hcont] with ω hω hle
        have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
        exact (Finset.sup'_le (dyadicGrid_nonempty T n) _ fun t ht ↦
          le_csSup hK.bddAbove ⟨t, dyadicGrid_subset_Icc n ht, rfl⟩).trans hle
      have hhalf : 1 / 2 < P.real {ω | M_n n ω ≤ (k₀ : ℝ)} := hk₀.trans_le hmn_le
      by_contra! hgt
      let ε : ℝ := √(2 * σ ^ 2 * Real.log 4)
      have hε : 0 ≤ ε := Real.sqrt_nonneg _
      have hsub_set : {ω | M_n n ω ≤ (k₀ : ℝ)} ⊆ {ω | M_n n ω ≤ ∫ ω', M_n n ω' ∂P - ε} :=
        fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; dsimp [B] at hgt; linarith
      have hbt := (borell_tis_finset hX (dyadicGrid_nonempty T n)
        (fun t ht ↦ hmean t (dyadicGrid_subset_Icc n ht)) hσ0
        (fun t ht ↦ hσ t (dyadicGrid_subset_Icc n ht))).2.2 ε hε
      have hexp : Real.exp (-ε ^ 2 / (2 * σ ^ 2)) = 1 / 4 := by
        have hsq : ε ^ 2 = 2 * σ ^ 2 * Real.log 4 :=
          Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
        rw [hsq]
        have hne : 2 * σ ^ 2 ≠ 0 := by positivity
        rw [show -(2 * σ ^ 2 * Real.log 4) / (2 * σ ^ 2) = -Real.log 4 by field_simp,
          Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hle_quarter : P.real {ω | M_n n ω ≤ (k₀ : ℝ)} ≤ 1 / 4 :=
        (measureReal_mono hsub_set).trans (hbt.trans_eq hexp)
      linarith
  have hint_n (n : ℕ) : Integrable (M_n n) P :=
    integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
      fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable
  obtain ⟨hM_int, htend_int, _⟩ := tendsto_integral_processRunningMax_of_bdd
    (fun t _ ↦ (hX.hasGaussianLaw_eval t).aemeasurable)
    (hX.hasGaussianLaw_eval 0).integrable (hmean 0 ⟨le_rfl, zero_le⟩) hcont hB_nn hbdd hint_n
  have hsub_n (n : ℕ) := (borell_tis_finset hX (dyadicGrid_nonempty T n)
    (fun t ht ↦ hmean t (dyadicGrid_subset_Icc n ht)) hσ0
    (fun t ht ↦ hσ t (dyadicGrid_subset_Icc n ht))).1
  have hbound (t : ℝ) : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (t * (processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P))) ∂P ≤
      ENNReal.ofReal (Real.exp ((σ.toNNReal ^ 2 : ℝ≥0) * t ^ 2 / 2)) := by
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (Real.exp (t * (M_n n ω - ∫ ω', M_n n ω' ∂P)))
    have hg_meas (n : ℕ) : AEMeasurable (g n) P :=
      ((hint_n n).aemeasurable.sub_const _).const_mul t |>.exp.ennreal_ofReal
    have hliminf : ∀ᵐ ω ∂P,
        ENNReal.ofReal
          (Real.exp (t * (processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P))) =
          Filter.liminf (fun n ↦ g n ω) atTop := by
      filter_upwards [hM_ae_tend] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        ((hω.sub htend_int).const_mul t))).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le' hg_meas).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hsub_n n).integrable_exp_mul t)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((hsub_n n).mgf_le t)
  have hint_exp (t : ℝ) : Integrable
      (fun ω ↦ Real.exp (t * (processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P))) P :=
    (integrable_toReal_of_lintegral_ne_top
      (((hM_meas.sub_const _).const_mul t).exp.ennreal_ofReal)
      ((hbound t).trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun ω ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine ⟨hM_int, hint_exp, fun t ↦ ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
  rw [mgf, ofReal_integral_eq_lintegral_ofReal (hint_exp t)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hbound t

/-- Integrability of `processRunningMax X T` for any centered Gaussian process with
almost-surely continuous paths on `[0, T]`. -/
theorem integrable_processRunningMax_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) :
    Integrable (processRunningMax X T) P := by
  let σSq : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P
  have hK : IsCompact ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_integral_sq_Icc_of_ae_continuousOn hX hmean hcont)
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ≥0) T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
    obtain ⟨M, hM⟩ := hK.bddAbove; exact ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ hM ⟨t.1, t.2, rfl⟩⟩
  have hσ_nn : 0 ≤ σSq := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    (le_ciSup hbdd ⟨0, ⟨le_rfl, zero_le⟩⟩)
  exact (borell_tis_core_Icc hX hmean hcont (Real.sqrt_nonneg _)
    (fun t ht ↦ by rw [Real.sq_sqrt hσ_nn]; exact le_ciSup hbdd ⟨t, ht⟩)).1

/-- Sub-Gaussian MGF concentration of `processRunningMax X T - E[processRunningMax X T]` with
variance proxy `σ^2`. -/
theorem hasSubgaussianMGF_processRunningMax_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2) :
    HasSubgaussianMGF
      (fun ω ↦ processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P)
      (σ.toNNReal ^ 2) P :=
  (borell_tis_core_Icc hX hmean hcont hσ0 hσ).2

/-- **Borell–TIS inequality on `[0, T]`**: for any centered Gaussian process `X` with
almost-surely continuous paths on `[0, T]` and `∀ t ∈ [0, T], E[X_t^2] ≤ σ^2`,
`processRunningMax X T` is integrable and for all `u ≥ E[processRunningMax X T]`,
`P.real {u < processRunningMax X T} ≤ exp (-(u - E[processRunningMax X T])^2 / (2 * σ^2))`. -/
theorem measureReal_processRunningMax_gt_le_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    {u : ℝ} (hu : ∫ ω, processRunningMax X T ω ∂P ≤ u) :
    P.real {ω | u < processRunningMax X T ω} ≤
      Real.exp (-(u - ∫ ω, processRunningMax X T ω ∂P) ^ 2 / (2 * σ ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hsub := hasSubgaussianMGF_processRunningMax_sub_integral hX hmean hcont hσ0 hσ
  have hset : {ω | u < processRunningMax X T ω} ⊆
      {ω | u - ∫ ω', processRunningMax X T ω' ∂P ≤
        processRunningMax X T ω - ∫ ω', processRunningMax X T ω' ∂P} :=
    fun ω hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  refine (measureReal_mono hset).trans ?_
  simpa [Real.coe_toNNReal σ hσ0] using hsub.measure_ge_le (sub_nonneg.mpr hu)

/-- **Borell–TIS inequality on `[0, T]` (strict tail form)**: integrability of
`processRunningMax X T` and exponential upper tail bound for `u > E[processRunningMax X T]`. -/
theorem borell_tis_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (processRunningMax X T) P ∧
      ∀ u : ℝ, ∫ ω, processRunningMax X T ω ∂P < u →
        P.real {ω | u < processRunningMax X T ω} ≤
          Real.exp (-(u - ∫ ω, processRunningMax X T ω ∂P) ^ 2 / (2 * σ ^ 2)) :=
  ⟨(borell_tis_core_Icc hX hmean hcont hσ0 hσ).1,
    fun _ hu ↦ measureReal_processRunningMax_gt_le_of_isGaussianProcess hX hmean hcont hσ0 hσ hu.le⟩

/-- **Borell–TIS inequality on `[0, T]` with exact `σ_T^2 = sup_{t ∈ [0, T]} E[X_t^2]`**. -/
theorem borell_tis_Icc_sSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) :
    Integrable (processRunningMax X T) P ∧
      ∀ u : ℝ, ∫ ω, processRunningMax X T ω ∂P < u →
        P.real {ω | u < processRunningMax X T ω} ≤
          Real.exp (-(u - ∫ ω, processRunningMax X T ω ∂P) ^ 2 /
            (2 * ⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P)) := by
  let σSq : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P
  have hK : IsCompact ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_integral_sq_Icc_of_ae_continuousOn hX hmean hcont)
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ≥0) T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
    obtain ⟨M, hM⟩ := hK.bddAbove; exact ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ hM ⟨t.1, t.2, rfl⟩⟩
  have hσ_nn : 0 ≤ σSq := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    (le_ciSup hbdd ⟨0, ⟨le_rfl, zero_le⟩⟩)
  have hbt := borell_tis_Icc hX hmean hcont (Real.sqrt_nonneg _)
    (fun t ht ↦ by rw [Real.sq_sqrt hσ_nn]; exact le_ciSup hbdd ⟨t, ht⟩)
  simpa only [Real.sq_sqrt hσ_nn] using hbt

end BorellTIS

end Papers.arxiv_2408_08240
