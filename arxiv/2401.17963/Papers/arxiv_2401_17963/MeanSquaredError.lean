module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_17963.Defs
public import Papers.arxiv_2401_17963.InvariantRep
public import Papers.arxiv_2401_17963.LogConcaveProposal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Mean Squared Error Analysis for the MSC Estimator

Formalization of Section 3 of Austin Brown, "A non-asymptotic error analysis for parallel Monte
Carlo estimation from many short Markov chains" (`arXiv:2401.17963`): mean squared bias bound
(Proposition 1), conditional variance bound (Proposition 2) together with a concrete 3-state
counterexample to the printed geometric-series factor in Proposition 2, combined MSE bound and
ratio bound (Theorem 1).

## Main declarations

* Section 3, Proposition 1: `msc_bias_mse_bound`.
* Section 3, Proposition 2: `msc_variance_bound` and
  `printed_proposition_variance_false` (source erratum counterexample).
* Section 3, Theorem 1: `msc_mse_bound`, `msc_mse_bound_geom`,
  and `msc_mse_ratio_bound`.

## Formalization Notes

1. **Proposition 2 (`\label{proposition:variance}`, line 267 & Appendix A line 1090)**: the printed
   geometric series sum $\sum_{k=1}^n \gamma_R^{k/2} \le (\gamma_R/2)/(1 - \gamma_R/2)$ confuses
   $\sqrt{\gamma_R}$ with $\gamma_R/2$; the true bound is $\sqrt{\gamma_R}/(1 - \sqrt{\gamma_R})$,
   yielding $\gamma_R (R + K) / (M (1 - \sqrt{\gamma_R})^2)$ (`msc_variance_bound`), disproved in
   printed form by `printed_proposition_variance_false`.
2. **Theorem 1 & ratio bound (lines 285, 311–326)**: inherit the repaired
   $(1 - \sqrt{\gamma_R})^{-2}$ variance denominator, giving constant $16$ (in place of $6.25$)
   in `msc_mse_ratio_bound`.
-/

@[expose] public section
noncomputable section

attribute [local instance 10] Classical.propDecidable

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Real Set TauCeti
open TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2401_17963

/-! ### 1. Auxiliary algebraic, i.i.d. sample-mean variance, and self-normalized IS bounds -/
section AuxIS

private lemma amgm_ratio_le {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (a b : ℝ) :
    a * b ≤ (r2 / (2 * r1)) * a ^ 2 + (r1 / (2 * r2)) * b ^ 2 := by
  have hdiv := div_nonneg (sq_nonneg (r2 * a - r1 * b))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hr1 hr2).le)
  have h_id : (r2 * a - r1 * b) ^ 2 / (2 * (r1 * r2)) =
      (r2 / (2 * r1)) * a ^ 2 + (r1 / (2 * r2)) * b ^ 2 - a * b := by
    field_simp [hr1.ne', hr2.ne']; ring
  linarith

private lemma add_sq_le_one_add {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + α) * a ^ 2 + (1 + α⁻¹) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt α * a - (Real.sqrt α)⁻¹ * b) ^ 2 := sq_nonneg _
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have h_id : (Real.sqrt α * a - (Real.sqrt α)⁻¹ * b) ^ 2 =
      (1 + α) * a ^ 2 + (1 + α⁻¹) * b ^ 2 - (a + b) ^ 2 := by
    calc (Real.sqrt α * a - (Real.sqrt α)⁻¹ * b) ^ 2
        = Real.sqrt α ^ 2 * a ^ 2 - 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (a * b) +
            ((Real.sqrt α) ^ 2)⁻¹ * b ^ 2 := by ring
      _ = α * a ^ 2 - 2 * (a * b) + α⁻¹ * b ^ 2 := by
          rw [Real.sq_sqrt hα.le, mul_inv_cancel₀ hs_ne, mul_one]
      _ = _ := by ring
  linarith

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i ^ 2 + ∑ j ∈ s.erase i, f i * f j) := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase s _ hi, sq]

private lemma integrable_of_sq_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → ℝ} (hh_meas : Measurable h)
    (hh_sq : Integrable (fun x ↦ h x ^ 2) μ) : Integrable h μ := by
  refine ((integrable_const (1 : ℝ)).add hh_sq).mono' hh_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|h x| - 1), sq_abs (h x), abs_nonneg (h x)]

private lemma integral_pi_avg_sub_sq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ} (hh_meas : Measurable h) (hh_sq : Integrable (fun x ↦ h x ^ 2) μ) :
    Integrable (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, h (y i) - ∫ x, h x ∂μ) ^ 2)
      (Measure.pi fun _ : ι ↦ μ) ∧
    ∫ y : ι → α, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, h (y i) - ∫ x, h x ∂μ) ^ 2
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      (Fintype.card ι : ℝ)⁻¹ * (∫ x, h x ^ 2 ∂μ - (∫ x, h x ∂μ) ^ 2) := by
  let μN := Measure.pi (fun _ : ι ↦ μ)
  let m : ℝ := ∫ x, h x ∂μ
  let g : α → ℝ := fun x ↦ h x - m
  have hh_int : Integrable h μ := integrable_of_sq_integrable μ hh_meas hh_sq
  have hg_meas : Measurable g := hh_meas.sub measurable_const
  have hg_int : Integrable g μ := hh_int.sub (integrable_const m)
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    simp only [g]; rw [integral_sub hh_int (integrable_const m), integral_const, probReal_univ,
      one_smul]; exact sub_self m
  have hg_sq_eq : (fun x ↦ g x ^ 2) = fun x ↦ (h x ^ 2 - 2 * m * h x) + m ^ 2 := by
    ext x; dsimp only [g]; ring
  have hg_sub_int : Integrable (fun x ↦ h x ^ 2 - 2 * m * h x) μ :=
    hh_sq.sub (hh_int.const_mul (2 * m))
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := by
    rw [hg_sq_eq]; exact hg_sub_int.add (integrable_const (m ^ 2))
  have hg_sq_mean : ∫ x, g x ^ 2 ∂μ = ∫ x, h x ^ 2 ∂μ - m ^ 2 := by
    rw [hg_sq_eq, integral_add hg_sub_int (integrable_const (m ^ 2)),
      integral_sub hh_sq (hh_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]; dsimp only [m]; ring
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hrew : (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, h (y i) - m) ^ 2) =
      fun y ↦ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
        (∑ i : ι, g (y i) ^ 2 + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, g (y i) * g (y j)) := by
    ext y
    have hdiff : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, h (y i) - m =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g (y i) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    rw [hdiff, mul_pow, finset_sum_sq, Finset.sum_add_distrib]
  have hdiag_int : ∀ i : ι, Integrable (fun y : ι → α ↦ g (y i) ^ 2) μN := fun i ↦
    ((measurePreserving_eval (fun _ : ι ↦ μ) i).integrable_comp
      (hg_meas.pow_const 2).aestronglyMeasurable).mpr hg_sq_int
  have hoff_int : ∀ i j : ι, Integrable (fun y : ι → α ↦ g (y i) * g (y j)) μN := fun i j ↦ by
    refine (((hdiag_int i).const_mul (1 / 2)).add ((hdiag_int j).const_mul (1 / 2))).mono'
      ((hg_meas.comp (measurable_pi_apply i)).mul
        (hg_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    have hle := amgm_ratio_le zero_lt_one zero_lt_one |g (y i)| |g (y j)|
    rwa [show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num, sq_abs, sq_abs] at hle
  have hint_all : Integrable
      (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, h (y i) - m) ^ 2) μN := by
    rw [hrew]; exact ((integrable_sum_finset _ fun i _ ↦ hdiag_int i).add
      (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        hoff_int i j)).const_mul _
  refine ⟨hint_all, ?_⟩; rw [hrew, integral_const_mul,
    integral_add (integrable_sum_finset _ fun i _ ↦ hdiag_int i)
      (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hoff_int i j),
    integral_sum_finset _ fun i _ ↦ hdiag_int i,
    integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hoff_int i j]
  simp_rw [integral_sum_finset _ fun j _ ↦ hoff_int _ j]
  have hdiag_val : ∀ i : ι, ∫ y : ι → α, g (y i) ^ 2 ∂μN = ∫ x, h x ^ 2 ∂μ - m ^ 2 := fun i ↦ by
    have hmap_g2 : ∫ x, g x ^ 2 ∂(μN.map fun y : ι → α ↦ y i) = ∫ y : ι → α, g (y i) ^ 2 ∂μN :=
      integral_map (measurable_pi_apply i).aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable
    rw [← hmap_g2, (measurePreserving_eval (fun _ : ι ↦ μ) i).map_eq, hg_sq_mean]
  have hoff_val : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ∫ y : ι → α, g (y i) * g (y j) ∂μN = 0 :=
    fun i ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hind : IndepFun (fun y : ι → α ↦ g (y i)) (fun y : ι → α ↦ g (y j)) μN :=
        (iIndepFun_pi fun _ ↦ hg_meas.aemeasurable).indepFun (Finset.ne_of_mem_erase hj).symm
      have hmul := hind.integral_mul_eq_mul_integral
        (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hg_meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      simp only [Pi.mul_apply] at hmul
      rw [hmul, ← integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : ι ↦ μ) i).map_eq, hg_mean, zero_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag_val i, Finset.sum_eq_zero fun i _ ↦ hoff_val i,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((Fintype.card ι : ℝ) * (∫ x, h x ^ 2 ∂μ - m ^ 2))
      = ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)) *
          ((Fintype.card ι : ℝ)⁻¹ * (∫ x, h x ^ 2 ∂μ - m ^ 2)) := by ring
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (∫ x, h x ^ 2 ∂μ - m ^ 2) := by
        rw [inv_mul_cancel₀ hcard_ne, one_mul]

private lemma abs_sum_selfNormWeight_sub_avg_le {X : Type*} {N : ℕ} [NeZero N]
    {w g : X → ℝ} (hw : ∀ x, 0 ≤ w x) {M_g : ℝ} (hg : ∀ x, |g x| ≤ M_g) (y : Fin N → X) :
    |∑ i : Fin N, selfNormWeight w y i * g (y i) - (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i)| ≤
      M_g * |(N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1| := by
  let S : ℝ := ∑ j : Fin N, w (y j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hw (y j)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hw0 : ∀ i : Fin N, w (y i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw (y j)).mp hS0.symm i (Finset.mem_univ i)
    have hnot_pos : ¬ 0 < S := by linarith
    rw [show (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) = 0 by simp [hw0],
      show (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) = 0 by simp [hw0],
      sub_zero, zero_sub, abs_neg, abs_one, mul_one]
    calc |∑ i : Fin N, selfNormWeight w y i * g (y i)|
        ≤ ∑ i : Fin N, |selfNormWeight w y i * g (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (N : ℝ)⁻¹ * M_g := Finset.sum_le_sum fun i _ ↦ by
          rw [selfNormWeight_of_not_pos hnot_pos, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hg (y i)) (by positivity)
      _ = M_g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hN_pos.ne', one_mul]
  · have h_id : ∑ i : Fin N, selfNormWeight w y i * g (y i) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) =
        (∑ i : Fin N, selfNormWeight w y i * g (y i)) * (1 - (N : ℝ)⁻¹ * S) := by
      simp_rw [selfNormWeight_of_pos hS_pos, rawSelfNormWeight_def]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change w (y i) / S * g (y i) - (N : ℝ)⁻¹ * (w (y i) * g (y i)) =
        w (y i) / S * g (y i) * (1 - (N : ℝ)⁻¹ * S)
      field_simp [hS_pos.ne', hN_pos.ne']
    rw [h_id, abs_mul, abs_sub_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ i : Fin N, selfNormWeight w y i * g (y i)|
        ≤ ∑ i : Fin N, |selfNormWeight w y i * g (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, selfNormWeight w y i * M_g := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (selfNormWeight_nonneg (fun j ↦ hw (y j)) i)]
          exact mul_le_mul_of_nonneg_left (hg (y i)) (selfNormWeight_nonneg (fun j ↦ hw (y j)) i)
      _ = M_g := by rw [← Finset.sum_mul, sum_selfNormWeight, one_mul]

private lemma withDensity_weight_integrals {X : Type*} [MeasurableSpace X]
    {Q P_inv : Measure X} [IsProbabilityMeasure P_inv]
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv) :
    Integrable w Q ∧ ∫ x, w x ∂Q = 1 ∧
    Integrable (fun x ↦ w x ^ 2) Q ∧ ∫ x, w x ^ 2 ∂Q = ∫ x, w x ∂P_inv := by
  have huniv : ∫⁻ x, ENNReal.ofReal (w x) ∂Q = 1 := by
    have h1 : P_inv Set.univ = 1 := measure_univ
    rwa [hP_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hw_int_Q : Integrable w Q := ⟨hw_meas.aestronglyMeasurable, by
    have habs : ∀ x, ‖w x‖ₑ = ENNReal.ofReal (w x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nonneg x)]
    simp_rw [HasFiniteIntegral, habs]; rw [huniv]; exact ENNReal.one_lt_top⟩
  have hw_mean_Q : ∫ x, w x ∂Q = 1 := ENNReal.ofReal_eq_one.mp
    ((ofReal_integral_eq_lintegral_ofReal hw_int_Q (Eventually.of_forall hw_nonneg)).trans huniv)
  have hw_sq_lint : ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂Q = ∫⁻ x, ENNReal.ofReal (w x) ∂P_inv := by
    rw [hP_eq,
      lintegral_withDensity_eq_lintegral_mul Q hw_meas.ennreal_ofReal hw_meas.ennreal_ofReal]
    congr 1; ext x; simp only [Pi.mul_apply, sq, ENNReal.ofReal_mul (hw_nonneg x)]
  have hw_sq_int_Q : Integrable (fun x ↦ w x ^ 2) Q :=
    ⟨(hw_meas.pow_const 2).aestronglyMeasurable, by
      have habs : ∀ x, ‖w x ^ 2‖ₑ = ENNReal.ofReal (w x ^ 2) := fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [HasFiniteIntegral, habs]; rw [hw_sq_lint,
        ← ofReal_integral_eq_lintegral_ofReal hw_int_P (Eventually.of_forall hw_nonneg)]
      exact ENNReal.ofReal_lt_top⟩
  have hw_sq_mean_Q : ∫ x, w x ^ 2 ∂Q = ∫ x, w x ∂P_inv := by
    have hcoe : (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ↑((Real.toNNReal ∘ w) x) := rfl
    symm; rw [hP_eq, hcoe, integral_withDensity_eq_integral_smul
      (continuous_real_toNNReal.measurable.comp hw_meas)]
    simp only [Function.comp_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw_nonneg _),
      sq]
  exact ⟨hw_int_Q, hw_mean_Q, hw_sq_int_Q, hw_sq_mean_Q⟩

end AuxIS

/-! ### 2. Proposition 1: Mean squared bias bound (`msc_bias_mse_bound`) -/
section BiasBound

private lemma msc_bias_mse_bound_aux {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V f γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x) :
    let C := driftSublevelSet f R
    let μJ := mscJointMeasure Q P hw_meas N M
    Integrable (fun ω ↦
      (∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 - ∫ x, φ x ∂P_inv) ^ 2) μJ ∧
    ∫ ω, (∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 - ∫ x, φ x ∂P_inv) ^ 2 ∂μJ ≤
      (4 * driftBiasConst V f γ K R ^ 2 * ∫ x, w x ∂P_inv - 2 * driftBiasConst V f γ K R ^ 2) /
        (N * (1 - gammaR γ K R) ^ 2) := by
  intro C μJ
  let g : X → ℝ := returnKernelOp P C φ
  let M_g : ℝ := driftBiasConst V f γ K R / (1 - gammaR γ K R)
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have hg_meas : Measurable g := measurable_returnKernelOp P hC hφ
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  have hg_bound : ∀ x, |g x| ≤ M_g := returnKernelOp_le_driftBiasConst hdrift hR_pos hR hne
    (bddAbove_driftBiasImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.f_nonneg x) hM_V) hφ hφf
  have hMg_nonneg : 0 ≤ M_g := by
    obtain ⟨x₀, _⟩ := hne; exact (abs_nonneg (g x₀)).trans (hg_bound x₀)
  have hV_int : IntegrableOn V C P_inv :=
    IntegrableOn.of_bound (measure_lt_top P_inv C) hdrift.measurable_V.aestronglyMeasurable M_V
      (ae_restrict_of_forall_mem hC fun x hx ↦
        (Real.norm_of_nonneg (hdrift.V_nonneg x)).trans_le (hM_V x hx))
  obtain ⟨_, _, h_rep⟩ := integral_returnKernelOp_eq hdrift hR_pos hR hinv huniq hV_int hφ hφf
  obtain ⟨hw_int_Q, hw_mean_Q, hw_sq_int_Q, hw_sq_mean_Q⟩ :=
    withDensity_weight_integrals hw_meas hw_nonneg hP_eq hw_int_P
  have hwg_mean_Q : ∫ x, w x * g x ∂Q = ∫ x, φ x ∂P_inv := by
    have hcoe : (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ↑((Real.toNNReal ∘ w) x) := rfl
    dsimp only [g, C]; rw [← h_rep, hP_eq, hcoe,
      integral_withDensity_eq_integral_smul (continuous_real_toNNReal.measurable.comp hw_meas)]
    simp only [Function.comp_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw_nonneg _)]
  have hg_sq_le : ∀ x, g x ^ 2 ≤ M_g ^ 2 := fun x ↦ by
    rw [← sq_abs (g x)]; exact (sq_le_sq₀ (abs_nonneg (g x)) hMg_nonneg).mpr (hg_bound x)
  have hwg_sq_int_Q : Integrable (fun x ↦ (w x * g x) ^ 2) Q :=
    (hw_sq_int_Q.const_mul (M_g ^ 2)).mono'
      ((hw_meas.mul hg_meas).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (M_g ^ 2)]
        exact mul_le_mul_of_nonneg_left (hg_sq_le x) (sq_nonneg _))
  have hwg_sq_mean_Q : ∫ x, (w x * g x) ^ 2 ∂Q ≤ M_g ^ 2 * ∫ x, w x ∂P_inv := by
    rw [← hw_sq_mean_Q, ← integral_const_mul]
    refine integral_mono hwg_sq_int_Q (hw_sq_int_Q.const_mul (M_g ^ 2)) fun x ↦ ?_
    rw [mul_pow, mul_comm (M_g ^ 2)]; exact mul_le_mul_of_nonneg_left (hg_sq_le x) (sq_nonneg _)
  let μY := Measure.pi (fun _ : Fin N ↦ Q)
  obtain ⟨hvar1_int, hvar1_le⟩ := integral_pi_avg_sub_sq_le (ι := Fin N) Q hw_meas hw_sq_int_Q
  obtain ⟨hvar2_int, hvar2_le⟩ :=
    integral_pi_avg_sub_sq_le (ι := Fin N) Q (hw_meas.mul hg_meas) hwg_sq_int_Q
  simp only [Fintype.card_fin, hw_mean_Q, hw_sq_mean_Q] at hvar1_int hvar1_le
  simp only [Fintype.card_fin, Pi.mul_apply, hwg_mean_Q] at hvar2_int hvar2_le
  let F_Y : (Fin N → X) → ℝ := fun y ↦
    (∫ x, g x ∂selfNormInitKernel hw_meas y - ∫ x, φ x ∂P_inv) ^ 2
  have hF_Y_eq : F_Y = fun y ↦
      (∑ i : Fin N, selfNormWeight w y i * g (y i) - ∫ x, φ x ∂P_inv) ^ 2 :=
    funext fun y ↦ by
      dsimp only [F_Y]
      rw [integral_selfNormInitKernel_of_nonneg hw_meas (fun j ↦ hw_nonneg (y j))
        hg_meas.stronglyMeasurable]
  have hF_Y_meas : Measurable F_Y := by
    rw [hF_Y_eq]; exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_selfNormWeight hw_meas i).mul (hg_meas.comp (measurable_pi_apply i))).sub
        measurable_const).pow_const 2
  have hF_Y_pt : ∀ y : Fin N → X, F_Y y ≤
      2 * M_g ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1) ^ 2 +
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv) ^ 2 := fun y ↦ by
    rw [hF_Y_eq]; dsimp only
    let a := ∑ i : Fin N, selfNormWeight w y i * g (y i) -
      (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i)
    let b := (N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv
    have ha_le : a ^ 2 ≤ M_g ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1) ^ 2 := by
      rw [← sq_abs a, ← sq_abs ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1), ← mul_pow]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
        (abs_sum_selfNormWeight_sub_avg_le hw_nonneg hg_bound y)
    rw [show ∑ i : Fin N, selfNormWeight w y i * g (y i) - ∫ x, φ x ∂P_inv = a + b by
      dsimp only [a, b]; ring]
    nlinarith [sq_nonneg (a - b)]
  have hdom_int : Integrable (fun y : Fin N → X ↦
      2 * M_g ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1) ^ 2 +
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv) ^ 2) μY :=
    (hvar1_int.const_mul (2 * M_g ^ 2)).add (hvar2_int.const_mul 2)
  have hF_Y_int : Integrable F_Y μY := hdom_int.mono' hF_Y_meas.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hF_Y_pt y))
  have hvar2_le' : ∫ y : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv) ^ 2 ∂μY ≤
      (N : ℝ)⁻¹ * (M_g ^ 2 * ∫ x, w x ∂P_inv - (∫ x, φ x ∂P_inv) ^ 2) :=
    hvar2_le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hwg_sq_mean_Q _) (by positivity))
  have h1 : ∫ y, F_Y y ∂μY ≤ 2 * M_g ^ 2 * ((N : ℝ)⁻¹ * (∫ x, w x ∂P_inv - 1 ^ 2)) +
        2 * ((N : ℝ)⁻¹ * (M_g ^ 2 * ∫ x, w x ∂P_inv - (∫ x, φ x ∂P_inv) ^ 2)) := by
    calc ∫ y, F_Y y ∂μY ≤ ∫ y, (2 * M_g ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1) ^ 2 +
            2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv) ^ 2) ∂μY :=
          integral_mono hF_Y_int hdom_int hF_Y_pt
      _ = 2 * M_g ^ 2 * ∫ y, ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) - 1) ^ 2 ∂μY +
            2 * ∫ y, ((N : ℝ)⁻¹ * ∑ i : Fin N, w (y i) * g (y i) - ∫ x, φ x ∂P_inv) ^ 2 ∂μY := by
          rw [integral_add (hvar1_int.const_mul _) (hvar2_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by gcongr
  have hne1 : 1 - gammaR γ K R ≠ 0 := (one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR).ne'
  have hneN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq_nn : 0 ≤ (∫ x, φ x ∂P_inv) ^ 2 := sq_nonneg _
  have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  dsimp only [M_g] at h1
  have h_alg : 2 * (driftBiasConst V f γ K R / (1 - gammaR γ K R)) ^ 2 *
        ((N : ℝ)⁻¹ * (∫ x, w x ∂P_inv - 1 ^ 2)) +
      2 * ((N : ℝ)⁻¹ * ((driftBiasConst V f γ K R / (1 - gammaR γ K R)) ^ 2 * ∫ x, w x ∂P_inv)) =
      (4 * driftBiasConst V f γ K R ^ 2 * ∫ x, w x ∂P_inv - 2 * driftBiasConst V f γ K R ^ 2) /
        (N * (1 - gammaR γ K R) ^ 2) := by
    field_simp [hne1, hneN]; ring
  refine ⟨(integrable_map_measure hF_Y_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    ((mscJointMeasure_fst Q P hw_meas N M).symm ▸ hF_Y_int), ?_⟩
  rw [← integral_map measurable_fst.aemeasurable hF_Y_meas.aestronglyMeasurable,
    mscJointMeasure_fst]
  nlinarith

/-- **Proposition 1 (`\label{proposition:bias}`, mean squared bias bound)**: under
`DriftCondition P V f γ K` with $R > K / (1 - \gamma)$, $\sup_{x \in C} V(x) < \infty$, and
$w = \mathrm{d}\Pi / \mathrm{d}Q \in L^1(\Pi)$, for every measurable $\varphi$ with
$|\varphi| \le f$,
$$\mathbb{E}\left[\left(\int \mathcal{K}_C \varphi\,\mathrm{d}\Pi_Y^N -
\int \varphi\,\mathrm{d}\Pi\right)^2\right]
\le \frac{4 A_R^2 \int w\,\mathrm{d}\Pi - 2 A_R^2}{N (1 - \gamma_R)^2}.$$ -/
theorem msc_bias_mse_bound {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V f γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x) :
    ∫ ω, (∫ x, returnKernelOp P (driftSublevelSet f R) φ x ∂selfNormInitKernel hw_meas ω.1 -
      ∫ x, φ x ∂P_inv) ^ 2 ∂mscJointMeasure Q P hw_meas N M ≤
      (4 * driftBiasConst V f γ K R ^ 2 * ∫ x, w x ∂P_inv - 2 * driftBiasConst V f γ K R ^ 2) /
        (N * (1 - gammaR γ K R) ^ 2) :=
  (msc_bias_mse_bound_aux hdrift hR_pos hR hinv huniq hw_meas hw_nonneg hP_eq hw_int_P hne hV_bdd
    hφ hφf).2

end BiasBound

/-! ### 3. Proposition 2: Conditional variance bound & printed erratum counterexample -/
section VarianceBound

private lemma ae_eval_zero_mem {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] {C : Set X} (hC : MeasurableSet C) {x : X} (hx : x ∈ C) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∈ C := by
  rw [ae_iff, show {ω : ℕ → X | ω 0 ∉ C} = (fun ω : ℕ → X ↦ ω 0) ⁻¹' Cᶜ from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) hC.compl,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC.compl]; simp [hx]

private lemma ae_eval_zero_notMem {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] {C : Set X} (hC : MeasurableSet C) {x : X} (hx : x ∉ C) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∉ C := by
  rw [ae_iff, show {ω : ℕ → X | ¬ ω 0 ∉ C} = (fun ω : ℕ → X ↦ ω 0) ⁻¹' C by ext; simp,
    ← Measure.map_apply (measurable_pi_apply 0) hC,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC]; simp [hx]

private lemma firstReturnTime_gt_of_notMem {X : Type*} {C : Set X} {ω : ℕ → X} {k : ℕ}
    (hk_le : (k : WithTop ℕ) ≤ firstReturnTime C ω) (hkC : ω k ∉ C) :
    ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω := by
  by_contra hlt; push Not at hlt
  have hle : firstReturnTime C ω ≤ (k : WithTop ℕ) := by
    cases hτ : firstReturnTime C ω with
    | top => rw [hτ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [hτ] at hlt
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt))
  obtain ⟨j, hj, hjC⟩ := firstReturnTime_le_iff.mp hle
  have hjk : j = k := le_antisymm hj.2 (WithTop.coe_le_coe.mp
    (le_trans hk_le (firstReturnTime_le_iff.mpr ⟨j, ⟨hj.1, le_rfl⟩, hjC⟩)))
  exact hkC (hjk ▸ hjC)

private lemma integrable_V_eval_of_drift {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K : ℝ}
    (hdrift : DriftCondition P V f γ K) (x : X) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun ω : ℕ → X ↦ V (ω k)) (markovChainLaw (Measure.dirac x) P) := by
  have hpow_univ : ∀ m : ℕ, ((P ^ m : Kernel X X) x) Set.univ = 1 := fun m ↦ by
    induction m with
    | zero =>
      change (Kernel.id x) Set.univ = 1; rw [Kernel.id_apply, Measure.dirac_apply' _ .univ]; simp
    | succ m ih =>
      rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.bind_apply MeasurableSet.univ P.aemeasurable]; simp [ih]
  have hfin : ∀ m : ℕ, 1 ≤ m → ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ m : Kernel X X) x) < ⊤ := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      rw [pow_one, ← ofReal_integral_eq_lintegral_ofReal (hdrift.integrable_V x)
        (Eventually.of_forall hdrift.V_nonneg)]; exact ENNReal.ofReal_lt_top
    | succ m _ ih =>
      rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.lintegral_bind P.aemeasurable hdrift.measurable_V.ennreal_ofReal.aemeasurable]
      calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (V z) ∂P y ∂((P ^ m : Kernel X X) x)
          ≤ ∫⁻ y, (ENNReal.ofReal (V y) + ENNReal.ofReal K) ∂((P ^ m : Kernel X X) x) :=
            lintegral_mono fun y ↦ by
              rw [← ofReal_integral_eq_lintegral_ofReal (hdrift.integrable_V y)
                (Eventually.of_forall hdrift.V_nonneg),
                ← ENNReal.ofReal_add (hdrift.V_nonneg y) hdrift.K_pos.le]
              exact ENNReal.ofReal_le_ofReal (by
                linarith [hdrift.drift_le y,
                  mul_nonneg hdrift.one_sub_gamma_pos.le (hdrift.f_nonneg y)])
        _ = ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ m : Kernel X X) x) + ENNReal.ofReal K := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, hpow_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ih, ENNReal.ofReal_lt_top⟩
  have hmarg : (markovChainLaw (Measure.dirac x) P).map (fun ω : ℕ → X ↦ ω k) =
      (P ^ k : Kernel X X) x := by
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (P ^ k).measurable]
  exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mp (hmarg.symm ▸
      ⟨hdrift.measurable_V.aestronglyMeasurable, by
        simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdrift.V_nonneg _)]
        exact hfin k hk⟩)

private lemma integral_V_ge_firstReturnTime_le {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R)
    {x : X} (hx : x ∈ driftSublevelSet V R) (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω in {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime (driftSublevelSet V R) ω},
      V (ω k) ∂markovChainLaw (Measure.dirac x) P ≤ gammaR γ K R ^ k * (R + K) := by
  let C := driftSublevelSet V R
  let μ := markovChainLaw (Measure.dirac x) P
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_V R
  have hgR_pos : 0 < gammaR γ K R := gammaR_pos hdrift.gamma_pos hdrift.K_pos.le hR_pos
  induction k, hk using Nat.le_induction with
  | base =>
    have huniv : {ω : ℕ → X | ((1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} = Set.univ := by
      ext ω; simp [one_le_firstReturnTime C ω]
    have hmarg : μ.map (fun ω : ℕ → X ↦ ω 1) = P x := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind P.measurable]
    rw [huniv, setIntegral_univ,
      ← integral_map (measurable_pi_apply 1).aemeasurable hdrift.measurable_V.aestronglyMeasurable,
      hmarg, pow_one]
    have hVx : V x ≤ R := hx
    have hstep : ∫ y, V y ∂P x ≤ γ * V x + K := by linarith [hdrift.drift_le x]
    have hgR_R : gammaR γ K R * R = γ * R + K := by rw [gammaR_def]; field_simp [hR_pos.ne']
    nlinarith [hdrift.gamma_pos, hdrift.K_pos]
  | succ k hk ih =>
    let E_k := {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω}
    let H_k := E_k ∩ (fun ω : ℕ → X ↦ ω k) ⁻¹' Cᶜ
    have h_succ_set : {ω : ℕ → X | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} = H_k := by
      ext ω; simp only [H_k, E_k, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff]
      exact ⟨fun hge ↦ ⟨le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hge, fun hkC ↦
          not_lt_of_ge hge (lt_of_le_of_lt (firstReturnTime_le_iff.mpr ⟨k, ⟨hk, le_rfl⟩, hkC⟩)
            (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)))⟩,
        fun h ↦ firstReturnTime_gt_of_notMem h.1 h.2⟩
    have hH_meas : MeasurableSet[Filtration.piLE k] H_k :=
      ((isStoppingTime_firstReturnTime hC).measurableSet_ge k).inter
        ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k) hC.compl)
    rw [Filtration.piLE_eq_comap_prefix] at hH_meas; obtain ⟨A, hA, hH_eq⟩ := hH_meas
    let A' := A ∩ (fun w : Fin (k + 1) → X ↦ w (Fin.last k)) ⁻¹' Cᶜ
    have hA' : MeasurableSet A' := hA.inter (hC.compl.preimage (measurable_pi_apply (Fin.last k)))
    have hH_eq' : H_k = (fun ω : ℕ → X ↦ fun i : Fin (k + 1) ↦ ω i.1) ⁻¹' A' := by
      ext ω; simp only [A', Fin.last, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h ↦ ⟨(Set.ext_iff.mp hH_eq ω).mpr h, h.2⟩,
        fun h ↦ (Set.ext_iff.mp hH_eq ω).mp h.1⟩
    let proj : (ℕ → X) → (Fin (k + 1) → X) × X :=
      fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))
    have hproj : Measurable proj := by fun_prop
    have hpref_meas : Measurable (fun ω : ℕ → X ↦ fun i : Fin (k + 1) ↦ ω i.1) := by fun_prop
    have hpre_prod : H_k = proj ⁻¹' (A' ×ˢ Set.univ) := by ext ω; simp [hH_eq', proj]
    have h_markov : μ.map proj = (μ.map fun ω (i : Fin (k + 1)) ↦ ω i.1) ⊗ₘ
          P.comap (fun w : Fin (k + 1) → X ↦ w (Fin.last k)) (measurable_pi_apply _) :=
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) P k
    have hint_snd_cp : Integrable (fun p : (Fin (k + 1) → X) × X ↦ V p.2)
        ((μ.map fun ω (i : Fin (k + 1)) ↦ ω i.1) ⊗ₘ
          P.comap (fun w : Fin (k + 1) → X ↦ w (Fin.last k)) (measurable_pi_apply _)) :=
      h_markov ▸ (integrable_map_measure
          (hdrift.measurable_V.comp measurable_snd).aestronglyMeasurable
          hproj.aemeasurable).mpr (integrable_V_eval_of_drift hdrift x (k + 1) (by omega))
    rw [h_succ_set, hpre_prod]
    change ∫ ω in proj ⁻¹' (A' ×ˢ Set.univ), (V ∘ Prod.snd) (proj ω) ∂μ ≤ _
    rw [← setIntegral_map (hA'.prod .univ)
        (hdrift.measurable_V.comp measurable_snd).aestronglyMeasurable hproj.aemeasurable,
      h_markov]
    change ∫ p in A' ×ˢ Set.univ, V p.2 ∂((μ.map fun ω (i : Fin (k + 1)) ↦ ω i.1) ⊗ₘ
      P.comap (fun w : Fin (k + 1) → X ↦ w (Fin.last k)) (measurable_pi_apply _)) ≤ _
    rw [Measure.setIntegral_compProd hA' .univ hint_snd_cp.integrableOn]
    simp only [Measure.restrict_univ, Kernel.comap_apply]
    have h_step_out :
        ∀ w ∈ A', ∫ y, V y ∂P (w (Fin.last k)) ≤ gammaR γ K R * V (w (Fin.last k)) :=
      fun w hw ↦ by
        have hnotC : V (w (Fin.last k)) > R := not_le.mp hw.2
        have h1 : ∫ y, V y ∂P (w (Fin.last k)) ≤ γ * V (w (Fin.last k)) + K := by
          linarith [hdrift.drift_le (w (Fin.last k))]
        have hKR : K < (K / R) * V (w (Fin.last k)) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hR_pos]; nlinarith [hdrift.K_pos]
        rw [gammaR_def]; linarith
    have hint_last : IntegrableOn (fun w : Fin (k + 1) → X ↦ V (w (Fin.last k))) A'
        (μ.map fun ω (i : Fin (k + 1)) ↦ ω i.1) :=
      ((integrable_map_measure
        (hdrift.measurable_V.comp (measurable_pi_apply (Fin.last k))).aestronglyMeasurable
        hpref_meas.aemeasurable).mpr (by
          simpa [Function.comp_def, Fin.last, μ] using
            integrable_V_eval_of_drift hdrift x k hk)).integrableOn
    let ν := μ.map fun ω (i : Fin (k + 1)) ↦ ω i.1
    calc ∫ w in A', ∫ y, V y ∂P (w (Fin.last k)) ∂ν
        ≤ ∫ w in A', gammaR γ K R * V (w (Fin.last k)) ∂ν :=
          setIntegral_mono_on hint_snd_cp.integral_compProd.integrableOn
            (hint_last.const_mul _) hA' h_step_out
      _ = gammaR γ K R * ∫ ω in H_k, V (ω k) ∂μ := by
          rw [integral_const_mul]
          congr 1
          have hmap := setIntegral_map (μ := μ) hA'
            (hdrift.measurable_V.comp
              (measurable_pi_apply (Fin.last k))).aestronglyMeasurable
            hpref_meas.aemeasurable
          exact hmap.trans (by rw [← hH_eq']; rfl)
      _ ≤ gammaR γ K R * ∫ ω in E_k, V (ω k) ∂μ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (integrable_V_eval_of_drift hdrift x k hk).integrableOn
              (Eventually.of_forall fun _ ↦ hdrift.V_nonneg _)
              (Eventually.of_forall fun _ h ↦ h.1)) hgR_pos.le
      _ ≤ gammaR γ K R * (gammaR γ K R ^ k * (R + K)) := mul_le_mul_of_nonneg_left ih hgR_pos.le
      _ = gammaR γ K R ^ (k + 1) * (R + K) := by ring

private lemma integral_pathReturnSumUpTo_sq_le {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {x : X} (hx : x ∈ driftSublevelSet V R)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ y, |φ y| ≤ Real.sqrt (V y)) (n : ℕ) :
    Integrable (fun ω ↦ pathReturnSumUpTo (driftSublevelSet V R) φ n ω ^ 2)
      (markovChainLaw (Measure.dirac x) P) ∧
    ∫ ω, pathReturnSumUpTo (driftSublevelSet V R) φ n ω ^ 2 ∂markovChainLaw (Measure.dirac x) P ≤
      gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2 := by
  let C := driftSublevelSet V R
  let μ := markovChainLaw (Measure.dirac x) P
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_V R
  have hgR_pos : 0 < gammaR γ K R := gammaR_pos hdrift.gamma_pos hdrift.K_pos.le hR_pos
  have hgR_lt : gammaR γ K R < 1 := gammaR_lt_one hdrift.gamma_lt_one hR_pos hR
  let r := Real.sqrt (gammaR γ K R)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hgR_pos
  have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hgR_pos.le hgR_lt
  have hr_sq : r ^ 2 = gammaR γ K R := Real.sq_sqrt hgR_pos.le
  let a : ℕ → (ℕ → X) → ℝ := fun k ω ↦
    if (k : WithTop ℕ) ≤ firstReturnTime C ω then φ (ω k) else 0
  have ha_meas : ∀ k, Measurable (a k) := fun k ↦
    Measurable.ite (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_ge k))
      (hφ.comp (measurable_pi_apply k)) measurable_const
  have ha_sq_le : ∀ k ω, a k ω ^ 2 ≤
      {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω}.indicator (fun ω ↦ V (ω k)) ω :=
    fun k ω ↦ by
      dsimp only [a]; split_ifs with hk
      · rw [Set.indicator_of_mem hk, ← sq_abs]
        exact ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr (hφV (ω k))).trans_eq
          (Real.sq_sqrt (hdrift.V_nonneg (ω k)))
      · simp [Set.indicator_nonneg, hdrift.V_nonneg]
  have ha_sq_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ a k ω ^ 2) μ := fun k hk ↦ by
    have hE_meas : MeasurableSet {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} :=
      (measurable_firstReturnTime hC) measurableSet_Ici
    exact ((integrable_V_eval_of_drift hdrift x k hk).indicator hE_meas).mono'
      ((ha_meas k).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le (ha_sq_le k ω))
  have ha_sq_bound : ∀ k, 1 ≤ k → ∫ ω, a k ω ^ 2 ∂μ ≤ (r ^ 2) ^ k * (R + K) := fun k hk ↦ by
    have hE_meas : MeasurableSet {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} :=
      (measurable_firstReturnTime hC) measurableSet_Ici
    rw [hr_sq]
    calc ∫ ω, a k ω ^ 2 ∂μ ≤ ∫ ω, {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω}.indicator
            (fun ω ↦ V (ω k)) ω ∂μ :=
          integral_mono (ha_sq_int k hk)
            ((integrable_V_eval_of_drift hdrift x k hk).indicator hE_meas) (ha_sq_le k)
      _ = ∫ ω in {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω}, V (ω k) ∂μ :=
          integral_indicator hE_meas
      _ ≤ gammaR γ K R ^ k * (R + K) := integral_V_ge_firstReturnTime_le hdrift hR_pos hx k hk
  have hprod_le : ∀ k l ω, a k ω * a l ω ≤
      (r ^ l / (2 * r ^ k)) * a k ω ^ 2 + (r ^ k / (2 * r ^ l)) * a l ω ^ 2 := fun k l ω ↦
    amgm_ratio_le (pow_pos hr_pos k) (pow_pos hr_pos l) (a k ω) (a l ω)
  have hprod_int : ∀ k l, 1 ≤ k → 1 ≤ l → Integrable (fun ω ↦ a k ω * a l ω) μ := fun k l hk hl ↦
    Integrable.mono'
      (g := fun ω ↦ (r ^ l / (2 * r ^ k)) * a k ω ^ 2 + (r ^ k / (2 * r ^ l)) * a l ω ^ 2)
      (((ha_sq_int k hk).const_mul _).add ((ha_sq_int l hl).const_mul _))
      ((ha_meas k).mul (ha_meas l)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; simpa only [sq_abs] using
          amgm_ratio_le (pow_pos hr_pos k) (pow_pos hr_pos l) |a k ω| |a l ω|)
  have hprod_bound : ∀ k l, 1 ≤ k → 1 ≤ l →
      ∫ ω, a k ω * a l ω ∂μ ≤ r ^ k * r ^ l * (R + K) := fun k l hk hl ↦ by
    have hsk : 0 < r ^ k := pow_pos hr_pos k
    have hsl : 0 < r ^ l := pow_pos hr_pos l
    calc ∫ ω, a k ω * a l ω ∂μ
        ≤ ∫ ω, ((r ^ l / (2 * r ^ k)) * a k ω ^ 2 + (r ^ k / (2 * r ^ l)) * a l ω ^ 2) ∂μ :=
          integral_mono (hprod_int k l hk hl)
            (((ha_sq_int k hk).const_mul _).add ((ha_sq_int l hl).const_mul _)) (hprod_le k l)
      _ = (r ^ l / (2 * r ^ k)) * ∫ ω, a k ω ^ 2 ∂μ +
            (r ^ k / (2 * r ^ l)) * ∫ ω, a l ω ^ 2 ∂μ := by
          rw [integral_add ((ha_sq_int k hk).const_mul _) ((ha_sq_int l hl).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (r ^ l / (2 * r ^ k)) * ((r ^ 2) ^ k * (R + K)) +
            (r ^ k / (2 * r ^ l)) * ((r ^ 2) ^ l * (R + K)) := by
          gcongr
          · exact ha_sq_bound k hk
          · exact ha_sq_bound l hl
      _ = r ^ k * r ^ l * (R + K) := by
          rw [show (r ^ 2) ^ k = r ^ k * r ^ k by rw [← pow_mul, two_mul, pow_add],
            show (r ^ 2) ^ l = r ^ l * r ^ l by rw [← pow_mul, two_mul, pow_add]]
          field_simp [hsk.ne', hsl.ne']; ring
  have h_eq_sum : (fun ω ↦ pathReturnSumUpTo C φ n ω ^ 2) = fun ω ↦ if ω 0 ∈ C then
        ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, a k ω * a l ω else 0 := by
    ext ω; rw [pathReturnSumUpTo_def]; dsimp only [a]; split_ifs with h0
    · rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    · simp
  have hint_sq : Integrable (fun ω ↦ pathReturnSumUpTo C φ n ω ^ 2) μ :=
    (integrable_sum_finset _ fun k hk ↦ integrable_sum_finset _ fun l hl ↦
      ((ha_sq_int k (Finset.mem_Icc.mp hk).1).const_mul _).add
        ((ha_sq_int l (Finset.mem_Icc.mp hl).1).const_mul _)).mono'
      ((measurable_pathReturnSumUpTo hC hφ n).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (fun ω ↦ pathReturnSumUpTo C φ n ω ^ 2) ω ≤ _; rw [h_eq_sum]; dsimp only
        split_ifs
        · exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hprod_le k l ω
        · exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            add_nonneg (mul_nonneg (div_nonneg (pow_nonneg hr_pos.le l)
              (mul_nonneg zero_le_two (pow_nonneg hr_pos.le k))) (sq_nonneg _))
              (mul_nonneg (div_nonneg (pow_nonneg hr_pos.le k)
                (mul_nonneg zero_le_two (pow_nonneg hr_pos.le l))) (sq_nonneg _)))
  refine ⟨hint_sq, ?_⟩
  have hae_eq : (fun ω ↦ pathReturnSumUpTo C φ n ω ^ 2) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, a k ω * a l ω := by
    filter_upwards [ae_eval_zero_mem P hC hx] with ω hω0
    change (fun ω ↦ pathReturnSumUpTo C φ n ω ^ 2) ω = _; rw [h_eq_sum]; dsimp only
    exact ite_eq_left hω0
  rw [integral_congr_ae hae_eq,
    integral_sum_finset _ fun k hk ↦ integrable_sum_finset _ fun l hl ↦
      hprod_int k l (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hl).1]
  have hgeom : ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ r / (1 - r) := by
    have hshift : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ j ∈ Finset.range n, r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1; have hk2 := (Finset.mem_Icc.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h; have := (Finset.mem_Icc.mp hk₁).1
        have := (Finset.mem_Icc.mp hk₂).1; omega
      · intro j hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩
      · intro k hk; rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
    rw [hshift, geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hr_pos.le n]) (sub_pos.mpr hr_lt).le
  calc ∑ k ∈ Finset.Icc 1 n, ∫ ω, ∑ l ∈ Finset.Icc 1 n, a k ω * a l ω ∂μ
      = ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, ∫ ω, a k ω * a l ω ∂μ :=
        Finset.sum_congr rfl fun k hk ↦ integral_sum_finset _ fun l hl ↦
          hprod_int k l (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hl).1
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, r ^ k * r ^ l * (R + K) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦
          hprod_bound k l (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hl).1
    _ = (R + K) * (∑ k ∈ Finset.Icc 1 n, r ^ k) ^ 2 := by
        simp_rw [show ∀ k l : ℕ, r ^ k * r ^ l * (R + K) = (R + K) * (r ^ k * r ^ l) from
          fun _ _ ↦ by ring, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ (R + K) * (r / (1 - r)) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_pos.le k)
          (by positivity)).mpr hgeom) (by linarith [hdrift.K_pos])
    _ = gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2 := by
        dsimp only [r]; rw [div_pow, hr_sq]; ring

private lemma integral_pathReturnSum_sq_le {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ y, |φ y| ≤ Real.sqrt (V y)) (x : X) :
    Integrable (fun ω ↦ pathReturnSum (driftSublevelSet V R) φ ω ^ 2)
      (markovChainLaw (Measure.dirac x) P) ∧
    ∫ ω, pathReturnSum (driftSublevelSet V R) φ ω ^ 2 ∂markovChainLaw (Measure.dirac x) P ≤
      gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2 := by
  let C := driftSublevelSet V R
  let μ := markovChainLaw (Measure.dirac x) P
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_V R
  have hgR_pos : 0 < gammaR γ K R := gammaR_pos hdrift.gamma_pos hdrift.K_pos.le hR_pos
  have hgR_lt : gammaR γ K R < 1 := gammaR_lt_one hdrift.gamma_lt_one hR_pos hR
  have hRK_pos : 0 < R + K := by linarith [hdrift.K_pos]
  have h1sgR : 0 < 1 - Real.sqrt (gammaR γ K R) :=
    sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hgR_pos.le hgR_lt)
  have hB_nn : 0 ≤ gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2 := by positivity
  by_cases hx : x ∈ C
  · have h_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ENNReal.ofReal (pathReturnSumUpTo C φ n ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (pathReturnSum C φ ω ^ 2))) := by
      filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pathReturnSumUpTo φ hτ).pow 2)
    have h_fatou : ∫⁻ ω, ENNReal.ofReal (pathReturnSum C φ ω ^ 2) ∂μ ≤
        ENNReal.ofReal (gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2) := by
      have h1 := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ)) fun n ↦
        ((measurable_pathReturnSumUpTo hC hφ n).pow_const 2).ennreal_ofReal
      rw [lintegral_congr_ae (h_lim.mono fun _ hω ↦ hω.liminf_eq),
        Filter.liminf_eq_iSup_iInf_of_nat] at h1
      refine h1.trans (iSup_le fun n ↦ iInf_le_of_le n (iInf_le_of_le le_rfl ?_))
      obtain ⟨hint_n, hle_n⟩ := integral_pathReturnSumUpTo_sq_le hdrift hR_pos hR hx hφ hφV n
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle_n
    have hint_sq : Integrable (fun ω ↦ pathReturnSum C φ ω ^ 2) μ :=
      ⟨((measurable_pathReturnSum hC hφ).pow_const 2).aestronglyMeasurable, by
        simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
          fun ω ↦ abs_of_nonneg (sq_nonneg (pathReturnSum C φ ω))]
        exact lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top⟩
    refine ⟨hint_sq, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at h_fatou
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp h_fatou
  · have hae0 : (fun ω ↦ pathReturnSum C φ ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_eval_zero_notMem P hC hx] with ω hω0; simp [pathReturnSum_of_notMem hω0]
    refine ⟨(integrable_zero _ _ _).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0, integral_zero]; exact hB_nn

private lemma msc_variance_bound_aux {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    (Q : Measure X) [IsProbabilityMeasure Q]
    {w : X → ℝ} (hw_meas : Measurable w)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    let C := driftSublevelSet V R
    let μJ := mscJointMeasure Q P hw_meas N M
    Integrable (fun ω ↦ (mscJointEstimator C φ N M ω -
      ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1) ^ 2) μJ ∧
    ∫ ω, (mscJointEstimator C φ N M ω -
      ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1) ^ 2 ∂μJ ≤
      gammaR γ K R * (R + K) / (M * (1 - Real.sqrt (gammaR γ K R)) ^ 2) := by
  intro C μJ
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_V R
  have hgR_pos : 0 < gammaR γ K R := gammaR_pos hdrift.gamma_pos hdrift.K_pos.le hR_pos
  have hgR_lt : gammaR γ K R < 1 := gammaR_lt_one hdrift.gamma_lt_one hR_pos hR
  have hRK_pos : 0 < R + K := by linarith [hdrift.K_pos]
  have h1sgR : 0 < 1 - Real.sqrt (gammaR γ K R) :=
    sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hgR_pos.le hgR_lt)
  let B_x : ℝ := gammaR γ K R * (R + K) / (1 - Real.sqrt (gammaR γ K R)) ^ 2
  have hBx_nn : 0 ≤ B_x := by positivity
  have h_cond_bound (y : Fin N → X) :
      let μ₀ := selfNormInitKernel hw_meas y
      let μX := Measure.pi (fun _ : Fin M ↦ markovChainLaw μ₀ P)
      Integrable (fun xs : Fin M → ℕ → X ↦
        (mscEstimator C φ M xs - ∫ x, returnKernelOp P C φ x ∂μ₀) ^ 2) μX ∧
      ∫ xs : Fin M → ℕ → X,
        (mscEstimator C φ M xs - ∫ x, returnKernelOp P C φ x ∂μ₀) ^ 2 ∂μX ≤ B_x / M := by
    intro μ₀ μX
    have hcomp : markovChainLaw μ₀ P = (P.markovChainKernel ∘ₖ Kernel.const Unit μ₀) () := by
      rw [Measure.markovChainLaw_eq_comp, Kernel.comp_apply, Kernel.const_apply]
    have hsq_outer_int : Integrable
        (fun x : X ↦ ∫ ω, pathReturnSum C φ ω ^ 2 ∂P.markovChainKernel x)
        (Kernel.const Unit μ₀ ()) :=
      (integrable_const B_x).mono'
        (((measurable_pathReturnSum hC hφ).pow_const 2).stronglyMeasurable.integral_kernel
          (κ := P.markovChainKernel)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
            Kernel.markovChainKernel_apply]
          exact (integral_pathReturnSum_sq_le hdrift hR_pos hR hφ hφV x).2)
    have hsq_int_law : Integrable (fun ω ↦ pathReturnSum C φ ω ^ 2) (markovChainLaw μ₀ P) := by
      rw [hcomp, integrable_comp_iff
        ((measurable_pathReturnSum hC hφ).pow_const 2).aestronglyMeasurable]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ⟨Eventually.of_forall fun x ↦ by
        rw [Kernel.markovChainKernel_apply]
        exact (integral_pathReturnSum_sq_le hdrift hR_pos hR hφ hφV x).1, hsq_outer_int⟩
    have h1_int_law : Integrable (pathReturnSum C φ) (markovChainLaw μ₀ P) :=
      integrable_of_sq_integrable (markovChainLaw μ₀ P) (measurable_pathReturnSum hC hφ) hsq_int_law
    have h1_mean_law : ∫ ω, pathReturnSum C φ ω ∂markovChainLaw μ₀ P =
        ∫ x, returnKernelOp P C φ x ∂μ₀ := by
      rw [hcomp, Kernel.integral_comp (hcomp ▸ h1_int_law)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Kernel.markovChainKernel_apply]
      by_cases hx : x ∈ C
      · rw [returnKernelOp_of_mem P φ hx]
      · rw [returnKernelOp_of_notMem P φ hx]
        exact integral_eq_zero_of_ae ((ae_eval_zero_notMem P hC hx).mono fun _ hω0 ↦
          pathReturnSum_of_notMem hω0)
    obtain ⟨hpi_int, hpi_le⟩ := integral_pi_avg_sub_sq_le (ι := Fin M)
      (markovChainLaw μ₀ P) (measurable_pathReturnSum hC hφ) hsq_int_law
    simp only [Fintype.card_fin, h1_mean_law] at hpi_int hpi_le
    have hsq_mean_law : ∫ ω, pathReturnSum C φ ω ^ 2 ∂markovChainLaw μ₀ P ≤ B_x := by
      rw [hcomp, Kernel.integral_comp (hcomp ▸ hsq_int_law)]
      refine (integral_mono hsq_outer_int (integrable_const B_x) fun x ↦ ?_).trans_eq (by simp)
      dsimp only; rw [Kernel.markovChainKernel_apply]
      exact (integral_pathReturnSum_sq_le hdrift hR_pos hR hφ hφV x).2
    refine ⟨hpi_int, hpi_le.trans ?_⟩
    rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [sq_nonneg (∫ x, returnKernelOp P C φ x ∂μ₀)]
  let μY := Measure.pi (fun _ : Fin N ↦ Q)
  let G : (Fin N → X) × (Fin M → ℕ → X) → ℝ := fun ω ↦
    (mscJointEstimator C φ N M ω -
      ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1) ^ 2
  have hG_meas : Measurable G :=
    ((measurable_mscJointEstimator hC hφ N M).sub
      ((((measurable_returnKernelOp P hC hφ).stronglyMeasurable.integral_kernel
        (κ := selfNormInitKernel hw_meas)).measurable).comp measurable_fst)).pow_const 2
  have hG_int : Integrable G μJ := by
    dsimp only [μJ]
    rw [mscJointMeasure_def, Measure.integrable_compProd_iff hG_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y ↦ by
      rw [mscChainsKernel_apply]; exact (h_cond_bound y).1, ?_⟩
    refine (integrable_const (B_x / M)).mono'
      hG_meas.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), mscChainsKernel_apply]
    have h_eq : (fun xs : Fin M → ℕ → X ↦ ‖G (y, xs)‖) = fun xs ↦ (mscEstimator C φ M xs -
          ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas y) ^ 2 :=
      funext fun xs ↦ Real.norm_of_nonneg (sq_nonneg _)
    rw [h_eq]; exact (h_cond_bound y).2
  refine ⟨hG_int, ?_⟩; rw [integral_mscJointMeasure Q P hw_meas N M hG_int]
  have h_eq : (fun y : Fin N → X ↦ ∫ xs, G (y, xs)
        ∂Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw_meas y) P)) =
      fun y ↦ ∫ xs, G (y, xs) ∂mscChainsKernel P hw_meas N M y :=
    funext fun y ↦ by rw [mscChainsKernel_apply]
  calc ∫ y, ∫ xs, G (y, xs)
        ∂Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw_meas y) P) ∂μY
      ≤ ∫ _, (B_x / M) ∂μY := by
        refine integral_mono ?_ (integrable_const _) fun y ↦ (h_cond_bound y).2
        rw [h_eq]; refine (integrable_const (B_x / M)).mono'
          hG_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), mscChainsKernel_apply]
        exact (h_cond_bound y).2
    _ = gammaR γ K R * (R + K) / (M * (1 - Real.sqrt (gammaR γ K R)) ^ 2) := by
        rw [integral_const, probReal_univ, one_smul]; dsimp only [B_x]
        field_simp [h1sgR.ne', (Nat.cast_ne_zero.mpr (NeZero.ne M))]

/-- **Proposition 2 (`\label{proposition:variance}`, conditional variance bound)**: under geometric
`DriftCondition P V V γ K` with $R > K / (1 - \gamma)$, for every measurable $\varphi$ with
$|\varphi| \le \sqrt{V}$,
$$\mathbb{E}\left[\left|\frac{1}{M}\sum_{m=1}^M S_{\tau_C}^m(\varphi) -
\int \mathcal{K}_C\varphi\,\mathrm{d}\Pi_Y^N\right|^2\right]
\le \frac{\gamma_R (R + K)}{M (1 - \sqrt{\gamma_R})^2}.$$ -/
theorem msc_variance_bound {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    (Q : Measure X) [IsProbabilityMeasure Q]
    {w : X → ℝ} (hw_meas : Measurable w)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    ∫ ω, (mscJointEstimator (driftSublevelSet V R) φ N M ω -
      ∫ x, returnKernelOp P (driftSublevelSet V R) φ x ∂selfNormInitKernel hw_meas ω.1) ^ 2
      ∂mscJointMeasure Q P hw_meas N M ≤
      gammaR γ K R * (R + K) / (M * (1 - Real.sqrt (gammaR γ K R)) ^ 2) :=
  (msc_variance_bound_aux hdrift hR_pos hR Q hw_meas hφ hφV).2

/-! #### Concrete 3-state counterexample to printed Proposition 2 -/

private def ceKernel : Kernel (Fin 3) (Fin 3) where
  toFun x := if x = 0 then ENNReal.ofReal (989 / 990) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 990) • Measure.dirac 1
    else if x = 1 then Measure.dirac 2 else Measure.dirac 0
  measurable' := measurable_of_finite _

private lemma ceKernel_zero : ceKernel 0 =
    ENNReal.ofReal (989 / 990) • Measure.dirac 0 + ENNReal.ofReal (1 / 990) • Measure.dirac 1 := rfl
private lemma ceKernel_one : ceKernel 1 = Measure.dirac 2 := rfl
private lemma ceKernel_two : ceKernel 2 = Measure.dirac 0 := rfl

private instance instIsMarkovKernelCeKernel : IsMarkovKernel ceKernel := by
  refine ⟨fun x ↦ ?_⟩; fin_cases x
  · refine ⟨?_⟩
    simp only [Fin.zero_eta, ceKernel_zero, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · change IsProbabilityMeasure (ceKernel 1); rw [ceKernel_one]; infer_instance
  · change IsProbabilityMeasure (ceKernel 2); rw [ceKernel_two]; infer_instance

private def ceV : Fin 3 → ℝ | 0 => 1 | 1 => 100 | 2 => 10
private def cePhi : Fin 3 → ℝ | 0 => 0 | 1 => 10 | 2 => Real.sqrt 10

private lemma ceKernel_driftCondition : DriftCondition ceKernel ceV ceV (1 / 10) 1 where
  measurable_V := measurable_of_finite _
  measurable_f := measurable_of_finite _
  one_le_V x := by fin_cases x <;> norm_num [ceV]
  one_le_f x := by fin_cases x <;> norm_num [ceV]
  gamma_pos := by norm_num
  gamma_lt_one := by norm_num
  K_pos := by norm_num
  integrable_V _ := Integrable.of_finite
  drift_le x := by
    fin_cases x
    · change ∫ y, ceV y ∂ceKernel 0 - ceV 0 ≤ -(1 - 1 / 10) * ceV 0 + 1
      rw [ceKernel_zero, integral_add_measure
          (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
          (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ StronglyMeasurable.of_discrete,
        integral_dirac' _ _ StronglyMeasurable.of_discrete,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]; norm_num [ceV]
    · change ∫ y, ceV y ∂ceKernel 1 - ceV 1 ≤ -(1 - 1 / 10) * ceV 1 + 1
      rw [ceKernel_one, integral_dirac' _ _ StronglyMeasurable.of_discrete]; norm_num [ceV]
    · change ∫ y, ceV y ∂ceKernel 2 - ceV 2 ≤ -(1 - 1 / 10) * ceV 2 + 1
      rw [ceKernel_two, integral_dirac' _ _ StronglyMeasurable.of_discrete]; norm_num [ceV]

/-- **Counterexample to printed Proposition 2 (`\label{proposition:variance}`, line 267)**:
on the 3-state Markov chain $0 \to 1 \to 2 \to 0$ with jump probability $1/990$ from $0$,
$V = (1, 100, 10)$, $\gamma = 1/10$, $K = 1$, $R = 20$, and $\varphi = (0, 10, \sqrt{10})$, the
printed bound $(R + K)((\gamma_R/2)/(1 - \gamma_R/2))^2 = 189/1369 \approx 0.1381$ is strictly
smaller than the true MSE $\ge 8/55 \approx 0.1455$. -/
theorem printed_proposition_variance_false :
    ∃ (P : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel P) (V : Fin 3 → ℝ) (γ K R : ℝ)
      (Q : Measure (Fin 3)) (_ : IsProbabilityMeasure Q)
      (w : Fin 3 → ℝ) (hw_meas : Measurable w) (φ : Fin 3 → ℝ),
      DriftCondition P V V γ K ∧ 0 < R ∧ K / (1 - γ) < R ∧
      Measurable φ ∧ (∀ x, |φ x| ≤ Real.sqrt (V x)) ∧
      (R + K) / 1 * ((gammaR γ K R / 2) / (1 - gammaR γ K R / 2)) ^ 2 <
        ∫ ω, (mscJointEstimator (driftSublevelSet V R) φ 1 1 ω -
          ∫ x, returnKernelOp P (driftSublevelSet V R) φ x ∂selfNormInitKernel hw_meas ω.1) ^ 2
          ∂mscJointMeasure Q P hw_meas 1 1 := by
  let Q : Measure (Fin 3) := Measure.dirac 0
  let w : Fin 3 → ℝ := fun _ ↦ 1
  have hw_meas : Measurable w := measurable_const
  have hφ_bound : ∀ x : Fin 3, |cePhi x| ≤ Real.sqrt (ceV x) := fun x ↦ by
    fin_cases x
    · simp [cePhi, ceV]
    · change |(10 : ℝ)| ≤ Real.sqrt 100
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · change |Real.sqrt 10| ≤ Real.sqrt 10; exact (abs_of_nonneg (Real.sqrt_nonneg _)).le
  refine ⟨ceKernel, instIsMarkovKernelCeKernel, ceV, 1 / 10, 1, 20, Q, inferInstance, w, hw_meas,
    cePhi, ceKernel_driftCondition, by norm_num, by norm_num, measurable_of_finite _, hφ_bound, ?_⟩
  let C := driftSublevelSet ceV 20
  have h0C : (0 : Fin 3) ∈ C := by simp [C, ceV]
  have h1C : (1 : Fin 3) ∉ C := by simp [C, ceV]; norm_num
  have h2C : (2 : Fin 3) ∈ C := by simp [C, ceV]; norm_num
  let μ₀ := markovChainLaw (Measure.dirac (0 : Fin 3)) ceKernel
  let B0 : Set (ℕ → Fin 3) := {ω | ω 0 = 0 ∧ ω 1 = 0}
  let B1 : Set (ℕ → Fin 3) := {ω | ω 0 = 0 ∧ ω 1 = 1 ∧ ω 2 = 2}
  have hB0_meas : MeasurableSet B0 :=
    ((measurableSet_singleton 0).preimage (measurable_pi_apply 0)).inter
      ((measurableSet_singleton 0).preimage (measurable_pi_apply 1))
  have hB1_meas : MeasurableSet B1 :=
    ((measurableSet_singleton 0).preimage (measurable_pi_apply 0)).inter
      (((measurableSet_singleton 1).preimage (measurable_pi_apply 1)).inter
        ((measurableSet_singleton 2).preimage (measurable_pi_apply 2)))
  have hB0_prob : μ₀ B0 = ENNReal.ofReal (989 / 990) := by
    let p0 : Fin 2 → Fin 3 := fun | 0 => 0 | 1 => 0
    have hpre : (fun ω : ℕ → Fin 3 ↦ fun i : Fin 2 ↦ ω i.1) ⁻¹' {p0} = B0 := by
      ext ω; simp only [B0, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Fin.forall_fin_two, Set.mem_ofPred_eq]; rfl
    rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton p0),
      markovChainLaw_map_prefix_apply_singleton]; simp [p0, ceKernel_zero]
  have hB1_prob : μ₀ B1 = ENNReal.ofReal (1 / 990) := by
    let p1 : Fin 3 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2
    have hpre : (fun ω : ℕ → Fin 3 ↦ fun i : Fin 3 ↦ ω i.1) ⁻¹' {p1} = B1 := by
      ext ω; simp only [B1, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Set.mem_ofPred_eq]; rfl
    rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton p1),
      markovChainLaw_map_prefix_apply_singleton]
    simp [p1, Fin.prod_univ_two, ceKernel_zero, ceKernel_one]
  have h_sum_B0 : ∀ ω ∈ B0, pathReturnSum C cePhi ω = 0 := by
    rintro ω ⟨hω0, hω1⟩
    have hτ := le_antisymm (firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω1.symm ▸ h0C⟩)
      (one_le_firstReturnTime C ω)
    rw [pathReturnSum_of_firstReturnTime_eq_coe hτ, ite_eq_left (hω0.symm ▸ h0C)]
    change ∑ k ∈ Finset.Icc 1 1, cePhi (ω k) = 0; simp [hω1, cePhi]
  have h_sum_B1 : ∀ ω ∈ B1, pathReturnSum C cePhi ω = 10 + Real.sqrt 10 := by
    rintro ω ⟨hω0, hω1, hω2⟩
    have hτ := le_antisymm (firstReturnTime_le_iff.mpr ⟨2, ⟨by omega, le_rfl⟩, hω2.symm ▸ h2C⟩)
      (firstReturnTime_gt_of_notMem (one_le_firstReturnTime C ω) (hω1.symm ▸ h1C))
    rw [pathReturnSum_of_firstReturnTime_eq_coe hτ, ite_eq_left (hω0.symm ▸ h0C)]
    change ∑ k ∈ Finset.Icc 1 2, cePhi (ω k) = 10 + Real.sqrt 10
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num), hω1, hω2]; rfl
  have h_ae_eq : pathReturnSum C cePhi =ᵐ[μ₀] B1.indicator (fun _ ↦ 10 + Real.sqrt 10) := by
    have h_compl : μ₀ (B0 ∪ B1)ᶜ = 0 := by
      have hdisj : Disjoint B0 B1 := Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [B1, h1.2] at h2
      rw [prob_compl_eq_zero_iff (hB0_meas.union hB1_meas), measure_union hdisj hB1_meas,
        hB0_prob, hB1_prob, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun ω hnot ↦ ?_) h_compl
    simp only [Set.mem_compl_iff, Set.mem_union]; rintro (hB0 | hB1)
    · apply hnot; rw [h_sum_B0 ω hB0, Set.indicator_of_notMem (fun h ↦ by simp [B1, hB0.2] at h)]
    · apply hnot; rw [h_sum_B1 ω hB1, Set.indicator_of_mem hB1]
  let m₀ : ℝ := (1 / 990) * (10 + Real.sqrt 10)
  have h_mean_0 : returnKernelOp ceKernel C cePhi 0 = m₀ := by
    rw [returnKernelOp_of_mem ceKernel cePhi h0C]; change ∫ ω, pathReturnSum C cePhi ω ∂μ₀ = _
    rw [integral_congr_ae h_ae_eq, integral_indicator hB1_meas, setIntegral_const,
      Measure.real, hB1_prob, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have hC_meas : MeasurableSet C := measurableSet_driftSublevelSet (measurable_of_finite _) _
  have h_var_ge : (1 / 990 : ℝ) * (10 + Real.sqrt 10 - m₀) ^ 2 ≤
      ∫ ω, (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi 0) ^ 2 ∂μ₀ := by
    rw [h_mean_0]
    have hsq := (integral_pathReturnSum_sq_le (γ := 1 / 10) (K := 1) (R := 20)
      ceKernel_driftCondition (by norm_num) (by norm_num) (measurable_of_finite _) hφ_bound 0).1
    have h1 := integrable_of_sq_integrable μ₀
      (measurable_pathReturnSum hC_meas (measurable_of_finite _)) hsq
    have hint_sq : Integrable (fun ω ↦ (pathReturnSum C cePhi ω - m₀) ^ 2) μ₀ := by
      rw [show (fun ω ↦ (pathReturnSum C cePhi ω - m₀) ^ 2) =
          fun ω ↦ pathReturnSum C cePhi ω ^ 2 - 2 * m₀ * pathReturnSum C cePhi ω + m₀ ^ 2 from
        funext fun ω ↦ by ring]
      exact (hsq.sub (h1.const_mul (2 * m₀))).add (integrable_const (m₀ ^ 2))
    calc (1 / 990 : ℝ) * (10 + Real.sqrt 10 - m₀) ^ 2
        = ∫ _ in B1, (10 + Real.sqrt 10 - m₀) ^ 2 ∂μ₀ := by
          rw [setIntegral_const, Measure.real, hB1_prob, ENNReal.toReal_ofReal (by norm_num),
            smul_eq_mul]
      _ = ∫ ω in B1, (pathReturnSum C cePhi ω - m₀) ^ 2 ∂μ₀ :=
          setIntegral_congr_fun hB1_meas fun ω hω ↦ by rw [h_sum_B1 ω hω]
      _ ≤ ∫ ω, (pathReturnSum C cePhi ω - m₀) ^ 2 ∂μ₀ :=
          setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h_joint_eq : ∫ ω, (mscJointEstimator C cePhi 1 1 ω -
      ∫ x, returnKernelOp ceKernel C cePhi x ∂selfNormInitKernel hw_meas ω.1) ^ 2
      ∂mscJointMeasure Q ceKernel hw_meas 1 1 =
      ∫ ω, (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi 0) ^ 2 ∂μ₀ := by
    rw [integral_mscJointMeasure Q ceKernel hw_meas 1 1
      (msc_variance_bound_aux (γ := 1 / 10) (K := 1) (R := 20) (N := 1) (M := 1)
        ceKernel_driftCondition (by norm_num) (by norm_num) Q hw_meas
        (measurable_of_finite _) hφ_bound).1]
    have h_outer_eq : (fun y : Fin 1 → Fin 3 ↦ ∫ xs, (mscJointEstimator C cePhi 1 1 (y, xs) -
          ∫ x, returnKernelOp ceKernel C cePhi x ∂selfNormInitKernel hw_meas y) ^ 2
          ∂Measure.pi (fun _ : Fin 1 ↦ markovChainLaw (selfNormInitKernel hw_meas y) ceKernel)) =
        fun y ↦ ∫ ω, (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi (y 0)) ^ 2
          ∂markovChainLaw (Measure.dirac (y 0)) ceKernel := by
      ext y
      have hinit_y : selfNormInitKernel hw_meas y = Measure.dirac (y 0) := by
        simp [selfNormInitKernel_def, selfNormInitMeasure_def, rawSelfNormWeight_def, w]
      rw [hinit_y]
      have hinner_eq : (fun xs : Fin 1 → ℕ → Fin 3 ↦
          (mscJointEstimator C cePhi 1 1 (y, xs) -
            ∫ x, returnKernelOp ceKernel C cePhi x ∂Measure.dirac (y 0)) ^ 2) =
          fun xs ↦ (pathReturnSum C cePhi (xs 0) - returnKernelOp ceKernel C cePhi (y 0)) ^ 2 := by
        ext xs
        rw [integral_dirac' _ _ StronglyMeasurable.of_discrete]
        simp [mscEstimator_def]
      rw [hinner_eq]
      calc (∫ xs : Fin 1 → ℕ → Fin 3,
            (pathReturnSum C cePhi (xs 0) - returnKernelOp ceKernel C cePhi (y 0)) ^ 2
            ∂Measure.pi fun _ : Fin 1 ↦ markovChainLaw (Measure.dirac (y 0)) ceKernel)
          = ∫ ω : ℕ → Fin 3,
              (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi (y 0)) ^ 2
              ∂Measure.map (Function.eval (0 : Fin 1))
                (Measure.pi fun _ : Fin 1 ↦ markovChainLaw (Measure.dirac (y 0)) ceKernel) := by
            rw [integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
              (((measurable_pathReturnSum hC_meas (measurable_of_finite _)).sub
                measurable_const).pow_const 2).aestronglyMeasurable]
        _ = ∫ ω : ℕ → Fin 3,
              (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi (y 0)) ^ 2
              ∂markovChainLaw (Measure.dirac (y 0)) ceKernel := by
            rw [(measurePreserving_eval
              (fun _ : Fin 1 ↦ markovChainLaw (Measure.dirac (y 0)) ceKernel)
              (0 : Fin 1)).map_eq]
    rw [h_outer_eq]
    calc (∫ y : Fin 1 → Fin 3,
          ∫ ω : ℕ → Fin 3,
            (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi (y 0)) ^ 2
            ∂markovChainLaw (Measure.dirac (y 0)) ceKernel
          ∂Measure.pi fun _ : Fin 1 ↦ Q)
        = ∫ z : Fin 3,
            ∫ ω : ℕ → Fin 3,
              (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi z) ^ 2
              ∂markovChainLaw (Measure.dirac z) ceKernel
            ∂Measure.map (Function.eval (0 : Fin 1)) (Measure.pi fun _ : Fin 1 ↦ Q) := by
          rw [integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
            StronglyMeasurable.of_discrete.aestronglyMeasurable]
      _ = ∫ ω, (pathReturnSum C cePhi ω - returnKernelOp ceKernel C cePhi 0) ^ 2 ∂μ₀ := by
          rw [(measurePreserving_eval (fun _ : Fin 1 ↦ Q) (0 : Fin 1)).map_eq,
            integral_dirac' _ _ StronglyMeasurable.of_discrete]
  rw [h_joint_eq]
  have hsqrt10_gt : (3 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt10_lt : Real.sqrt 10 < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff_gt : (12 : ℝ) < 10 + Real.sqrt 10 - m₀ := by dsimp only [m₀]; linarith
  rw [show ((20 : ℝ) + 1) / 1 *
      ((gammaR (1 / 10) 1 20 / 2) / (1 - gammaR (1 / 10) 1 20 / 2)) ^ 2 =
    189 / 1369 by rw [gammaR_def]; norm_num]
  nlinarith

end VarianceBound

/-! ### 4. Theorem 1: Combined MSE bound (`msc_mse_bound`) and ratio bound -/
section MSEBound

/-- Positivity and strict upper-bound properties of `gammaR γ K R` under $0 < \gamma < 1$,
$K > 0$, and $R > K / (1 - \gamma)$. -/
lemma gammaR_props {γ K R : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) :
    0 < gammaR γ K R ∧ gammaR γ K R < 1 ∧ 0 < R + K ∧
    0 < 1 - gammaR γ K R ∧ 0 < 1 - Real.sqrt (gammaR γ K R) := by
  have h1 := gammaR_pos hγ0 hK.le hR_pos
  have h2 := gammaR_lt_one hγ1 hR_pos hR
  exact ⟨h1, h2, by linarith, sub_pos.mpr h2,
    sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h1.le h2)⟩

private lemma driftBiasConst_geom_pos {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hne : (driftSublevelSet V R).Nonempty) :
    0 < driftBiasConst V V γ K R := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 : (1 : ℝ) ≤ ∫ y, V y ∂P x₀ := (show (1 : ℝ) = ∫ _, (1 : ℝ) ∂P x₀ by simp).trans_le
    (integral_mono (integrable_const 1) (hdrift.integrable_V x₀) hdrift.one_le_V)
  have h2 : ∫ y, V y ∂P x₀ ≤ γ * V x₀ + K := by linarith [hdrift.drift_le x₀]
  have h3 : V x₀ + (γ - 1) * V x₀ + 2 * K - 1 ≤ driftBiasConst V V γ K R :=
    le_driftBiasConst_of_mem
      (bddAbove_driftBiasImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.V_nonneg x)
        (fun _ hx ↦ hx)) hx₀
  linarith [hdrift.K_pos]

/-- Square-integrability of the MSC estimation error under a geometric drift condition. -/
lemma integrable_msc_mse_of_geom_drift {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet V R).Nonempty)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    Integrable (fun ω ↦ (mscJointEstimator (driftSublevelSet V R) φ N M ω - ∫ x, φ x ∂P_inv) ^ 2)
      (mscJointMeasure Q P hw_meas N M) := by
  have hφf : ∀ x, |φ x| ≤ V x := fun x ↦ by
    nlinarith [hφV x, hdrift.one_le_V x, Real.sq_sqrt (hdrift.V_nonneg x), Real.sqrt_nonneg (V x)]
  obtain ⟨hv, _⟩ := msc_variance_bound_aux hdrift hR_pos hR (N := N) (M := M) Q hw_meas hφ hφV
  obtain ⟨hb, _⟩ := msc_bias_mse_bound_aux hdrift hR_pos hR (N := N) (M := M) hinv huniq hw_meas
    hw_nonneg hP_eq hw_int_P hne ⟨R, fun _ hx ↦ hx⟩ hφ hφf
  have hmeas : Measurable (fun ω ↦
      (mscJointEstimator (driftSublevelSet V R) φ N M ω - ∫ x, φ x ∂P_inv) ^ 2) :=
    ((measurable_mscJointEstimator (measurableSet_driftSublevelSet hdrift.measurable_V R)
      hφ N M).sub measurable_const).pow_const 2
  refine ((hv.const_mul 2).add (hb.const_mul 2)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Pi.mul_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((mscJointEstimator (driftSublevelSet V R) φ N M ω -
      ∫ x, returnKernelOp P (driftSublevelSet V R) φ x ∂selfNormInitKernel hw_meas ω.1) -
    (∫ x, returnKernelOp P (driftSublevelSet V R) φ x ∂selfNormInitKernel hw_meas ω.1 -
      ∫ x, φ x ∂P_inv))]

/-- **Theorem 1 (`\label{theorem:mse_bound}`, non-asymptotic MSE bound)**: under geometric
`DriftCondition P V V γ K` with $R > K / (1 - \gamma)$, for every measurable $\varphi$ with
$|\varphi| \le \sqrt{V}$,
$$\mathbb{E}\left[\left|\frac{1}{M}\sum_{m=1}^M S_{\tau_C}^m(\varphi) -
\int \varphi\,\mathrm{d}\Pi\right|^2\right]
\le \left(\frac{\sqrt{\gamma_R (R + K)}}{\sqrt{M}(1 - \sqrt{\gamma_R})} +
\frac{2 A_R \sqrt{\int w\,\mathrm{d}\Pi}}{\sqrt{N}(1 - \gamma_R)}\right)^2.$$ -/
theorem msc_mse_bound {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet V R).Nonempty)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    ∫ ω, (mscJointEstimator (driftSublevelSet V R) φ N M ω - ∫ x, φ x ∂P_inv) ^ 2
      ∂mscJointMeasure Q P hw_meas N M ≤
      (Real.sqrt (gammaR γ K R * (R + K)) / (Real.sqrt M * (1 - Real.sqrt (gammaR γ K R))) +
        2 * driftBiasConst V V γ K R * Real.sqrt (∫ x, w x ∂P_inv) /
          (Real.sqrt N * (1 - gammaR γ K R))) ^ 2 := by
  let C := driftSublevelSet V R
  let μJ := mscJointMeasure Q P hw_meas N M
  have hφf : ∀ x, |φ x| ≤ V x := fun x ↦ by
    nlinarith [hφV x, hdrift.one_le_V x, Real.sq_sqrt (hdrift.V_nonneg x), Real.sqrt_nonneg (V x)]
  obtain ⟨hint_var, hle_var⟩ :=
    msc_variance_bound_aux hdrift hR_pos hR (N := N) (M := M) Q hw_meas hφ hφV
  obtain ⟨hint_bias, hle_bias⟩ :=
    msc_bias_mse_bound_aux hdrift hR_pos hR (N := N) (M := M) hinv huniq hw_meas
      hw_nonneg hP_eq hw_int_P hne ⟨R, fun _ hx ↦ hx⟩ hφ hφf
  obtain ⟨hgR_pos, hgR_lt, hRK_pos, h1gR, h1sgR⟩ :=
    gammaR_props hdrift.gamma_pos hdrift.gamma_lt_one hdrift.K_pos hR_pos hR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hAR_pos : 0 < driftBiasConst V V γ K R := driftBiasConst_geom_pos hdrift hne
  have hw_int_nn : 0 ≤ ∫ x, w x ∂P_inv := integral_nonneg hw_nonneg
  let A : ℝ := Real.sqrt (gammaR γ K R * (R + K)) / (Real.sqrt M * (1 - Real.sqrt (gammaR γ K R)))
  let B : ℝ := (2 * driftBiasConst V V γ K R * Real.sqrt (∫ x, w x ∂P_inv)) /
    (Real.sqrt N * (1 - gammaR γ K R))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hA_sq : A ^ 2 =
      (gammaR γ K R * (R + K)) / ((M : ℝ) * (1 - Real.sqrt (gammaR γ K R)) ^ 2) := by
    dsimp only [A]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM_pos.le]
  have hB_sq : B ^ 2 = (4 * driftBiasConst V V γ K R ^ 2 * ∫ x, w x ∂P_inv) /
      ((N : ℝ) * (1 - gammaR γ K R) ^ 2) := by
    dsimp only [B]
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw_int_nn, Real.sq_sqrt hN_pos.le]; ring
  have hle_B_sq : ∫ ω, (∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 -
      ∫ x, φ x ∂P_inv) ^ 2 ∂μJ ≤ B ^ 2 := by
    rw [hB_sq]; refine hle_bias.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [sq_nonneg (driftBiasConst V V γ K R)]
  let E1 := fun ω : (Fin N → X) × (Fin M → ℕ → X) ↦
    mscJointEstimator C φ N M ω - ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1
  let E2 := fun ω : (Fin N → X) × (Fin M → ℕ → X) ↦
    ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 - ∫ x, φ x ∂P_inv
  have hsplit : (fun ω ↦ (mscJointEstimator C φ N M ω - ∫ x, φ x ∂P_inv) ^ 2) =
      fun ω ↦ (E1 ω + E2 ω) ^ 2 := by ext ω; dsimp only [E1, E2]; ring
  change ∫ ω, (mscJointEstimator C φ N M ω - ∫ x, φ x ∂P_inv) ^ 2 ∂μJ ≤ (A + B) ^ 2; rw [hsplit]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hae_E2 : (fun ω ↦ E2 ω ^ 2) =ᵐ[μJ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_bias).mp
        (le_antisymm (hle_B_sq.trans_eq (by rw [← hB0]; ring))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hae_tot : (fun ω ↦ (E1 ω + E2 ω) ^ 2) =ᵐ[μJ] fun ω ↦ E1 ω ^ 2 := by
      filter_upwards [hae_E2] with ω hω; simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hae_tot, ← hB0, add_zero, hA_sq]; exact hle_var
  · let α : ℝ := B / A
    have hα_pos : 0 < α := div_pos hB_pos hA_pos
    have hint_sum : Integrable (fun ω ↦ (E1 ω + E2 ω) ^ 2) μJ := by
      rw [← hsplit]; exact integrable_msc_mse_of_geom_drift hdrift hR_pos hR hinv huniq hw_meas
        hw_nonneg hP_eq hw_int_P hne hφ hφV
    calc ∫ ω, (E1 ω + E2 ω) ^ 2 ∂μJ ≤ ∫ ω, ((1 + α) * E1 ω ^ 2 + (1 + α⁻¹) * E2 ω ^ 2) ∂μJ :=
          integral_mono hint_sum ((hint_var.const_mul _).add (hint_bias.const_mul _))
            fun ω ↦ add_sq_le_one_add hα_pos (E1 ω) (E2 ω)
      _ = (1 + α) * ∫ ω, E1 ω ^ 2 ∂μJ + (1 + α⁻¹) * ∫ ω, E2 ω ^ 2 ∂μJ := by
          rw [integral_add (hint_var.const_mul _) (hint_bias.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 + α) * A ^ 2 + (1 + α⁻¹) * B ^ 2 := by gcongr; exact hle_var.trans_eq hA_sq.symm
      _ = (A + B) ^ 2 := by dsimp only [α]; field_simp [hA_pos.ne', hB_pos.ne']; ring

/-- **Theorem 1 (geometric-drift explicit constant form)**: replaces `driftBiasConst V V γ K R`
by the explicit upper bound $\gamma R + 2K - 1$ via `driftBiasConst_geom_le`. -/
theorem msc_mse_bound_geom {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet V R).Nonempty)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    ∫ ω, (mscJointEstimator (driftSublevelSet V R) φ N M ω - ∫ x, φ x ∂P_inv) ^ 2
      ∂mscJointMeasure Q P hw_meas N M ≤
      (Real.sqrt (gammaR γ K R * (R + K)) / (Real.sqrt M * (1 - Real.sqrt (gammaR γ K R))) +
        2 * (γ * R + 2 * K - 1) * Real.sqrt (∫ x, w x ∂P_inv) /
          (Real.sqrt N * (1 - gammaR γ K R))) ^ 2 := by
  refine (msc_mse_bound hdrift hR_pos hR hinv huniq hw_meas hw_nonneg hP_eq hw_int_P hne
    hφ hφV).trans ?_
  obtain ⟨_, _, _, h1gR, h1sgR⟩ :=
    gammaR_props hdrift.gamma_pos hdrift.gamma_lt_one hdrift.K_pos hR_pos hR
  have hAR_le := driftBiasConst_geom_le (R := R) (K := K) hdrift.gamma_pos.le hne
  have hAR_pos := driftBiasConst_geom_pos hdrift hne
  have h_lin_nn : 0 ≤ γ * R + 2 * K - 1 := by linarith
  refine (sq_le_sq₀ (by positivity) (by positivity)).mpr ?_; gcongr

/-- **Section 3 simplified ratio bound (`arXiv:2401.17963`, lines 306–327)**: when the
proposal-to-chain sample ratio satisfies $N / M \ge (\gamma R + 2K) \int w\,\mathrm{d}\Pi$,
$$\mathbb{E}\left[\left|\frac{1}{M}\sum_{m=1}^M S_{\tau_C}^m(\varphi) -
\int \varphi\,\mathrm{d}\Pi\right|^2\right]
\le \frac{16 (\gamma_R R + 2K)}{M (1 - \gamma_R)^2}.$$ -/
theorem msc_mse_ratio_bound {X : Type*} [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {γ K R : ℝ}
    (hdrift : DriftCondition P V V γ K) (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {N M : ℕ} [NeZero N] [NeZero M]
    {Q P_inv : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P_inv]
    (hinv : P.Invariant P_inv)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = P_inv)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hP_eq : P_inv = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hw_int_P : Integrable w P_inv)
    (hne : (driftSublevelSet V R).Nonempty)
    (hratio : (γ * R + 2 * K) * ∫ x, w x ∂P_inv ≤ (N : ℝ) / M)
    {φ : X → ℝ} (hφ : Measurable φ) (hφV : ∀ x, |φ x| ≤ Real.sqrt (V x)) :
    ∫ ω, (mscJointEstimator (driftSublevelSet V R) φ N M ω - ∫ x, φ x ∂P_inv) ^ 2
      ∂mscJointMeasure Q P hw_meas N M ≤
      16 * (gammaR γ K R * R + 2 * K) / (M * (1 - gammaR γ K R) ^ 2) := by
  obtain ⟨hgR_pos, _, hRK_pos, h1gR, h1sgR⟩ :=
    gammaR_props hdrift.gamma_pos hdrift.gamma_lt_one hdrift.K_pos hR_pos hR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hw_int_nn : 0 ≤ ∫ x, w x ∂P_inv := integral_nonneg hw_nonneg
  have hgRK_pos : 0 < γ * R + 2 * K := by nlinarith [hdrift.gamma_pos, hdrift.K_pos]
  have h_gRK : γ * R + 2 * K ≤ gammaR γ K R * R + 2 * K := by
    have : gammaR γ K R * R = γ * R + K := by rw [gammaR_def]; field_simp [hR_pos.ne']
    linarith [hdrift.K_pos]
  have hgR2K_pos : 0 < gammaR γ K R * R + 2 * K := lt_of_lt_of_le hgRK_pos h_gRK
  have h_den1 : 1 - gammaR γ K R ≤ 2 * (1 - Real.sqrt (gammaR γ K R)) := by
    have := Real.sq_sqrt hgR_pos.le; nlinarith
  have h_term1 :
      Real.sqrt (gammaR γ K R * (R + K)) / (Real.sqrt M * (1 - Real.sqrt (gammaR γ K R))) ≤
      2 * Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R)) := by
    calc Real.sqrt (gammaR γ K R * (R + K)) / (Real.sqrt M * (1 - Real.sqrt (gammaR γ K R)))
        ≤ Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * ((1 - gammaR γ K R) / 2)) :=
          div_le_div₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [hdrift.K_pos]))
            (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R)) := by
          field_simp [h1gR.ne', (Real.sqrt_pos.mpr hM_pos).ne']
  have h_term2 : 2 * (γ * R + 2 * K - 1) * Real.sqrt (∫ x, w x ∂P_inv) /
      (Real.sqrt N * (1 - gammaR γ K R)) ≤
      2 * Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R)) := by
    have h_ratio_mul := (le_div_iff₀' hM_pos).mp hratio
    have h_sqrt_le : Real.sqrt (γ * R + 2 * K) * Real.sqrt (∫ x, w x ∂P_inv) ≤
        Real.sqrt N / Real.sqrt M := by
      rw [← Real.sqrt_mul hgRK_pos.le, le_div_iff₀ (Real.sqrt_pos.mpr hM_pos),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_num_le : 2 * (γ * R + 2 * K - 1) * Real.sqrt (∫ x, w x ∂P_inv) ≤
        2 * Real.sqrt (γ * R + 2 * K) *
          (Real.sqrt (γ * R + 2 * K) * Real.sqrt (∫ x, w x ∂P_inv)) := by
      have hsq : Real.sqrt (γ * R + 2 * K) * Real.sqrt (γ * R + 2 * K) = γ * R + 2 * K :=
        Real.mul_self_sqrt hgRK_pos.le
      nlinarith [Real.sqrt_nonneg (∫ x, w x ∂P_inv)]
    calc 2 * (γ * R + 2 * K - 1) * Real.sqrt (∫ x, w x ∂P_inv) / (Real.sqrt N * (1 - gammaR γ K R))
        ≤ 2 * Real.sqrt (γ * R + 2 * K) *
            (Real.sqrt (γ * R + 2 * K) * Real.sqrt (∫ x, w x ∂P_inv)) /
            (Real.sqrt N * (1 - gammaR γ K R)) :=
          div_le_div_of_nonneg_right h_num_le (by positivity)
      _ ≤ 2 * Real.sqrt (γ * R + 2 * K) * (Real.sqrt N / Real.sqrt M) /
            (Real.sqrt N * (1 - gammaR γ K R)) := by gcongr
      _ = 2 * Real.sqrt (γ * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R)) := by
          field_simp [(Real.sqrt_pos.mpr hN_pos).ne', (Real.sqrt_pos.mpr hM_pos).ne', h1gR.ne']
      _ ≤ 2 * Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R)) := by gcongr
  have hAR_pos := driftBiasConst_geom_pos hdrift hne
  have hAR_le := driftBiasConst_geom_le (R := R) (K := K) hdrift.gamma_pos.le hne
  have h_lin_nn : 0 ≤ γ * R + 2 * K - 1 := by linarith
  refine (msc_mse_bound_geom hdrift hR_pos hR hinv huniq hw_meas hw_nonneg hP_eq hw_int_P hne
    hφ hφV).trans ?_
  calc _ ≤ (4 * Real.sqrt (gammaR γ K R * R + 2 * K) / (Real.sqrt M * (1 - gammaR γ K R))) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr
          (by have := add_le_add h_term1 h_term2; convert this using 1; ring)
    _ = 16 * (gammaR γ K R * R + 2 * K) / (M * (1 - gammaR γ K R) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hgR2K_pos.le, Real.sq_sqrt hM_pos.le]; ring

end MSEBound

end Papers.arxiv_2401_17963
end
