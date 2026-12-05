module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Independence.BorelCantelli

/-!
# Step Birth Probabilities, Harmonic Bounds, and Negatively Correlated Borel–Cantelli

Analytic and probabilistic foundations for uniform clustering attachment ($\epsilon = 0$, $m = 2$,
$f(x) = \mathbf{1}_{x > 0}$):
1. Harmonic lower bounds `log_add_one_lt_sum_Icc_one_div`, `log_lt_sum_Icc_one_div`, and active
   vertex count recovery `half_one_add_sqrt_active_edges`.
2. Pairwise negatively correlated second Borel–Cantelli lemma (`IsPairwiseQuasiIndepSet` with
   $C = 1$) in `0`-indexed and `1`-indexed forms.
3. Conditional birth probability `caStepProb v₁ e₁ s` (`p_n(G_k)` with `s = n - k`), positivity,
   upper bounds, strict antitonicity, harmonic lower bound `lt_caStepProb_sub_one`, logarithmic
   partial-sum bound `sum_caStepProb_gt_log`, and divergence `not_summable_caStepProb`.

## Main declarations

- `Papers.arxiv_2401_11548.log_add_one_lt_sum_Icc_one_div`,
  `Papers.arxiv_2401_11548.log_lt_sum_Icc_one_div`,
  `Papers.arxiv_2401_11548.half_one_add_sqrt_active_edges`
- `Papers.arxiv_2401_11548.measureReal_limsup_eq_one_of_pairwise_neg_corr`,
  `Papers.arxiv_2401_11548.measure_limsup_eq_one_of_pairwise_neg_corr_one_based`,
  `Papers.arxiv_2401_11548.ae_frequently_mem_of_pairwise_neg_corr_one_based`
- `Papers.arxiv_2401_11548.caStepProb`, `Papers.arxiv_2401_11548.caStepProb_eq`,
  `Papers.arxiv_2401_11548.caStepProb_pos`, `Papers.arxiv_2401_11548.caStepProb_le_one`,
  `Papers.arxiv_2401_11548.caStepProb_succ_lt`,
  `Papers.arxiv_2401_11548.lt_caStepProb_sub_one`,
  `Papers.arxiv_2401_11548.sum_caStepProb_gt_log`,
  `Papers.arxiv_2401_11548.not_summable_caStepProb`

## Source correspondence (`CA-08.tex`, `arXiv:2401.11548v1`)

- `\label{c03-n1}`, `\label{lem0}`: `caStepProb`,
  `caStepProb_eq`, `caStepProb_pos`, `caStepProb_le_one`, `caStepProb_succ_lt`.
- `\label{borel}`: `measureReal_limsup_eq_one_of_pairwise_neg_corr`,
  `measure_limsup_eq_one_of_pairwise_neg_corr`,
  `measure_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top`,
  `measureReal_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top`,
  `measure_limsup_eq_one_of_pairwise_neg_corr_one_based`,
  `ae_frequently_mem_of_pairwise_neg_corr_one_based`.
- `\label{c11-a}`, `\label{20}`: `log_lt_sum_Icc_one_div`,
  `lt_caStepProb_sub_one`, `sum_caStepProb_gt_log`, `not_summable_caStepProb`,
  `half_one_add_sqrt_active_edges`.

## Formalization Notes

- Eq.: equality holds when $\#\tilde V_1 = 3$; the strict bound for $n \ge 3$
  holds unconditionally (`lt_caStepProb_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2401_11548

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma two_mul_mul_pred_div_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring, Nat.mul_div_right _ (by omega)]

private lemma two_mul_le_mul_pred {v₁ e₁ : ℕ} (hv : 1 ≤ v₁) (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    2 * (e₁ : ℝ) ≤ (v₁ : ℝ) * ((v₁ : ℝ) - 1) := by
  have hmul := two_mul_mul_pred_div_two v₁
  have hreal : ((2 * e₁ : ℕ) : ℝ) ≤ ((v₁ * (v₁ - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * e₁ ≤ v₁ * (v₁ - 1))
  rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hv, Nat.cast_one] at hreal

section HarmonicAndAlgebra

/-- Strict harmonic lower bound `Real.log ((N : ℝ) + 1) < ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))` for
`1 ≤ N`. -/
theorem log_add_one_lt_sum_Icc_one_div {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N : ℝ) + 1) < ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
  have hsum : ∑ k ∈ Finset.Icc 1 N, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) <
      ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1) / (k : ℝ))
      (by rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith)
    rw [Real.log_div (by linarith) (by linarith)] at hlog
    linarith [show ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) by field_simp; ring]
  have htel : ∑ k ∈ Finset.Icc 1 N, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
      Real.log ((N : ℝ) + 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Nat.add_sub_cancel, show ∑ k ∈ Finset.range N, (Real.log (((1 + k : ℕ) : ℝ) + 1) -
        Real.log ((1 + k : ℕ) : ℝ)) = ∑ k ∈ Finset.range N, (Real.log (((k + 1 : ℕ) : ℝ) + 1) -
        Real.log (((k : ℕ) : ℝ) + 1)) from Finset.sum_congr rfl fun k _ ↦ by
        simp [Nat.cast_add, add_comm, add_left_comm],
      Finset.sum_range_sub (fun m ↦ Real.log ((m : ℝ) + 1)) N]; simp
  linarith

/-- Strict harmonic lower bound `Real.log (N : ℝ) < ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))` for
`1 ≤ N`. -/
theorem log_lt_sum_Icc_one_div {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) < ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) :=
  (Real.log_lt_log (by exact_mod_cast hN) (by linarith)).trans (log_add_one_lt_sum_Icc_one_div hN)

/-- Algebraic recovery of the active vertex count `v` from `v * (v - 1) / 2` for `1 ≤ v`. -/
theorem half_one_add_sqrt_active_edges {v : ℕ} (hv : 1 ≤ v) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * ((v * (v - 1) / 2 : ℕ) : ℝ))) = (v : ℝ) := by
  have hcast : ((v * (v - 1) / 2 : ℕ) : ℝ) = (v : ℝ) * ((v : ℝ) - 1) / 2 := by
    have h1 : (2 : ℝ) * ((v * (v - 1) / 2 : ℕ) : ℝ) = ((v * (v - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_mul_pred_div_two v
    rw [Nat.cast_mul, Nat.cast_sub hv, Nat.cast_one] at h1; linarith
  have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  rw [show 1 + 8 * ((v * (v - 1) / 2 : ℕ) : ℝ) = (2 * (v : ℝ) - 1) ^ 2 by rw [hcast]; ring,
    Real.sqrt_sq (by linarith)]; ring

end HarmonicAndAlgebra

section BorelCantelliNegCorr

private lemma limsup_shift_one_eq {Ω : Type*} (C : ℕ → Set Ω) :
    Filter.limsup (fun n : ℕ ↦ C (n + 1)) Filter.atTop = Filter.limsup C Filter.atTop := by
  ext ω; simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  refine ⟨fun h N ↦ let ⟨k, _, hk⟩ := h N; ⟨k + 1, by omega, hk⟩, fun h N ↦ ?_⟩
  obtain ⟨m, _, hmC⟩ := h (N + 1); exact ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pairwise negatively correlated second Borel–Cantelli lemma in real measure (`0`-indexed). -/
theorem measureReal_limsup_eq_one_of_pairwise_neg_corr {C : ℕ → Set Ω}
    (hC : ∀ n, MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C n))) :
    P.real (Filter.limsup C Filter.atTop) = 1 := by
  have hQI : IsPairwiseQuasiIndepSet P 1 C :=
    isPairwiseQuasiIndepSet_iff.mpr fun _ _ huv ↦ by simpa only [one_mul] using hneg huv
  linarith [inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet hC hdiv hQI one_pos,
    measureReal_le_one (μ := P) (s := Filter.limsup C Filter.atTop)]

/-- Pairwise negatively correlated second Borel–Cantelli lemma in `ℝ≥0∞` (`0`-indexed). -/
theorem measure_limsup_eq_one_of_pairwise_neg_corr {C : ℕ → Set Ω} (hC : ∀ n, MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C n))) : P (Filter.limsup C Filter.atTop) = 1 := by
  rw [← ofReal_measureReal (h := measure_ne_top P _),
    measureReal_limsup_eq_one_of_pairwise_neg_corr hC hneg hdiv, ENNReal.ofReal_one]

/-- Pairwise negatively correlated second Borel–Cantelli in `ℝ≥0∞` (`∑' n, P (C n) = ⊤`). -/
theorem measure_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top {C : ℕ → Set Ω}
    (hC : ∀ n, MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, u ≠ v → P (C u ∩ C v) ≤ P (C u) * P (C v))
    (hdiv : (∑' n : ℕ, P (C n)) = ⊤) : P (Filter.limsup C Filter.atTop) = 1 := by
  refine measure_limsup_eq_one_of_pairwise_neg_corr hC (fun u v huv ↦ ?_)
    ((tsum_measure_eq_top_iff_not_summable_measureReal C).mp hdiv)
  simpa only [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) (hneg huv)

/-- Pairwise negatively correlated second Borel–Cantelli in real measure (`∑' n, P (C n) = ⊤`). -/
theorem measureReal_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top {C : ℕ → Set Ω}
    (hC : ∀ n, MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, u ≠ v → P (C u ∩ C v) ≤ P (C u) * P (C v))
    (hdiv : (∑' n : ℕ, P (C n)) = ⊤) : P.real (Filter.limsup C Filter.atTop) = 1 := by
  simp [measureReal_def, measure_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top hC hneg hdiv]

/-- Almost-sure infinitely-many-events conclusion (`0`-indexed). -/
theorem ae_frequently_mem_of_pairwise_neg_corr {C : ℕ → Set Ω} (hC : ∀ n, MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C n))) :
    ∀ᵐ ω ∂P, ∃ᶠ n in Filter.atTop, ω ∈ C n := by
  rw [MeasureTheory.ae_iff, show {ω | ¬ ∃ᶠ n in Filter.atTop, ω ∈ C n} =
      (Filter.limsup C Filter.atTop)ᶜ by ext ω; simp [mem_limsup_iff_frequently_mem],
    measure_compl (MeasurableSet.measurableSet_limsup hC) (measure_ne_top P _),
    measure_limsup_eq_one_of_pairwise_neg_corr hC hneg hdiv, measure_univ, tsub_self]

/-- Pairwise negatively correlated second Borel–Cantelli lemma in real measure (`1`-indexed). -/
theorem measureReal_limsup_eq_one_of_pairwise_neg_corr_one_based {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C (n + 1)))) :
    P.real (Filter.limsup C Filter.atTop) = 1 :=
  (limsup_shift_one_eq C) ▸ measureReal_limsup_eq_one_of_pairwise_neg_corr
    (fun n ↦ hC (n + 1) (by omega))
    (fun u v huv ↦ hneg (by omega) (by omega) (Nat.succ_ne_succ_iff.mpr huv)) hdiv

/-- Pairwise negatively correlated second Borel–Cantelli lemma in `ℝ≥0∞` (`1`-indexed). -/
theorem measure_limsup_eq_one_of_pairwise_neg_corr_one_based {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C (n + 1)))) :
    P (Filter.limsup C Filter.atTop) = 1 := by
  rw [← ofReal_measureReal (h := measure_ne_top P _),
    measureReal_limsup_eq_one_of_pairwise_neg_corr_one_based hC hneg hdiv, ENNReal.ofReal_one]

/-- Pairwise negatively correlated second Borel–Cantelli in `ℝ≥0∞` (`1`-indexed, `tsum = ⊤`). -/
theorem measure_limsup_eq_one_of_pairwise_neg_corr_one_based_of_tsum_eq_top {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P (C u ∩ C v) ≤ P (C u) * P (C v))
    (hdiv : (∑' n : ℕ, P (C (n + 1))) = ⊤) : P (Filter.limsup C Filter.atTop) = 1 :=
  (limsup_shift_one_eq C) ▸ measure_limsup_eq_one_of_pairwise_neg_corr_of_tsum_eq_top
    (fun n ↦ hC (n + 1) (by omega))
    (fun u v huv ↦ hneg (by omega) (by omega) (Nat.succ_ne_succ_iff.mpr huv)) hdiv

/-- `1`-indexed pairwise negatively correlated second Borel–Cantelli (`ℝ`, `tsum = ⊤`). -/
theorem measureReal_limsup_eq_one_of_pairwise_neg_corr_one_based_of_tsum_eq_top {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P (C u ∩ C v) ≤ P (C u) * P (C v))
    (hdiv : (∑' n : ℕ, P (C (n + 1))) = ⊤) : P.real (Filter.limsup C Filter.atTop) = 1 := by
  simp [measureReal_def,
    measure_limsup_eq_one_of_pairwise_neg_corr_one_based_of_tsum_eq_top hC hneg hdiv]

/-- Almost-sure infinitely-many-events conclusion (`1`-indexed, under `¬ Summable`). -/
theorem ae_frequently_mem_of_pairwise_neg_corr_one_based {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C (n + 1)))) :
    ∀ᵐ ω ∂P, ∃ᶠ n in Filter.atTop, ω ∈ C n :=
  (ae_frequently_mem_of_pairwise_neg_corr (fun n ↦ hC (n + 1) (by omega))
    (fun u v huv ↦ hneg (by omega) (by omega) (Nat.succ_ne_succ_iff.mpr huv)) hdiv).mono
    fun _ hω ↦ Filter.frequently_atTop.mpr fun N ↦
      let ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hω N; ⟨k + 1, by omega, hk⟩

/-- Almost-sure infinitely-many-events (`1`-indexed, under `∑' n, P (C (n + 1)) = ⊤`). -/
theorem ae_frequently_mem_of_pairwise_neg_corr_one_based_of_tsum_eq_top {C : ℕ → Set Ω}
    (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P (C u ∩ C v) ≤ P (C u) * P (C v))
    (hdiv : (∑' n : ℕ, P (C (n + 1))) = ⊤) : ∀ᵐ ω ∂P, ∃ᶠ n in Filter.atTop, ω ∈ C n := by
  refine ae_frequently_mem_of_pairwise_neg_corr_one_based hC (fun u v hu hv huv ↦ ?_)
    ((tsum_measure_eq_top_iff_not_summable_measureReal (fun n ↦ C (n + 1))).mp hdiv)
  simpa only [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) (hneg hu hv huv)

end BorelCantelliNegCorr

section StepProbability

/-- Conditional birth probability `p_n(G_k)` after `s = n - k` successful triangle attachments
starting from `v₁` active vertices and `e₁` active edges. -/
noncomputable def caStepProb (v₁ e₁ s : ℕ) : ℝ := ((e₁ : ℝ) + 2 * (s : ℝ)) /
    (((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + (s : ℝ) * (v₁ : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / 2)

/-- Definitional unfolding of `caStepProb`. -/
lemma caStepProb_def (v₁ e₁ s : ℕ) : caStepProb v₁ e₁ s = ((e₁ : ℝ) + 2 * (s : ℝ)) /
    (((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + (s : ℝ) * (v₁ : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / 2) := rfl

/-- Closed-form expression for `caStepProb` when `2 ≤ v₁`. -/
theorem caStepProb_eq {v₁ e₁ s : ℕ} (hv : 2 ≤ v₁) : caStepProb v₁ e₁ s =
    2 * ((e₁ : ℝ) + 2 * (s : ℝ)) / (((v₁ + s : ℕ) : ℝ) * ((v₁ + s - 1 : ℕ) : ℝ)) := by
  rw [caStepProb_def]
  have hcast : ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) = (v₁ : ℝ) * ((v₁ : ℝ) - 1) / 2 := by
    have hEq : (2 : ℝ) * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) = ((v₁ * (v₁ - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_mul_pred_div_two v₁
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ v₁), Nat.cast_one] at hEq; linarith
  have ha : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
  have hb : (0 : ℝ) < ((v₁ + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s - 1)
  have hden : 2 * (((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + (s : ℝ) * (v₁ : ℝ) +
      (s : ℝ) * ((s : ℝ) - 1) / 2) = ((v₁ + s : ℕ) : ℝ) * ((v₁ + s - 1 : ℕ) : ℝ) := by
    rw [hcast, Nat.cast_sub (by omega : 1 ≤ v₁ + s), Nat.cast_add, Nat.cast_one]; ring
  have : 0 < (((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + (s : ℝ) * (v₁ : ℝ) +
      (s : ℝ) * ((s : ℝ) - 1) / 2) := by linarith [mul_pos ha hb]
  rw [← hden]; field_simp

/-- Positivity `0 < caStepProb v₁ e₁ s` for `3 ≤ v₁` and `v₁ ≤ e₁`. -/
theorem caStepProb_pos {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) : 0 < caStepProb v₁ e₁ s := by
  rw [caStepProb_eq (by omega)]
  have : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast (by omega : 0 < e₁)
  have : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
  have : (0 : ℝ) < ((v₁ + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s - 1)
  positivity

private lemma caStepProb_le_or_lt_one {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) :
    (caStepProb v₁ e₁ s ≤ 1 ↔ 2 * ((e₁ : ℝ) + 2 * (s : ℝ)) ≤
      ((v₁ : ℝ) + (s : ℝ)) * ((v₁ : ℝ) + (s : ℝ) - 1)) ∧
    (caStepProb v₁ e₁ s < 1 ↔ 2 * ((e₁ : ℝ) + 2 * (s : ℝ)) <
      ((v₁ : ℝ) + (s : ℝ)) * ((v₁ : ℝ) + (s : ℝ) - 1)) := by
  rw [caStepProb_eq (by omega)]
  have : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
  have : (0 : ℝ) < ((v₁ + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s - 1)
  have hc : ((v₁ + s : ℕ) : ℝ) * ((v₁ + s - 1 : ℕ) : ℝ) =
      ((v₁ : ℝ) + (s : ℝ)) * ((v₁ : ℝ) + (s : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ v₁ + s), Nat.cast_add, Nat.cast_one]
  rw [div_le_one (by positivity), div_lt_one (by positivity), hc]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Upper bound `caStepProb v₁ e₁ s ≤ 1` for `3 ≤ v₁` and `e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem caStepProb_le_one {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    caStepProb v₁ e₁ s ≤ 1 := by
  rw [(caStepProb_le_or_lt_one hv).1]
  have : (3 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
  have := Nat.cast_nonneg (α := ℝ) s; have := two_mul_le_mul_pred (by omega) he; nlinarith

/-- Strict upper bound `caStepProb v₁ e₁ s < 1` whenever `1 ≤ s`. -/
theorem caStepProb_lt_one_of_pos {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (he : e₁ ≤ v₁ * (v₁ - 1) / 2)
    (hs : 1 ≤ s) : caStepProb v₁ e₁ s < 1 := by
  rw [(caStepProb_le_or_lt_one hv).2]
  have : (3 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
  have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have := two_mul_le_mul_pred (by omega) he; nlinarith

/-- Strict upper bound `caStepProb v₁ e₁ s < 1` whenever `e₁ < v₁ * (v₁ - 1) / 2`. -/
theorem caStepProb_lt_one_of_lt {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (he : e₁ < v₁ * (v₁ - 1) / 2) :
    caStepProb v₁ e₁ s < 1 := by
  rw [(caStepProb_le_or_lt_one hv).2]
  have : (3 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
  have := Nat.cast_nonneg (α := ℝ) s
  have he2 : 2 * (e₁ : ℝ) < (v₁ : ℝ) * ((v₁ : ℝ) - 1) := by
    have := two_mul_mul_pred_div_two v₁
    have hreal : ((2 * e₁ : ℕ) : ℝ) < ((v₁ * (v₁ - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * e₁ < v₁ * (v₁ - 1))
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ v₁),
      Nat.cast_one] at hreal
  nlinarith

/-- Exact rational formula for `caStepProb v₁ e₁ s - caStepProb v₁ e₁ (s + 1)` when `2 ≤ v₁`. -/
theorem caStepProb_sub_succ_eq {v₁ e₁ s : ℕ} (hv : 2 ≤ v₁) :
    caStepProb v₁ e₁ s - caStepProb v₁ e₁ (s + 1) =
      4 * ((e₁ : ℝ) - (v₁ : ℝ) + (s : ℝ) + 1) /
        (((v₁ + s + 1 : ℕ) : ℝ) * ((v₁ + s : ℕ) : ℝ) * ((v₁ + s - 1 : ℕ) : ℝ)) := by
  rw [caStepProb_eq hv, caStepProb_eq hv]
  have hc : ((v₁ + s - 1 : ℕ) : ℝ) = (v₁ : ℝ) + (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ v₁ + s), Nat.cast_add, Nat.cast_one]
  have he : ((v₁ + (s + 1) - 1 : ℕ) : ℝ) = (v₁ : ℝ) + (s : ℝ) := by
    rw [show v₁ + (s + 1) - 1 = v₁ + s by omega, Nat.cast_add]
  have : (v₁ : ℝ) + (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : v₁ + s ≠ 0)
  have : (v₁ : ℝ) + (s : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : v₁ + s + 1 ≠ 0)
  have : (v₁ : ℝ) + (s : ℝ) - 1 ≠ 0 := by rw [← hc]; exact_mod_cast (by omega : v₁ + s - 1 ≠ 0)
  rw [hc, he]; simp only [Nat.cast_add, Nat.cast_one]; field_simp; ring

/-- Strict step-wise monotonicity `caStepProb v₁ e₁ (s + 1) < caStepProb v₁ e₁ s`. -/
theorem caStepProb_succ_lt {v₁ e₁ s : ℕ} (hv : 2 ≤ v₁) (hve : v₁ ≤ e₁) :
    caStepProb v₁ e₁ (s + 1) < caStepProb v₁ e₁ s := by
  have hsub := caStepProb_sub_succ_eq (e₁ := e₁) (s := s) hv
  have : (v₁ : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast hve
  have : 0 < 4 * ((e₁ : ℝ) - (v₁ : ℝ) + (s : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have : (0 : ℝ) < ((v₁ + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s + 1)
  have : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
  have : (0 : ℝ) < ((v₁ + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s - 1)
  linarith [show 0 < caStepProb v₁ e₁ s - caStepProb v₁ e₁ (s + 1) by rw [hsub]; positivity]

/-- Strict antitonicity of `caStepProb v₁ e₁` in `s`. -/
theorem caStepProb_strictAnti {v₁ e₁ : ℕ} (hv : 2 ≤ v₁) (hve : v₁ ≤ e₁) :
    StrictAnti (caStepProb v₁ e₁) := strictAnti_nat_of_succ_lt fun _ ↦ caStepProb_succ_lt hv hve

private lemma caStepProb_rate_pos {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) :
    0 < (e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ)) := by
  have hprod : 0 < v₁ * (v₁ - 1) := mul_pos (by omega) (by omega)
  have hmul := two_mul_mul_pred_div_two v₁
  have hE : (0 : ℝ) < ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < v₁ * (v₁ - 1) / 2)
  have he' : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast (by omega : 0 < e₁)
  positivity

/-- Explicit harmonic lower bound on `caStepProb v₁ e₁ (n - 1)` for `3 ≤ n`. -/
theorem lt_caStepProb_sub_one {v₁ e₁ n : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (hn : 3 ≤ n) :
    ((e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ))) * (1 / ((n : ℝ) - 2)) <
      caStepProb v₁ e₁ (n - 1) := by
  rw [caStepProb_def]; set E₀ : ℕ := v₁ * (v₁ - 1) / 2
  have hE0_ge_v1 : v₁ ≤ E₀ := by have := two_mul_mul_pred_div_two v₁; nlinarith
  have : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast (by omega : 0 < E₀)
  have : (e₁ : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast he
  have : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast (by omega : 0 < e₁)
  have : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast (by omega : 0 < v₁)
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hden_pos : 0 < (E₀ : ℝ) + ((n - 1 : ℕ) : ℝ) * (v₁ : ℝ) +
      ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / 2 := by rw [hn1]; nlinarith
  have : (v₁ : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE0_ge_v1
  have hmid : ((e₁ : ℝ) + 2 * ((n : ℝ) - 1)) /
        ((n : ℝ) * (E₀ : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) ≤
      ((e₁ : ℝ) + 2 * ((n - 1 : ℕ) : ℝ)) / ((E₀ : ℝ) + ((n - 1 : ℕ) : ℝ) * (v₁ : ℝ) +
        ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / 2) := by
    rw [← hn1]; refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_; rw [hn1]; nlinarith
  refine lt_of_lt_of_le ?_ hmid
  rw [show ((e₁ : ℝ) / (3 * (E₀ : ℝ))) * (1 / ((n : ℝ) - 2)) =
      (e₁ : ℝ) / (3 * (E₀ : ℝ) * ((n : ℝ) - 2)) by field_simp,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith : 0 < (n : ℝ) * (E₀ : ℝ) +
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2)]
  have : 0 < (12 * (E₀ : ℝ) - (e₁ : ℝ)) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : 0 < 12 * (E₀ : ℝ) - (e₁ : ℝ) := by linarith
    have : 0 < (n : ℝ) - 1 := by linarith
    have : 0 < (n : ℝ) - 2 := by linarith
    positivity
  have : 0 ≤ (e₁ : ℝ) * (E₀ : ℝ) * (4 * (n : ℝ) - 12) := by
    have : 0 ≤ 4 * (n : ℝ) - 12 := by linarith
    positivity
  linarith [show 2 * (((e₁ : ℝ) + 2 * ((n : ℝ) - 1)) * (3 * (E₀ : ℝ) * ((n : ℝ) - 2))) -
      2 * ((e₁ : ℝ) * ((n : ℝ) * (E₀ : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2)) =
    (e₁ : ℝ) * (E₀ : ℝ) * (4 * (n : ℝ) - 12) +
      (12 * (E₀ : ℝ) - (e₁ : ℝ)) * ((n : ℝ) - 1) * ((n : ℝ) - 2) by ring]

/-- Shifted sum lower bound `∑ j ∈ Finset.Icc 3 (n + 1), caStepProb v₁ e₁ (j - 1)` for `2 ≤ n`. -/
theorem sum_caStepProb_gt_log {v₁ e₁ n : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (hn : 2 ≤ n) :
    ((e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ))) * Real.log ((n : ℝ) - 1) <
      ∑ j ∈ Finset.Icc 3 (n + 1), caStepProb v₁ e₁ (j - 1) := by
  set c : ℝ := (e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ))
  have h1 : ∑ j ∈ Finset.Icc 3 (n + 1), c * (1 / ((j : ℝ) - 2)) <
      ∑ j ∈ Finset.Icc 3 (n + 1), caStepProb v₁ e₁ (j - 1) :=
    Finset.sum_lt_sum_of_nonempty ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun j hj ↦
      lt_caStepProb_sub_one hv hve he (Finset.mem_Icc.mp hj).1
  have hshift : ∑ j ∈ Finset.Icc 3 (n + 1), c * (1 / ((j : ℝ) - 2)) =
      c * ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Order.succ_eq_add_one, show n + 1 + 1 - 3 = n - 1 + 1 - 1 by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((3 + k : ℕ) : ℝ) - 2 = ((1 + k : ℕ) : ℝ) by simp [Nat.cast_add]; ring]
  have hlog : Real.log ((n : ℝ) - 1) < ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
    exact log_lt_sum_Icc_one_div (by omega)
  linarith [mul_lt_mul_of_pos_left hlog (caStepProb_rate_pos hv hve)]

/-- Divergence of `∑ n, caStepProb v₁ e₁ n` for `3 ≤ v₁` and `v₁ ≤ e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem not_summable_caStepProb {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ¬ Summable (fun n : ℕ ↦ caStepProb v₁ e₁ n) := by
  intro hsum; set c : ℝ := (e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ))
  have hc_pos : 0 < c := caStepProb_rate_pos hv hve
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp Real.tendsto_log_atTop)
    ((∑' n, caStepProb v₁ e₁ n) / c + 1)
  set M : ℕ := max 2 (⌈N⌉₊ + 1)
  have hlogM := hN (M : ℝ) (by
    have := Nat.le_ceil N
    have : (⌈N⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 2 _)
    linarith)
  have hsum_log : c * Real.log (M : ℝ) < ∑ j ∈ Finset.Icc 3 (M + 2), caStepProb v₁ e₁ (j - 1) := by
    rw [← show ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) by simp [Nat.cast_add]]
    exact sum_caStepProb_gt_log hv hve he (le_trans (le_max_left 2 _) (Nat.le_succ _))
  have hshift : ∑ j ∈ Finset.Icc 3 (M + 2), caStepProb v₁ e₁ (j - 1) ≤
      ∑ n ∈ Finset.range (M + 2), caStepProb v₁ e₁ n := by
    have hinj : Set.InjOn (fun j : ℕ ↦ j - 1) (Finset.Icc 3 (M + 2)) := fun a ha b hb hab ↦ by
      have ha1 := le_trans (by decide : 1 ≤ 3) (Finset.mem_Icc.mp ha).1
      have hb1 := le_trans (by decide : 1 ≤ 3) (Finset.mem_Icc.mp hb).1
      dsimp only at hab; linarith [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1]
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      fun n _ _ ↦ (caStepProb_pos hv hve).le
  have htsum := hsum.sum_le_tsum (Finset.range (M + 2)) fun n _ ↦ (caStepProb_pos hv hve).le
  have hmul := mul_le_mul_of_nonneg_left hlogM hc_pos.le
  rw [show c * ((∑' n, caStepProb v₁ e₁ n) / c + 1) = ∑' n, caStepProb v₁ e₁ n + c by field_simp]
    at hmul
  linarith

end StepProbability

end Papers.arxiv_2401_11548
