module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_16954.Model

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Vector BDG Inequality and Windowed Stochastic Error Estimates (`arXiv:2405.16954`)

This module formalizes the Hilbert-space `p = 2` and finite-dimensional vector
Burkholder–Davis–Gundy (BDG) inequalities (`Thm:BDG`) together with the windowed stochastic error
aggregation process `s_k`, the summable error event `𝒮`, its measurability, and the almost-sure
probability-`1` error estimate (`lem:err_estimate`) from Junwen Qiu, Bohao Ma, and Andre Milzarek,
*Convergence of SGD with momentum in the nonconvex setting: A time window-based analysis*,
`arXiv:2405.16954` (2024).

## Main declarations

* `Papers.arxiv_2405_16954.hilbert_bdg_two`: `L²` infinite-horizon maximal inequality for a
  zero-initialized martingale in any real Hilbert space (`p = 2`).
* `Papers.arxiv_2405_16954.vectorBdgConst`, `Papers.arxiv_2405_16954.vector_bdg_ineq`:
  finite-dimensional vector Burkholder–Davis–Gundy inequality (`Thm:BDG`) for all `p ∈ (1, ∞)`.
* `Papers.arxiv_2405_16954.aggError`, `Papers.arxiv_2405_16954.errorEvent`,
  `Papers.arxiv_2405_16954.measurableSet_errorEvent`,
  `Papers.arxiv_2405_16954.prob_errorEvent_eq_one`: aggregated error `s_k`, event `𝒮`,
  measurability, and probability-`1` bound (`lem:err_estimate`).

## Source correspondence

* `\label{Thm:BDG}` (`sgdm.tex`, lines 1074–1079):
  `hilbert_bdg_two`, `vectorBdgConst`, `vector_bdg_ineq`.
* `\label{eq:def-stochastic err}` (`sgdm.tex`, lines 577–581):
  `aggError`, `errorEvent`.
* `\label{lem:err_estimate}` (`sgdm.tex`, lines 582–585,
  1080–1116): `prob_errorEvent_eq_one`, `prob_real_errorEvent_eq_one`, `ae_mem_errorEvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_16954

section VectorBDG

private lemma iSup_ofReal_rpow_eq_partialSups {Ω E : Type*} [NormedAddCommGroup E]
    (w : ℕ → Ω → E) {p : ℝ} (hp : 0 < p) (ω : Ω) :
    (⨆ k : ℕ, ENNReal.ofReal (‖w k ω‖ ^ p)) =
      ⨆ N : ℕ, ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p) := by
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun N ↦ ?_)
  · refine le_iSup_of_le k (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (norm_nonneg _)
      (le_partialSups_of_le (fun j ω' ↦ ‖w j ω'‖) le_rfl ω) hp.le
  · rw [Pi.partialSups_apply, partialSups_apply]
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_Iic (fun j ↦ ‖w j ω‖)
    rw [hmax]
    exact le_iSup_of_le k le_rfl

private lemma integrable_of_lintegral_ofReal_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_meas : StronglyMeasurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hlt : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ⊤) :
    Integrable f P := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt ?_ hlt
  refine lintegral_mono fun ω ↦ ?_
  rw [Real.norm_of_nonneg (hf_nn ω)]

private lemma memLp_two_of_lintegral_sq_lt_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E}
    (hf_meas : StronglyMeasurable f)
    (hlt : ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P < ⊤) :
    MemLp f 2 P := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    integrable_of_lintegral_ofReal_lt_top (hf_meas.norm.pow 2) (fun _ ↦ sq_nonneg _) hlt
  exact (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr hint

/-- Hilbert-space `p = 2` Burkholder–Davis–Gundy maximal inequality (`Thm:BDG` at `p = 2`) for any
zero-initialized martingale in a complete real inner product space, stated cleanly via `∫⁻`. -/
theorem hilbert_bdg_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {𝒰 : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {w : ℕ → Ω → E} (hw : Martingale w 𝒰 P) (hw0 : w 0 =ᵐ[P] 0) :
    ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal (‖w k ω‖ ^ 2)) ∂P ≤
      4 * ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2)) ∂P := by
  have hw_meas : ∀ k, StronglyMeasurable (w k) := fun k ↦ (hw.stronglyAdapted k).mono (𝒰.le k)
  have hd_meas : ∀ k, StronglyMeasurable (fun ω ↦ ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2)) :=
    fun k ↦ (ENNReal.measurable_ofReal.comp
      (((hw_meas (k + 1)).sub (hw_meas k)).norm.pow 2).measurable).stronglyMeasurable
  have htsum_eq :
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2)) ∂P =
        ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) ∂P :=
    lintegral_tsum fun k ↦ (hd_meas k).aemeasurable
  rw [htsum_eq]
  rcases eq_or_lt_of_le (le_top :
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) ∂P ≤ ⊤) with htop | hlt
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hd_L2 : ∀ k, MemLp (fun ω ↦ w (k + 1) ω - w k ω) 2 P := by
      intro k
      have hk_lt : ∫⁻ ω, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) ∂P < ⊤ :=
        lt_of_le_of_lt (le_tsum (fun j ↦ ∫⁻ ω, ENNReal.ofReal (‖w (j + 1) ω - w j ω‖ ^ 2) ∂P) k)
          hlt
      exact memLp_two_of_lintegral_sq_lt_top ((hw_meas (k + 1)).sub (hw_meas k)) hk_lt
    have hw_L2 : ∀ k, MemLp (w k) 2 P := by
      intro k
      induction k with
      | zero =>
        exact (MemLp.zero (p := 2) (μ := P)).ae_eq hw0.symm
      | succ m ih =>
        have heq : w (m + 1) = fun ω ↦ w m ω + (w (m + 1) ω - w m ω) := by
          ext ω; abel
        rw [heq]
        exact ih.add (hd_L2 m)
    have hsup_meas : ∀ N : ℕ,
        Measurable (fun ω ↦ ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2)) := by
      intro N
      refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
      have hs : StronglyMeasurable (fun ω ↦ partialSups (fun k ω' ↦ ‖w k ω'‖) N ω) := by
        change StronglyMeasurable (partialSups (fun k ω' ↦ ‖w k ω'‖) N)
        rw [partialSups_apply]
        exact Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable g)
          (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ (hw_meas j).norm
      exact hs.measurable
    have hsup_mono :
        Monotone (fun N ω ↦ ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2)) := by
      intro M N hMN ω
      have h0 : 0 ≤ partialSups (fun k ω' ↦ ‖w k ω'‖) M ω := by
        rw [Pi.partialSups_apply]
        exact (norm_nonneg (w 0 ω)).trans (le_partialSups_of_le (fun k ↦ ‖w k ω‖) (Nat.zero_le M))
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ h0 (partialSups_monotone (fun k ω' ↦ ‖w k ω'‖) hMN ω) 2)
    have hiSup : ∀ ω, (⨆ k : ℕ, ENNReal.ofReal (‖w k ω‖ ^ 2)) =
        ⨆ N : ℕ, ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2) := fun ω ↦ by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        iSup_ofReal_rpow_eq_partialSups w (p := (2 : ℝ)) (by norm_num) ω
    simp_rw [hiSup]
    rw [lintegral_iSup hsup_meas hsup_mono]
    refine iSup_le fun N ↦ ?_
    have hmem_sup : MemLp (partialSups (fun k ω' ↦ ‖w k ω'‖) N) 2 P := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g 2 P)
        (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ (hw_L2 j).norm
    have hint_sup : Integrable (fun ω ↦ partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2) P :=
      hmem_sup.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sup (.of_forall fun _ ↦ sq_nonneg _)]
    have hdoob := hw.integral_sq_partialSups_norm_le N (hw_L2 N)
    have hmd := hw.isMartingaleDifference_sub
    have hsum_eq : ∀ (n : ℕ) (ω : Ω),
        martingaleSum (fun k ω' ↦ w (k + 1) ω' - w k ω') n ω = w n ω - w 0 ω := by
      intro n ω
      induction n with
      | zero => simp
      | succ m ih => rw [martingaleSum_succ, ih]; abel
    have hmg_ae : (fun ω ↦ ‖w N ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖martingaleSum (fun k ω' ↦ w (k + 1) ω' - w k ω') N ω‖ ^ 2 := by
      filter_upwards [hw0] with ω hω
      rw [hsum_eq N ω, hω, Pi.zero_apply, sub_zero]
    have hpyth : ∫ ω, ‖w N ω‖ ^ 2 ∂P =
        ∑ k ∈ Finset.range N, ∫ ω, ‖w (k + 1) ω - w k ω‖ ^ 2 ∂P := by
      rw [integral_congr_ae hmg_ae]
      exact hmd.integral_norm_martingaleSum_sq_eq hd_L2 N
    have hbound : ∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2 ∂P ≤
        4 * ∑ k ∈ Finset.range N, ∫ ω, ‖w (k + 1) ω - w k ω‖ ^ 2 ∂P := by
      linarith [hdoob, hpyth]
    calc ENNReal.ofReal (∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ 2 ∂P)
        ≤ ENNReal.ofReal (4 * ∑ k ∈ Finset.range N, ∫ ω, ‖w (k + 1) ω - w k ω‖ ^ 2 ∂P) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = 4 * ∑ k ∈ Finset.range N, ENNReal.ofReal (∫ ω, ‖w (k + 1) ω - w k ω‖ ^ 2 ∂P) := by
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
          norm_num
      _ = 4 * ∑ k ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) ∂P := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ofReal_integral_eq_lintegral_ofReal ((hd_L2 k).integrable_norm_pow (by norm_num))
            (.of_forall fun _ ↦ sq_nonneg _)]
      _ ≤ 4 * ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) ∂P := by
          gcongr
          exact sum_le_tsum (Finset.range N)

/-- Explicit positive constant in the finite-dimensional vector Burkholder–Davis–Gundy inequality
(`Thm:BDG`). -/
def vectorBdgConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) : ℝ :=
  (max 1 (Module.finrank ℝ E : ℝ)) ^ (p / 2 + 1) * discreteBdgConst p

lemma vectorBdgConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) :
    vectorBdgConst E p = (max 1 (Module.finrank ℝ E : ℝ)) ^ (p / 2 + 1) * discreteBdgConst p := by
  rfl

lemma vectorBdgConst_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) :
    0 < vectorBdgConst E p := by
  rw [vectorBdgConst_def]
  exact mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
    (discreteBdgConst_pos p)

private lemma coord_martingale {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {𝒰 : Filtration ℕ mΩ} {P : Measure Ω} {w : ℕ → Ω → E}
    (hw : Martingale w 𝒰 P) (v : E) :
    Martingale (fun k ω ↦ ⟪v, w k ω⟫) 𝒰 P := by
  let T : E →L[ℝ] ℝ := innerSL ℝ v
  have hT_meas : ∀ k, StronglyMeasurable[𝒰 k] (fun ω ↦ T (w k ω)) :=
    fun k ↦ T.continuous.comp_stronglyMeasurable (hw.stronglyAdapted k)
  refine ⟨hT_meas, fun s t hst ↦ ?_⟩
  have hcomm := T.comp_condExp_comm (m := 𝒰 s) (hw.integrable t)
  have hmg := hw.condExp_ae_eq hst
  filter_upwards [hcomm, hmg] with ω h1 h2
  have h1' : T (P[w t | 𝒰 s] ω) = P[fun ω' ↦ T (w t ω') | 𝒰 s] ω := h1
  dsimp only [T, innerSL_apply_apply] at h1' ⊢
  rw [← h1', h2]

private lemma integrable_partialSups_rpow_of_quadraticVariation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒰 : Filtration ℕ mΩ} {P : Measure Ω}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝒰 P) (hM0 : M 0 =ᵐ[P] 0) {p : ℝ} (hp : 1 ≤ p)
    (N : ℕ) (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) P) :
    Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) P := by
  have hM_meas : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hM.stronglyAdapted k).mono (𝒰.le k)
  have hsup_meas : Measurable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) := by
    refine Measurable.pow_const ?_ p
    have hs : StronglyMeasurable (partialSups (fun k ω' ↦ |M k ω'|) N) := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable g)
        (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ (hM_meas j).norm
    exact hs.measurable
  refine (hquad.const_mul (((N : ℝ) ^ (1 / 2 : ℝ)) ^ p)).mono'
    hsup_meas.aestronglyMeasurable ?_
  filter_upwards [hM0] with ω hω0
  have hω0' : M 0 ω = 0 := hω0
  have hnn : 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω := by
    rw [Pi.partialSups_apply]
    exact (abs_nonneg (M 0 ω)).trans (le_partialSups_of_le (fun k ↦ |M k ω|) (Nat.zero_le N))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
  have hsup_le : partialSups (fun k ω' ↦ |M k ω'|) N ω ≤
      ((N : ℝ) ^ (1 / 2 : ℝ)) * quadraticVariation M N ω ^ (1 / 2 : ℝ) := by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.mem_Iic.mp hk
    have htel : M k ω = ∑ r ∈ Finset.range k, (M (r + 1) ω - M r ω) := by
      have heq : ∀ j : ℕ, M j ω - M 0 ω = ∑ r ∈ Finset.range j, (M (r + 1) ω - M r ω) := by
        intro j
        induction j with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← ih]; abel
      rw [← heq k, hω0', sub_zero]
    have habs_sum : |M k ω| ≤ ∑ r ∈ Finset.range N, |M (r + 1) ω - M r ω| := by
      rw [htel]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun _ _ _ ↦ abs_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun _ ↦ (1 : ℝ))
      fun r ↦ |M (r + 1) ω - M r ω|
    have h1 : (∑ _ ∈ Finset.range N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
    have h2 : (∑ r ∈ Finset.range N, |M (r + 1) ω - M r ω| ^ 2) = quadraticVariation M N ω := by
      simp [quadraticVariation_def, Real.norm_eq_abs]
    have hsum1 : ∑ r ∈ Finset.range N, (1 : ℝ) * |M (r + 1) ω - M r ω| =
        ∑ r ∈ Finset.range N, |M (r + 1) ω - M r ω| := by
      simp
    rw [hsum1, h1, h2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hcs
    exact habs_sum.trans hcs
  calc partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p
      ≤ (((N : ℝ) ^ (1 / 2 : ℝ)) * quadraticVariation M N ω ^ (1 / 2 : ℝ)) ^ p :=
        Real.rpow_le_rpow hnn hsup_le (zero_lt_one.trans_le hp).le
    _ = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ p * (quadraticVariation M N ω ^ (1 / 2 : ℝ)) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          (Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _)
    _ = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ p * quadraticVariation M N ω ^ (p / 2) := by
        rw [← Real.rpow_mul (quadraticVariation_nonneg M N ω)]
        ring_nf

private lemma partialSups_rpow_le_sum {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) (N : ℕ)
    (u : ℕ → ℝ) (v : Fin d → ℕ → ℝ)
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ i k, 0 ≤ v i k)
    (hsq : ∀ k, u k ^ 2 ≤ ∑ i : Fin d, v i k ^ 2) :
    partialSups u N ^ p ≤ (d : ℝ) ^ (p / 2) * ∑ i : Fin d, partialSups (v i) N ^ p := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let Msup : ℝ := Finset.univ.sup' hne fun i ↦ partialSups (v i) N
  have hMsup_nn : 0 ≤ Msup :=
    ((hv_nn i₀ 0).trans (le_partialSups_of_le (v i₀) (Nat.zero_le N))).trans
      (Finset.le_sup' (fun i ↦ partialSups (v i) N) (Finset.mem_univ i₀))
  have hu_sup_nn : 0 ≤ partialSups u N :=
    (hu_nn 0).trans (le_partialSups_of_le u (Nat.zero_le N))
  have hsq_sup : partialSups u N ^ 2 ≤ (d : ℝ) * Msup ^ 2 := by
    rw [partialSups_apply]
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_Iic u
    rw [hmax]
    calc u k ^ 2
        ≤ ∑ i : Fin d, v i k ^ 2 := hsq k
      _ ≤ ∑ _i : Fin d, Msup ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hv_nn i k) ?_ 2
          have hkN : k ≤ N := Finset.mem_Iic.mp hk
          exact (le_partialSups_of_le (v i) hkN).trans
            (Finset.le_sup' (fun j ↦ partialSups (v j) N) (Finset.mem_univ i))
      _ = (d : ℝ) * Msup ^ 2 := by simp
  have hpow : partialSups u N ^ p ≤ (d : ℝ) ^ (p / 2) * Msup ^ p := by
    calc partialSups u N ^ p
        = (partialSups u N ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_sup_nn]
          ring_nf
      _ ≤ ((d : ℝ) * Msup ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) hsq_sup (by positivity)
      _ = (d : ℝ) ^ (p / 2) * (Msup ^ 2) ^ (p / 2) :=
          Real.mul_rpow (Nat.cast_nonneg d) (sq_nonneg _)
      _ = (d : ℝ) ^ (p / 2) * Msup ^ p := by
          rw [← Real.rpow_natCast Msup 2, ← Real.rpow_mul hMsup_nn]
          ring_nf
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ partialSups (v i) N
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  rw [show Msup = partialSups (v j) N from hj]
  exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg
    ((hv_nn i 0).trans (le_partialSups_of_le (v i) (Nat.zero_le N))) p) (Finset.mem_univ j)

/-- Finite-dimensional vector Burkholder–Davis–Gundy inequality (`Thm:BDG`): for any
zero-initialized martingale `w` in a finite-dimensional real inner product space `E` and any
`p ∈ (1, ∞)`,
`∫⁻ ω, ⨆ k, ‖w k ω‖^p ≤ vectorBdgConst E p * ∫⁻ ω, (∑' k, ‖w (k + 1) ω - w k ω‖^2)^(p/2)`. -/
theorem vector_bdg_ineq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒰 : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {w : ℕ → Ω → E} (hw : Martingale w 𝒰 P) (hw0 : w 0 =ᵐ[P] 0)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal (‖w k ω‖ ^ p)) ∂P ≤
      ENNReal.ofReal (vectorBdgConst E p) *
        ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2)) ^ (p / 2) ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp2_pos : 0 < p / 2 := by linarith
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hzero : ∀ k ω, ‖w k ω‖ = 0 := fun k ω ↦ by
      have hsq : ‖w k ω‖ ^ 2 = ∑ i : Fin d, ‖⟪b i, w k ω⟫‖ ^ 2 :=
        (b.sum_sq_norm_inner_right (w k ω)).symm
      have hsum0 : ∑ i : Fin d, ‖⟪b i, w k ω⟫‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hd0 ▸ i)
      rw [hsum0, sq_eq_zero_iff] at hsq
      exact hsq
    simp only [hzero, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero, iSup_const, lintegral_const,
      zero_mul, zero_le]
  · let Q : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2)
    change _ ≤ ENNReal.ofReal (vectorBdgConst E p) * ∫⁻ ω, Q ω ^ (p / 2) ∂P
    rcases eq_or_lt_of_le (le_top : ∫⁻ ω, Q ω ^ (p / 2) ∂P ≤ ⊤) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (vectorBdgConst_pos E p))]
      exact le_top
    · have hw_meas : ∀ k, StronglyMeasurable (w k) := fun k ↦ (hw.stronglyAdapted k).mono (𝒰.le k)
      let wi : Fin d → ℕ → Ω → ℝ := fun i k ω ↦ ⟪b i, w k ω⟫
      have hwi_mg : ∀ i : Fin d, Martingale (wi i) 𝒰 P := fun i ↦ coord_martingale hw (b i)
      have hwi0 : ∀ i : Fin d, wi i 0 =ᵐ[P] 0 := fun i ↦ by
        filter_upwards [hw0] with ω hω
        simp [wi, hω]
      have hwi_meas : ∀ i k, StronglyMeasurable (wi i k) :=
        fun i k ↦ ((hwi_mg i).stronglyAdapted k).mono (𝒰.le k)
      have hqv_le_Q : ∀ (i : Fin d) (N : ℕ) (ω : Ω),
          ENNReal.ofReal (quadraticVariation (wi i) N ω ^ (p / 2)) ≤ Q ω ^ (p / 2) := by
        intro i N ω
        have hinc : ∀ k, ‖wi i (k + 1) ω - wi i k ω‖ ^ 2 ≤ ‖w (k + 1) ω - w k ω‖ ^ 2 := by
          intro k
          have heq : wi i (k + 1) ω - wi i k ω = ⟪b i, w (k + 1) ω - w k ω⟫ := by
            simp [wi, inner_sub_right]
          rw [heq, Real.norm_eq_abs]
          have hcs := norm_inner_le_norm (𝕜 := ℝ) (b i) (w (k + 1) ω - w k ω)
          rw [b.orthonormal.1 i, one_mul, Real.norm_eq_abs] at hcs
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        have hqv_le : ENNReal.ofReal (quadraticVariation (wi i) N ω) ≤ Q ω := by
          calc ENNReal.ofReal (quadraticVariation (wi i) N ω)
              = ∑ k ∈ Finset.range N, ENNReal.ofReal (‖wi i (k + 1) ω - wi i k ω‖ ^ 2) := by
                rw [quadraticVariation_def,
                  ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
            _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (‖w (k + 1) ω - w k ω‖ ^ 2) :=
                Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal (hinc k)
            _ ≤ Q ω := sum_le_tsum (Finset.range N)
        rw [← ENNReal.ofReal_rpow_of_nonneg (quadraticVariation_nonneg (wi i) N ω) hp2_pos.le]
        exact ENNReal.rpow_le_rpow hqv_le hp2_pos.le
      have hquad_int : ∀ (i : Fin d) (N : ℕ),
          Integrable (fun ω ↦ quadraticVariation (wi i) N ω ^ (p / 2)) P := by
        intro i N
        have hqm : StronglyMeasurable (fun ω ↦ quadraticVariation (wi i) N ω ^ (p / 2)) := by
          have hs : StronglyMeasurable (fun ω ↦ quadraticVariation (wi i) N ω) := by
            have : (fun ω ↦ quadraticVariation (wi i) N ω) =
                ∑ k ∈ Finset.range N, fun ω ↦ ‖wi i (k + 1) ω - wi i k ω‖ ^ 2 := by
              ext ω; simp [quadraticVariation_def]
            rw [this]
            exact Finset.stronglyMeasurable_sum _ fun k _ ↦
              ((hwi_meas i (k + 1)).sub (hwi_meas i k)).norm.pow 2
          exact (hs.measurable.pow_const (p / 2)).stronglyMeasurable
        refine integrable_of_lintegral_ofReal_lt_top hqm
          (fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg (wi i) N ω) _) ?_
        exact lt_of_le_of_lt (lintegral_mono fun ω ↦ hqv_le_Q i N ω) hlt
      have hsup_meas : ∀ N : ℕ,
          Measurable (fun ω ↦ ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p)) := by
        intro N
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ p)
        have hs : StronglyMeasurable (partialSups (fun k ω' ↦ ‖w k ω'‖) N) := by
          rw [partialSups_apply]
          exact Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable g)
            (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ (hw_meas j).norm
        exact hs.measurable
      have hsup_mono :
          Monotone (fun N ω ↦ ENNReal.ofReal (partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p)) := by
        intro M N hMN ω
        have h0 : 0 ≤ partialSups (fun k ω' ↦ ‖w k ω'‖) M ω := by
          rw [Pi.partialSups_apply]
          exact (norm_nonneg (w 0 ω)).trans
            (le_partialSups_of_le (fun k ↦ ‖w k ω‖) (Nat.zero_le M))
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 ?_ hp0.le)
        exact partialSups_monotone (fun k ω' ↦ ‖w k ω'‖) hMN ω
      simp_rw [iSup_ofReal_rpow_eq_partialSups w hp0]
      rw [lintegral_iSup hsup_meas hsup_mono]
      refine iSup_le fun N ↦ ?_
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hpt_bound : ∀ ω : Ω,
          partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p ≤
            (d : ℝ) ^ (p / 2) * ∑ i : Fin d, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p := by
        intro ω
        have h1 : partialSups (fun k ω' ↦ ‖w k ω'‖) N ω = partialSups (fun k ↦ ‖w k ω‖) N := by
          simp [Pi.partialSups_apply, partialSups_apply]
        have h2 : ∀ i, partialSups (fun k ω' ↦ |wi i k ω'|) N ω =
            partialSups (fun k ↦ |wi i k ω|) N := fun i ↦ by
          simp [Pi.partialSups_apply, partialSups_apply]
        rw [h1]
        simp_rw [h2]
        exact partialSups_rpow_le_sum hd_pos hp0 N (fun k ↦ ‖w k ω‖) (fun i k ↦ |wi i k ω|)
          (fun _ ↦ norm_nonneg _) (fun _ _ ↦ abs_nonneg _) fun k ↦ by
            rw [← b.sum_sq_norm_inner_right (w k ω)]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp [wi, Real.norm_eq_abs]
      have hi_sup_int : ∀ i : Fin d,
          Integrable (fun ω ↦ partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p) P :=
        fun i ↦ integrable_partialSups_rpow_of_quadraticVariation (hwi_mg i) (hwi0 i) hp.le N
          (hquad_int i N)
      have hw_sup_int : Integrable (fun ω ↦ partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p) P := by
        refine ((integrable_finsetSum Finset.univ fun i _ ↦ hi_sup_int i).const_mul
          ((d : ℝ) ^ (p / 2))).mono' ?_ (.of_forall fun ω ↦ ?_)
        · have hs : StronglyMeasurable (partialSups (fun k ω' ↦ ‖w k ω'‖) N) := by
            rw [partialSups_apply]
            exact Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable g)
              (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ (hw_meas j).norm
          exact (hs.measurable.pow_const p).aestronglyMeasurable
        · have h0 : 0 ≤ partialSups (fun k ω' ↦ ‖w k ω'‖) N ω := by
            rw [Pi.partialSups_apply]
            exact (norm_nonneg (w 0 ω)).trans
              (le_partialSups_of_le (fun k ↦ ‖w k ω‖) (Nat.zero_le N))
          rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
          exact hpt_bound ω
      have hint_sum :
          ∫ ω, (∑ i : Fin d, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p) ∂P =
            ∑ i : Fin d, ∫ ω, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p ∂P := by
        classical
        have hind : ∀ s : Finset (Fin d),
            ∫ ω, (∑ i ∈ s, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p) ∂P =
              ∑ i ∈ s, ∫ ω, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p ∂P := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            rw [integral_add (hi_sup_int a) (integrable_finsetSum s fun i _ ↦ hi_sup_int i), ih]
        exact hind Finset.univ
      have hint_mono : ∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p ∂P ≤
          (d : ℝ) ^ (p / 2) *
            ∑ i : Fin d, ∫ ω, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p ∂P := by
        rw [← hint_sum, ← integral_const_mul]
        exact integral_mono hw_sup_int
          ((integrable_finsetSum Finset.univ fun i _ ↦ hi_sup_int i).const_mul _) hpt_bound
      have hbdg_sum :
          ∑ i : Fin d, ∫ ω, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p ∂P ≤
            discreteBdgConst p *
              ∑ i : Fin d, ∫ ω, quadraticVariation (wi i) N ω ^ (p / 2) ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (hwi_mg i).integral_partialSups_abs_rpow_le_quadraticVariation (hwi0 i) hp.le N
          (hquad_int i N)
      have hsum_bdg : ENNReal.ofReal (∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p ∂P) ≤
          ENNReal.ofReal (vectorBdgConst E p) * ∫⁻ ω, Q ω ^ (p / 2) ∂P := by
        calc ENNReal.ofReal (∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p ∂P)
            ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2) * discreteBdgConst p *
                ∑ i : Fin d, ∫ ω, quadraticVariation (wi i) N ω ^ (p / 2) ∂P) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hd_nn : 0 ≤ (d : ℝ) ^ (p / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
              calc ∫ ω, partialSups (fun k ω' ↦ ‖w k ω'‖) N ω ^ p ∂P
                  ≤ (d : ℝ) ^ (p / 2) *
                      ∑ i : Fin d, ∫ ω, partialSups (fun k ω' ↦ |wi i k ω'|) N ω ^ p ∂P :=
                    hint_mono
                _ ≤ (d : ℝ) ^ (p / 2) * (discreteBdgConst p *
                      ∑ i : Fin d, ∫ ω, quadraticVariation (wi i) N ω ^ (p / 2) ∂P) :=
                    mul_le_mul_of_nonneg_left hbdg_sum hd_nn
                _ = (d : ℝ) ^ (p / 2) * discreteBdgConst p *
                      ∑ i : Fin d, ∫ ω, quadraticVariation (wi i) N ω ^ (p / 2) ∂P := by ring
          _ = ENNReal.ofReal ((d : ℝ) ^ (p / 2) * discreteBdgConst p) *
                ∑ i : Fin d, ∫⁻ ω, ENNReal.ofReal (quadraticVariation (wi i) N ω ^ (p / 2)) ∂P := by
              rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
                  (discreteBdgConst_pos p).le),
                ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦
                  Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact ofReal_integral_eq_lintegral_ofReal (hquad_int i N)
                (.of_forall fun _ ↦ Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _)
          _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2) * discreteBdgConst p) *
                ∑ _i : Fin d, ∫⁻ ω, Q ω ^ (p / 2) ∂P := by
              refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
              exact lintegral_mono fun ω ↦ hqv_le_Q i N ω
          _ = ENNReal.ofReal (vectorBdgConst E p) * ∫⁻ ω, Q ω ^ (p / 2) ∂P := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, ← ENNReal.ofReal_natCast d,
                ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
                  (discreteBdgConst_pos p).le)]
              congr 2
              rw [vectorBdgConst_def, max_eq_right hd_ge1,
                Real.rpow_add (zero_lt_one.trans_le hd_ge1), Real.rpow_one]
              ring
      rw [← ofReal_integral_eq_lintegral_ofReal hw_sup_int (.of_forall fun ω ↦ by
        refine Real.rpow_nonneg ?_ p
        rw [Pi.partialSups_apply]
        exact (norm_nonneg (w 0 ω)).trans (le_partialSups_of_le (fun k ↦ ‖w k ω‖) (Nat.zero_le N)))]
      exact hsum_bdg

end VectorBDG

section AggregatedError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Aggregated stochastic error `s_k(ω) = max_{t ∈ Γ_k} ‖∑_{i = γ_k}^{t - 1} α_i e^i(ω)‖` over
the `k`-th time-window block (`eq:def-stochastic err`). -/
def aggError {Ω : Type*} (α : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) : ℝ :=
  if h : (Finset.Ioc (windowIndex α T k) (windowIndex α T (k + 1))).Nonempty then
    (Finset.Ioc (windowIndex α T k) (windowIndex α T (k + 1))).sup' h fun t ↦
      ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖
  else 0

lemma aggError_def {Ω : Type*} (α : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    aggError α T e k ω =
      (Finset.Ioc (windowIndex α T k) (windowIndex α T (k + 1))).sup'
        (Finset.nonempty_Ioc.mpr (windowIndex_strictMono α T (Nat.lt_succ_self k))) fun t ↦
        ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖ := by
  simp [aggError, Finset.nonempty_Ioc.mpr (windowIndex_strictMono α T (Nat.lt_succ_self k))]

lemma aggError_nonneg {Ω : Type*} (α : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    0 ≤ aggError α T e k ω := by
  rw [aggError_def]
  have hmem :=
    (Finset.nonempty_Ioc.mpr (windowIndex_strictMono α T (Nat.lt_succ_self k))).choose_spec
  exact (norm_nonneg _).trans
    (Finset.le_sup' (fun t ↦ ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖) hmem)

lemma norm_sum_le_aggError {Ω : Type*} (α : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) {k t : ℕ}
    (ht : t ∈ windowSet α T k) (ω : Ω) :
    ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖ ≤ aggError α T e k ω := by
  rw [aggError_def]
  exact Finset.le_sup' (fun t ↦ ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖)
    (Finset.mem_Ioc.mpr ((mem_windowSet_iff α T k t).mp ht))

lemma aggError_le {Ω : Type*} (α : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) {k : ℕ} {ω : Ω} {B : ℝ}
    (hB : ∀ t ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖ ≤ B) :
    aggError α T e k ω ≤ B := by
  rw [aggError_def]
  exact Finset.sup'_le _ _ fun t ht ↦ hB t ((mem_windowSet_iff α T k t).mpr (Finset.mem_Ioc.mp ht))

/-- Event `𝒮 = {ω | ∑_{k ≥ 1} β_{γ_k}^2 s_k(ω)^2 < ∞}` of finite weighted aggregated stochastic
error (`eq:def-stochastic err`). -/
def errorEvent {Ω : Type*} (α β : ℕ → ℝ) (T : ℝ) (e : ℕ → Ω → E) : Set Ω :=
  {ω : Ω | Summable fun k : ℕ ↦ β (windowIndex α T (k + 1)) ^ 2 * aggError α T e (k + 1) ω ^ 2}

lemma mem_errorEvent_shifted_iff {Ω : Type*} {α β : ℕ → ℝ} {T : ℝ} {e : ℕ → Ω → E} {ω : Ω} :
    ω ∈ errorEvent α β T e ↔
      Summable fun k : ℕ ↦ β (windowIndex α T (k + 1)) ^ 2 * aggError α T e (k + 1) ω ^ 2 := by
  rfl

lemma mem_errorEvent_iff {Ω : Type*} {α β : ℕ → ℝ} {T : ℝ} {e : ℕ → Ω → E} {ω : Ω} :
    ω ∈ errorEvent α β T e ↔
      Summable fun k : ℕ ↦ β (windowIndex α T k) ^ 2 * aggError α T e k ω ^ 2 := by
  rw [mem_errorEvent_shifted_iff, summable_nat_add_iff (f := fun k ↦
    β (windowIndex α T k) ^ 2 * aggError α T e k ω ^ 2) 1]

lemma measurable_aggError {Ω : Type*} {mΩ : MeasurableSpace Ω} {α : ℕ → ℝ} {T : ℝ}
    {e : ℕ → Ω → E} (he_meas : ∀ k, StronglyMeasurable (e k)) (k : ℕ) :
    Measurable (aggError α T e k) := by
  have heq : aggError α T e k =
      (Finset.Ioc (windowIndex α T k) (windowIndex α T (k + 1))).sup'
        (Finset.nonempty_Ioc.mpr (windowIndex_strictMono α T (Nat.lt_succ_self k))) fun t ω ↦
        ‖∑ i ∈ Finset.Ico (windowIndex α T k) t, α i • e i ω‖ := by
    ext ω
    rw [aggError_def, Finset.sup'_apply]
  rw [heq]
  refine StronglyMeasurable.measurable ?_
  refine Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable g)
    (fun _ hf _ hg ↦ hf.sup hg) fun t _ ↦ ?_
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (he_meas i).const_smul (α i)).norm

lemma measurableSet_errorEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α β : ℕ → ℝ} {T : ℝ} {e : ℕ → Ω → E} (he_meas : ∀ k, StronglyMeasurable (e k)) :
    MeasurableSet (errorEvent α β T e) := by
  let g : ℕ → Ω → ℝ := fun k ω ↦ β (windowIndex α T (k + 1)) ^ 2 * aggError α T e (k + 1) ω ^ 2
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    measurable_const.mul ((measurable_aggError he_meas (k + 1)).pow_const 2)
  have heq : errorEvent α β T e =
      ⋃ N : ℕ, ⋂ n : ℕ, (fun ω ↦ ∑ k ∈ Finset.range n, g k ω) ⁻¹' Set.Iic (N : ℝ) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
      mem_errorEvent_shifted_iff]
    constructor
    · intro hsum
      obtain ⟨N, hN⟩ := exists_nat_ge (∑' k : ℕ, g k ω)
      exact ⟨N, fun n ↦ (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hg_nn k ω).trans hN⟩
    · rintro ⟨N, hN⟩
      exact summable_of_sum_range_le (fun k ↦ hg_nn k ω) hN
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    (Finset.measurable_sum _ fun k _ ↦ hg_meas k) measurableSet_Iic

end AggregatedError

section ErrorEstimateProof

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma abel_sum_Ico_inv {β : ℕ → ℝ} {v : ℕ → E} {m : ℕ} :
    ∀ n : ℕ,
      ∑ i ∈ Finset.Ico m (m + n + 1), (β i)⁻¹ • (v (i + 1) - v i) =
        (β (m + n))⁻¹ • (v (m + n + 1) - v m) +
          ∑ ℓ ∈ Finset.Ico m (m + n), ((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹) • (v (ℓ + 1) - v m) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) + 1 = m + k + 1 + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : m ≤ m + k + 1), ih,
      show m + (k + 1) = m + k + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : m ≤ m + k)]
    simp only [sub_smul, smul_sub]
    abel

private lemma sum_Ico_inv_sub_succ (f : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    ∑ ℓ ∈ Finset.Ico m k, (f ℓ - f (ℓ + 1)) = f m - f k := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    rw [Finset.sum_Ico_succ_top hmj, ih]
    ring

/-- **Aggregated error estimate (`lem:err_estimate`)**: under `IsSGDMNoise` and
`IsAdmissibleStepSize`, the summable error event `errorEvent α β T e` has probability `1`. -/
theorem prob_errorEvent_eq_one {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℕ → ℝ} {T σ : ℝ} {e : ℕ → Ω → E}
    (he : IsSGDMNoise e ℱ P σ) (hαβ : IsAdmissibleStepSize α β) :
    P (errorEvent α β T e) = 1 := by
  have h1m : ∀ k : ℕ, 1 ≤ windowIndex α T (k + 1) := fun k ↦
    (Nat.le_add_left 1 k).trans (le_windowIndex α T (k + 1))
  let g : ℕ → Ω → ℝ := fun k ω ↦ β (windowIndex α T (k + 1)) ^ 2 * aggError α T e (k + 1) ω ^ 2
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    measurable_const.mul ((measurable_aggError he_meas (k + 1)).pow_const 2)
  have hterm_bound : ∀ k : ℕ,
      Integrable (g k) P ∧
        ∫ ω, g k ω ∂P ≤
          4 * σ ^ 2 *
            ∑ i ∈ Finset.Ico (windowIndex α T (k + 1)) (windowIndex α T (k + 2)),
              α i ^ 2 * β i ^ 2 := by
    intro k
    let m := windowIndex α T (k + 1)
    let n := windowIndex α T (k + 2)
    have hm1 : 1 ≤ m := h1m k
    have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self (k + 1))
    let 𝒰 : Filtration ℕ mΩ := {
      seq := fun ℓ ↦ ℱ (m + ℓ)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij m)
      le' := fun ℓ ↦ ℱ.le (m + ℓ)
    }
    let d : ℕ → Ω → E := fun ℓ ω ↦ if m + ℓ < n then (α (m + ℓ) * β (m + ℓ)) • e (m + ℓ) ω else 0
    have hd_md : IsMartingaleDifference d 𝒰 P := by
      refine isMartingaleDifference_iff.mpr ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
      · by_cases hℓ : m + ℓ < n
        · simp only [d, hℓ, ↓reduceIte]
          exact ((he.stronglyMeasurable_succ (m + ℓ)).const_smul _).mono
            (ℱ.mono (by omega : m + ℓ + 1 ≤ m + (ℓ + 1)))
        · simp only [d, hℓ, ↓reduceIte]; exact stronglyMeasurable_zero
      · by_cases hℓ : m + ℓ < n
        · simp only [d, hℓ, ↓reduceIte]
          exact ((he.memLp_two (m + ℓ)).integrable one_le_two).smul _
        · simp only [d, hℓ, ↓reduceIte]; exact integrable_zero _ _ _
      · by_cases hℓ : m + ℓ < n
        · simp only [d, hℓ, ↓reduceIte]
          change P[(α (m + ℓ) * β (m + ℓ)) • e (m + ℓ) | ℱ (m + ℓ)] =ᵐ[P] 0
          filter_upwards [condExp_smul (α (m + ℓ) * β (m + ℓ)) (e (m + ℓ)) (ℱ (m + ℓ)),
            he.condExp_eq_zero (m + ℓ)] with ω hsm h0
          simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢
          rw [hsm, h0, smul_zero]
        · simp only [d, hℓ, ↓reduceIte]
          change P[(0 : Ω → E) | ℱ (m + ℓ)] =ᵐ[P] 0
          rw [condExp_zero]
    have hd_L2 : ∀ ℓ, MemLp (d ℓ) 2 P := fun ℓ ↦ by
      by_cases hℓ : m + ℓ < n
      · simp only [d, hℓ, ↓reduceIte]
        exact (he.memLp_two (m + ℓ)).const_smul _
      · simp only [d, hℓ, ↓reduceIte]; exact MemLp.zero
    let y : ℕ → Ω → E := martingaleSum d
    have hy_mg : Martingale y 𝒰 P := hd_md.martingale_martingaleSum
    let N : ℕ := n - m
    have hyN_L2 : MemLp (y N) 2 P := by
      have hyN_eq : y N = fun ω ↦ ∑ ℓ ∈ Finset.range N, d ℓ ω :=
        funext fun ω ↦ martingaleSum_def d N ω
      exact hyN_eq ▸ memLp_finsetSum _ fun ℓ _ ↦ hd_L2 ℓ
    let sBar : Ω → ℝ := partialSups (fun ℓ ω ↦ ‖y ℓ ω‖) N
    have hsBar_meas : StronglyMeasurable sBar := by
      dsimp only [sBar]
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (p := fun f ↦ StronglyMeasurable f)
        (fun _ hf _ hg ↦ hf.sup hg) fun ℓ _ ↦ ((hy_mg.stronglyAdapted ℓ).mono (𝒰.le ℓ)).norm
    have hsBar_L2 : MemLp sBar 2 P := by
      dsimp only [sBar]
      rw [partialSups_apply]
      refine Finset.sup'_induction _ _ (p := fun f ↦ MemLp f 2 P)
        (fun _ hf _ hg ↦ hf.sup hg) fun ℓ _ ↦ ?_
      have hyℓ_eq : (fun ω ↦ ‖y ℓ ω‖) = fun ω ↦ ‖∑ j ∈ Finset.range ℓ, d j ω‖ :=
        funext fun ω ↦ congrArg norm (martingaleSum_def d ℓ ω)
      exact hyℓ_eq ▸ (memLp_finsetSum _ fun j _ ↦ hd_L2 j).norm
    have hdoob : ∫ ω, sBar ω ^ 2 ∂P ≤ 4 * ∫ ω, ‖y N ω‖ ^ 2 ∂P :=
      hy_mg.integral_sq_partialSups_norm_le N hyN_L2
    have hpyth : ∫ ω, ‖y N ω‖ ^ 2 ∂P = ∑ ℓ ∈ Finset.range N, ∫ ω, ‖d ℓ ω‖ ^ 2 ∂P :=
      hd_md.integral_norm_martingaleSum_sq_eq hd_L2 N
    have hy_eq : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ N) (ω : Ω),
        y ℓ ω = ∑ i ∈ Finset.Ico m (m + ℓ), (α i * β i) • e i ω := by
      intro ℓ hℓ ω
      dsimp only [y]
      rw [martingaleSum_def]
      have hsub : ∀ j ∈ Finset.range ℓ, d j ω = (α (m + j) * β (m + j)) • e (m + j) ω :=
        fun j hj ↦ by
          have hjℓ : m + j < n := by have := Finset.mem_range.mp hj; omega
          simp [d, hjℓ]
      rw [Finset.sum_congr rfl hsub, Finset.sum_Ico_eq_sum_range,
        show m + ℓ - m = ℓ by omega]
    have hpt_le : ∀ ω : Ω, g k ω ≤ sBar ω ^ 2 := by
      intro ω
      have hagg : aggError α T e (k + 1) ω ≤ (β m)⁻¹ * sBar ω := by
        refine aggError_le α T e fun t ht ↦ ?_
        rw [mem_windowSet_iff] at ht
        have hmt : m < t := ht.1
        have htn : t ≤ n := ht.2
        let S : ℕ → E := fun j ↦ ∑ i ∈ Finset.Ico m j, (α i * β i) • e i ω
        have hS_m : S m = 0 := by simp [S]
        have hS_bound : ∀ j, m ≤ j → j ≤ n → ‖S j‖ ≤ sBar ω := fun j hmj hjn ↦ by
          have hjm : j - m ≤ N := by omega
          have heq : S j = y (j - m) ω := by
            rw [hy_eq (j - m) hjm ω, Nat.add_sub_cancel' hmj]
          rw [heq]
          dsimp only [sBar]
          rw [Pi.partialSups_apply, partialSups_apply]
          exact Finset.le_sup' (fun ℓ ↦ ‖y ℓ ω‖) (Finset.mem_Iic.mpr hjm)
        have hinc : ∑ i ∈ Finset.Ico m t, α i • e i ω =
            ∑ i ∈ Finset.Ico m t, (β i)⁻¹ • (S (i + 1) - S i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : m ≤ i := (Finset.mem_Ico.mp hi).1
          have hi1 : 1 ≤ i := hm1.trans him
          have hβi : β i ≠ 0 := (hαβ.weight_pos hi1).ne'
          have hS_diff : S (i + 1) - S i = (α i * β i) • e i ω := by
            dsimp only [S]
            rw [Finset.sum_Ico_succ_top him, add_sub_cancel_left]
          rw [hS_diff, smul_smul, ← mul_assoc, mul_comm ((β i)⁻¹) (α i), mul_assoc,
            inv_mul_cancel₀ hβi, mul_one]
        have habel := abel_sum_Ico_inv (β := β) (v := S) (m := m) (t - m - 1)
        have htm1 : m + (t - m - 1) + 1 = t := by omega
        have htm : m + (t - m - 1) = t - 1 := by omega
        rw [htm1, htm] at habel
        rw [hinc, habel, hS_m, sub_zero]
        have ht1_m : m ≤ t - 1 := by omega
        have ht1_1 : 1 ≤ t - 1 := hm1.trans ht1_m
        have hβt1_nn : 0 ≤ (β (t - 1))⁻¹ := inv_nonneg.mpr (hαβ.weight_pos ht1_1).le
        have hdiff_nn : ∀ ℓ ∈ Finset.Ico m (t - 1), 0 ≤ (β ℓ)⁻¹ - (β (ℓ + 1))⁻¹ := by
          intro ℓ hℓ
          have hℓm : m ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
          have hℓ1 : 1 ≤ ℓ := hm1.trans hℓm
          have hle := hαβ.weight_monotoneOn hℓ1 (Nat.le_add_left 1 _) (Nat.le_succ ℓ)
          exact sub_nonneg.mpr (inv_anti₀ (hαβ.weight_pos hℓ1) hle)
        calc ‖(β (t - 1))⁻¹ • S t +
                ∑ ℓ ∈ Finset.Ico m (t - 1), ((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹) • (S (ℓ + 1) - 0)‖
            ≤ ‖(β (t - 1))⁻¹ • S t‖ +
                ∑ ℓ ∈ Finset.Ico m (t - 1), ‖((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹) • (S (ℓ + 1) - 0)‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ = (β (t - 1))⁻¹ * ‖S t‖ +
                ∑ ℓ ∈ Finset.Ico m (t - 1), ((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹) * ‖S (ℓ + 1)‖ := by
              simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβt1_nn]
              congr 1
              refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
              rw [abs_of_nonneg (hdiff_nn ℓ hℓ)]
          _ ≤ (β (t - 1))⁻¹ * sBar ω +
                ∑ ℓ ∈ Finset.Ico m (t - 1), ((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹) * sBar ω := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hS_bound t hmt.le htn) hβt1_nn)
                (Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left ?_ (hdiff_nn ℓ hℓ))
              have hℓ_mem := Finset.mem_Ico.mp hℓ
              have hℓm : m ≤ ℓ + 1 := by omega
              have hℓn : ℓ + 1 ≤ n := by omega
              exact hS_bound (ℓ + 1) hℓm hℓn
          _ = ((β (t - 1))⁻¹ + ∑ ℓ ∈ Finset.Ico m (t - 1), ((β ℓ)⁻¹ - (β (ℓ + 1))⁻¹)) * sBar ω := by
              rw [← Finset.sum_mul, ← add_mul]
          _ = (β m)⁻¹ * sBar ω := by
              rw [sum_Ico_inv_sub_succ (fun ℓ ↦ (β ℓ)⁻¹) ht1_m]
              ring_nf
      have hβm_pos : 0 < β m := hαβ.weight_pos hm1
      have hmul : β m * aggError α T e (k + 1) ω ≤ sBar ω := by
        calc β m * aggError α T e (k + 1) ω
            ≤ β m * ((β m)⁻¹ * sBar ω) := mul_le_mul_of_nonneg_left hagg hβm_pos.le
          _ = sBar ω := by rw [← mul_assoc, mul_inv_cancel₀ hβm_pos.ne', one_mul]
      have hmul_nn : 0 ≤ β m * aggError α T e (k + 1) ω :=
        mul_nonneg hβm_pos.le (aggError_nonneg α T e (k + 1) ω)
      calc g k ω = (β m * aggError α T e (k + 1) ω) ^ 2 := by dsimp [g, m]; ring
        _ ≤ sBar ω ^ 2 := pow_le_pow_left₀ hmul_nn hmul 2
    have hg_int : Integrable (g k) P := by
      refine hsBar_L2.integrable_sq.mono' (hg_meas k).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hg_nn : 0 ≤ g k ω := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hg_nn]
      exact hpt_le ω
    have hsum_noise :
        ∑ ℓ ∈ Finset.range N, ∫ ω, ‖d ℓ ω‖ ^ 2 ∂P ≤
          σ ^ 2 * ∑ i ∈ Finset.Ico m n, α i ^ 2 * β i ^ 2 := by
      have hstep : ∑ ℓ ∈ Finset.range N, ∫ ω, ‖d ℓ ω‖ ^ 2 ∂P ≤
          ∑ ℓ ∈ Finset.range N, α (m + ℓ) ^ 2 * β (m + ℓ) ^ 2 * σ ^ 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓN : m + ℓ < n := by have := Finset.mem_range.mp hℓ; omega
        have hd_sq : ∀ ω, ‖d ℓ ω‖ ^ 2 = (α (m + ℓ) * β (m + ℓ)) ^ 2 * ‖e (m + ℓ) ω‖ ^ 2 :=
          fun ω ↦ by simp [d, hℓN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [hd_sq, integral_const_mul]
        calc (α (m + ℓ) * β (m + ℓ)) ^ 2 * ∫ ω, ‖e (m + ℓ) ω‖ ^ 2 ∂P
            ≤ (α (m + ℓ) * β (m + ℓ)) ^ 2 * σ ^ 2 :=
              mul_le_mul_of_nonneg_left (he.integral_norm_sq_le (m + ℓ)) (sq_nonneg _)
          _ = α (m + ℓ) ^ 2 * β (m + ℓ) ^ 2 * σ ^ 2 := by ring
      refine hstep.trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, show n - m = N by rfl]
      ring
    refine ⟨hg_int, ?_⟩
    calc ∫ ω, g k ω ∂P
        ≤ ∫ ω, sBar ω ^ 2 ∂P := integral_mono hg_int hsBar_L2.integrable_sq hpt_le
      _ ≤ 4 * ∫ ω, ‖y N ω‖ ^ 2 ∂P := hdoob
      _ = 4 * ∑ ℓ ∈ Finset.range N, ∫ ω, ‖d ℓ ω‖ ^ 2 ∂P := by rw [hpyth]
      _ ≤ 4 * (σ ^ 2 * ∑ i ∈ Finset.Ico m n, α i ^ 2 * β i ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_noise (by norm_num)
      _ = 4 * σ ^ 2 * ∑ i ∈ Finset.Ico m n, α i ^ 2 * β i ^ 2 := by ring
  have hg_lint : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (g k ω)) ∂P ≤
      ENNReal.ofReal (4 * σ ^ 2 * ∑' i : ℕ, α i ^ 2 * β i ^ 2) := by
    rw [lintegral_tsum (f := fun k ω ↦ ENNReal.ofReal (g k ω))
      fun k ↦ (ENNReal.measurable_ofReal.comp (hg_meas k)).aemeasurable]
    have htsum_eq : ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂P =
        ∑' k : ℕ, ENNReal.ofReal (∫ ω, g k ω ∂P) := by
      congr 1; ext k
      exact (ofReal_integral_eq_lintegral_ofReal (hterm_bound k).1
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    rw [htsum_eq]
    refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
    have hsum_K : ∑ k ∈ Finset.range K, ∫ ω, g k ω ∂P ≤
        4 * σ ^ 2 * ∑' i : ℕ, α i ^ 2 * β i ^ 2 := by
      calc ∑ k ∈ Finset.range K, ∫ ω, g k ω ∂P
          ≤ ∑ k ∈ Finset.range K, 4 * σ ^ 2 *
              ∑ i ∈ Finset.Ico (windowIndex α T (k + 1)) (windowIndex α T (k + 2)),
                α i ^ 2 * β i ^ 2 := Finset.sum_le_sum fun k _ ↦ (hterm_bound k).2
        _ = 4 * σ ^ 2 * ∑ k ∈ Finset.range K,
              ∑ i ∈ Finset.Ico (windowIndex α T (k + 1)) (windowIndex α T (k + 2)),
                α i ^ 2 * β i ^ 2 := by rw [← Finset.mul_sum]
        _ = 4 * σ ^ 2 * ∑ k ∈ Finset.Ico 1 (K + 1),
              ∑ i ∈ Finset.Ico (windowIndex α T k) (windowIndex α T (k + 1)),
                α i ^ 2 * β i ^ 2 := by
              congr 1
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
              simp_rw [add_comm 1]
        _ = 4 * σ ^ 2 * ∑ i ∈ Finset.Ico 1 (windowIndex α T (K + 1)), α i ^ 2 * β i ^ 2 := by
              rw [sum_Ico_windowIndex_eq]
        _ ≤ 4 * σ ^ 2 * ∑' i : ℕ, α i ^ 2 * β i ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hαβ.summable_mul_sq.sum_le_tsum _ fun i _ ↦
                mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsum_K
  have hlt : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (g k ω)) ∂P < ⊤ :=
    lt_of_le_of_lt hg_lint ENNReal.ofReal_lt_top
  have htsum_meas : Measurable (fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (g k ω)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun k _ ↦ ENNReal.measurable_ofReal.comp (hg_meas k)
  have hae : ∀ᵐ ω ∂P, ω ∈ errorEvent α β T e := by
    have hae_lt : ∀ᵐ ω ∂P, (∑' k : ℕ, ENNReal.ofReal (g k ω)) ≠ ⊤ :=
      (ae_lt_top htsum_meas hlt.ne).mono fun _ h ↦ h.ne
    filter_upwards [hae_lt] with ω hω
    rw [mem_errorEvent_shifted_iff]
    let r : ℕ → ℝ≥0 := fun k ↦ ⟨g k ω, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
    have hcoe : ∀ k, ENNReal.ofReal (g k ω) = (r k : ℝ≥0∞) := fun k ↦
      ENNReal.ofReal_eq_coe_nnreal _
    simp_rw [hcoe] at hω
    exact not_not.mp ((not_iff_not.mpr ENNReal.tsum_coe_eq_top_iff_not_summable_coe).mp hω)
  exact (mem_ae_iff_prob_eq_one (measurableSet_errorEvent he_meas)).mp hae

/-- Real-valued probability version `Measure.real P (errorEvent α β T e) = 1`
(`lem:err_estimate`). -/
theorem prob_real_errorEvent_eq_one {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℕ → ℝ} {T σ : ℝ} {e : ℕ → Ω → E}
    (he : IsSGDMNoise e ℱ P σ) (hαβ : IsAdmissibleStepSize α β) :
    P.real (errorEvent α β T e) = 1 := by
  rw [Measure.real_def, prob_errorEvent_eq_one he hαβ, ENNReal.toReal_one]

/-- Almost-everywhere membership in `errorEvent α β T e` under `IsSGDMNoise` and
`IsAdmissibleStepSize`. -/
theorem ae_mem_errorEvent {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℕ → ℝ} {T σ : ℝ} {e : ℕ → Ω → E}
    (he : IsSGDMNoise e ℱ P σ) (hαβ : IsAdmissibleStepSize α β) :
    ∀ᵐ ω ∂P, ω ∈ errorEvent α β T e := by
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  exact (mem_ae_iff_prob_eq_one (measurableSet_errorEvent he_meas)).mpr
    (prob_errorEvent_eq_one he hαβ)

end ErrorEstimateProof

end Papers.arxiv_2405_16954
