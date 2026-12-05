module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.MeasureCompactness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Weak-* $L^\infty([0, T])$ Compactness for Discrete Price Sequences

This module proves sequential weak-* compactness in $L^\infty([0, T])$ via Lipschitz primitive
compactness (Arzelà–Ascoli, absolute continuity, and integration by parts) and applies it to
piecewise-constant discrete price sequences `stepGridPrice` and their temporal Riemann sums for
Section 7.2 (`Proposition 7.7` `\label{prop:convergence}`, lines 1586–1666) of `arXiv:2403.02785v1`,
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02785.exists_subseq_weakStar_Linfty_Icc`: sequential weak-* compactness of
  uniformly bounded measurable functions on `[0, T]` against all `ContinuousOn` tests.
* `Papers.arxiv_2403_02785.exists_subseq_tendsto_stepGridPrice`: subsequence extraction for
  `stepGridPrice` giving convergence of both `[0, T]` integrals and discrete temporal Riemann sums
  to `∫ t in 0..T, g t * ϖ t`.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Section 1: Sequential Weak-* Compactness in $L^\infty([0, T])$ -/

private lemma intervalIntegrable_of_measurable_bounded {T M a b : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := M) (a := a) (b := b)).mono_fun'
    hf_meas.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht ↦ by
    dsimp only; rw [Real.norm_eq_abs]
    have hmem : t ∈ Set.Icc 0 T := (Set.uIcc_subset_Icc ha hb) (Set.uIoc_subset_uIcc ht)
    exact hf_bd t hmem)

private lemma abs_integral_sub_le_of_bounded {T M : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf_meas : Measurable f)
    (hf_bd : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    |(∫ s in (0 : ℝ)..t₁, f s) - ∫ s in (0 : ℝ)..t₂, f s| ≤ M * |t₁ - t₂| := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 := intervalIntegrable_of_measurable_bounded hf_meas hf_bd h0 ht₂
  have h2 := intervalIntegrable_of_measurable_bounded hf_meas hf_bd ht₂ ht₁
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  have hbd : ∀ s ∈ Set.uIoc t₂ t₁, ‖f s‖ ≤ M := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact hf_bd s ((Set.uIcc_subset_Icc ht₂ ht₁) (Set.uIoc_subset_uIcc hs))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rwa [Real.norm_eq_abs] at hnorm

private lemma continuous_clampT (T : ℝ) : Continuous (fun t : ℝ ↦ max 0 (min T t)) :=
  continuous_const.max (continuous_const.min continuous_id')

private lemma clampT_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    max 0 (min T t) ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private lemma clampT_eq_self {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    max 0 (min T t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clampT_sub_le (T t₁ t₂ : ℝ) :
    |max 0 (min T t₁) - max 0 (min T t₂)| ≤ |t₁ - t₂| := by
  have hmin : |min T t₁ - min T t₂| ≤ |t₁ - t₂| := by
    rw [abs_le]
    rcases le_total T t₁ with h1 | h1 <;> rcases le_total T t₂ with h2 | h2
    · simp only [min_eq_left h1, min_eq_left h2, sub_self]
      constructor <;> linarith [abs_nonneg (t₁ - t₂)]
    · simp only [min_eq_left h1, min_eq_right h2]
      constructor <;> linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]
    · simp only [min_eq_right h1, min_eq_left h2]
      constructor <;> linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]
    · simp only [min_eq_right h1, min_eq_right h2]
      exact abs_le.mp (le_refl |t₁ - t₂|)
  rw [max_comm 0 (min T t₁), max_comm 0 (min T t₂)]
  exact (abs_max_sub_max_le_abs _ _ _).trans hmin

/-- Sequential weak-* compactness in $L^\infty([0, T])$: every uniformly bounded sequence of
measurable functions on `[0, T]` has a subsequence converging against all `ContinuousOn` test
functions to integration against a bounded measurable limit `ϖ`. -/
theorem exists_subseq_weakStar_Linfty_Icc {T M : ℝ} {fSeq : ℕ → ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hf_meas : ∀ n, Measurable (fSeq n))
    (hf_bd : ∀ n, ∀ t ∈ Set.Icc 0 T, |fSeq n t| ≤ M) :
    ∃ (φ : ℕ → ℕ) (ϖ : ℝ → ℝ), StrictMono φ ∧ Measurable ϖ ∧
      (∀ t : ℝ, |ϖ t| ≤ M) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) →
        Filter.Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, g t * fSeq (φ n) t) Filter.atTop
          (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t)) := by
  let PSeq : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in (0 : ℝ)..t, fSeq n s
  have hP_lip : ∀ n, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |PSeq n t₁ - PSeq n t₂| ≤ M * |t₁ - t₂| := fun n t₁ ht₁ t₂ ht₂ ↦
    abs_integral_sub_le_of_bounded hT (hf_meas n) (hf_bd n) ht₁ ht₂
  let K : Set ℝ := Set.Icc 0 T
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → ↥K →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t : ↥K ↦ PSeq n t.1, by
      rw [Metric.continuous_iff]; intro t₀ ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := hP_lip n t.1 t.2 t₀.1 t₀.2
      simp_rw [← Real.dist_eq, ← Subtype.dist_eq] at h1
      have h2 : M * dist t t₀ < (M + 1) * (ε / (M + 1)) := by
        nlinarith [dist_nonneg (x := t) (y := t₀)]
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      exact h1.trans_lt h2⟩
  have hF_bd : ∀ (f : ↥K →ᵇ ℝ) (t : ↥K), f ∈ Set.range F →
      f t ∈ Set.Icc (-(M * T)) (M * T) := by
    rintro _ t ⟨n, rfl⟩
    change PSeq n t.1 ∈ Set.Icc (-(M * T)) (M * T)
    have h0 : (0 : ℝ) ∈ K := ⟨le_rfl, hT.le⟩
    have h1 := hP_lip n t.1 t.2 0 h0
    have hp0 : PSeq n 0 = 0 := intervalIntegral.integral_same
    rw [hp0, sub_zero, sub_zero, abs_of_nonneg t.2.1] at h1
    exact abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left t.2.2 hM))
  have hF_equi : Equicontinuous ((↑) : Set.range F → ↥K → ℝ) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr ?_)
    intro ε hε; refine ⟨ε / (M + 1), div_pos hε (by positivity), ?_⟩
    rintro t₁ t₂ ht ⟨_, n, rfl⟩
    change dist (PSeq n t₁.1) (PSeq n t₂.1) < ε
    rw [Real.dist_eq]
    have h1 := hP_lip n t₁.1 t₁.2 t₂.1 t₂.2
    simp_rw [← Real.dist_eq, ← Subtype.dist_eq] at h1
    have h2 : M * dist t₁ t₂ < (M + 1) * (ε / (M + 1)) := by
      nlinarith [dist_nonneg (x := t₁) (y := t₂)]
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    exact h1.trans_lt h2
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Set.Icc (-(M * T)) (M * T))
    isCompact_Icc (Set.range F) hF_bd hF_equi
  obtain ⟨P_comp, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  let clampT : ℝ → ℝ := fun t ↦ max 0 (min T t)
  let P : ℝ → ℝ := fun t ↦ P_comp ⟨clampT t, clampT_mem_Icc hT.le t⟩
  have hP_lim : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ t ∈ Set.Icc 0 T,
      |PSeq (φ n) t - P t| < ε := fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn t ht ↦ ?_⟩
    have hdist := (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN₁ n hn)
    dsimp only [Function.comp_apply, F] at hdist
    rw [Real.dist_eq, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at hdist
    have hcl : P t = P_comp ⟨t, ht⟩ :=
      congrArg P_comp (Subtype.ext (by dsimp only [clampT]; exact clampT_eq_self ht))
    rwa [hcl]
  have hP_lip_K : ∀ t₁ ∈ K, ∀ t₂ ∈ K, |P t₁ - P t₂| ≤ M * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    by_contra hgt; push Not at hgt
    set δ := |P t₁ - P t₂| - M * |t₁ - t₂|
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hP_lim (δ / 3) (by positivity))
    have e1 := hN₁ N₁ le_rfl t₁ ht₁
    have e2 := hN₁ N₁ le_rfl t₂ ht₂
    have htri := abs_sub_le (P t₁) (PSeq (φ N₁) t₁) (P t₂)
    have htri2 := abs_sub_le (PSeq (φ N₁) t₁) (PSeq (φ N₁) t₂) (P t₂)
    have hl := hP_lip (φ N₁) t₁ ht₁ t₂ ht₂
    rw [abs_sub_comm (P t₁) (PSeq (φ N₁) t₁)] at htri
    linarith
  have hP_lip_all : ∀ t₁ t₂ : ℝ, |P t₁ - P t₂| ≤ M * |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hcl : ∀ t : ℝ, P t = P (clampT t) := fun t ↦
      congrArg P_comp (Subtype.ext (by
        dsimp only [clampT]; exact (clampT_eq_self (clampT_mem_Icc hT.le t)).symm))
    rw [hcl t₁, hcl t₂]
    exact (hP_lip_K _ (clampT_mem_Icc hT.le t₁) _ (clampT_mem_Icc hT.le t₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampT_sub_le T t₁ t₂) hM)
  let ϖ : ℝ → ℝ := deriv P
  have hϖ_meas : Measurable ϖ := measurable_deriv P
  have hϖ_bd : ∀ t : ℝ, |ϖ t| ≤ M := fun t ↦ by
    by_cases hd : DifferentiableAt ℝ P t
    · have hten := hd.hasDerivAt.tendsto_slope_zero_right
      have hbd : ∀ᶠ r in 𝓝[>] (0 : ℝ), |r⁻¹ • (P (t + r) - P t)| ≤ M := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
        have h1 := hP_lip_all (t + r) t
        rw [add_sub_cancel_left, abs_of_pos hr] at h1
        rw [← div_eq_inv_mul]; exact (div_le_iff₀ hr).mpr (by linarith)
      exact le_of_tendsto hten.abs hbd
    · rw [show ϖ t = deriv P t from rfl, deriv_zero_of_not_differentiableAt hd, abs_zero]
      exact hM
  have hP_ac : AbsolutelyContinuousOnInterval P 0 T :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ t₂ ↦ by
      simpa only [Real.dist_eq, Real.coe_toNNReal _ hM] using hP_lip_all t₁ t₂).lipschitzOnWith
        (s := Set.uIcc 0 T) |>.absolutelyContinuousOnInterval
  have hlim_c1 : ∀ q : ℝ → ℝ, ContDiff ℝ 1 q →
      Filter.Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, q t * fSeq (φ n) t) Filter.atTop
        (nhds (∫ t in (0 : ℝ)..T, q t * ϖ t)) := fun q hq ↦ by
    have hq_ac : AbsolutelyContinuousOnInterval q 0 T :=
      (hq.contDiffOn).absolutelyContinuousOnInterval
    have h_ibp_P : (∫ t in (0 : ℝ)..T, q t * ϖ t) =
        q T * P T - q 0 * P 0 - ∫ t in (0 : ℝ)..T, deriv q t * P t :=
      hq_ac.integral_mul_deriv_eq_deriv_mul hP_ac
    have h_ibp_n : ∀ n, (∫ t in (0 : ℝ)..T, q t * fSeq n t) =
        q T * PSeq n T - q 0 * PSeq n 0 - ∫ t in (0 : ℝ)..T, deriv q t * PSeq n t := fun n ↦ by
      have hf_int := intervalIntegrable_of_measurable_bounded (hf_meas n) (hf_bd n)
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hPSeq_ac : AbsolutelyContinuousOnInterval (PSeq n) 0 T :=
        hf_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
          q t * fSeq n t = q t * deriv (PSeq n) t := by
        filter_upwards [hf_int.ae_hasDerivAt_integral] with t ht hmem
        rw [(ht (Set.uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc).deriv]
      rw [intervalIntegral.integral_congr_ae hae]
      exact hq_ac.integral_mul_deriv_eq_deriv_mul hPSeq_ac
    have hq'_cont : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq).2
    obtain ⟨M₀', hM₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc 0 T) hq'_cont.continuousOn
    let M_q' : ℝ := max M₀' 0; have hMq'0 : 0 ≤ M_q' := le_max_right _ _
    have hP_cont : Continuous P :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ t₂ ↦ by
        simpa only [Real.dist_eq, Real.coe_toNNReal _ hM] using hP_lip_all t₁ t₂).continuous
    have hPSeq_cont : ∀ n, ContinuousOn (PSeq n) (Set.Icc 0 T) := fun n ↦ by
      rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity), fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h2 : M * |t - t₀| < (M + 1) * (ε / (M + 1)) := by nlinarith [abs_nonneg (t - t₀)]
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      exact (hP_lip n t ht t₀ ht₀).trans_lt h2
    rw [Metric.tendsto_atTop]; intro ε hε
    let η : ℝ := ε / (2 * (|q T| + T * M_q' + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hP_lim η hη)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hn_bd := hN₁ n hn
    have hT_err : |q T * PSeq (φ n) T - q T * P T| ≤ |q T| * η := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hn_bd T ⟨hT.le, le_rfl⟩).le (abs_nonneg _)
    have h0_eq : q 0 * PSeq (φ n) 0 - q 0 * P 0 = 0 := by
      have hp0 : PSeq (φ n) 0 = 0 := intervalIntegral.integral_same
      have hp0' : P 0 = 0 := by
        by_contra hne
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
          (hP_lim (|P 0| / 2) (half_pos (abs_pos.mpr hne)))
        have hlt := hN₂ N₂ le_rfl 0 ⟨le_rfl, hT.le⟩
        have hz : PSeq (φ N₂) 0 = 0 := intervalIntegral.integral_same
        rw [hz, zero_sub, abs_neg] at hlt
        linarith [abs_pos.mpr hne]
      rw [hp0, hp0', mul_zero, sub_self]
    have hint_err : |(∫ t in (0 : ℝ)..T, deriv q t * PSeq (φ n) t) -
        ∫ t in (0 : ℝ)..T, deriv q t * P t| ≤ T * M_q' * η := by
      have hi1 : IntervalIntegrable (fun t ↦ deriv q t * PSeq (φ n) t) volume 0 T :=
        (hq'_cont.continuousOn.mul (hPSeq_cont (φ n))).intervalIntegrable_of_Icc hT.le
      have hi2 : IntervalIntegrable (fun t ↦ deriv q t * P t) volume 0 T :=
        (hq'_cont.mul hP_cont).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbd : ∀ t ∈ Set.uIoc 0 T,
          ‖deriv q t * PSeq (φ n) t - deriv q t * P t‖ ≤ M_q' * η := fun t ht ↦ by
        rw [Set.uIoc_of_le hT.le] at ht
        have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        have hq' : |deriv q t| ≤ M_q' :=
          (by simpa [Real.norm_eq_abs] using hM₀' t ht_Icc : |deriv q t| ≤ M₀').trans
            (le_max_left _ _)
        exact mul_le_mul hq' (hn_bd t ht_Icc).le (abs_nonneg _) hMq'0
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
      linarith
    rw [Real.dist_eq, h_ibp_n (φ n), h_ibp_P]
    have hcomb : (q T * PSeq (φ n) T - q 0 * PSeq (φ n) 0 -
          ∫ t in (0 : ℝ)..T, deriv q t * PSeq (φ n) t) -
        (q T * P T - q 0 * P 0 - ∫ t in (0 : ℝ)..T, deriv q t * P t) =
        (q T * PSeq (φ n) T - q T * P T) - (q 0 * PSeq (φ n) 0 - q 0 * P 0) -
          ((∫ t in (0 : ℝ)..T, deriv q t * PSeq (φ n) t) -
            ∫ t in (0 : ℝ)..T, deriv q t * P t) := by ring
    rw [hcomb, h0_eq, sub_zero]
    have htri := abs_sub (q T * PSeq (φ n) T - q T * P T)
      ((∫ t in (0 : ℝ)..T, deriv q t * PSeq (φ n) t) - ∫ t in (0 : ℝ)..T, deriv q t * P t)
    have hlt : (|q T| + T * M_q') * η < ε := by
      dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm ε]
      nlinarith [abs_nonneg (q T), mul_nonneg hT.le hMq'0, hε]
    linarith
  refine ⟨φ, ϖ, hφ_mono, hϖ_meas, hϖ_bd, fun g hg ↦ ?_⟩
  let gExt : ℝ → ℝ := fun t ↦ g (clampT t)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_clampT T) (clampT_mem_Icc hT.le)
  have hg_eq : ∀ t ∈ Set.Icc 0 T, g t = gExt t := fun t ht ↦ by
    dsimp only [gExt, clampT]; rw [clampT_eq_self ht]
  have hint_eq : ∀ (h : ℝ → ℝ),
      (∫ t in (0 : ℝ)..T, g t * h t) = ∫ t in (0 : ℝ)..T, gExt t * h t := fun h ↦
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; rw [hg_eq t ht]
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (3 * (T * M + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨w_δ, hw_δ_c2, hw_δ_err⟩ :=
    exists_contDiff_two_approx_on_box (wLim := fun _ t ↦ gExt t)
      (hgExt_cont.comp continuous_snd) (B_x := 0) (T := T) hδ
  let q : ℝ → ℝ := fun t ↦ w_δ 0 t
  have hq_c1 : ContDiff ℝ 1 q :=
    (hw_δ_c2.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)
  have hq_err : ∀ t ∈ Set.Icc 0 T, |q t - g t| ≤ δ := fun t ht ↦ by
    have h1 := hw_δ_err 0 ⟨by norm_num, le_rfl⟩ t ht
    rwa [← hg_eq t ht] at h1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim_c1 q hq_c1) (ε / 3) (by positivity)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have h_mid := hN₁ n hn; rw [Real.dist_eq] at h_mid ⊢
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hgExt_cont.continuousOn
  let M_g : ℝ := max Mg₀ 0
  have hMg_nn : 0 ≤ M_g := le_max_right _ _
  have hMg_bd : ∀ t ∈ Set.Icc 0 T, |gExt t| ≤ M_g := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hMg₀ t ht : |gExt t| ≤ Mg₀).trans (le_max_left _ _)
  obtain ⟨Mq₀, hMq₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hq_c1.continuous.continuousOn
  let M_q : ℝ := max Mq₀ 0
  have hMq_nn : 0 ≤ M_q := le_max_right _ _
  have hMq_bd : ∀ t ∈ Set.Icc 0 T, |q t| ≤ M_q := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hMq₀ t ht : |q t| ≤ Mq₀).trans (le_max_left _ _)
  have h_app : ∀ (f : ℝ → ℝ), Measurable f → (∀ t ∈ Set.Icc 0 T, |f t| ≤ M) →
      |(∫ t in (0 : ℝ)..T, g t * f t) - ∫ t in (0 : ℝ)..T, q t * f t| ≤ T * M * δ := by
    intro f hf_m hf_b
    rw [hint_eq f]
    have hi1 : IntervalIntegrable (fun t ↦ gExt t * f t) volume 0 T :=
      intervalIntegrable_of_measurable_bounded (hgExt_cont.measurable.mul hf_m)
        (fun t ht ↦ by
          rw [abs_mul]; exact mul_le_mul (hMg_bd t ht) (hf_b t ht) (abs_nonneg _) hMg_nn)
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    have hi2 : IntervalIntegrable (fun t ↦ q t * f t) volume 0 T :=
      intervalIntegrable_of_measurable_bounded (hq_c1.continuous.measurable.mul hf_m)
        (fun t ht ↦ by
          rw [abs_mul]; exact mul_le_mul (hMq_bd t ht) (hf_b t ht) (abs_nonneg _) hMq_nn)
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hbd : ∀ t ∈ Set.uIoc 0 T, ‖gExt t * f t - q t * f t‖ ≤ M * δ := fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht
      have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, ← hg_eq t ht_Icc, abs_sub_comm]
      exact (mul_le_mul (hq_err t ht_Icc) (hf_b t ht_Icc) (abs_nonneg _) hδ.le).trans_eq
        (mul_comm δ M)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
    exact hnorm.trans_eq (by ring)
  have h1 := h_app (fSeq (φ n)) (hf_meas (φ n)) (hf_bd (φ n))
  have h2 := h_app ϖ hϖ_meas (fun t _ ↦ hϖ_bd t)
  have hTMδ : T * M * δ < ε / 3 := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have htri1 := abs_sub_le (∫ t in (0 : ℝ)..T, g t * fSeq (φ n) t)
    (∫ t in (0 : ℝ)..T, q t * fSeq (φ n) t) (∫ t in (0 : ℝ)..T, g t * ϖ t)
  have htri2 := abs_sub_le (∫ t in (0 : ℝ)..T, q t * fSeq (φ n) t)
    (∫ t in (0 : ℝ)..T, q t * ϖ t) (∫ t in (0 : ℝ)..T, g t * ϖ t)
  rw [abs_sub_comm (∫ t in (0 : ℝ)..T, q t * ϖ t) (∫ t in (0 : ℝ)..T, g t * ϖ t)] at htri2
  linarith

/-! ### Section 2: `L^∞([0, T])` Integrability and `stepGridPrice` Weak-* Compactness -/

/-- Interval integrability on `[0, T]` of the product `g * ϖ` for a `ContinuousOn` function `g`
on `[0, T]` and a measurable uniformly bounded function `ϖ` on `[0, T]`. -/
theorem intervalIntegrable_mul_of_continuousOn_of_bounded {T M : ℝ} {g ϖ : ℝ → ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Set.Icc 0 T)) (hϖ_meas : Measurable ϖ)
    (hϖ_bd : ∀ t ∈ Set.Icc 0 T, |ϖ t| ≤ M) :
    IntervalIntegrable (fun t ↦ g t * ϖ t) volume 0 T := by
  let gExt : ℝ → ℝ := fun t ↦ g (max 0 (min T t))
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_clampT T) (clampT_mem_Icc hT.le)
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hgExt_cont.continuousOn
  let M_g : ℝ := max Mg₀ 0
  have hMg_nn : 0 ≤ M_g := le_max_right _ _
  have hMg_bd : ∀ t ∈ Set.Icc 0 T, |gExt t| ≤ M_g := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hMg₀ t ht : |gExt t| ≤ Mg₀).trans (le_max_left _ _)
  have hi : IntervalIntegrable (fun t ↦ gExt t * ϖ t) volume 0 T :=
    intervalIntegrable_of_measurable_bounded (hgExt_cont.measurable.mul hϖ_meas)
      (fun t ht ↦ by
        rw [abs_mul]; exact mul_le_mul (hMg_bd t ht) (hϖ_bd t ht) (abs_nonneg _) hMg_nn)
      ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
  refine ⟨hi.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
    hi.2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc⟩
  · dsimp only [gExt]; rw [clampT_eq_self ⟨ht.1.le, ht.2⟩]
  · exact absurd (ht.1.trans_le ht.2) (not_lt.mpr hT.le)

private lemma intervalIntegral_stepGridPrice_eq_sum {T h : ℝ} {N : ℕ} {ϖ : ℕ → ℝ} {g : ℝ → ℝ}
    (hT : 0 < T) (hh : 0 < h) (hNh : (N : ℝ) * h = T)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, g t * stepGridPrice h N ϖ t) =
      ∑ k ∈ Finset.range N, ∫ t in (gridT h k)..(gridT h (k + 1)), g t * ϖ k := by
  let gExt : ℝ → ℝ := fun t ↦ g (max 0 (min T t))
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_clampT T) (clampT_mem_Icc hT.le)
  have hg_eq : ∀ t ∈ Set.Icc 0 T, g t = gExt t := fun t ht ↦ by
    dsimp only [gExt]; rw [clampT_eq_self ht]
  have hint_l : (∫ t in (0 : ℝ)..T, g t * stepGridPrice h N ϖ t) =
      ∫ t in (0 : ℝ)..T, gExt t * stepGridPrice h N ϖ t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; rw [hg_eq t ht]
  have hint_r : (∑ k ∈ Finset.range N, ∫ t in (gridT h k)..(gridT h (k + 1)), g t * ϖ k) =
      ∑ k ∈ Finset.range N, ∫ t in (gridT h k)..(gridT h (k + 1)), gExt t * ϖ k := by
    refine Finset.sum_congr rfl fun k hk ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    have hkN := Finset.mem_range.mp hk
    have htk0 := gridT_mem_Icc hh hNh hkN.le
    have htk1 := gridT_mem_Icc hh hNh (Nat.succ_le_of_lt hkN)
    rw [Set.uIcc_of_le (by rw [gridT_succ]; linarith)] at ht
    rw [hg_eq t ⟨htk0.1.trans ht.1, ht.2.trans htk1.2⟩]
  rw [hint_l, hint_r]
  have hcell : ∀ k < N,
      IntervalIntegrable (fun t ↦ gExt t * stepGridPrice h N ϖ t)
        volume (gridT h k) (gridT h (k + 1)) ∧
      (∫ t in (gridT h k)..(gridT h (k + 1)), gExt t * stepGridPrice h N ϖ t) =
        ∫ t in (gridT h k)..(gridT h (k + 1)), gExt t * ϖ k := fun k hk ↦ by
    have hc : Continuous (fun t ↦ gExt t * ϖ k) := hgExt_cont.mul continuous_const
    have htk_le : gridT h k ≤ gridT h (k + 1) := by rw [gridT_succ]; linarith
    have hcongr : Set.EqOn (fun t ↦ gExt t * ϖ k)
        (fun t ↦ gExt t * stepGridPrice h N ϖ t)
        (Set.uIoo (gridT h k) (gridT h (k + 1))) := fun t ht ↦ by
      rw [Set.uIoo_of_le htk_le] at ht
      dsimp only
      rw [stepGridPrice_eq_on_cell ϖ hh hk ⟨ht.1.le, ht.2⟩]
    refine ⟨(hc.intervalIntegrable _ _).congr_uIoo hcongr, ?_⟩
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (gridT h (k + 1)))] with t ht1 hmem
    rw [Set.uIoc_of_le htk_le] at hmem
    exact (hcongr (by rw [Set.uIoo_of_le htk_le]; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩)).symm
  rw [← show gridT h 0 = 0 by simp [gridT_apply],
    ← show gridT h N = T by rw [gridT_apply, hNh],
    ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk ↦ (hcell k hk).1)]
  exact Finset.sum_congr rfl fun k hk ↦ (hcell k (Finset.mem_range.mp hk)).2

private lemma abs_integral_stepGridPrice_sub_sum_le {T h M_ϖ : ℝ} {N : ℕ} {ϖ : ℕ → ℝ}
    {g : ℝ → ℝ} (hT : 0 < T) (hh : 0 < h) (hNh : (N : ℝ) * h = T)
    (hϖ : ∀ k < N, |ϖ k| ≤ M_ϖ) (hg : ContinuousOn g (Set.Icc 0 T))
    {η : ℝ} (hη : 0 ≤ η)
    (hmod : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |t₁ - t₂| ≤ h → |g t₁ - g t₂| ≤ η) :
    |(∫ t in (0 : ℝ)..T, g t * stepGridPrice h N ϖ t) -
      ∑ k ∈ Finset.range N, h * (g (gridT h k) * ϖ k)| ≤ T * M_ϖ * η := by
  rw [intervalIntegral_stepGridPrice_eq_sum hT hh hNh hg, ← Finset.sum_sub_distrib]
  have hk_err : ∀ k ∈ Finset.range N,
      |(∫ t in (gridT h k)..(gridT h (k + 1)), g t * ϖ k) - h * (g (gridT h k) * ϖ k)| ≤
        h * M_ϖ * η := fun k hk ↦ by
    have hkN := Finset.mem_range.mp hk
    set t₀ := gridT h k; set t₁ := gridT h (k + 1)
    have ht₀ := gridT_mem_Icc hh hNh hkN.le
    have ht₁ := gridT_mem_Icc hh hNh (Nat.succ_le_of_lt hkN)
    have hstep : t₁ - t₀ = h := by dsimp only [t₀, t₁]; rw [gridT_succ]; ring
    have hc_gt : ContinuousOn (fun t ↦ g t * ϖ k) (Set.Icc t₀ t₁) :=
      (hg.mono (Set.Icc_subset_Icc ht₀.1 ht₁.2)).mul continuousOn_const
    rw [show h * (g t₀ * ϖ k) = ∫ _t in t₀..t₁, g t₀ * ϖ k by
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep],
      ← intervalIntegral.integral_sub (hc_gt.intervalIntegrable_of_Icc (by linarith))
        intervalIntegrable_const]
    have hbd : ∀ t ∈ Set.uIoc t₀ t₁, ‖g t * ϖ k - g t₀ * ϖ k‖ ≤ M_ϖ * η := fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht₀.1.trans ht.1.le, ht.2.trans ht₁.2⟩
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hdt : |t - t₀| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hstep]⟩
      exact (mul_le_mul (hmod t ht_Icc t₀ ht₀ hdt) (hϖ k hkN) (abs_nonneg _) hη).trans_eq
        (mul_comm η M_ϖ)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hstep, abs_of_pos hh] at hnorm
    exact hnorm.trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk_err).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, hNh]

/-- **Sequential weak-* compactness for discrete prices (`Proposition 7.7`)**: given vanishing
temporal step sizes `h n → 0` with `N n * h n = T` and uniformly bounded prices
`|ϖSeq n k| ≤ M_ϖ`, there exist a strictly monotone subsequence `φ` and a bounded measurable
limit `ϖ : ℝ → ℝ` with `∀ t, |ϖ t| ≤ M_ϖ` such that both the step-price integrals and the
temporal Riemann sums converge to `∫ t in 0..T, g t * ϖ t` for every continuous `g` on `[0, T]`.
-/
theorem exists_subseq_tendsto_stepGridPrice {T M_ϖ : ℝ} {h : ℕ → ℝ} {N : ℕ → ℕ}
    {ϖSeq : ℕ → ℕ → ℝ} (hT : 0 < T) (hM : 0 ≤ M_ϖ)
    (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hϖ_bd : ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ) :
    ∃ (φ : ℕ → ℕ) (ϖ : ℝ → ℝ), StrictMono φ ∧ Measurable ϖ ∧
      (∀ t : ℝ, |ϖ t| ≤ M_ϖ) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) →
        Filter.Tendsto
          (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
          Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t)) ∧
        Filter.Tendsto
          (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) * (g (gridT (h (φ n)) k) * ϖSeq (φ n) k))
          Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t)) := by
  let fSeq : ℕ → ℝ → ℝ := fun n ↦ stepGridPrice (h n) (N n) (ϖSeq n)
  have hf_meas : ∀ n, Measurable (fSeq n) := fun n ↦ measurable_stepGridPrice (h n) (N n) (ϖSeq n)
  have hf_bd : ∀ n, ∀ t ∈ Set.Icc 0 T, |fSeq n t| ≤ M_ϖ := fun n t _ ↦ by
    dsimp only [fSeq]; rw [stepGridPrice_apply]; split_ifs with ht
    · have hk_lt : Nat.floor (t / h n) < N n := by
        by_contra hge
        have hle : (N n : ℝ) * h n ≤ (Nat.floor (t / h n) : ℝ) * h n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) (hh n).le
        have hfl := (le_div_iff₀ (hh n)).mp (Nat.floor_le (div_nonneg ht.1 (hh n).le))
        linarith [ht.2]
      exact hϖ_bd n _ hk_lt
    · rwa [abs_zero]
  obtain ⟨φ, ϖ, hφ_mono, hϖ_meas, hϖ_lim_bd, hlim⟩ :=
    exists_subseq_weakStar_Linfty_Icc hT hM hf_meas hf_bd
  refine ⟨φ, ϖ, hφ_mono, hϖ_meas, hϖ_lim_bd, fun g hg ↦ ⟨hlim g hg, ?_⟩⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * (T * M_ϖ + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim g hg) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (hh0.comp hφ_mono.tendsto_atTop)).2 δ hδ)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := hN₁ n ((le_max_left _ _).trans hn)
  have hh_lt : h (φ n) < δ := hN₂ n ((le_max_right _ _).trans hn)
  have hosc : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |t₁ - t₂| ≤ h (φ n) → |g t₁ - g t₂| ≤ η := fun t₁ ht₁ t₂ ht₂ hdt ↦ by
    have hlt := hmod t₁ ht₁ t₂ ht₂ (by rw [Real.dist_eq]; exact hdt.trans_lt hh_lt)
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hquad := abs_integral_stepGridPrice_sub_sum_le hT (hh (φ n)) (hNh (φ n))
    (hϖ_bd (φ n)) hg hη.le hosc
  have hquad_lt : T * M_ϖ * η < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hT hε]
  rw [Real.dist_eq] at hn₁ ⊢
  linarith [abs_sub_le
      (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (g (gridT (h (φ n)) k) * ϖSeq (φ n) k))
      (∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
      (∫ t in (0 : ℝ)..T, g t * ϖ t),
    abs_sub_comm
      (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (g (gridT (h (φ n)) k) * ϖSeq (φ n) k))
      (∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)]

end Papers.arxiv_2403_02785
