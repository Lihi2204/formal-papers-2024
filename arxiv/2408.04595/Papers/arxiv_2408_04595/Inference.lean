module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2408_04595.Stability
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.StrongLaw

/-!
# Asymptotic Normality and Variance Consistency (Section 2.1, Corollary 1)

This module formalizes the variance consistency and asymptotic normality theorems of Khamaru and
Zhang (arXiv:2408.04595v1):

1. Divergence in probability `n_{a, T} →^P ∞` from `IsArmStable` and random-index transfer of
   almost-sure convergence to convergence in probability.
2. **Corollary 1**: consistency in probability of the sample mean
   `\bar{X}_{a, T}` and sample variance `\hat{\sigma}_a^2` (`sampleVar`).
3. **Asymptotic normality** (`Eq. (2.6)` and `Eq. (5.19)`): marginal
   Studentized normality `\sqrt{n_{a, T}} / \hat{\sigma}_a (\bar{X}_{a, T} - \mu_a) →^d N(0, 1)`
   and joint multivariate normality of
   `(\sqrt{n_{1, T}} (\bar{X}_{1, T} - \mu_1), ..., \sqrt{n_{K, T}} (\bar{X}_{K, T} - \mu_K))`
   with diagonal covariance `\mathrm{diag}(\sigma_1^2, ..., \sigma_K^2)`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_04595

public section

section TendstoInMeasureHelpers

/-- Deterministic scalar convergence implies `TendstoInMeasure` for constant random variables. -/
lemma tendstoInMeasure_const_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) :
    TendstoInMeasure P (fun T (_ : Ω) ↦ u T) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hev : ∀ᶠ T : ℕ in atTop, P.real {x : Ω | ε ≤ ‖u T - c‖} = 0 := by
    filter_upwards [(Metric.tendsto_nhds.mp hu) ε hε] with T hT
    have hemp : {x : Ω | ε ≤ ‖u T - c‖} = ∅ := by
      ext _
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hT
    rw [hemp]
    simp
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Constant-limit continuous mapping for `TendstoInMeasure` on `ℝ`. -/
lemma tendstoInMeasure_comp_continuous_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ} {g : ℝ → ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ c)) (hg : ContinuousAt g c) :
    TendstoInMeasure P (fun T ω ↦ g (f T ω)) atTop (fun _ ↦ g c) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
    (hf δ hδ_pos)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have hlt' : dist (f T ω) c < δ := by rwa [Real.dist_eq]
  have hg_lt := hδ hlt'
  rw [Real.dist_eq] at hg_lt
  linarith

/-- Constant-limit difference for `TendstoInMeasure` on `ℝ`. -/
lemma tendstoInMeasure_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun T ω ↦ f T ω - g T ω) atTop (fun _ ↦ a - b) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have hsum : Tendsto
      (fun T : ℕ ↦ P.real {ω | ε / 2 ≤ ‖f T ω - a‖} + P.real {ω | ε / 2 ≤ ‖g T ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
  have hsub : {ω | ε ≤ ‖(f T ω - g T ω) - (a - b)‖} ⊆
      {ω | ε / 2 ≤ ‖f T ω - a‖} ∪ {ω | ε / 2 ≤ ‖g T ω - b‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    by_contra! hnot
    have htri : |(f T ω - g T ω) - (a - b)| ≤ |f T ω - a| + |g T ω - b| := by
      rw [show (f T ω - g T ω) - (a - b) = (f T ω - a) - (g T ω - b) by ring]
      exact abs_sub _ _
    linarith [hnot.1, hnot.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Constant-limit product for `TendstoInMeasure` on `ℝ`. -/
lemma tendstoInMeasure_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun T ω ↦ f T ω * g T ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (|a| + |b| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hsum : Tendsto
      (fun T : ℕ ↦ P.real {ω | δ ≤ ‖f T ω - a‖} + P.real {ω | δ ≤ ‖g T ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hf δ hδ_pos).add (hg δ hδ_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
  have hsub : {ω | ε ≤ ‖f T ω * g T ω - a * b‖} ⊆
      {ω | δ ≤ ‖f T ω - a‖} ∪ {ω | δ ≤ ‖g T ω - b‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    by_contra! hnot
    have hf_bdd : |f T ω| ≤ |a| + 1 := by
      have h1 : |f T ω| - |a| ≤ |f T ω - a| := abs_sub_abs_le_abs_sub _ _
      linarith [hnot.1]
    have hid : f T ω * g T ω - a * b = f T ω * (g T ω - b) + (f T ω - a) * b := by ring
    have htri : |f T ω * g T ω - a * b| ≤ |f T ω| * |g T ω - b| + |f T ω - a| * |b| := by
      rw [hid, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have hm1 : |f T ω| * |g T ω - b| ≤ (|a| + 1) * δ :=
      mul_le_mul hf_bdd hnot.2.le (abs_nonneg _) (by positivity)
    have hm2 : |f T ω - a| * |b| ≤ δ * |b| :=
      mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)
    have hδ_bound : δ * (|a| + |b| + 1) ≤ ε / 2 := by
      have hmin : δ ≤ ε / (2 * (|a| + |b| + 1)) := min_le_right _ _
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (|a| + |b| + 1))).mp hmin
      linarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Reciprocal of a sequence converging in probability to `1` converges in probability to `1`. -/
lemma tendstoInMeasure_inv_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ 1)) :
    TendstoInMeasure P (fun T ω ↦ (f T ω)⁻¹) atTop (fun _ ↦ 1) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
    (hf δ hδ_pos)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have hf_ge : 1 / 2 ≤ f T ω := by
    have h1 := (abs_lt.mp hlt).1
    have h2 : δ ≤ 1 / 2 := min_le_right _ _
    linarith only [h1, h2]
  have hf_pos : 0 < f T ω := by linarith only [hf_ge]
  have hinv_id : |(f T ω)⁻¹ - 1| = |1 - f T ω| / f T ω := by
    have hid : (f T ω)⁻¹ - 1 = (1 - f T ω) / f T ω := by field_simp [hf_pos.ne']
    rw [hid, abs_div, abs_of_pos hf_pos]
  rw [hinv_id] at hω
  have hle_div : |1 - f T ω| / f T ω ≤ 2 * δ := by
    rw [div_le_iff₀ hf_pos]
    have h1' : |1 - f T ω| ≤ δ := by
      rw [abs_sub_comm]
      exact hlt.le
    nlinarith only [h1', hf_ge, hδ_pos]
  have h2δ : 2 * δ < ε := by
    have : δ ≤ ε / 3 := min_le_left _ _
    linarith only [this, hε]
  linarith only [hω, hle_div, h2δ]

private lemma tendstoInMeasure_congr_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f₁ f₂ : ℕ → Ω → ℝ} {c : ℝ}
    (hf : TendstoInMeasure P f₁ atTop (fun _ ↦ c))
    (heq : ∀ᶠ T : ℕ in atTop, ∀ ω, f₁ T ω = f₂ T ω) :
    TendstoInMeasure P f₂ atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [heq] with T hT
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hT ω]

end TendstoInMeasureHelpers

section RandomIndexConsistency

/-- Under `IsArmStable P A a nStar`, the pull count `pullCount (A T) (a T) T` diverges to `+∞` in
probability: for every threshold `M : ℝ`,
`P.real {ω | (pullCount (A T) (a T) T ω : ℝ) ≤ M} → 0`. -/
theorem tendsto_measureReal_pullCount_le_real_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ}
    {A : (T : ℕ) → ℕ → Ω → Fin (K T)} {a : (T : ℕ) → Fin (K T)} {nStar : ℕ → ℝ}
    (hstab : IsArmStable P A a nStar) (M : ℝ) :
    Tendsto (fun T : ℕ ↦ P.real {ω | (pullCount (A T) (a T) T ω : ℝ) ≤ M}) atTop (𝓝 0) := by
  have h12 := (tendstoInMeasure_iff_measureReal_norm.mp hstab.1) (1 / 2) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h12
  filter_upwards [hstab.2.eventually (eventually_ge_atTop (2 * max M 1))] with T hT
  have hn_pos : 0 < nStar T := by
    have : 1 ≤ max M 1 := le_max_right M 1
    linarith only [hT, this]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have hdiv : (pullCount (A T) (a T) T ω : ℝ) / nStar T ≤ M / nStar T :=
    div_le_div_of_nonneg_right hω hn_pos.le
  have hM_le : M ≤ max M 1 := le_max_left M 1
  have hhalf : M / nStar T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hT, hM_le]
  have hle : (pullCount (A T) (a T) T ω : ℝ) / nStar T ≤ 1 / 2 := hdiv.trans hhalf
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
  linarith only [hle]

/-- Under `IsArmStable P A a nStar`, for every `N : ℕ`,
`P.real {ω | pullCount (A T) (a T) T ω ≤ N} → 0` as `T → ∞`. -/
theorem tendsto_measureReal_pullCount_le_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ}
    {A : (T : ℕ) → ℕ → Ω → Fin (K T)} {a : (T : ℕ) → Fin (K T)} {nStar : ℕ → ℝ}
    (hstab : IsArmStable P A a nStar) (N : ℕ) :
    Tendsto (fun T : ℕ ↦ P.real {ω | pullCount (A T) (a T) T ω ≤ N}) atTop (𝓝 0) := by
  simpa only [Nat.cast_le] using
    tendsto_measureReal_pullCount_le_real_of_isArmStable hstab (N : ℝ)

/-- If `f m ω → c` `P`-almost surely as `m → ∞` and `τ T ω → ∞` in `P`-probability as `T → ∞`,
then `f (τ T ω) ω → c` in `P`-probability. -/
theorem tendstoInMeasure_randomIndex_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {τ : ℕ → Ω → ℕ} {c : ℝ}
    (hf_meas : ∀ m, Measurable (f m))
    (hae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ f m ω) atTop (𝓝 c))
    (hτ : ∀ N : ℕ, Tendsto (fun T : ℕ ↦ P.real {ω | τ T ω ≤ N}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun T ω ↦ f (τ T ω) ω) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let bad : ℕ → Set Ω := fun N ↦ ⋃ m ≥ N, {ω | ε ≤ ‖f m ω - c‖}
  have hbad_meas : ∀ N, MeasurableSet (bad N) := fun N ↦
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const ((hf_meas m).sub measurable_const).norm
  have hbad_anti : Antitone bad := fun m n hmn ↦
    Set.iUnion₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, Subset.rfl⟩
  have hinter_null : P (⋂ N : ℕ, bad N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hae
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
    obtain ⟨m, hmN, hm_ge⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hm_ge
    have hlt := hN m hmN
    rw [Real.dist_eq] at hlt
    linarith only [hm_ge, hlt]
  have hbad_tendsto : Tendsto (fun N : ℕ ↦ P.real (bad N)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun N ↦ (hbad_meas N).nullMeasurableSet) hbad_anti ⟨0, measure_ne_top P _⟩
    rw [hinter_null] at h1
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hbad_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)))
  filter_upwards [(hτ N₀).eventually (gt_mem_nhds (by positivity : 0 < δ / 2))] with T hT_small
  have hsub : {ω | ε ≤ ‖f (τ T ω) ω - c‖} ⊆ {ω | τ T ω ≤ N₀} ∪ bad N₀ := by
    intro ω hω
    rcases le_or_gt (τ T ω) N₀ with hle | hgt
    · exact Or.inl hle
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨τ T ω, by omega, hω⟩)
  have hle :
      P.real {ω | ε ≤ ‖f (τ T ω) ω - c‖} ≤ P.real {ω | τ T ω ≤ N₀} + P.real (bad N₀) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hN₀' := hN₀ N₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hle, hT_small, hN₀', hδ]

end RandomIndexConsistency

section VarianceConsistency

private lemma sum_Icc_one_eq_sum_range_succ (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, g m = ∑ j ∈ Finset.range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, add_comm]

private lemma integrable_arm_reward {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y) (a : Fin K) :
    Integrable (Y a 1) P := by
  have hsub_int : Integrable (fun ω ↦ Y a 1 ω - μ a) P := (henv.subgaussian a).integrable
  have hadd := hsub_int.add (integrable_const (μ a))
  have heq : (fun ω ↦ Y a 1 ω - μ a) + (fun _ ↦ μ a) = Y a 1 := by ext ω; simp
  rwa [heq] at hadd

private lemma integral_arm_reward_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y) (a : Fin K) :
    Integrable (fun ω ↦ (Y a 1 ω) ^ 2) P ∧ ∫ ω, (Y a 1 ω) ^ 2 ∂P = μ a ^ 2 + σSq a := by
  have hmem2 : MemLp (fun ω ↦ Y a 1 ω - μ a) 2 P := (henv.subgaussian a).memLp 2
  have hY1_mem2 : MemLp (Y a 1) 2 P := by
    have hadd := hmem2.add (memLp_const (μ a))
    have heq : (fun ω ↦ Y a 1 ω - μ a) + (fun _ ↦ μ a) = Y a 1 := by
      ext ω; simp
    rwa [heq] at hadd
  have hsq_int : Integrable (fun ω ↦ (Y a 1 ω) ^ 2) P := hY1_mem2.integrable_sq
  have hsub_int : Integrable (fun ω ↦ Y a 1 ω - μ a) P := (henv.subgaussian a).integrable
  have hsub_sq_int : Integrable (fun ω ↦ (Y a 1 ω - μ a) ^ 2) P := hmem2.integrable_sq
  have hlin_int : Integrable (fun ω ↦ 2 * μ a * (Y a 1 ω - μ a)) P := hsub_int.const_mul _
  have hint1 :
      ∫ ω, ((Y a 1 ω - μ a) ^ 2 + 2 * μ a * (Y a 1 ω - μ a) + (μ a) ^ 2) ∂P =
        ∫ ω, (Y a 1 ω - μ a) ^ 2 ∂P + ∫ ω, 2 * μ a * (Y a 1 ω - μ a) ∂P +
          ∫ _ : Ω, (μ a) ^ 2 ∂P := by
    have h1 := integral_add (hsub_sq_int.add hlin_int) (integrable_const ((μ a) ^ 2))
    have h2 := integral_add hsub_sq_int hlin_int
    simp only [Pi.add_apply] at h1 h2
    linarith only [h1, h2]
  have hint_eq : ∫ ω, (Y a 1 ω) ^ 2 ∂P = μ a ^ 2 + σSq a := by
    have hdecomp : (fun ω ↦ (Y a 1 ω) ^ 2) =
        fun ω ↦ (Y a 1 ω - μ a) ^ 2 + 2 * μ a * (Y a 1 ω - μ a) + (μ a) ^ 2 := by
      ext ω; ring
    rw [hdecomp, hint1, henv.var_eq a, integral_const_mul,
      integral_sub (integrable_arm_reward henv a) (integrable_const (μ a)), henv.mean_eq a,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    ring
  exact ⟨hsq_int, hint_eq⟩

/-- Consistency in probability of the sample mean `\bar{X}_{a, T}` for any stable arm
`a : Fin K`. -/
theorem sampleMean_tendstoInMeasure_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (_hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar) :
    TendstoInMeasure P (fun T ω ↦ sampleMean (A T) (X T) a T ω) atTop (fun _ ↦ μ a) := by
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω
  have hZ_int : Integrable (Z 0) P := integrable_arm_reward henv a
  have hZ_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Z) := fun i j hij ↦
    (henv.indep_pulls a).indepFun (by omega : i + 1 ≠ j + 1)
  have hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦ henv.ident_pulls a (j + 1)
  have hslln := strong_law_ae_real Z hZ_int hZ_indep hZ_ident
  rw [henv.mean_eq a] at hslln
  let f : ℕ → Ω → ℝ := fun m ω ↦ (∑ j ∈ Finset.range m, Z j ω) / (m : ℝ)
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    (Finset.measurable_sum _ fun j _ ↦ henv.measurable_reward a (j + 1)).div_const _
  have htransfer := tendstoInMeasure_randomIndex_of_ae_tendsto hf_meas hslln
    (tendsto_measureReal_pullCount_le_of_isArmStable hstab)
  rw [tendstoInMeasure_iff_measureReal_norm] at htransfer ⊢
  intro ε hε
  refine (htransfer ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop K] with T hKT
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, f, Z]
  rw [sampleMean_eq_sum_rewardTable (hreal T hKT ω) a le_rfl, sum_Icc_one_eq_sum_range_succ]

/-- **Corollary 1** (stability form): if arm `a : Fin K` satisfies
`IsArmStable`, then the empirical arm reward variance `sampleVar (A T) (X T) a T` converges in
probability to `σSq a` as `T → ∞`. -/
theorem sampleVar_tendstoInMeasure_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (_hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar) :
    TendstoInMeasure P (fun T ω ↦ sampleVar (A T) (X T) a T ω) atTop (fun _ ↦ σSq a) := by
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω
  have hZ_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Z) := fun i j hij ↦
    (henv.indep_pulls a).indepFun (by omega : i + 1 ≠ j + 1)
  have hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦ henv.ident_pulls a (j + 1)
  have hslln1 := strong_law_ae_real Z (integrable_arm_reward henv a) hZ_indep hZ_ident
  rw [henv.mean_eq a] at hslln1
  let Z2 : ℕ → Ω → ℝ := fun j ω ↦ (Y a (j + 1) ω) ^ 2
  obtain ⟨hZ2_int, hZ2_mean⟩ := integral_arm_reward_sq henv a
  have hZ2_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Z2) := fun i j hij ↦
    ((henv.indep_pulls a).indepFun (by omega : i + 1 ≠ j + 1)).comp
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
  have hZ2_ident : ∀ j, IdentDistrib (Z2 j) (Z2 0) P P := fun j ↦
    (henv.ident_pulls a (j + 1)).comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
  have hslln2 := strong_law_ae_real Z2 hZ2_int hZ2_indep hZ2_ident
  rw [hZ2_mean] at hslln2
  let f : ℕ → Ω → ℝ := fun m ω ↦
    (∑ j ∈ Finset.range m, Z2 j ω) / (m : ℝ) - ((∑ j ∈ Finset.range m, Z j ω) / (m : ℝ)) ^ 2
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    ((Finset.measurable_sum _ fun j _ ↦
      (henv.measurable_reward a (j + 1)).pow_const 2).div_const _).sub
      (((Finset.measurable_sum _ fun j _ ↦
        henv.measurable_reward a (j + 1)).div_const _).pow_const 2)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ f m ω) atTop (𝓝 (σSq a)) := by
    filter_upwards [hslln1, hslln2] with ω h1 h2
    have hsub := h2.sub (h1.pow 2)
    have hlim : (μ a ^ 2 + σSq a) - (μ a) ^ 2 = σSq a := by ring
    rwa [hlim] at hsub
  have htransfer := tendstoInMeasure_randomIndex_of_ae_tendsto hf_meas hae
    (tendsto_measureReal_pullCount_le_of_isArmStable hstab)
  rw [tendstoInMeasure_iff_measureReal_norm] at htransfer ⊢
  intro ε hε
  refine (htransfer ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop K] with T hKT
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, f, Z, Z2]
  by_cases hn : 1 ≤ pullCount (A T) a T ω
  · rw [sampleVar_eq_secondMoment_sub_sq (A T) (X T) a T ω hn,
      armSumSq_eq_sum_rewardTable (hreal T hKT ω) a le_rfl,
      sampleMean_eq_sum_rewardTable (hreal T hKT ω) a le_rfl,
      sum_Icc_one_eq_sum_range_succ, sum_Icc_one_eq_sum_range_succ]
  · have hn0 : pullCount (A T) a T ω = 0 := by omega
    rw [sampleVar_def, hn0, Nat.cast_zero, div_zero, div_zero, div_zero]
    norm_num

/-- **Corollary 1** (full UCB statement): under the hypotheses of
Theorem 3.1 (`bandit_stability`), for every arm `a : Fin K`, `sampleVar (A T) (X T) a T` converges
in probability to `σSq a` as `T → ∞`. -/
theorem bandit_sampleVar_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {B : ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hucb : ∀ T, K ≤ T → ∀ ω, IsUCBAllocation (A T) (X T) T ω)
    (hopt : ∀ a : Fin K, μ a ≤ μ ⟨0, hK⟩)
    (hlam_nn : ∀ a : Fin K, 0 ≤ lam a) (hlam_le : ∀ a : Fin K, lam a ≤ B)
    (hgap : ∀ a : Fin K,
      Tendsto (fun T : ℕ ↦ (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0))
    (a : Fin K) :
    TendstoInMeasure P (fun T ω ↦ sampleVar (A T) (X T) a T ω) atTop (fun _ ↦ σSq a) :=
  sampleVar_tendstoInMeasure_of_isArmStable hK henv hreal
    (bandit_stability hK henv hreal hucb hopt hlam_nn hlam_le hgap a)

end VarianceConsistency

section AsymptoticNormality

lemma measurable_pullCount {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {A : ℕ → Ω → Fin K} (hA : ∀ t, Measurable (A t)) (a : Fin K) (T : ℕ) :
    Measurable (pullCount A a T) := by
  have heq : pullCount A a T = fun ω ↦ ∑ s ∈ Finset.Icc 1 T, if A s ω = a then (1 : ℕ) else 0 := by
    ext ω
    simp [pullCount_def, Finset.sum_boole]
  rw [heq]
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (hA s) measurable_const)
    measurable_const measurable_const

lemma measurable_sampleMean {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) (hX : ∀ t, Measurable (X t)) (a : Fin K) (T : ℕ) :
    Measurable (sampleMean A X a T) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hsum : Measurable (armSum A X a T) := by
    refine Finset.measurable_sum _ fun s _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun (hA s) measurable_const) (hX s) measurable_const
  exact hsum.div (hcast.comp (measurable_pullCount hA a T))

private lemma variance_arm_reward_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y) (a : Fin K) :
    Var[Y a 1; P] = σSq a := by
  have hmeas : AEMeasurable (Y a 1) P := (henv.measurable_reward a 1).aemeasurable
  rw [variance_eq_integral hmeas, henv.mean_eq a, henv.var_eq a]

private lemma arm_scaled_mean_eq_stopped_sum {Ω : Type*} {K T : ℕ}
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ} {μ : Fin K → ℝ}
    (hreal : ∀ ω, IsRewardTableRealization A X Y T ω) (a : Fin K) (ω : Ω) :
    Real.sqrt (pullCount A a T ω : ℝ) * (sampleMean A X a T ω - μ a) =
      (Real.sqrt (pullCount A a T ω : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a) := by
  by_cases hna0 : pullCount A a T ω = 0
  · simp [sampleMean_def, hna0]
  · have hn_pos : 0 < pullCount A a T ω := Nat.pos_of_ne_zero hna0
    have hnR_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsqrt_pos : 0 < Real.sqrt (pullCount A a T ω : ℝ) := Real.sqrt_pos.mpr hnR_pos
    rw [sampleMean_eq_sum_rewardTable (hreal ω) a le_rfl, sum_Icc_one_eq_sum_range_succ]
    have hsub :
        (∑ j ∈ Finset.range (pullCount A a T ω), Y a (j + 1) ω) / (pullCount A a T ω : ℝ) - μ a =
          (∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a)) /
            (pullCount A a T ω : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hnR_pos.ne']
    rw [hsub, div_eq_inv_mul, ← mul_assoc]
    congr 1
    have hsq : Real.sqrt (pullCount A a T ω : ℝ) * Real.sqrt (pullCount A a T ω : ℝ) =
        (pullCount A a T ω : ℝ) := Real.mul_self_sqrt hnR_pos.le
    calc Real.sqrt (pullCount A a T ω : ℝ) * (pullCount A a T ω : ℝ)⁻¹
        = Real.sqrt (pullCount A a T ω : ℝ) *
            (Real.sqrt (pullCount A a T ω : ℝ) * Real.sqrt (pullCount A a T ω : ℝ))⁻¹ := by
          rw [hsq]
      _ = (Real.sqrt (pullCount A a T ω : ℝ))⁻¹ := by
          field_simp [hsqrt_pos.ne']

private lemma tendsto_measureReal_dist_ge_of_eventually_lt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {ε : ℝ}
    (hev : ∀ᶠ T : ℕ in atTop, ∀ ω, dist (X T ω) (Y T ω) < ε) :
    Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ dist (X T ω) (Y T ω)}) atTop (𝓝 0) := by
  have hev0 : ∀ᶠ T : ℕ in atTop, P.real {ω | ε ≤ dist (X T ω) (Y T ω)} = 0 := by
    filter_upwards [hev] with T hT
    have hemp : {ω | ε ≤ dist (X T ω) (Y T ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hT ω
    simp [hemp]
  exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

private lemma tendstoInDistribution_inv_sqrt_mul_sum_sub_of_iid {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]))
      atTop Z (fun _ ↦ P) P' := by
  have hτ_const :
      TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ (n : ℝ) / (n : ℝ)) atTop (fun _ ↦ (1 : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (div_self hn_ne).symm
    exact tendstoInMeasure_const_of_tendsto hlim
  exact tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub
    hZ hX hindep hident tendsto_natCast_atTop_atTop zero_lt_one
    (fun _ ↦ aemeasurable_const) hτ_const

private lemma armSeq_iid_variance_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y) (a : Fin K) (hσ_nn : 0 ≤ σSq a) :
    MemLp (fun ω ↦ Y a 1 ω) 2 P ∧
      iIndepFun (fun j ω ↦ Y a (j + 1) ω) P ∧
      (∀ j : ℕ, IdentDistrib (fun ω ↦ Y a (j + 1) ω) (fun ω ↦ Y a 1 ω) P P) ∧
      Var[fun ω ↦ Y a 1 ω; P].toNNReal = NNReal.mk (σSq a) hσ_nn := by
  refine ⟨?_, (henv.indep_pulls a).precomp (add_left_injective 1),
    fun j ↦ henv.ident_pulls a (j + 1), ?_⟩
  · have hadd := ((henv.subgaussian a).memLp 2).add (memLp_const (μ a))
    have heq : (fun ω ↦ Y a 1 ω - μ a) + (fun _ ↦ μ a) = fun ω ↦ Y a 1 ω := by ext ω; simp
    rwa [heq] at hadd
  · apply NNReal.coe_injective
    rw [NNReal.coe_mk, variance_arm_reward_eq henv a, Real.coe_toNNReal _ hσ_nn]

/-- Marginal unstudentized asymptotic normality (`Section 2.1`): if arm `a` satisfies `IsArmStable`,
then `\sqrt{n_{a, T}} (\bar{X}_{a, T} - \mu_a) →^d N(0, \sigma_a^2)`. -/
theorem arm_unstudentized_asymptotic_normality {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K : ℕ} (_hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K} {Z : Ω' → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hA_meas : ∀ T t, Measurable (A T t))
    (hX_meas : ∀ T t, Measurable (X T t))
    (hσ_nn : 0 ≤ σSq a)
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq a, hσ_nn⟩) P') :
    TendstoInDistribution
      (fun T ω ↦ Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a))
      atTop Z (fun _ ↦ P) P' := by
  let Xseq : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω
  obtain ⟨hX0_mem2, hX_indep, hX_ident, hvar_nnreal⟩ := armSeq_iid_variance_props henv a hσ_nn
  have hZ' : HasLaw Z (gaussianReal 0 Var[Xseq 0; P].toNNReal) P' := hvar_nnreal ▸ hZ
  have hansc := tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub
    hZ' hX0_mem2 hX_indep hX_ident hstab.2 zero_lt_one
    (fun T ↦ (measurable_pullCount (hA_meas T) a T).aemeasurable) hstab.1
  have hmean0 : P[Xseq 0] = μ a := henv.mean_eq a
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hmeas_lhs : ∀ T,
      AEMeasurable
        (fun ω ↦ Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a)) P :=
    fun T ↦ ((Real.continuous_sqrt.measurable.comp
        (hcast_meas.comp (measurable_pullCount (hA_meas T) a T))).mul
      ((measurable_sampleMean (hA_meas T) (hX_meas T) a T).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hansc hmeas_lhs fun ε hε ↦
    tendsto_measureReal_dist_ge_of_eventually_lt_zero ?_
  filter_upwards [eventually_ge_atTop K] with T hKT ω
  have hpt :
      Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a) =
        (Real.sqrt (pullCount (A T) a T ω : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (pullCount (A T) a T ω), (Xseq j ω - P[Xseq 0]) := by
    rw [hmean0]
    exact arm_scaled_mean_eq_stopped_sum (hreal T hKT) a ω
  rw [hpt, dist_self]
  exact hε

/-- **Studentized asymptotic normality** (`Eq. (2.6)`):
for any stable arm `a : Fin K` with `σSq a > 0` and any consistent variance estimator `σSqHat`
(`σSqHat T →^P σSq a`), `\sqrt{n_{a, T}} / \hat{\sigma}_a (\bar{X}_{a, T} - \mu_a) →^d N(0, 1)`. -/
theorem arm_asymptotic_normality {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {σSqHat : ℕ → Ω → ℝ} {a : Fin K} {W : Ω' → ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hA_meas : ∀ T t, Measurable (A T t))
    (hX_meas : ∀ T t, Measurable (X T t))
    (hσ_pos : 0 < σSq a)
    (hσHat_aem : ∀ T, AEMeasurable (σSqHat T) P)
    (hσHat_cons : TendstoInMeasure P σSqHat atTop (fun _ ↦ σSq a))
    (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun T ω ↦
        Real.sqrt (pullCount (A T) a T ω : ℝ) / Real.sqrt (σSqHat T ω) *
          (sampleMean (A T) (X T) a T ω - μ a))
      atTop W (fun _ ↦ P) P' := by
  let c : ℝ := Real.sqrt (σSq a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hσ_pos
  have hc_sq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = ⟨σSq a, hσ_pos.le⟩ := by
    apply NNReal.coe_injective
    dsimp [c]
    exact Real.sq_sqrt hσ_pos.le
  let μ_c : Measure ℝ := gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))
  have hZ_self : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) μ_c := HasLaw.id
  have hZ_self' : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨σSq a, hσ_pos.le⟩) μ_c :=
    hc_sq ▸ hZ_self
  have hunstud := arm_unstudentized_asymptotic_normality hK henv hreal hstab hA_meas hX_meas
    hσ_pos.le hZ_self'
  have hsqrt_cons :
      TendstoInMeasure P (fun T ω ↦ Real.sqrt (σSqHat T ω)) atTop (fun _ ↦ c) :=
    tendstoInMeasure_comp_continuous_const hσHat_cons Real.continuous_sqrt.continuousAt
  have hsc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt (σSqHat T ω) - c|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hsqrt_cons) ε hε
  have hdiv := tendstoInDistribution_div_gaussianReal_std hc_pos hunstud hZ_self hW
    (fun T ↦ Real.continuous_sqrt.measurable.comp_aemeasurable (hσHat_aem T)) hsc
  dsimp only [Function.comp_def] at hdiv
  have hfun_eq :
      (fun T ω ↦
        Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a) /
          Real.sqrt (σSqHat T ω)) =
      (fun T ω ↦
        Real.sqrt (pullCount (A T) a T ω : ℝ) / Real.sqrt (σSqHat T ω) *
          (sampleMean (A T) (X T) a T ω - μ a)) := by
    ext T ω; ring
  rwa [hfun_eq] at hdiv

private lemma tendstoInMeasure_stopped_diff_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {A : ℕ → ℕ → Ω → Fin K} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hσ_nn : 0 ≤ σSq a) :
    TendstoInMeasure P
      (fun T ω ↦
        (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
          ((∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a)) -
            (∑ j ∈ Finset.range ⌊nStar T⌋₊, (Y a (j + 1) ω - μ a))))
      atTop (fun _ ↦ 0) := by
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω - μ a
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, ξ j ω
  let k : ℕ → ℕ := fun T ↦ ⌊nStar T⌋₊
  have hind_ξ : iIndepFun ξ P :=
    ((henv.indep_pulls a).precomp (add_left_injective 1)).comp
      (fun _ x ↦ x - μ a) (fun _ ↦ measurable_sub_const (μ a))
  have hLp_ξ : ∀ j, MemLp (ξ j) 2 P := fun j ↦
    ((henv.ident_pulls a (j + 1)).comp (measurable_sub_const (μ a))).memLp_iff.mpr
      ((henv.subgaussian a).memLp 2)
  have hmean_ξ : ∀ j, ∫ ω, ξ j ω ∂P = 0 := fun j ↦ by
    have hid := ((henv.ident_pulls a (j + 1)).comp (measurable_sub_const (μ a))).integral_eq
    change ∫ ω, ξ j ω ∂P = ∫ ω, (Y a 1 ω - μ a) ∂P at hid
    rw [hid, integral_sub (integrable_arm_reward henv a) (integrable_const (μ a)), henv.mean_eq a,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hsq_ξ : ∀ j, ∫ ω, (ξ j ω) ^ 2 ∂P = σSq a := fun j ↦ by
    have hid :=
      (((henv.ident_pulls a (j + 1)).comp (measurable_sub_const (μ a))).comp
        (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq
    change ∫ ω, (ξ j ω) ^ 2 ∂P = ∫ ω, (Y a 1 ω - μ a) ^ 2 ∂P at hid
    exact hid.trans (henv.var_eq a)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let v : ℝ := σSq a
  let δ : ℝ := min (1 / 4) (η * ε ^ 2 / (24 * (v + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδv_le : 8 * δ * v / ε ^ 2 ≤ η / 3 := by
    have hmin : δ ≤ η * ε ^ 2 / (24 * (v + 1)) := min_le_right _ _
    have hv_le : v ≤ v + 1 := by linarith only []
    have h1 : 8 * δ * v ≤ 8 * (η * ε ^ 2 / (24 * (v + 1))) * (v + 1) := by
      have ha : 8 * δ * v ≤ 8 * δ * (v + 1) :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
      have hb : 8 * δ * (v + 1) ≤ 8 * (η * ε ^ 2 / (24 * (v + 1))) * (v + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (by norm_num)) (by positivity)
      linarith only [ha, hb]
    have h3 : 8 * (η * ε ^ 2 / (24 * (v + 1))) * (v + 1) = η * ε ^ 2 / 3 := by
      field_simp [show v + 1 ≠ 0 by linarith only [hσ_nn]]
      ring
    rw [div_le_iff₀ (sq_pos_of_pos hε)]
    linarith only [h1, h3]
  have hτ_prob :
      Tendsto (fun T : ℕ ↦ P.real {ω | δ / 4 ≤ |(pullCount (A T) a T ω : ℝ) / nStar T - 1|})
        atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hstab.1) (δ / 4) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 2 (2 / δ))
  filter_upwards [hstab.2.eventually (eventually_ge_atTop ((M₀ : ℝ) + 1)),
    hτ_prob.eventually (gt_mem_nhds (by positivity : 0 < η / 3))] with T hbn hτ_small
  have hkn_ge_M₀ : M₀ ≤ k T := Nat.le_floor (by linarith only [hbn] : (M₀ : ℝ) ≤ nStar T)
  have hM₀_ge2 : (2 : ℝ) ≤ M₀ := (le_max_left 2 (2 / δ)).trans hM₀.le
  have hknR_ge : (M₀ : ℝ) ≤ (k T : ℝ) := by exact_mod_cast hkn_ge_M₀
  have hkn_pos : 0 < (k T : ℝ) := by linarith only [hknR_ge, hM₀_ge2]
  have hsqrt_pos : 0 < Real.sqrt (k T : ℝ) := Real.sqrt_pos.mpr hkn_pos
  have hkn_gt_δ : 2 / δ < (k T : ℝ) := ((le_max_right 2 (2 / δ)).trans_lt hM₀).trans_le hknR_ge
  have hbn_pos : 0 < nStar T := by linarith only [hbn, hM₀_ge2]
  let r : ℕ := ⌊δ * (k T : ℝ)⌋₊
  let m₀ : ℕ := k T - r
  have h_event_sub :
      {ω | ε ≤ ‖(Real.sqrt (k T : ℝ))⁻¹ * (S (pullCount (A T) a T ω) ω - S (k T) ω)‖} ⊆
        {ω | δ / 4 ≤ |(pullCount (A T) a T ω : ℝ) / nStar T - 1|} ∪
          {ω | ∃ u ≤ 2 * r,
            (ε / 2) * Real.sqrt (k T : ℝ) ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_pos hsqrt_pos] at hω ⊢
    have hS_ge : ε * Real.sqrt (k T : ℝ) ≤ |S (pullCount (A T) a T ω) ω - S (k T) ω| := by
      have h1 := (le_inv_mul_iff₀ hsqrt_pos).mp hω
      linarith only [h1]
    rcases lt_or_ge (δ * (k T : ℝ)) |(pullCount (A T) a T ω : ℝ) - (k T : ℝ)| with
      h_idx_far | h_idx_near
    · refine Or.inl (by_contra fun h_close ↦ ?_)
      have h_close' : |(pullCount (A T) a T ω : ℝ) / nStar T - 1| < δ / 4 := lt_of_not_ge h_close
      have hdiff_id : (pullCount (A T) a T ω : ℝ) - (k T : ℝ) =
          nStar T * ((pullCount (A T) a T ω : ℝ) / nStar T - 1) + (nStar T - (k T : ℝ)) := by
        field_simp [hbn_pos.ne']
        ring
      have hfl_diff : |nStar T - (k T : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
        linarith only [Nat.lt_floor_add_one (nStar T)]
      have hbn_le : nStar T ≤ 2 * (k T : ℝ) := by
        linarith only [Nat.lt_floor_add_one (nStar T), hknR_ge, hM₀_ge2]
      have h1_lt : 1 < (δ / 2) * (k T : ℝ) := by
        have h2_lt : 2 < (k T : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hkn_gt_δ
        linarith only [h2_lt]
      have htri : |(pullCount (A T) a T ω : ℝ) - (k T : ℝ)| ≤
          nStar T * |(pullCount (A T) a T ω : ℝ) / nStar T - 1| + |nStar T - (k T : ℝ)| :=
        hdiff_id ▸ (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hbn_pos])
      have hmul1 : nStar T * |(pullCount (A T) a T ω : ℝ) / nStar T - 1| ≤
          (2 * (k T : ℝ)) * (δ / 4) :=
        mul_le_mul hbn_le h_close'.le (abs_nonneg _) (by positivity)
      linarith only [h_idx_far, htri, hmul1, hfl_diff, h1_lt]
    · refine Or.inr ?_
      have hr_le_k : r ≤ k T := Nat.floor_le_of_le (by
        have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
        nlinarith only [hδ_pos, hδ_le, hkn_pos])
      have hm₀_add : m₀ + r = k T := Nat.sub_add_cancel hr_le_k
      let j : ℕ := pullCount (A T) a T ω
      have hj_bounds : m₀ ≤ j ∧ j ≤ m₀ + 2 * r := by
        rcases lt_or_ge j (k T) with hlt | hge
        · have hsub_le : k T - j ≤ r := Nat.le_floor <| (Nat.cast_sub hlt.le).trans_le <|
            (le_abs_self _).trans (abs_sub_comm (j : ℝ) (k T : ℝ) ▸ h_idx_near)
          exact ⟨by omega, by omega⟩
        · have hsub_le : j - k T ≤ r := Nat.le_floor <|
            (Nat.cast_sub hge).trans_le ((le_abs_self _).trans h_idx_near)
          exact ⟨by omega, by omega⟩
      have hSj : S j ω - S m₀ ω = ∑ i ∈ Finset.range (j - m₀), ξ (m₀ + i) ω := by
        have hadd := Finset.sum_range_add (fun i ↦ ξ i ω) m₀ (j - m₀)
        rw [Nat.add_sub_of_le hj_bounds.1] at hadd; dsimp [S]; linarith only [hadd]
      have hSk : S (k T) ω - S m₀ ω = ∑ i ∈ Finset.range r, ξ (m₀ + i) ω := by
        have hadd := Finset.sum_range_add (fun i ↦ ξ i ω) m₀ r
        rw [hm₀_add] at hadd; dsimp [S]; linarith only [hadd]
      have htri : |S j ω - S (k T) ω| ≤
          |∑ i ∈ Finset.range (j - m₀), ξ (m₀ + i) ω| + |∑ i ∈ Finset.range r, ξ (m₀ + i) ω| := by
        rw [← hSj, ← hSk, show S j ω - S (k T) ω = (S j ω - S m₀ ω) - (S (k T) ω - S m₀ ω) by ring]
        exact abs_sub _ _
      by_contra! hall
      have h1 := hall (j - m₀) (by omega)
      have h2 := hall r (by omega)
      linarith only [hS_ge, htri, h1, h2]
  have hkol_bound : P.real
      {ω | ∃ u ≤ 2 * r, (ε / 2) * Real.sqrt (k T : ℝ) ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} ≤
      η / 3 := by
    let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hv₀ : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
    let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
    have he_norm (x : ℝ) : ‖e x‖ = |x| := by simp [e, norm_smul, hv₀, Real.norm_eq_abs]
    have hmean_e (i : ℕ) : ∫ ω, e (ξ (m₀ + i) ω) ∂P = 0 := by
      rw [e.integral_comp_comm ((hLp_ξ (m₀ + i)).integrable one_le_two), hmean_ξ (m₀ + i), map_zero]
    have hkol := measureReal_exists_le_norm_sum_range_le
      ((hind_ξ.precomp (add_right_injective m₀)).comp (fun _ ↦ e) (fun _ ↦ e.measurable))
      (fun i ↦ e.comp_memLp' (hLp_ξ (m₀ + i))) hmean_e (2 * r)
      (ε := (ε / 2) * Real.sqrt (k T : ℝ)) (by positivity)
    simp only [Function.comp_def] at hkol
    have hset :
        {ω | ∃ u ≤ 2 * r, (ε / 2) * Real.sqrt (k T : ℝ) ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} =
          {ω | ∃ u ≤ 2 * r,
            (ε / 2) * Real.sqrt (k T : ℝ) ≤ ‖∑ i ∈ Finset.range u, e (ξ (m₀ + i) ω)‖} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← map_sum e, he_norm]
    have hsum : (∑ i ∈ Finset.range (2 * r), ∫ ω, ‖e (ξ (m₀ + i) ω)‖ ^ 2 ∂P) =
        ∑ i ∈ Finset.range (2 * r), ∫ ω, (ξ (m₀ + i) ω) ^ 2 ∂P :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [he_norm, sq_abs])
    rw [← hset, hsum] at hkol
    refine hkol.trans ?_
    simp_rw [hsq_ξ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr_le : (r : ℝ) ≤ δ * (k T : ℝ) := Nat.floor_le (by positivity)
    rw [inv_pow, mul_pow, Real.sq_sqrt hkn_pos.le, Nat.cast_mul, Nat.cast_ofNat]
    have hmul_le : 2 * (r : ℝ) * v ≤ 2 * (δ * (k T : ℝ)) * v := by
      nlinarith only [hr_le, hσ_nn]
    refine ((mul_le_mul_of_nonneg_left hmul_le (by positivity)).trans_eq ?_).trans hδv_le
    field_simp [hε.ne', hkn_pos.ne']
    ring
  have htot : P.real
      {ω | ε ≤ ‖(Real.sqrt (k T : ℝ))⁻¹ * (S (pullCount (A T) a T ω) ω - S (k T) ω)‖} ≤
        η / 3 + η / 3 :=
    (measureReal_mono h_event_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add (le_of_lt hτ_small) hkol_bound))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have htot0 : P.real
      {ω | ε ≤ ‖(Real.sqrt (k T : ℝ))⁻¹ * (S (pullCount (A T) a T ω) ω - S (k T) ω) - 0‖} ≤
        η / 3 + η / 3 := by
    simpa only [sub_zero] using htot
  linarith only [htot0, hη]

private lemma tendstoInMeasure_mul_zero_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R U : ℕ → Ω → ℝ} {μ_a : Measure ℝ}
    [IsProbabilityMeasure μ_a]
    (hR_meas : ∀ T, Measurable (R T))
    (hU_meas : ∀ T, Measurable (U T))
    (hR : TendstoInMeasure P R atTop (fun _ ↦ 0))
    (hU_dist : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ ↦ P) μ_a) :
    TendstoInMeasure P (fun T ω ↦ R T ω * U T ω) atTop (fun _ ↦ 0) := by
  have hR_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ dist (R T ω) 0}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hR) ε hε
  have hprod_dist := hU_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
    (fun T ↦ (hR_meas T).aemeasurable) hR_prob
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hmap0 : μ_a.map (fun ω' : ℝ ↦ (0 : ℝ) * id ω') = Measure.dirac 0 := by
    simp only [zero_mul]
    rw [Measure.map_const, measure_univ, one_smul]
  have hcdf := (tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf
    hprod_dist.forall_aemeasurable hprod_dist.aemeasurable_limit).mp hprod_dist
  have hcont_dirac : ∀ x : ℝ, x ≠ 0 → ContinuousAt (cdf (Measure.dirac (0 : ℝ))) x := by
    intro x hx
    rw [Measure.continuousAt_cdf_iff, Measure.dirac_apply' 0 (measurableSet_singleton x)]
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hx))]
  have hpos_cdf := hcdf (ε / 2) (by
    rw [hmap0]
    exact hcont_dirac (ε / 2) (by positivity))
  have hneg_cdf := hcdf (-ε) (by
    rw [hmap0]
    exact hcont_dirac (-ε) (by linarith only [hε]))
  rw [hmap0] at hpos_cdf hneg_cdf
  have hcdf_pos_val : cdf (Measure.dirac (0 : ℝ)) (ε / 2) = 1 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' 0 measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr (by positivity)), Pi.one_apply, ENNReal.toReal_one]
  have hcdf_neg_val : cdf (Measure.dirac (0 : ℝ)) (-ε) = 0 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' 0 measurableSet_Iic,
      Set.indicator_of_notMem (Set.mem_Iic.not.mpr (by linarith only [hε])), ENNReal.toReal_zero]
  have h1 : Tendsto (fun T : ℕ ↦ P.real {ω | R T ω * U T ω ≤ ε / 2}) atTop (𝓝 1) := by
    have hmap_cdf : ∀ T : ℕ,
        cdf (P.map (fun ω ↦ R T ω * U T ω)) (ε / 2) =
          P.real {ω | R T ω * U T ω ≤ ε / 2} := fun T ↦
      Measure.cdf_map P _ (hprod_dist.forall_aemeasurable T) (ε / 2)
    simpa only [hmap_cdf, hcdf_pos_val] using hpos_cdf
  have h2 : Tendsto (fun T : ℕ ↦ P.real {ω | R T ω * U T ω ≤ -ε}) atTop (𝓝 0) := by
    have hmap_cdf : ∀ T : ℕ,
        cdf (P.map (fun ω ↦ R T ω * U T ω)) (-ε) =
          P.real {ω | R T ω * U T ω ≤ -ε} := fun T ↦
      Measure.cdf_map P _ (hprod_dist.forall_aemeasurable T) (-ε)
    simpa only [hmap_cdf, hcdf_neg_val] using hneg_cdf
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1_lt : (1 : ℝ) - δ / 2 < (1 : ℝ) := by linarith only [hδ]
  filter_upwards [h1.eventually (lt_mem_nhds h1_lt),
    h2.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))] with T hT1 hT2
  have hsub : {ω | ε ≤ ‖R T ω * U T ω - 0‖} ⊆
      {ω | R T ω * U T ω ≤ -ε} ∪ {ω | R T ω * U T ω ≤ ε / 2}ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sub_zero, Set.mem_union,
      Set.mem_compl_iff, not_le] at hω ⊢
    rcases le_total (R T ω * U T ω) 0 with hle | hge
    · rw [abs_of_nonpos hle] at hω; exact Or.inl (by linarith only [hω])
    · rw [abs_of_nonneg hge] at hω; exact Or.inr (by linarith only [hω, hε])
  have hmeas_le : MeasurableSet {ω | R T ω * U T ω ≤ ε / 2} :=
    measurableSet_le ((hR_meas T).mul (hU_meas T)) measurable_const
  have hcompl : P.real {ω | R T ω * U T ω ≤ ε / 2}ᶜ =
      1 - P.real {ω | R T ω * U T ω ≤ ε / 2} := by
    rw [Set.compl_eq_univ_sdiff, measureReal_sdiff (Set.subset_univ _) hmeas_le, probReal_univ]
  have hle := (measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hle, hcompl, hT1, hT2, hδ]

private lemma tendstoInDistribution_det_scaled_sum_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {A : ℕ → ℕ → Ω → Fin K} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hσ_nn : 0 ≤ σSq a) :
    TendstoInDistribution
      (fun T ω ↦
        (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ * ∑ j ∈ Finset.range ⌊nStar T⌋₊, (Y a (j + 1) ω - μ a))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (σSq a) hσ_nn)) := by
  let k : ℕ → ℕ := fun T ↦ ⌊nStar T⌋₊
  let Xseq : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω
  obtain ⟨hX0_mem2, hX_indep, hX_ident, hvar_nnreal⟩ := armSeq_iid_variance_props henv a hσ_nn
  have hZ' : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Xseq 0; P].toNNReal)
      (gaussianReal 0 (NNReal.mk (σSq a) hσ_nn)) :=
    hvar_nnreal ▸ HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_iid hZ' hX0_mem2 hX_indep hX_ident
  have hk_lim : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hstab.2
  have hmean0 : P[Xseq 0] = μ a := henv.mean_eq a
  have hfun_eq :
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (Xseq j ω - P[Xseq 0])) =
      fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (Y a (j + 1) ω - μ a) := by
    ext n ω; simp [Xseq, hmean0]
  rw [hfun_eq] at hclt
  exact ⟨fun T ↦ hclt.forall_aemeasurable (k T), hclt.aemeasurable_limit,
    hclt.tendsto.comp hk_lim⟩

private lemma tendstoInMeasure_sqrt_ratio_sub_one_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (_hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {nStar : ℕ → ℝ} {a : Fin K}
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar) :
    TendstoInMeasure P
      (fun T ω ↦ Real.sqrt ((⌊nStar T⌋₊ : ℝ) / (pullCount (A T) a T ω : ℝ)) - 1)
      atTop (fun _ ↦ 0) := by
  let k : ℕ → ℕ := fun T ↦ ⌊nStar T⌋₊
  have hk_div : Tendsto (fun T : ℕ ↦ (k T : ℝ) / nStar T) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / ε))
    filter_upwards [hstab.2.eventually (eventually_ge_atTop (M : ℝ))] with T hT
    have hM1 : (1 : ℝ) < M := (le_max_left 1 (1 / ε)).trans_lt hM
    have hMε : 1 / ε < M := (le_max_right 1 (1 / ε)).trans_lt hM
    have hb_pos : 0 < nStar T := by linarith only [hT, hM1]
    have h1 : (k T : ℝ) / nStar T ≤ 1 := (div_le_one hb_pos).mpr (Nat.floor_le hb_pos.le)
    have h2 : 1 - 1 / nStar T < (k T : ℝ) / nStar T := by
      rw [sub_div' hb_pos.ne', one_mul]
      exact div_lt_div_of_pos_right (by linarith only [Nat.lt_floor_add_one (nStar T)]) hb_pos
    have hinv : 1 / nStar T < ε := by
      rw [div_lt_iff₀ hb_pos]
      have h1' : 1 < M * ε := (div_lt_iff₀ hε).mp hMε
      nlinarith only [hT, hM1, h1', hε]
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith only [h1, hε], by linarith only [h2, hinv]⟩
  have h_inv := tendstoInMeasure_inv_one hstab.1
  have h_prod := tendstoInMeasure_mul_const
    (tendstoInMeasure_const_of_tendsto hk_div) h_inv
  rw [mul_one] at h_prod
  have h_ratio :
      TendstoInMeasure P (fun T ω ↦ (k T : ℝ) / (pullCount (A T) a T ω : ℝ))
        atTop (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at h_prod ⊢
    intro ε hε
    refine (h_prod ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop K,
      hstab.2.eventually (eventually_gt_atTop (0 : ℝ))] with T _ hn_pos
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    by_cases hna0 : pullCount (A T) a T ω = 0
    · simp [hna0]
    · have hna_pos : (0 : ℝ) < (pullCount (A T) a T ω : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hna0)
      field_simp [hn_pos.ne', hna_pos.ne']
  have hmap := tendstoInMeasure_comp_continuous_const h_ratio
    (Real.continuous_sqrt.sub (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).continuousAt
  simpa only [Pi.sub_apply, Real.sqrt_one, sub_self] using hmap

private lemma tendstoInDistribution_stopped_sum_of_isArmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {A : ℕ → ℕ → Ω → Fin K} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hA_meas : ∀ T t, Measurable (A T t))
    (hσ_nn : 0 ≤ σSq a) :
    (∀ T, Measurable fun ω ↦
      (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a)) ∧
    TendstoInDistribution
      (fun T ω ↦
        (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (σSq a) hσ_nn)) := by
  let k : ℕ → ℕ := fun T ↦ ⌊nStar T⌋₊
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, (Y a (j + 1) ω - μ a)
  have hD : TendstoInMeasure P
      (fun T ω ↦ (Real.sqrt (k T : ℝ))⁻¹ * (S (pullCount (A T) a T ω) ω - S (k T) ω))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_stopped_diff_of_isArmStable henv hstab hσ_nn
  have hW_clt := tendstoInDistribution_det_scaled_sum_of_isArmStable henv hstab hσ_nn
  refine ⟨fun T ↦ ?_, ?_⟩
  · have heq : (fun ω ↦ (Real.sqrt (k T : ℝ))⁻¹ * S (pullCount (A T) a T ω) ω) = fun ω ↦
        (Real.sqrt (k T : ℝ))⁻¹ *
          ∑ m ∈ Finset.Icc 1 T,
            if m ≤ pullCount (A T) a T ω then (Y a m ω - μ a) else 0 := by
      ext ω
      dsimp only [S]
      have hpull_le : pullCount (A T) a T ω ≤ T := by
        calc pullCount (A T) a T ω
            ≤ (Finset.Icc 1 T).card := Finset.card_filter_le _ _
          _ = T := by simp
      have hsum_eq :
          (∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a)) =
            ∑ m ∈ Finset.Icc 1 T,
              if m ≤ pullCount (A T) a T ω then (Y a m ω - μ a) else 0 := by
        rw [← sum_Icc_one_eq_sum_range_succ (fun m ↦ Y a m ω - μ a), ← Finset.sum_filter]
        congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsum_eq]
    rw [heq]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun m _ ↦ ?_
    exact Measurable.ite
      (measurableSet_le measurable_const (measurable_pullCount (hA_meas T) a T))
      ((henv.measurable_reward a m).sub measurable_const) measurable_const
  · refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_clt
      (fun T ↦ ?_) fun ε hε ↦ ?_
    · have hS_stop : AEMeasurable (fun ω ↦ S (pullCount (A T) a T ω) ω) P :=
        aemeasurable_eval_randomIndex (Y := S)
          (fun m ↦ (Finset.measurable_sum _ fun j _ ↦
            (henv.measurable_reward a (j + 1)).sub measurable_const).aemeasurable)
          (measurable_pullCount (hA_meas T) a T).aemeasurable
      exact hS_stop.const_mul (Real.sqrt (k T : ℝ))⁻¹
    · have hDε := (tendstoInMeasure_iff_measureReal_norm.mp hD) ε hε
      refine hDε.congr fun T ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs, sub_zero]
      dsimp only [S, k]
      rw [mul_sub]

private lemma arm_scaled_sub_det_eq {Ω : Type*} {K : ℕ}
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ : Fin K → ℝ} {nStar : ℝ} (a : Fin K) (T : ℕ) (ω : Ω)
    (hreal : ∀ ω, IsRewardTableRealization A X Y T ω) (hk1 : (1 : ℝ) ≤ nStar) :
    (Real.sqrt (⌊nStar⌋₊ : ℝ))⁻¹ *
        (∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a) -
          ∑ j ∈ Finset.range ⌊nStar⌋₊, (Y a (j + 1) ω - μ a)) +
      (Real.sqrt ((⌊nStar⌋₊ : ℝ) / (pullCount A a T ω : ℝ)) - 1) *
        ((Real.sqrt (⌊nStar⌋₊ : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a)) =
      Real.sqrt (pullCount A a T ω : ℝ) * (sampleMean A X a T ω - μ a) -
        (Real.sqrt (⌊nStar⌋₊ : ℝ))⁻¹ *
          ∑ j ∈ Finset.range ⌊nStar⌋₊, (Y a (j + 1) ω - μ a) := by
  have hk_pos : (0 : ℝ) < (⌊nStar⌋₊ : ℝ) := by
    have : 1 ≤ ⌊nStar⌋₊ := Nat.le_floor (by exact_mod_cast hk1 : ((1 : ℕ) : ℝ) ≤ nStar)
    exact Nat.cast_pos.mpr (by omega)
  have hsqrt_k_ne : Real.sqrt (⌊nStar⌋₊ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  rw [arm_scaled_mean_eq_stopped_sum hreal a ω]
  by_cases hna0 : pullCount A a T ω = 0
  · simp [hna0]; ring
  · have hR_mul :
        (Real.sqrt ((⌊nStar⌋₊ : ℝ) / (pullCount A a T ω : ℝ)) - 1) *
          ((Real.sqrt (⌊nStar⌋₊ : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a)) =
          (Real.sqrt (pullCount A a T ω : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a) -
          (Real.sqrt (⌊nStar⌋₊ : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (pullCount A a T ω), (Y a (j + 1) ω - μ a) := by
      rw [Real.sqrt_div hk_pos.le, sub_mul, one_mul, div_mul_eq_mul_div,
        mul_inv_cancel_left₀ hsqrt_k_ne, div_eq_inv_mul]
    rw [hR_mul]
    ring

private lemma tendstoInMeasure_arm_scaled_sub_det {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : ℕ → ℝ} {a : Fin K}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) nStar)
    (hA_meas : ∀ T t, Measurable (A T t))
    (hσ_nn : 0 ≤ σSq a) :
    TendstoInMeasure P
      (fun T ω ↦
        Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a) -
          (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
            ∑ j ∈ Finset.range ⌊nStar T⌋₊, (Y a (j + 1) ω - μ a))
      atTop (fun _ ↦ 0) := by
  have hD := tendstoInMeasure_stopped_diff_of_isArmStable henv hstab hσ_nn
  have hR := tendstoInMeasure_sqrt_ratio_sub_one_of_isArmStable hK hstab
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hR_meas : ∀ T, Measurable (fun ω ↦
      Real.sqrt ((⌊nStar T⌋₊ : ℝ) / (pullCount (A T) a T ω : ℝ)) - 1) := fun T ↦
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.div (hcast_meas.comp (measurable_pullCount (hA_meas T) a T)))).sub
      measurable_const
  obtain ⟨hWD_meas, hWD_clt⟩ :=
    tendstoInDistribution_stopped_sum_of_isArmStable henv hstab hA_meas hσ_nn
  have hRW := tendstoInMeasure_mul_zero_of_tendstoInDistribution hR_meas hWD_meas hR hWD_clt
  have htot : TendstoInMeasure P
      (fun T ω ↦
        (Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
            (∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a) -
              ∑ j ∈ Finset.range ⌊nStar T⌋₊, (Y a (j + 1) ω - μ a)) +
          (Real.sqrt ((⌊nStar T⌋₊ : ℝ) / (pullCount (A T) a T ω : ℝ)) - 1) *
            ((Real.sqrt (⌊nStar T⌋₊ : ℝ))⁻¹ *
              ∑ j ∈ Finset.range (pullCount (A T) a T ω), (Y a (j + 1) ω - μ a)))
      atTop (fun _ ↦ 0) := by
    have hneg := tendstoInMeasure_sub_const
      (tendstoInMeasure_const_of_tendsto (tendsto_const_nhds (x := (0 : ℝ)))) hRW
    have hsub := tendstoInMeasure_sub_const hD hneg
    simpa [sub_neg_eq_add] using hsub
  refine tendstoInMeasure_congr_left htot ?_
  filter_upwards [eventually_ge_atTop K,
    hstab.2.eventually (eventually_ge_atTop (1 : ℝ))] with T hKT hk1 ω
  exact arm_scaled_sub_det_eq a T ω (hreal T hKT) hk1

/-- **Joint asymptotic normality** (`Eq. (5.19)`, Section 5.2):
if every arm `a : Fin K` satisfies `IsArmStable`, then the vector of normalized sample means
`(\sqrt{n_{1, T}} (\bar{X}_{1, T} - \mu_1), ..., \sqrt{n_{K, T}} (\bar{X}_{K, T} - \mu_K))`
converges in distribution in `EuclideanSpace ℝ (Fin K)` to
`N(0, \mathrm{diag}(\sigma_1^2, ..., \sigma_K^2))`. -/
theorem joint_arm_asymptotic_normality {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {nStar : Fin K → ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hstab : ∀ a : Fin K, IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) (nStar a))
    (hA_meas : ∀ T t, Measurable (A T t))
    (hX_meas : ∀ T t, Measurable (X T t))
    (hσ_nn : ∀ a : Fin K, 0 ≤ σSq a)
    (hZ : HasLaw Z (multivariateGaussian 0 (Matrix.diagonal σSq)) P') :
    TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (fun a : Fin K ↦
        Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a)))
      atTop Z (fun _ ↦ P) P' := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let k : Fin K → ℕ → ℕ := fun a T ↦ ⌊nStar a T⌋₊
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦
    WithLp.toLp 2 (fun a : Fin K ↦
      (Real.sqrt (k a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (k a T), (Y a (j + 1) ω - μ a))
  have hS_psd : (Matrix.diagonal σSq).PosSemidef := Matrix.PosSemidef.diagonal hσ_nn
  have hW_meas : ∀ T, Measurable (W T) := fun T ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp ?_
    refine Measurable.of_eval fun a ↦ Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun j _ ↦ (henv.measurable_reward a (j + 1)).sub measurable_const
  have hW_dist : TendstoInDistribution W atTop Z (fun _ ↦ P) P' := by
    rw [tendstoInDistribution_multivariateGaussian_iff hS_psd (fun T ↦ (hW_meas T).aemeasurable) hZ]
    intro u
    let v_u : ℝ := u.ofLp ⬝ᵥ (Matrix.diagonal σSq).mulVec u.ofLp
    have hv_u_nn : 0 ≤ v_u := hS_psd.dotProduct_mulVec_nonneg u.ofLp
    refine TendstoInDistribution.of_tendsto_charFun
      (fun T ↦ ((continuous_id.inner continuous_const).measurable.comp (hW_meas T)).aemeasurable)
      aemeasurable_id fun t ↦ ?_
    have hcf_prod_T : ∀ T : ℕ,
        charFun (P.map (fun ω ↦ ⟪W T ω, u⟫)) t =
          ∏ a : Fin K, charFun (P.map (fun ω ↦ u.ofLp a * (W T ω).ofLp a)) t := by
      intro T
      let comp : Fin K → Ω → ℝ := fun a ω ↦ u.ofLp a * (W T ω).ofLp a
      have hcomp_meas : ∀ a, Measurable (comp a) := fun a ↦
        measurable_const.mul ((measurable_pi_apply a).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp (hW_meas T)))
      have hcomp_indep : iIndepFun comp P := by
        refine henv.indep_arms.comp (fun a (f : ℕ → ℝ) ↦
          u.ofLp a * ((Real.sqrt (k a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (k a T), (f (j + 1) - μ a)))
          fun a ↦ measurable_const.mul (measurable_const.mul ?_)
        exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply (j + 1)).sub measurable_const
      have hinner_eq : (fun ω ↦ ⟪W T ω, u⟫) = ∑ a : Fin K, comp a := by
        ext ω
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, comp, Finset.sum_apply]
      have hcf_prod := hcomp_indep.charFun_map_sum_eq_prod (fun a ↦ (hcomp_meas a).aemeasurable)
      have hcf_eval := congrFun hcf_prod t
      simp only [Finset.prod_apply] at hcf_eval
      rw [hinner_eq, hcf_eval]
    simp_rw [hcf_prod_T]
    have hterm_lim : ∀ a : Fin K,
        Tendsto
          (fun T : ℕ ↦ charFun (P.map (fun ω ↦ u.ofLp a * (W T ω).ofLp a)) t)
          atTop
          (𝓝 (Complex.exp (-(((u.ofLp a) ^ 2 * σSq a : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
      intro a
      let Xseq : ℕ → Ω → ℝ := fun j ω ↦ Y a (j + 1) ω
      have hX0_mem2 : MemLp (Xseq 0) 2 P := by
        have hadd := ((henv.subgaussian a).memLp 2).add (memLp_const (μ a))
        have heq : (fun ω ↦ Y a 1 ω - μ a) + (fun _ ↦ μ a) = Xseq 0 := by ext ω; simp [Xseq]
        rwa [heq] at hadd
      have hX_indep : iIndepFun Xseq P := (henv.indep_pulls a).precomp (add_left_injective 1)
      have hX_ident : ∀ j, IdentDistrib (Xseq j) (Xseq 0) P P := fun j ↦ henv.ident_pulls a (j + 1)
      have hvar_nnreal : Var[Xseq 0; P].toNNReal = NNReal.mk (σSq a) (hσ_nn a) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_mk, variance_arm_reward_eq henv a, Real.coe_toNNReal _ (hσ_nn a)]
      let μ_a : Measure ℝ := gaussianReal 0 (NNReal.mk (σSq a) (hσ_nn a))
      have hZ_a : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Xseq 0; P].toNNReal) μ_a :=
        hvar_nnreal ▸ HasLaw.id
      have hclt_a :=
        tendstoInDistribution_inv_sqrt_mul_sum_sub_of_iid hZ_a hX0_mem2 hX_indep hX_ident
      have hk_lim : Tendsto (k a) atTop atTop := tendsto_nat_floor_atTop.comp (hstab a).2
      have hmean0 : P[Xseq 0] = μ a := henv.mean_eq a
      have hfun_eq :
          (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (Xseq j ω - P[Xseq 0])) =
          fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (Y a (j + 1) ω - μ a) := by
        ext n ω; simp [Xseq, hmean0]
      rw [hfun_eq] at hclt_a
      have hW_a :
          TendstoInDistribution (fun T ω ↦ (W T ω).ofLp a) atTop (id : ℝ → ℝ) (fun _ ↦ P) μ_a :=
        ⟨fun T ↦ hclt_a.forall_aemeasurable (k a T), hclt_a.aemeasurable_limit,
          hclt_a.tendsto.comp hk_lim⟩
      have hmul_a := hW_a.continuous_comp (g := fun x : ℝ ↦ u.ofLp a * x)
        (continuous_const.mul continuous_id)
      have hcf_a := hmul_a.tendsto_charFun t
      simp only [Function.comp_id] at hcf_a
      have hlaw_mul :
          HasLaw (fun x : ℝ ↦ u.ofLp a * x)
            (gaussianReal 0
              (NNReal.mk ((u.ofLp a) ^ 2) (sq_nonneg _) * NNReal.mk (σSq a) (hσ_nn a)))
            μ_a := by
        simpa only [id_eq, mul_zero] using
          gaussianReal_const_mul (HasLaw.id (μ := μ_a)) (u.ofLp a)
      rw [hlaw_mul.map_eq, charFun_gaussianReal] at hcf_a
      have hexp_eq :
          Complex.exp
            ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
              ((NNReal.mk ((u.ofLp a) ^ 2) (sq_nonneg _) * NNReal.mk (σSq a) (hσ_nn a) : ℝ≥0) : ℂ) *
                (t : ℂ) ^ 2 / 2) =
            Complex.exp (-(((u.ofLp a) ^ 2 * σSq a : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
        congr 1
        simp only [NNReal.coe_mul, NNReal.coe_mk, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero]
        ring
      rwa [hexp_eq] at hcf_a
    have hprod_lim :
        Tendsto
          (fun T : ℕ ↦ ∏ a : Fin K, charFun (P.map (fun ω ↦ u.ofLp a * (W T ω).ofLp a)) t)
          atTop
          (𝓝 (∏ a : Fin K,
            Complex.exp (-(((u.ofLp a) ^ 2 * σSq a : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
      have hgen : ∀ s : Finset (Fin K),
          Tendsto
            (fun T : ℕ ↦ ∏ a ∈ s, charFun (P.map (fun ω ↦ u.ofLp a * (W T ω).ofLp a)) t)
            atTop
            (𝓝 (∏ a ∈ s,
              Complex.exp (-(((u.ofLp a) ^ 2 * σSq a : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hterm_lim a).mul ih
      exact hgen Finset.univ
    have hrhs_eq :
        (∏ a : Fin K, Complex.exp (-(((u.ofLp a) ^ 2 * σSq a : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) =
          charFun (Measure.map id (gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin K)), u⟫
            (NNReal.mk v_u hv_u_nn))) t := by
      rw [← Complex.exp_sum, Measure.map_id, charFun_gaussianReal]
      simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_mk]
      congr 1
      have hvu_sum : v_u = ∑ a : Fin K, (u.ofLp a) ^ 2 * σSq a := by
        simp [v_u, dotProduct, Matrix.mulVec, Matrix.diagonal, sq, mul_comm, mul_left_comm]
      rw [hvu_sum]
      push_cast
      simp only [Finset.sum_mul, Finset.sum_div, zero_sub]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    exact hrhs_eq ▸ hprod_lim
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦
    WithLp.toLp 2 (fun a : Fin K ↦
      Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a))
  have hV_aem : ∀ T, AEMeasurable (V T) P := fun T ↦ by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp ?_).aemeasurable
    refine Measurable.of_eval fun a ↦ ?_
    exact (Real.continuous_sqrt.measurable.comp
        (hcast_meas.comp (measurable_pullCount (hA_meas T) a T))).mul
      ((measurable_sampleMean (hA_meas T) (hX_meas T) a T).sub measurable_const)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_dist hV_aem fun ε hε ↦ ?_
  have hcomp_diff : ∀ a : Fin K,
      Tendsto (fun T : ℕ ↦ P.real {ω | ε / (K : ℝ) ≤ |(V T ω).ofLp a - (W T ω).ofLp a|})
        atTop (𝓝 0) := by
    intro a
    have hdiff_a := tendstoInMeasure_arm_scaled_sub_det hK henv hreal (hstab a)
      hA_meas (hσ_nn a)
    simpa only [V, W, k, Real.norm_eq_abs, sub_zero] using
      (tendstoInMeasure_iff_measureReal_norm.mp hdiff_a) (ε / (K : ℝ)) (by positivity)
  have hsum_lim :
      Tendsto
        (fun T : ℕ ↦ ∑ a : Fin K, P.real {ω | ε / (K : ℝ) ≤ |(V T ω).ofLp a - (W T ω).ofLp a|})
        atTop (𝓝 0) := by
    have hgen : ∀ s : Finset (Fin K),
        Tendsto
          (fun T : ℕ ↦ ∑ a ∈ s, P.real {ω | ε / (K : ℝ) ≤ |(V T ω).ofLp a - (W T ω).ofLp a|})
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hcomp_diff a).add ih
    exact hgen Finset.univ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
  have hsub : {ω | ε ≤ dist (V T ω) (W T ω)} ⊆
      ⋃ a : Fin K, {ω | ε / (K : ℝ) ≤ |(V T ω).ofLp a - (W T ω).ofLp a|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hall
    have hdist_le : dist (V T ω) (W T ω) ≤ ∑ a : Fin K, |(V T ω).ofLp a - (W T ω).ofLp a| := by
      rw [EuclideanSpace.dist_eq]
      have hsq_le :
          ∑ a : Fin K, dist ((V T ω).ofLp a) ((W T ω).ofLp a) ^ 2 ≤
            (∑ a : Fin K, |(V T ω).ofLp a - (W T ω).ofLp a|) ^ 2 := by
        simp_rw [Real.dist_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg _
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun a _ ↦ abs_nonneg _))
    have hsum_lt : ∑ a : Fin K, |(V T ω).ofLp a - (W T ω).ofLp a| < ε := by
      calc ∑ a : Fin K, |(V T ω).ofLp a - (W T ω).ofLp a|
          < ∑ _a : Fin K, (ε / (K : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hall a
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hK).ne']
    linarith only [hω, hdist_le, hsum_lt]
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end AsymptoticNormality

end

end Papers.arxiv_2408_04595

end
