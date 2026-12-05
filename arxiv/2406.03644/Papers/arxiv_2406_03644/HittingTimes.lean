module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "On Exponential
   Convergence of Random Variables", arXiv:2406.03644, https://arxiv.org/abs/2406.03644, DOI:
   https://doi.org/10.4064/am2540-7-2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03644.ConvergenceRate

/-!
# Expected Hitting Times Under Exponential Convergence

This module formalizes the hitting-time and expected hitting-time theory from Dawid Tarłowski,
*On Exponential Convergence of Random Variables* (`arXiv:2406.03644`), analyzing the discrete
hitting times $\tau_\varepsilon = \inf\{t \in \mathbb{N} \colon X_t < \varepsilon\}$ represented by
`MeasureTheory.hittingAfter X (Set.Iio ε) 0 : Ω → WithTop ℕ`.

We establish measurability and the layer-cake tail-sum expectation formula
$\mathbb{E}[\tau] = \sum_{t \in \mathbb{N}} \mathbb{P}[\tau > t]$ for `WithTop ℕ`-valued random
variables, trajectorywise geometric envelopes and almost-sure logarithmic growth bounds controlled
by $\mathrm{ess\,sup}\,\overline{R}(X_t)$, the discrete tail-indicator process showing that
vanishing trajectory convergence rate $\overline{R}(X_t) = 0$ is compatible with
$\mathbb{E}[\tau_\varepsilon] = \infty$, finiteness of the expected tail-envelope time
$\mathbb{E}[H_R] < \infty$ whenever $\overline{R}(\mathbb{E}[X_t]) < R$, integrability of
$\tau_\varepsilon$ for every $\varepsilon > 0$ when $\overline{R}(\mathbb{E}[X_t]) < 1$, and the
logarithmic growth rate bound
$\limsup_{\varepsilon \to 0^+} \mathbb{E}[\tau_\varepsilon] / |\log \varepsilon| \le
-1 / \log A$ (with right-hand side $0$ when $A = 0$).

## Main declarations

- `Papers.arxiv_2406_03644.measurable_hittingAfter_nat`,
  `Papers.arxiv_2406_03644.lintegral_toENNReal_eq_tsum_meas_lt`: measurability of discrete-time
  `hittingAfter` and the tail-sum formula for `∫⁻ ω, ENat.toENNReal (τ ω) ∂μ`.
- `Papers.arxiv_2406_03644.ae_expConvRate_le_one_of_ae_tendsto_zero`,
  `Papers.arxiv_2406_03644.exists_measurable_envelope_of_essSup_expConvRate_lt`,
  `Papers.arxiv_2406_03644.ae_limsup_hittingAfter_div_abs_log_le_of_essSup`: almost-sure unit
  rate bound, measurable geometric envelope $X_t \le M_R R^t$, and almost-sure logarithmic
  hitting-time bound from $\mathrm{ess\,sup}\,\overline{R}(X_t)$.
- `Papers.arxiv_2406_03644.tailIndicatorProcess`,
  `Papers.arxiv_2406_03644.expConvRate_tailIndicatorProcess`,
  `Papers.arxiv_2406_03644.hittingAfter_tailIndicatorProcess`,
  `Papers.arxiv_2406_03644.tendsto_hittingAfter_tailIndicatorProcess_div_abs_log`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_tailIndicatorProcess`, and
  `exists_probMeasure_nat_lintegral_hittingAfter_tailIndicatorProcess_eq_top`:
  indicator process $1_{\mathbb{N} \setminus \{0, \dots, t\}}(n)$ with zero trajectory rate and
  heavy-tailed probability law giving $\mathbb{E}[\tau_\varepsilon] = \infty$.
- `Papers.arxiv_2406_03644.tailEnvelopeTime`,
  `Papers.arxiv_2406_03644.tailEnvelopeTime_le_iff`,
  `Papers.arxiv_2406_03644.le_pow_of_tailEnvelopeTime_le`,
  `Papers.arxiv_2406_03644.lt_tailEnvelopeTime_iff`,
  `Papers.arxiv_2406_03644.lintegral_tailEnvelopeTime_lt_top`,
  `Papers.arxiv_2406_03644.ae_tailEnvelopeTime_lt_top`: trajectory tail-envelope time
  $H_R = \inf\{t \in \mathbb{N} \colon \sup_{i \ge t} X_i / R^i \le 1\}$ and finiteness of its
  expectation when $\overline{R}(\mathbb{E}[X_t]) < R$.
- `Papers.arxiv_2406_03644.hittingAfter_le_max_tailEnvelopeTime_of_pow_lt`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_lt_top_of_expConvRate_lt_one`,
  `Papers.arxiv_2406_03644.ae_hittingAfter_lt_top_of_expConvRate_lt_one`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_div_abs_log_le`: integrability and
  asymptotic logarithmic bound for $\mathbb{E}[\tau_\varepsilon]$ when
  $\overline{R}(\mathbb{E}[X_t]) < 1$.

## Source correspondence

Corresponds to `Exponential.Tar.tex` (`arXiv:2406.03644`):
- Section 2 hitting-time definition and tail-sum expectation identity (lines 276–277, 290, 315):
  `measurable_hittingAfter_nat`, `lintegral_toENNReal_eq_tsum_meas_lt`.
- Section 2 trajectory convergence rate, random envelope $M_R$, and almost-sure hitting-time rate
  (lines 278–282):
  `ae_expConvRate_le_one_of_ae_tendsto_zero`, `exists_measurable_envelope_of_essSup_expConvRate_lt`,
  `ae_limsup_hittingAfter_div_abs_log_le_of_essSup`.
- Example 1 (lines 284–292):
  `tailIndicatorProcess`, `tailIndicatorProcess_def`, `tailIndicatorProcess_eq_zero_iff`,
  `tailIndicatorProcess_eq_one_iff`, `tailIndicatorProcess_nonneg`,
  `measurable_tailIndicatorProcess`, `expConvRate_tailIndicatorProcess`,
  `hittingAfter_tailIndicatorProcess`, `tendsto_hittingAfter_tailIndicatorProcess_div_abs_log`,
  `lintegral_hittingAfter_tailIndicatorProcess`,
  `exists_probMeasure_nat_lintegral_hittingAfter_tailIndicatorProcess_eq_top`.
- Lemma 5 (`\label{HC}`, lines 306–322):
  `tailEnvelopeTime`, `tailEnvelopeTime_def`, `measurable_tailEnvelopeTime`,
  `tailEnvelopeTime_le_iff`, `le_pow_of_tailEnvelopeTime_le`, `lt_tailEnvelopeTime_iff`,
  `lintegral_tailEnvelopeTime_lt_top`, `ae_tailEnvelopeTime_lt_top`.
- Equation (3) (`\label{E2}`, lines 185–188), Theorem 4 (`\label{T2}`, lines 298–304), and
  Equations (8)–(9) (`\label{tauH}`, lines 326–342):
  `hittingAfter_le_max_tailEnvelopeTime_of_pow_lt`,
  `lintegral_hittingAfter_lt_top_of_expConvRate_lt_one`,
  `ae_hittingAfter_lt_top_of_expConvRate_lt_one`, `limsup_lintegral_hittingAfter_div_abs_log_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03644

/-! ### Discrete hitting-time measurability and tail-sum expectation identity -/

/-- Discrete-time hitting time `hittingAfter X s n : Ω → WithTop ℕ` of a measurable set `s` by a
sequence of measurable functions `X : ℕ → Ω → β` is measurable. -/
theorem measurable_hittingAfter_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {X : ℕ → Ω → β} (hX : ∀ t, Measurable (X t)) {s : Set β} (hs : MeasurableSet s) (n : ℕ) :
    Measurable (hittingAfter X s n) := by
  refine measurable_of_Iic fun i ↦ ?_
  cases i with
  | top => simp
  | coe m =>
    have hset : hittingAfter X s n ⁻¹' Set.Iic (WithTop.some m) =
        ⋃ j ∈ Set.Icc n m, X j ⁻¹' s := by
      ext ω
      simp only [mem_preimage, mem_Iic, hittingAfter_le_iff, mem_iUnion, exists_prop]
    change MeasurableSet (hittingAfter X s n ⁻¹' Set.Iic (WithTop.some m))
    rw [hset]
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hX j) hs

/-- Evaluation of `ENat.toENNReal` on a natural number cast in `WithTop ℕ`. -/
private theorem toENNReal_natCast_withTop (n : ℕ) :
    ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) := by
  rfl

/-- Measurability of `ENat.toENNReal` with respect to `WithTop.instMeasurableSpace`. -/
private theorem measurable_toENNReal_withTop :
    Measurable (fun z : WithTop ℕ ↦ ENat.toENNReal z) :=
  WithTop.measurable_of_measurable_comp_coe (measurable_of_countable _)

/-- Pointwise series representation of `ENat.toENNReal z` as `∑_{t ∈ ℕ} 1_{t < z}`. -/
private theorem toENNReal_eq_tsum_ite_lt (z : WithTop ℕ) :
    ENat.toENNReal z = ∑' t : ℕ, if (t : WithTop ℕ) < z then (1 : ℝ≥0∞) else 0 := by
  cases z with
  | top =>
    have h1 : (fun t : ℕ ↦ if (t : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
        fun _ ↦ 1 := by
      ext t
      exact ite_eq_left (WithTop.coe_lt_top t)
    change (⊤ : ℝ≥0∞) = _
    rw [h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe k =>
    have hfin : (∑' t : ℕ, if (t : WithTop ℕ) < WithTop.some k then (1 : ℝ≥0∞) else 0) =
        ∑ t ∈ Finset.range k,
          (if (t : WithTop ℕ) < WithTop.some k then (1 : ℝ≥0∞) else 0) := by
      refine tsum_eq_sum fun t ht ↦ ?_
      rw [Finset.mem_range, not_lt] at ht
      rw [← Nat.cast_withTop]
      exact ite_eq_right (not_lt.mpr (WithTop.coe_le_coe.mpr ht))
    change (k : ℝ≥0∞) = _
    rw [hfin]
    have hsum : (∑ t ∈ Finset.range k,
        (if (t : WithTop ℕ) < WithTop.some k then (1 : ℝ≥0∞) else 0)) =
        ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [← Nat.cast_withTop]
      exact ite_eq_left (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp ht))
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_one]

/-- Layer-cake tail-sum formula for the Lebesgue integral of a measurable `WithTop ℕ`-valued
function `τ`: `∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' t : ℕ, μ {ω | (t : WithTop ℕ) < τ ω}`. -/
theorem lintegral_toENNReal_eq_tsum_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' t : ℕ, μ {ω | (t : WithTop ℕ) < τ ω} := by
  have hmeas_set : ∀ t : ℕ, MeasurableSet {ω | (t : WithTop ℕ) < τ ω} := fun t ↦
    measurableSet_lt measurable_const hτ
  set ind : ℕ → Ω → ℝ≥0∞ := fun t ↦ ({ω' | (t : WithTop ℕ) < τ ω'}).indicator (fun _ ↦ 1)
  have hcongr : (fun ω ↦ ENat.toENNReal (τ ω)) = fun ω ↦ ∑' t : ℕ, ind t ω := by
    ext ω
    rw [toENNReal_eq_tsum_ite_lt (τ ω)]
    refine tsum_congr fun t ↦ ?_
    by_cases ht : (t : WithTop ℕ) < τ ω
    · simp [ind, Set.indicator_of_mem, ht]
    · simp [ind, Set.indicator_of_notMem, ht]
  rw [hcongr, lintegral_tsum fun t ↦ (measurable_const.indicator (hmeas_set t)).aemeasurable]
  exact tsum_congr fun t ↦ lintegral_indicator_one (hmeas_set t)

/-! ### Almost-sure trajectory envelopes and trajectory hitting-time rate -/

/-- If a sequence of nonnegative real functions `X_t` converges to `0` almost everywhere with
respect to `μ`, then its trajectorywise exponential convergence rate is at most `1` almost
everywhere. -/
theorem ae_expConvRate_le_one_of_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hX_zero : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) ≤ 1 :=
  hX_zero.mono fun ω hω ↦ expConvRate_le_one_of_tendsto_zero (fun t ↦ hX_nonneg t ω) hω

/-- If the essential supremum of the trajectorywise exponential convergence rate of nonnegative
measurable real functions `X_t` is strictly below `R`, then there exists a nonnegative measurable
function `M : Ω → ℝ` such that `X_t(ω) ≤ M(ω) * R^t` for all `t ∈ ℕ` almost everywhere. -/
theorem exists_measurable_envelope_of_essSup_expConvRate_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_nonneg : ∀ t ω, 0 ≤ X t ω) {R : ℝ}
    (hR : essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ < ENNReal.ofReal R) :
    ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ ∀ᵐ ω ∂μ, ∀ t : ℕ, X t ω ≤ M ω * R ^ t := by
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (zero_le.trans_lt hR)
  set M_enn : Ω → ℝ≥0∞ := fun ω ↦ ⨆ i : ℕ, ENNReal.ofReal (X i ω / R ^ i)
  have hM_enn_meas : Measurable M_enn :=
    Measurable.iSup fun i ↦ ((hX_meas i).div_const (R ^ i)).ennreal_ofReal
  refine ⟨fun ω ↦ (M_enn ω).toReal, hM_enn_meas.ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ENNReal.ae_le_essSup
    (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω)))] with ω hω
  have hrate_lt : expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) < ENNReal.ofReal R :=
    hω.trans_lt hR
  obtain ⟨⟨B, hB⟩, -⟩ :=
    bddAbove_and_le_sSup_mul_pow_of_expConvRate_lt (fun t ↦ hX_nonneg t ω) hrate_lt
  have hM_le : M_enn ω ≤ ENNReal.ofReal B :=
    iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hB ⟨i, rfl⟩)
  have hM_ne_top : M_enn ω ≠ ⊤ := (hM_le.trans_lt ENNReal.ofReal_lt_top).ne
  intro t
  have hle_enn : ENNReal.ofReal (X t ω / R ^ t) ≤ M_enn ω :=
    le_iSup (fun i : ℕ ↦ ENNReal.ofReal (X i ω / R ^ i)) t
  have hdiv_le : X t ω / R ^ t ≤ (M_enn ω).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hM_ne_top).mp hle_enn
  exact (div_le_iff₀ (pow_pos hR_pos t)).mp hdiv_le

/-- When the essential supremum `C` of the trajectorywise exponential convergence rate of
nonnegative functions `X_t` satisfies `0 < C < 1`, the hitting times
`τ_ε = hittingAfter X (Set.Iio ε) 0` satisfy `limsup_{ε → 0^+} τ_ε / |log ε| ≤ |log C|⁻¹` almost
everywhere. -/
theorem ae_limsup_hittingAfter_div_abs_log_le_of_essSup {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hC0 : 0 < essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ)
    (hC1 : essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ < 1) :
    ∀ᵐ ω ∂μ,
      limsup (fun ε : ℝ ↦
          ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) / (ENNReal.ofReal ε).log.abs)
        (𝓝[>] 0) ≤
        (essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ).log.abs⁻¹ := by
  set C_enn := essSup (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω))) μ
  have hC_ne_top : C_enn ≠ ⊤ := (hC1.trans ENNReal.one_lt_top).ne
  set C : ℝ := C_enn.toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hC0.ne' hC_ne_top
  have hC_lt_one : C < 1 := by
    simpa [C] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hC1
  have hC_eq : ENNReal.ofReal C = C_enn := ENNReal.ofReal_toReal hC_ne_top
  filter_upwards [ENNReal.ae_le_essSup
    (fun ω ↦ expConvRate (fun t ↦ ENNReal.ofReal (X t ω)))] with ω hω
  change expConvRate (fun t ↦ ENNReal.ofReal (X t ω)) ≤ C_enn at hω
  rw [← hC_eq] at hω ⊢
  exact limsup_hittingAfter_div_abs_log_le (fun t ↦ hX_nonneg t ω) hC_pos hC_lt_one hω

/-! ### Discrete tail-indicator process with zero trajectory rate and infinite mean hitting time -/

/-- Discrete tail-indicator process `X_t(n) = 1` for `t < n` and `0` for `n ≤ t`, representing the
indicator function of `ℕ \ {0, ..., t}` on the sample space `ℕ`. -/
def tailIndicatorProcess (t n : ℕ) : ℝ :=
  if t < n then 1 else 0

/-- Unfolded formula for `tailIndicatorProcess`. -/
theorem tailIndicatorProcess_def (t n : ℕ) :
    tailIndicatorProcess t n = if t < n then 1 else 0 := by
  rfl

@[simp]
theorem tailIndicatorProcess_eq_zero_iff {t n : ℕ} :
    tailIndicatorProcess t n = 0 ↔ n ≤ t := by
  rw [tailIndicatorProcess_def]
  split_ifs with h
  · simp [Nat.not_le_of_gt h]
  · simp [Nat.le_of_not_lt h]

@[simp]
theorem tailIndicatorProcess_eq_one_iff {t n : ℕ} :
    tailIndicatorProcess t n = 1 ↔ t < n := by
  rw [tailIndicatorProcess_def]
  split_ifs with h <;> simp [h]

@[simp]
theorem tailIndicatorProcess_nonneg (t n : ℕ) : 0 ≤ tailIndicatorProcess t n := by
  rw [tailIndicatorProcess_def]
  split_ifs <;> norm_num

/-- Each time slice `tailIndicatorProcess t : ℕ → ℝ` is measurable. -/
theorem measurable_tailIndicatorProcess (t : ℕ) : Measurable (tailIndicatorProcess t) :=
  measurable_of_countable _

@[simp]
theorem expConvRate_tailIndicatorProcess (n : ℕ) :
    expConvRate (fun t ↦ ENNReal.ofReal (tailIndicatorProcess t n)) = 0 := by
  have hev : (fun t ↦ ENNReal.ofReal (tailIndicatorProcess t n)) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop n] with t ht
    rw [tailIndicatorProcess_eq_zero_iff.mpr ht, ENNReal.ofReal_zero]
  rw [expConvRate_congr hev, expConvRate_const_zero]

/-- For every threshold `ε ∈ (0, 1]` and sample point `n : ℕ`, the hitting time of `Set.Iio ε` by
`tailIndicatorProcess` equals `n`. -/
theorem hittingAfter_tailIndicatorProcess {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n = n := by
  refine le_antisymm ?_ ?_
  · rw [Nat.cast_withTop]
    refine hittingAfter_le_of_mem (Nat.zero_le n) ?_
    simpa [tailIndicatorProcess_eq_zero_iff.mpr le_rfl] using hε0
  · rw [← not_lt, Nat.cast_withTop, hittingAfter_lt_iff]
    rintro ⟨j, ⟨-, hjn⟩, hj_lt⟩
    rw [Set.mem_Iio, tailIndicatorProcess_eq_one_iff.mpr hjn] at hj_lt
    exact not_lt_of_ge hε1 hj_lt

/-- Along every trajectory `n : ℕ`, the scaled hitting time `τ_ε(n) / |log ε|` of
`tailIndicatorProcess` tends to `0` as `ε → 0^+`. -/
theorem tendsto_hittingAfter_tailIndicatorProcess_div_abs_log (n : ℕ) :
    Tendsto (fun ε : ℝ ↦
        ENat.toENNReal (hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ (n : ℝ) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hofReal : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((n : ℝ) / (-Real.log ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  rw [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hneg_pos : 0 < -Real.log ε := neg_pos.mpr hlog_neg
  have habs : (ENNReal.ofReal ε).log.abs = ENNReal.ofReal (-Real.log ε) := by
    rw [ENNReal.log_ofReal_of_pos hε0, EReal.abs_def, abs_of_neg hlog_neg]
  rw [hittingAfter_tailIndicatorProcess hε0 hε1.le n, toENNReal_natCast_withTop, habs,
    ENNReal.ofReal_div_of_pos hneg_pos, ENNReal.ofReal_natCast]

/-- For any measure `ℙ` on `ℕ` and threshold `ε ∈ (0, 1]`, the expected hitting time of
`tailIndicatorProcess` expands as the iterated tail sum `∑_{t ∈ ℕ} ∑_{n > t} ℙ {n}`. -/
theorem lintegral_hittingAfter_tailIndicatorProcess (ℙ : Measure ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ n, ENat.toENNReal (hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n) ∂ℙ =
      ∑' t : ℕ, ∑' n : {k : ℕ // t < k}, ℙ {(n : ℕ)} := by
  rw [lintegral_toENNReal_eq_tsum_meas_lt ℙ
    (measurable_hittingAfter_nat measurable_tailIndicatorProcess measurableSet_Iio 0)]
  refine tsum_congr fun t ↦ ?_
  have hset : {n : ℕ | (t : WithTop ℕ) < hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n} =
      ⋃ n : {k : ℕ // t < k}, {(n : ℕ)} := by
    ext k
    simp only [mem_ofPred_eq, hittingAfter_tailIndicatorProcess hε0 hε1 k, Nat.cast_lt,
      mem_iUnion, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨m, hm, hkm⟩ ↦ hkm ▸ hm⟩
  rw [hset, measure_iUnion]
  · intro a b hab
    exact Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
  · exact fun _ ↦ measurableSet_singleton _

/-- There exists a probability measure `ℙ` on `ℕ` under which the expected hitting time of
`tailIndicatorProcess` is `⊤` for every threshold `ε ∈ (0, 1]`, even though every trajectory has
exponential convergence rate `0`. -/
theorem exists_probMeasure_nat_lintegral_hittingAfter_tailIndicatorProcess_eq_top :
    ∃ ℙ : Measure ℕ, IsProbabilityMeasure ℙ ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∫⁻ n, ENat.toENNReal (hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n) ∂ℙ = ⊤ := by
  set μ_k : ℕ → Measure ℕ := fun k ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (2 ^ k)
  set ℙ : Measure ℕ := Measure.sum μ_k
  have hhalf_ne_zero : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hhalf_ne_top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hsub_half : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have htwo : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
      simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
    nth_rw 1 [htwo]
    exact ENNReal.add_sub_cancel_right hhalf_ne_top
  have hprob : IsProbabilityMeasure ℙ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : (fun k : ℕ ↦ μ_k k Set.univ) = fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
      ext k
      simp [μ_k, pow_succ']
    rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub_half,
      ENNReal.mul_inv_cancel hhalf_ne_zero hhalf_ne_top]
  refine ⟨ℙ, hprob, fun ε hε ↦ ?_⟩
  have hcongr : (fun n : ℕ ↦ ENat.toENNReal (hittingAfter tailIndicatorProcess (Set.Iio ε) 0 n)) =
      fun n : ℕ ↦ (n : ℝ≥0∞) := by
    ext n
    rw [hittingAfter_tailIndicatorProcess hε.1 hε.2 n, toENNReal_natCast_withTop]
  rw [hcongr, lintegral_sum_measure]
  have hterm : (fun k : ℕ ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ_k k) = fun _ : ℕ ↦ (2 : ℝ≥0∞)⁻¹ := by
    ext k
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  rw [hterm, ENNReal.tsum_const_eq_top_of_ne_zero hhalf_ne_zero]

/-! ### Tail-envelope time and finiteness of its expectation -/

/-- First time `t ∈ ℕ` from which `sup_{i ≥ t} X_i / R^i ≤ 1` holds along a trajectory. -/
noncomputable def tailEnvelopeTime {Ω : Type*} (X : ℕ → Ω → ℝ) (R : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (fun t ω ↦ ⨆ i : {i : ℕ // t ≤ i}, ENNReal.ofReal (X i ω / R ^ (i : ℕ)))
    (Set.Iic 1) 0

/-- Unfolded formula for `tailEnvelopeTime`. -/
theorem tailEnvelopeTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (R : ℝ) :
    tailEnvelopeTime X R =
      hittingAfter (fun t ω ↦ ⨆ i : {i : ℕ // t ≤ i}, ENNReal.ofReal (X i ω / R ^ (i : ℕ)))
        (Set.Iic 1) 0 := by
  rfl

/-- For measurable random variables `X_t`, the trajectory tail-envelope time `tailEnvelopeTime X R`
is measurable. -/
theorem measurable_tailEnvelopeTime {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (R : ℝ) :
    Measurable (tailEnvelopeTime X R) := by
  rw [tailEnvelopeTime_def]
  refine measurable_hittingAfter_nat (fun t ↦ ?_) measurableSet_Iic 0
  exact Measurable.iSup fun i ↦ ((hX_meas i).div_const (R ^ (i : ℕ))).ennreal_ofReal

/-- Sublevel characterization of `tailEnvelopeTime`: for `R > 0`, `tailEnvelopeTime X R ω ≤ t`
holds if and only if `X_i(ω) ≤ R^i` for every `i ≥ t`. -/
theorem tailEnvelopeTime_le_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 < R)
    {t : ℕ} {ω : Ω} :
    tailEnvelopeTime X R ω ≤ (t : WithTop ℕ) ↔ ∀ i ≥ t, X i ω ≤ R ^ i := by
  rw [tailEnvelopeTime_def, Nat.cast_withTop, hittingAfter_le_iff]
  constructor
  · rintro ⟨j, ⟨-, hjt⟩, hj_mem⟩ i hit
    have hle_one : ENNReal.ofReal (X i ω / R ^ i) ≤ 1 :=
      (le_iSup (fun k : {k : ℕ // j ≤ k} ↦ ENNReal.ofReal (X k ω / R ^ (k : ℕ)))
        ⟨i, hjt.trans hit⟩).trans (Set.mem_Iic.mp hj_mem)
    exact (div_le_one (pow_pos hR i)).mp (ENNReal.ofReal_le_one.mp hle_one)
  · intro hall
    refine ⟨t, ⟨Nat.zero_le t, le_rfl⟩, Set.mem_Iic.mpr (iSup_le fun i ↦ ?_)⟩
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (pow_pos hR i)).mpr (hall i i.2))

/-- If `tailEnvelopeTime X R ω ≤ t` and `R > 0`, then `X_t(ω) ≤ R^t`. -/
theorem le_pow_of_tailEnvelopeTime_le {Ω : Type*} {X : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 < R)
    {t : ℕ} {ω : Ω} (ht : tailEnvelopeTime X R ω ≤ (t : WithTop ℕ)) :
    X t ω ≤ R ^ t :=
  (tailEnvelopeTime_le_iff hR).mp ht t le_rfl

/-- Strict superlevel characterization of `tailEnvelopeTime`: for `R > 0`,
`t < tailEnvelopeTime X R ω` holds if and only if `R^i < X_i(ω)` for some `i ≥ t`. -/
theorem lt_tailEnvelopeTime_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 < R)
    {t : ℕ} {ω : Ω} :
    (t : WithTop ℕ) < tailEnvelopeTime X R ω ↔ ∃ i ≥ t, R ^ i < X i ω := by
  rw [← not_le, tailEnvelopeTime_le_iff hR]
  push Not
  rfl

/-- Equivalence between `ℕ` and `{t : ℕ // T ≤ t}` given by `k ↦ k + T`. -/
private def natAddRightEquivSubtypeGe (T : ℕ) : ℕ ≃ {t : ℕ // T ≤ t} where
  toFun k := ⟨k + T, Nat.le_add_left T k⟩
  invFun t := (t : ℕ) - T
  left_inv k := Nat.add_sub_cancel k T
  right_inv t := Subtype.ext (Nat.sub_add_cancel t.2)

/-- Splitting `∑' t : ℕ, f t` in `ℝ≥0∞` into the initial finite sum up to `T` plus the tail. -/
private theorem ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (T : ℕ) :
    (∑ t ∈ Finset.range T, f t) + (∑' k : ℕ, f (k + T)) = ∑' t : ℕ, f t :=
  (CompleteLattice.summable (f := fun k ↦ f (k + T))).sum_add_tsum_nat_add'

/-- Whenever the exponential convergence rate of the expectations `E[X_t]` of nonnegative
measurable random variables on a probability space is strictly less than `R`, the tail-envelope
time `tailEnvelopeTime X R` has finite expectation. -/
theorem lintegral_tailEnvelopeTime_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    {R : ℝ} (hR : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) < ENNReal.ofReal R) :
    (∫⁻ ω, ENat.toENNReal (tailEnvelopeTime X R ω) ∂ℙ) < ⊤ := by
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (zero_le.trans_lt hR)
  have hR_ne_zero : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR_pos).ne'
  rw [lintegral_toENNReal_eq_tsum_meas_lt ℙ (measurable_tailEnvelopeTime hX_meas R)]
  obtain ⟨T, hT_lt⟩ := exists_tsum_tail_div_pow_lt_top_of_expConvRate_lt hR
  have hmarkov : ∀ i : ℕ,
      ℙ {ω | R ^ i < X i ω} ≤
        (∫⁻ ω, ENNReal.ofReal (X i ω) ∂ℙ) / ENNReal.ofReal R ^ i := by
    intro i
    have hsub : {ω | R ^ i < X i ω} ⊆ {ω | R ^ i ≤ X i ω} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    have hset : {ω | R ^ i ≤ X i ω} = {ω | ENNReal.ofReal (R ^ i) ≤ ENNReal.ofReal (X i ω)} := by
      ext ω
      exact (ENNReal.ofReal_le_ofReal_iff (hX_nonneg i ω)).symm
    have hmul : ENNReal.ofReal R ^ i * ℙ {ω | R ^ i < X i ω} ≤
        ∫⁻ ω, ENNReal.ofReal (X i ω) ∂ℙ := by
      calc
        ENNReal.ofReal R ^ i * ℙ {ω | R ^ i < X i ω}
            ≤ ENNReal.ofReal (R ^ i) * ℙ {ω | R ^ i ≤ X i ω} := by
              rw [ENNReal.ofReal_pow hR_pos.le i]
              exact mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ ω, ENNReal.ofReal (X i ω) ∂ℙ := by
              rw [hset]
              exact mul_meas_ge_le_lintegral (hX_meas i).ennreal_ofReal _
    exact (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero i hR_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr (by simpa [mul_comm] using hmul)
  have hf_tail : ∀ t : ℕ,
      ℙ {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω} ≤
        ∑' i : {i : ℕ // t ≤ i},
          (∫⁻ ω, ENNReal.ofReal (X i ω) ∂ℙ) / ENNReal.ofReal R ^ (i : ℕ) := by
    intro t
    have hset : {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω} =
        ⋃ i : {i : ℕ // t ≤ i}, {ω | R ^ (i : ℕ) < X i ω} := by
      ext ω
      simp only [mem_ofPred_eq, lt_tailEnvelopeTime_iff hR_pos, mem_iUnion, Subtype.exists,
        exists_prop]
    calc
      ℙ {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω}
          = ℙ (⋃ i : {i : ℕ // t ≤ i}, {ω | R ^ (i : ℕ) < X i ω}) := by rw [hset]
      _ ≤ ∑' i : {i : ℕ // t ≤ i}, ℙ {ω | R ^ (i : ℕ) < X i ω} := measure_iUnion_le _
      _ ≤ ∑' i : {i : ℕ // t ≤ i},
            (∫⁻ ω, ENNReal.ofReal (X i ω) ∂ℙ) / ENNReal.ofReal R ^ (i : ℕ) :=
            tsum_le_tsum fun i ↦ hmarkov i
  rw [← ennreal_sum_add_tsum_nat_add
    (fun t ↦ ℙ {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω}) T]
  have hinit_lt :
      (∑ t ∈ Finset.range T, ℙ {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω}) < ⊤ := by
    have hle : (∑ t ∈ Finset.range T, ℙ {ω | (t : WithTop ℕ) < tailEnvelopeTime X R ω}) ≤
        ∑ _t ∈ Finset.range T, (1 : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    refine hle.trans_lt ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_one]
    exact ENNReal.natCast_lt_top T
  have htail_lt :
      (∑' k : ℕ, ℙ {ω | ((k + T : ℕ) : WithTop ℕ) < tailEnvelopeTime X R ω}) < ⊤ := by
    have heq : (∑' k : ℕ, ℙ {ω | ((k + T : ℕ) : WithTop ℕ) < tailEnvelopeTime X R ω}) =
        ∑' t : {t : ℕ // T ≤ t},
          ℙ {ω | ((t : ℕ) : WithTop ℕ) < tailEnvelopeTime X R ω} :=
      (natAddRightEquivSubtypeGe T).tsum_eq
        (fun t : {t : ℕ // T ≤ t} ↦ ℙ {ω | ((t : ℕ) : WithTop ℕ) < tailEnvelopeTime X R ω})
    rw [heq]
    exact (tsum_le_tsum fun t : {t : ℕ // T ≤ t} ↦ hf_tail t).trans_lt hT_lt
  exact ENNReal.add_lt_top.mpr ⟨hinit_lt, htail_lt⟩

/-- Under `expConvRate (E[X_t]) < R` on a probability space, `tailEnvelopeTime X R` is almost
surely finite. -/
theorem ae_tailEnvelopeTime_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    {R : ℝ} (hR : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) < ENNReal.ofReal R) :
    ∀ᵐ ω ∂ℙ, tailEnvelopeTime X R ω < ⊤ := by
  have hmeas : Measurable (fun ω ↦ ENat.toENNReal (tailEnvelopeTime X R ω)) :=
    measurable_toENNReal_withTop.comp (measurable_tailEnvelopeTime hX_meas R)
  filter_upwards [ae_lt_top hmeas (lintegral_tailEnvelopeTime_lt_top ℙ hX_meas hX_nonneg hR).ne]
    with ω hω
  exact ENat.toENNReal_lt_top.mp hω

/-! ### Integrability and logarithmic growth bound for expected hitting times -/

/-- Pathwise bound comparing `hittingAfter X (Set.Iio ε) 0 ω` against `tailEnvelopeTime X C ω`
and any deterministic index `K : ℕ` satisfying `C^K < ε` when `C ∈ (0, 1]`. -/
theorem hittingAfter_le_max_tailEnvelopeTime_of_pow_lt {Ω : Type*}
    (X : ℕ → Ω → ℝ) {C ε : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1)
    {K : ℕ} (hCK : C ^ K < ε) (ω : Ω) :
    hittingAfter X (Set.Iio ε) 0 ω ≤ max (tailEnvelopeTime X C ω) (K : WithTop ℕ) := by
  cases hH : tailEnvelopeTime X C ω with
  | top => simp
  | coe h =>
    have hhit : hittingAfter X (Set.Iio ε) 0 ω ≤ WithTop.some (max h K) := by
      refine hittingAfter_le_of_mem (Nat.zero_le (max h K)) ?_
      have hH_le : tailEnvelopeTime X C ω ≤ ((max h K : ℕ) : WithTop ℕ) := by
        rw [hH, Nat.cast_withTop]
        exact WithTop.coe_le_coe.mpr (le_max_left h K)
      have hX_le : X (max h K) ω ≤ C ^ max h K := le_pow_of_tailEnvelopeTime_le hC0 hH_le
      have hpow_le : C ^ max h K ≤ C ^ K :=
        pow_le_pow_of_le_one hC0.le hC1 (le_max_right h K)
      exact (hX_le.trans hpow_le).trans_lt hCK
    refine hhit.trans ?_
    rw [Nat.cast_withTop]
    rcases max_choice h K with heq | heq
    · rw [heq]
      exact le_max_left _ _
    · rw [heq]
      exact le_max_right _ _

/-- Helper converting `a ≤ max b (K : WithTop ℕ)` into `ENat.toENNReal a ≤ ENat.toENNReal b + K`. -/
private theorem toENNReal_le_add_of_le_max {a b : WithTop ℕ} {K : ℕ}
    (h : a ≤ max b (K : WithTop ℕ)) :
    ENat.toENNReal a ≤ ENat.toENNReal b + (K : ℝ≥0∞) := by
  cases b with
  | top =>
    change ENat.toENNReal a ≤ (⊤ : ℝ≥0∞) + (K : ℝ≥0∞)
    simp
  | coe m =>
    rw [Nat.cast_withTop] at h
    cases a with
    | top =>
      exact absurd h (not_le_of_gt (max_lt (WithTop.coe_lt_top m) (WithTop.coe_lt_top K)))
    | coe j =>
      change (j : ℝ≥0∞) ≤ (m : ℝ≥0∞) + (K : ℝ≥0∞)
      rcases le_max_iff.mp h with hjm | hjK
      · exact (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hjm)).trans le_self_add
      · exact (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hjK)).trans le_add_self

/-- Expected hitting-time upper bound from `tailEnvelopeTime X C` and any `K : ℕ` with `C^K < ε`
on a probability space. -/
private theorem lintegral_hittingAfter_le_lintegral_tailEnvelopeTime_add {Ω : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (X : ℕ → Ω → ℝ) {C ε : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) {K : ℕ} (hCK : C ^ K < ε) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ) ≤
      (∫⁻ ω, ENat.toENNReal (tailEnvelopeTime X C ω) ∂ℙ) + (K : ℝ≥0∞) := by
  have hpt : ∀ ω : Ω,
      ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ≤
        ENat.toENNReal (tailEnvelopeTime X C ω) + (K : ℝ≥0∞) := fun ω ↦
    toENNReal_le_add_of_le_max (hittingAfter_le_max_tailEnvelopeTime_of_pow_lt X hC0 hC1 hCK ω)
  calc
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ)
        ≤ ∫⁻ ω, (ENat.toENNReal (tailEnvelopeTime X C ω) + (K : ℝ≥0∞)) ∂ℙ := lintegral_mono hpt
    _ = (∫⁻ ω, ENat.toENNReal (tailEnvelopeTime X C ω) ∂ℙ) + (K : ℝ≥0∞) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- If the exponential convergence rate of the expectations `E[X_t]` is strictly less than `1` on a
probability space, then the hitting time `τ_ε = hittingAfter X (Set.Iio ε) 0` has finite
expectation for every threshold `ε > 0`. -/
theorem lintegral_hittingAfter_lt_top_of_expConvRate_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ) < ⊤ := by
  set A := expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ)
  have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between (max_lt hA hhalf_lt)
  have hc_ne_top : c ≠ ⊤ := (hc_lt.trans ENNReal.one_lt_top).ne
  have hhalf_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hc_pos : 0 < c := hhalf_pos.trans ((le_max_right A (2 : ℝ≥0∞)⁻¹).trans_lt hc_gt)
  set C : ℝ := c.toReal
  have hC0 : 0 < C := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  have hC1 : C < 1 := by
    simpa [C] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hc_lt
  have hAC : A < ENNReal.ofReal C := by
    rw [ENNReal.ofReal_toReal hc_ne_top]
    exact (le_max_left A (2 : ℝ≥0∞)⁻¹).trans_lt hc_gt
  have htend : Tendsto (fun k : ℕ ↦ C ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1
  obtain ⟨K, hCK⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  exact (lintegral_hittingAfter_le_lintegral_tailEnvelopeTime_add ℙ X hC0 hC1.le hCK).trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨lintegral_tailEnvelopeTime_lt_top ℙ hX_meas hX_nonneg hAC, ENNReal.natCast_lt_top K⟩)

/-- Under `expConvRate (E[X_t]) < 1` on a probability space, the hitting time
`hittingAfter X (Set.Iio ε) 0` is almost surely finite for every `ε > 0`. -/
theorem ae_hittingAfter_lt_top_of_expConvRate_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂ℙ, hittingAfter X (Set.Iio ε) 0 ω < ⊤ := by
  have hmeas : Measurable (fun ω ↦ ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω)) :=
    measurable_toENNReal_withTop.comp (measurable_hittingAfter_nat hX_meas measurableSet_Iio 0)
  filter_upwards [ae_lt_top hmeas
    (lintegral_hittingAfter_lt_top_of_expConvRate_lt_one ℙ hX_meas hX_nonneg hA hε).ne] with ω hω
  exact ENat.toENNReal_lt_top.mp hω

/-- If the exponential convergence rate `A = expConvRate (E[X_t])` of the expectations of
nonnegative measurable random variables on a probability space satisfies `A < 1`, then the expected
hitting times `E[τ_ε]` of `Set.Iio ε` satisfy
`limsup_{ε → 0^+} E[τ_ε] / |log ε| ≤ |log A|⁻¹` (with right-hand side `0` when `A = 0` and
`-1 / log A` when `0 < A < 1`). -/
theorem limsup_lintegral_hittingAfter_div_abs_log_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ) < 1) :
    limsup (fun ε : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ)).log.abs⁻¹ := by
  set A := expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂ℙ)
  set f : ℝ → ℝ≥0∞ := fun ε ↦
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ) / (ENNReal.ofReal ε).log.abs
  have hA_ne_top : A ≠ ⊤ := (hA.trans ENNReal.one_lt_top).ne
  set a : ℝ := A.toReal
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have ha_lt_one : a < 1 := by
    simpa [a] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hA
  have ha_eq : ENNReal.ofReal a = A := ENNReal.ofReal_toReal hA_ne_top
  have hfor_C : ∀ C ∈ Set.Ioo a 1, limsup f (𝓝[>] 0) ≤ ENNReal.ofReal ((-Real.log C)⁻¹) := by
    rintro C ⟨haC, hC1⟩
    have hC0 : 0 < C := ha_nonneg.trans_lt haC
    have hlogC_neg : Real.log C < 0 := Real.log_neg hC0 hC1
    have hneg_logC_pos : 0 < -Real.log C := neg_pos.mpr hlogC_neg
    have hAC : A < ENNReal.ofReal C := by
      rw [← ha_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hC0).mpr haC
    set H : ℝ≥0∞ := ∫⁻ ω, ENat.toENNReal (tailEnvelopeTime X C ω) ∂ℙ
    have hH_ne_top : H ≠ ⊤ := (lintegral_tailEnvelopeTime_lt_top ℙ hX_meas hX_nonneg hAC).ne
    set g : ℝ → ℝ≥0∞ := fun ε ↦
      ENNReal.ofReal ((-Real.log C)⁻¹ + (H.toReal + 1) / (-Real.log ε))
    have hev_fg : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε ≤ g ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
      have hneg_logε_pos : 0 < -Real.log ε := neg_pos.mpr hlogε_neg
      set u : ℝ := (-Real.log ε) / (-Real.log C)
      have hu_nonneg : 0 ≤ u := div_nonneg hneg_logε_pos.le hneg_logC_pos.le
      set K : ℕ := ⌊u⌋₊ + 1
      have hu_lt_K : u < (K : ℝ) := by
        simpa [K] using Nat.lt_floor_add_one u
      have hCK : C ^ K < ε := by
        have hmul : -Real.log ε < (K : ℝ) * (-Real.log C) :=
          (div_lt_iff₀ hneg_logC_pos).mp hu_lt_K
        calc
          C ^ K = Real.exp ((K : ℝ) * Real.log C) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hC0, mul_comm]
          _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
          _ = ε := Real.exp_log hε0
      have hlint_le : (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iio ε) 0 ω) ∂ℙ) ≤
          ENNReal.ofReal (H.toReal + (K : ℝ)) := by
        refine (lintegral_hittingAfter_le_lintegral_tailEnvelopeTime_add ℙ X hC0 hC1.le
          hCK).trans_eq ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg K.cast_nonneg,
          ENNReal.ofReal_toReal hH_ne_top, ENNReal.ofReal_natCast]
      have habs_ε : (ENNReal.ofReal ε).log.abs = ENNReal.ofReal (-Real.log ε) := by
        rw [ENNReal.log_ofReal_of_pos hε0, EReal.abs_def, abs_of_neg hlogε_neg]
      have hK_le : (K : ℝ) ≤ u + 1 := by
        have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nonneg
        have hK_cast : (K : ℝ) = (⌊u⌋₊ : ℝ) + 1 := by exact_mod_cast rfl
        linarith
      have hnum_le : H.toReal + (K : ℝ) ≤ H.toReal + (u + 1) := by gcongr
      have hdiv_real : (H.toReal + (K : ℝ)) / (-Real.log ε) ≤
          (-Real.log C)⁻¹ + (H.toReal + 1) / (-Real.log ε) := by
        refine (div_le_div_of_nonneg_right hnum_le hneg_logε_pos.le).trans_eq ?_
        have hsplit : H.toReal + (u + 1) = u + (H.toReal + 1) := by ring
        rw [hsplit, add_div]
        congr 1
        dsimp [u]
        rw [div_right_comm, div_self hneg_logε_pos.ne', one_div]
      calc
        f ε ≤ ENNReal.ofReal (H.toReal + (K : ℝ)) / ENNReal.ofReal (-Real.log ε) := by
          dsimp [f]
          rw [habs_ε]
          exact ENNReal.div_le_div_right hlint_le _
        _ = ENNReal.ofReal ((H.toReal + (K : ℝ)) / (-Real.log ε)) :=
          (ENNReal.ofReal_div_of_pos hneg_logε_pos).symm
        _ ≤ g ε := ENNReal.ofReal_le_ofReal hdiv_real
    have htend_g : Tendsto g (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((-Real.log C)⁻¹))) := by
      have hdiv_zero : Tendsto (fun ε : ℝ ↦ (H.toReal + 1) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      have hadd : Tendsto (fun ε : ℝ ↦ (-Real.log C)⁻¹ + (H.toReal + 1) / (-Real.log ε))
          (𝓝[>] 0) (𝓝 ((-Real.log C)⁻¹)) := by
        simpa using tendsto_const_nhds.add hdiv_zero
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    exact (limsup_le_limsup hev_fg).trans_eq htend_g.limsup_eq
  by_cases ha0 : a = 0
  · have hA0 : A = 0 := by
      rw [← ha_eq, ha0, ENNReal.ofReal_zero]
    have hrhs : A.log.abs⁻¹ = 0 := by
      simp [hA0]
    rw [hrhs]
    have hinv : Tendsto (fun C : ℝ ↦ (-Real.log C)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have htend_0 : Tendsto (fun C : ℝ ↦ ENNReal.ofReal ((-Real.log C)⁻¹))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
    rw [ENNReal.ofReal_zero] at htend_0
    rw [ha0] at hfor_C
    exact ge_of_tendsto htend_0 (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hfor_C)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
    have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt_one
    have hneg_loga_pos : 0 < -Real.log a := neg_pos.mpr hloga_neg
    have hrhs : A.log.abs⁻¹ = ENNReal.ofReal ((-Real.log a)⁻¹) := by
      rw [← ha_eq, ENNReal.log_ofReal_of_pos ha_pos, EReal.abs_def, abs_of_neg hloga_neg,
        ENNReal.ofReal_inv_of_pos hneg_loga_pos]
    rw [hrhs]
    have htend_a : Tendsto (fun C : ℝ ↦ ENNReal.ofReal ((-Real.log C)⁻¹))
        (𝓝[>] a) (𝓝 (ENNReal.ofReal ((-Real.log a)⁻¹))) :=
      (ENNReal.continuous_ofReal.continuousAt.comp
        (ContinuousAt.inv₀ (Real.continuousAt_log ha_pos.ne').neg
          hneg_loga_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend_a (Filter.mem_of_superset (Ioo_mem_nhdsGT ha_lt_one) hfor_C)

end Papers.arxiv_2406_03644
