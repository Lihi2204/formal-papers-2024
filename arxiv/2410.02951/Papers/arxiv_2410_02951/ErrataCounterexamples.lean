module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2410_02951.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples to Literal Bounds in `arXiv:2410.02951v2`

Constructs a non-vacuity witness for all standing discrete-time $L$-mixing, zero-mean, and
second-order stationarity hypotheses on `fairCoinProduct`, proves a standard-axiom disproof of
the literal Welch `discMixingSum` bound in `\label{lem:transformMixing}`, and provides shared
Rademacher/moving-average helper infrastructure for `ErrataEstimatorCounterexamples`.

- `Papers.arxiv_2410_02951.nonvacuity_standing_hypotheses`: joint satisfiability of the
  standing hypotheses on `fairCoinProduct`.
- `Papers.arxiv_2410_02951.not_lem_transformMixing_literal`: disproof of literal
  `\label{lem:transformMixing}`.

## Source correspondence

Corresponds to Lemma 3 and standing hypotheses of
`main.tex` (`arXiv:2410.02951v2`).
-/


public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Shared probability, conditional expectation, and $L^2$ orthogonality helpers -/

section Helpers

/-- Isometric embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realToEucl1 : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' _ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private noncomputable def realToEucl1C : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℂ))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]
  norm_map' _ := by simp [EuclideanSpace.norm_eq, Complex.norm_real, Real.sqrt_sq_eq_abs]

/-- Pointwise evaluation of `realToEucl1`. -/
@[simp] lemma realToEucl1_apply (x : ℝ) :
    realToEucl1 x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by rfl

@[simp] private lemma realToEucl1C_apply (x : ℝ) :
    realToEucl1C x = WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℂ)) := rfl

/-- Conditional expectation given an independent sub-`σ`-algebra is a.e. constant. -/
lemma condExp_eq_const_of_indep {Ω E : Type*} {m m₁ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hm : m ≤ m₀) (hind : Indep m₁ m μ)
    (hf : StronglyMeasurable[m₁] f) (hf_int : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun _ ↦ ∫ ω, f ω ∂μ := by
  borelize E
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs0 : MeasurableSet s := hm s hs
  have hms : @Measurable Ω ℝ m _ (s.indicator (fun _ ↦ (1 : ℝ))) :=
    (@measurable_const ℝ Ω _ m (1 : ℝ)).indicator hs
  have hind_fun : (s.indicator (fun _ ↦ (1 : ℝ))) ⟂ᵢ[μ] f :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm hf.measurable.comap_le)
      hms.comap_le
  have h1 : ∫ ω in s, f ω ∂μ = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω • f ω ∂μ := by
    rw [← integral_indicator hs0]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
  have h2 := hind_fun.integral_fun_smul_eq_smul_integral
    (measurable_const.indicator hs0).aestronglyMeasurable hf_int.aestronglyMeasurable
  rw [h1, h2, integral_indicator hs0]
  simp

/-- Independence of past and strictly future `σ`-algebras for a sequence of independent measurable
maps. -/
lemma indep_pastSigma_futureSigma {Ω E : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℤ → Ω → E} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) (k : ℤ) :
    Indep (pastSigma X k) (futureSigma X (k + 1)) μ := by
  have hp : pastSigma X k =
      ⨆ (s : ℤ) (_ : s ∈ Set.Iic k), MeasurableSpace.comap (X s) inferInstance := by
    rw [pastSigma_def, sSup_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ iSup_le fun hm ↦ ?_
      rcases hm with ⟨s, hsk, rfl⟩
      exact le_iSup₂_of_le s hsk le_rfl
    · refine iSup₂_le fun s hsk ↦ ?_
      exact le_iSup₂_of_le (MeasurableSpace.comap (X s) inferInstance) ⟨s, hsk, rfl⟩ le_rfl
  have hf : futureSigma X (k + 1) =
      ⨆ (s : ℤ) (_ : s ∈ Set.Ici (k + 1)), MeasurableSpace.comap (X s) inferInstance := by
    rw [futureSigma_def, sSup_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ iSup_le fun hm ↦ ?_
      rcases hm with ⟨s, hks, rfl⟩
      exact le_iSup₂_of_le s hks le_rfl
    · refine iSup₂_le fun s hks ↦ ?_
      exact le_iSup₂_of_le (MeasurableSpace.comap (X s) inferInstance) ⟨s, hks, rfl⟩ le_rfl
  rw [hp, hf]
  exact indep_iSup_of_disjoint (fun s ↦ (hX_meas s).comap_le) hX_indep
    (Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      change s ≤ k at hs1; change k + 1 ≤ s at hs2; omega)

private lemma condExp_finset_sum_futureSigma {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_int : ∀ n, Integrable (X n) μ) (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (S : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) :
    (fun ω ↦ (∑ m ∈ S, c m * X m ω) -
        (μ[fun ω' ↦ ∑ m ∈ S, c m * X m ω' | futureSigma X k]) ω) =ᵐ[μ]
      fun ω ↦ ∑ m ∈ S.filter (· < k), c m * X m ω := by
  let S_hi : Finset ℤ := S.filter (k ≤ ·)
  let S_lo : Finset ℤ := S.filter (· < k)
  have hsplit : (fun ω ↦ ∑ m ∈ S, c m * X m ω) =
      (fun ω ↦ ∑ m ∈ S_hi, c m * X m ω) + (fun ω ↦ ∑ m ∈ S_lo, c m * X m ω) := by
    ext ω; simp only [Pi.add_apply, S_hi, S_lo]
    exact (Finset.sum_filter_add_sum_filter_not S (k ≤ ·) fun m ↦ c m * X m ω).symm.trans
      (by congr 2; ext m; simp [not_le])
  have hi_sm : StronglyMeasurable[futureSigma X k] (fun ω ↦ ∑ m ∈ S_hi, c m * X m ω) :=
    Finset.stronglyMeasurable_fun_sum S_hi fun m hm ↦ (measurable_const.mul
      (measurable_futureSigma_of_le X (Finset.mem_filter.mp hm).2)).stronglyMeasurable
  have hi_int : Integrable (fun ω ↦ ∑ m ∈ S_hi, c m * X m ω) μ :=
    integrable_finsetSum S_hi fun m _ ↦ (hX_int m).const_mul (c m)
  have hlo_int : Integrable (fun ω ↦ ∑ m ∈ S_lo, c m * X m ω) μ :=
    integrable_finsetSum S_lo fun m _ ↦ (hX_int m).const_mul (c m)
  have hk : futureSigma X k ≤ m₀ := futureSigma_le hX_meas k
  have hce_hi := condExp_of_stronglyMeasurable hk hi_sm hi_int
  have hce_lo : μ[fun ω ↦ ∑ m ∈ S_lo, c m * X m ω | futureSigma X k] =ᵐ[μ] 0 := by
    have hfn : (fun ω ↦ ∑ m ∈ S_lo, c m * X m ω) = ∑ m ∈ S_lo, (fun ω ↦ c m * X m ω) := by
      ext ω; simp [Finset.sum_apply]
    have hsum := condExp_finsetSum (μ := μ) (m := futureSigma X k)
      (f := fun m ω ↦ c m * X m ω) (s := S_lo) fun m _ ↦ (hX_int m).const_mul (c m)
    rw [← hfn] at hsum; refine hsum.trans ?_
    have hzero_each : ∀ m ∈ S_lo, μ[fun ω ↦ c m * X m ω | futureSigma X k] =ᵐ[μ] 0 := by
      intro m hm
      have hmk : m ≤ k - 1 := by have := (Finset.mem_filter.mp hm).2; omega
      have hind : Indep (pastSigma X (k - 1)) (futureSigma X k) μ := by
        simpa [sub_add_cancel] using indep_pastSigma_futureSigma hX_meas hX_indep (k - 1)
      filter_upwards [condExp_eq_const_of_indep hk hind
        (measurable_const.mul (measurable_pastSigma_of_le X hmk)).stronglyMeasurable
        ((hX_int m).const_mul (c m))] with ω hω
      have hω' : μ[fun ω' ↦ c m * X m ω' | futureSigma X k] ω =
          ∫ ω', c m * X m ω' ∂μ := hω
      rw [hω', integral_const_mul, hX_zero m, mul_zero, Pi.zero_apply]
    filter_upwards [(ae_ball_iff S_lo.countable_toSet).mpr hzero_each] with ω hω
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun m hm ↦ hω m hm
  have hce_tot : μ[fun ω ↦ ∑ m ∈ S, c m * X m ω | futureSigma X k] =ᵐ[μ]
      fun ω ↦ ∑ m ∈ S_hi, c m * X m ω := by
    rw [hsplit]
    filter_upwards [condExp_add hi_int hlo_int (futureSigma X k), hce_lo] with ω h1 h2
    rw [h1, Pi.add_apply, hce_hi, h2, Pi.zero_apply, add_zero]
  filter_upwards [hce_tot] with ω hω
  rw [hω]; have hs := congrFun hsplit ω; simp only [Pi.add_apply] at hs; linarith

/-- `L²` norm equals the square root of the second moment integral. -/
lemma lpNorm_two_eq_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    lpNorm μ 2 f = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  rw [lpNorm_def, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
  rw [hint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]

private lemma eLpNorm_two_eq_ofReal_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) {r : ℝ}
    (hr : Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) = r) :
    eLpNorm f (ENNReal.ofReal 2) μ = ENNReal.ofReal r := by
  have hlp : lpNorm μ 2 f = r := (lpNorm_two_eq_sqrt_integral_sq hf).trans hr
  rw [lpNorm_def] at hlp
  have hne : eLpNorm f (ENNReal.ofReal 2) μ ≠ ⊤ := by simpa using hf.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hne, hlp]

private lemma integral_sq_sum_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_int : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (σSq : ℝ) (hX_sq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ = σSq)
    (S : Finset ℤ) (c : ℤ → ℝ) :
    ∫ ω, (∑ m ∈ S, c m * X m ω) ^ 2 ∂μ = σSq * ∑ m ∈ S, (c m) ^ 2 := by
  have hX1 : ∀ n, Integrable (X n) μ := fun n ↦
    ((memLp_two_iff_integrable_sq (hX_meas n).aestronglyMeasurable).mpr (hX_int n)).integrable
      one_le_two
  have hint_prod : ∀ m₁ m₂ : ℤ, Integrable (fun ω ↦ (c m₁ * X m₁ ω) * (c m₂ * X m₂ ω)) μ :=
    fun m₁ m₂ ↦ by
      rw [show (fun ω ↦ (c m₁ * X m₁ ω) * (c m₂ * X m₂ ω)) =
          fun ω ↦ (c m₁ * c m₂) * (X m₁ ω * X m₂ ω) by ext ω; ring]
      refine Integrable.const_mul ?_ _
      by_cases h12 : m₁ = m₂
      · subst h12; simpa [sq] using hX_int m₁
      · exact (hX_indep.indepFun h12).integrable_mul (hX1 m₁) (hX1 m₂)
  have hexp : (fun ω ↦ (∑ m ∈ S, c m * X m ω) ^ 2) =
      fun ω ↦ ∑ m₁ ∈ S, ∑ m₂ ∈ S, (c m₁ * X m₁ ω) * (c m₂ * X m₂ ω) := by
    ext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [hexp, integral_finsetSum S fun m₁ _ ↦ integrable_finsetSum S fun m₂ _ ↦ hint_prod m₁ m₂]
  have hrow : ∀ m₁ ∈ S,
      (∫ ω, ∑ m₂ ∈ S, (c m₁ * X m₁ ω) * (c m₂ * X m₂ ω) ∂μ) = (c m₁) ^ 2 * σSq := by
    intro m₁ hm₁
    rw [integral_finsetSum S fun m₂ _ ↦ hint_prod m₁ m₂, Finset.sum_eq_single m₁]
    · rw [show (fun ω ↦ (c m₁ * X m₁ ω) * (c m₁ * X m₁ ω)) =
          fun ω ↦ (c m₁) ^ 2 * (X m₁ ω) ^ 2 by ext ω; ring, integral_const_mul, hX_sq m₁]
    · intro m₂ _ hne
      rw [show (fun ω ↦ (c m₁ * X m₁ ω) * (c m₂ * X m₂ ω)) =
          fun ω ↦ (c m₁ * c m₂) * (X m₁ ω * X m₂ ω) by ext ω; ring, integral_const_mul,
        (hX_indep.indepFun hne.symm).integral_fun_mul_eq_mul_integral
          (hX_meas m₁).aestronglyMeasurable (hX_meas m₂).aestronglyMeasurable,
        hX_zero m₁, zero_mul, mul_zero]
    · intro habs; exact absurd hm₁ habs
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, mul_comm]

/-- Vanishing of `discMixingCoeff` for future-adapted processes. -/
lemma discMixingCoeff_eq_zero_of_stronglyMeasurable {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hℱ : ∀ k, ℱplus k ≤ m₀) (hint : ∀ r, Integrable (y r) μ) {q : ℝ} {τ : ℕ}
    (hsm : ∀ r : ℕ, τ ≤ r → StronglyMeasurable[ℱplus (r - τ)] (y r)) :
    discMixingCoeff μ ℱplus y q τ = 0 := by
  rw [discMixingCoeff_def, discMixingCoeffENN_def]
  have h0 : ∀ r : {r : ℕ // τ ≤ r},
      eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ)]) ω) (ENNReal.ofReal q) μ = 0 :=
    fun r ↦ by
      simp only [condExp_of_stronglyMeasurable (hℱ _) (hsm r.1 r.2) (hint r.1), sub_self]
      exact eLpNorm_zero
  have : Nonempty {r : ℕ // τ ≤ r} := ⟨⟨τ, le_rfl⟩⟩
  simp only [h0, ciSup_const, ENNReal.toReal_zero]

/-- `L^q` distance to conditional expectation is bounded by `discMixingCoeff`. -/
lemma lpNorm_sub_condExp_le_discMixingCoeff_of_bound {Ω E : Type*}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hsm : ∀ r, AEStronglyMeasurable (y r) μ) (B : ℝ) (hB : 0 ≤ B)
    (hbdd : ∀ r ω, ‖y r ω‖ ≤ B) {q : ℝ} (hq : 1 ≤ q) {τ k : ℕ} (hτk : τ ≤ k) :
    lpNorm μ q (fun ω ↦ y k ω - (μ[y k | ℱplus (k - τ)]) ω) ≤
      discMixingCoeff μ ℱplus y q τ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  rw [lpNorm_def, discMixingCoeff_def, discMixingCoeffENN_def]
  have hfin : (⨆ r : {r : ℕ // τ ≤ r},
      eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ)]) ω)
        (ENNReal.ofReal q) μ) ≠ ⊤ := by
    refine (iSup_le fun r ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := 2 * B)) |>.ne
    have hel : eLpNorm (y r.1) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B := by
      refine (eLpNorm_mono_ae_real (hsm r.1) (Eventually.of_forall (hbdd r.1))).trans ?_
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
        (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
        Real.norm_of_nonneg hB]
    rw [show (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ)]) ω) =
      y r.1 + -(μ[y r.1 | ℱplus (r.1 - τ)]) from funext fun _ ↦ sub_eq_add_neg _ _]
    refine (eLpNorm_add_le hq1).trans ?_
    rw [eLpNorm_neg]
    refine (add_le_add hel ((eLpNorm_condExp_le_eLpNorm _ hq1).trans hel)).trans_eq ?_
    rw [← ENNReal.ofReal_add hB hB, two_mul]
  exact ENNReal.toReal_mono hfin (le_iSup (fun r : {r : ℕ // τ ≤ r} ↦
    eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ)]) ω) (ENNReal.ofReal q) μ) ⟨k, hτk⟩)

/-- Causal finite-order moving-average process in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def causalFiniteMA {Ω : Type*} (X : ℤ → Ω → ℝ) (coeff : ℕ → ℝ) (L : ℕ)
    (r : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  realToEucl1 (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω)

/-- Definitional unfolding of `causalFiniteMA`. -/
lemma causalFiniteMA_def {Ω : Type*} (X : ℤ → Ω → ℝ) (coeff : ℕ → ℝ) (L r : ℕ) (ω : Ω) :
    causalFiniteMA X coeff L r ω =
      realToEucl1 (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω) := by rfl

/-- Pointwise evaluation of `causalFiniteMA`. -/
lemma causalFiniteMA_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (coeff : ℕ → ℝ) (L : ℕ)
    (r : ℕ) (ω : Ω) (a : Fin 1) :
    causalFiniteMA X coeff L r ω a = ∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω := by
  rfl

/-- Theoretical autocovariance matrix sequence of `causalFiniteMA`. -/
noncomputable def maAutocovariance (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ) (d : ℤ) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ σSq * ∑ j ∈ Finset.range L,
    if 0 ≤ (j : ℤ) - d ∧ (j : ℤ) - d < L then coeff j * coeff ((j : ℤ) - d).toNat else 0

/-- Entrywise evaluation of `maAutocovariance`. -/
lemma maAutocovariance_apply (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ) (d : ℤ) (a b : Fin 1) :
    maAutocovariance coeff L σSq d a b = σSq * ∑ j ∈ Finset.range L,
      if 0 ≤ (j : ℤ) - d ∧ (j : ℤ) - d < L then coeff j * coeff ((j : ℤ) - d).toNat else 0 := by
  rfl

private lemma causalFiniteMA_isDiscPastFuture {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℤ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ) :
    IsDiscPastFuture m₀ μ (fun k : ℕ ↦ pastSigma X (k : ℤ))
      (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1)) where
  le_past k := pastSigma_le hX_meas (k : ℤ)
  le_future k := futureSigma_le hX_meas ((k : ℤ) + 1)
  mono_past _ _ hab := pastSigma_mono X (Int.ofNat_le.mpr hab)
  anti_future _ _ hab := futureSigma_anti X (by omega)
  indep k := indep_pastSigma_futureSigma hX_meas hX_indep (k : ℤ)

/-- `causalFiniteMA` is adapted to `pastSigma`. -/
lemma causalFiniteMA_adapted {Ω : Type*} {X : ℤ → Ω → ℝ} (coeff : ℕ → ℝ) (L r : ℕ) :
    StronglyMeasurable[pastSigma X (r : ℤ)] (causalFiniteMA X coeff L r) :=
  realToEucl1.continuous.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum (Finset.range L)
    fun j _ ↦ (measurable_const.mul (measurable_pastSigma_of_le X (by omega))).stronglyMeasurable)

/-- Uniform pointwise norm bound for `causalFiniteMA`. -/
lemma causalFiniteMA_norm_le {Ω : Type*} {X : ℤ → Ω → ℝ} (coeff : ℕ → ℝ) (L : ℕ)
    {B : ℝ} (hX_bdd : ∀ n ω, |X n ω| ≤ B) (r : ℕ) (ω : Ω) :
    ‖causalFiniteMA X coeff L r ω‖ ≤ max B 0 * ∑ j ∈ Finset.range L, |coeff j| := by
  change ‖realToEucl1 (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - j) ω)‖ ≤ _
  rw [realToEucl1.norm_map, Real.norm_eq_abs]
  calc |∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - j) ω|
      ≤ ∑ j ∈ Finset.range L, |coeff j * X ((r : ℤ) - j) ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range L, |coeff j| * max B 0 := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hX_bdd _ ω).trans (le_max_left B 0)) (abs_nonneg _)
    _ = max B 0 * ∑ j ∈ Finset.range L, |coeff j| := by rw [← Finset.sum_mul, mul_comm]

/-- `causalFiniteMA` has zero mean under zero-mean innovations. -/
lemma causalFiniteMA_isZeroMeanDisc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℤ → Ω → ℝ} (coeff : ℕ → ℝ) (L : ℕ)
    (hX_int : ∀ n, Integrable (X n) μ) (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) :
    IsZeroMeanDisc μ (causalFiniteMA X coeff L) := by
  rw [isZeroMeanDisc_iff]; intro r
  have hint : Integrable (fun ω ↦ ∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω) μ :=
    integrable_finsetSum (Finset.range L) fun j _ ↦ (hX_int _).const_mul (coeff j)
  change ∫ ω, realToEucl1.toContinuousLinearMap
      (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω) ∂μ = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint,
    integral_finsetSum (Finset.range L) fun j _ ↦ (hX_int _).const_mul (coeff j)]
  simp only [integral_const_mul, hX_zero, mul_zero, Finset.sum_const_zero, map_zero]

/-- Second-order stationarity of `causalFiniteMA` with `maAutocovariance`. -/
lemma causalFiniteMA_isSecondOrderStationary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ) (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) (hX_int2 : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) (hX_sq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ = σSq) :
    IsSecondOrderStationary μ (causalFiniteMA X coeff L) (maAutocovariance coeff L σSq) := by
  have hX1 : ∀ n, Integrable (X n) μ := fun n ↦
    ((memLp_two_iff_integrable_sq (hX_meas n).aestronglyMeasurable).mpr (hX_int2 n)).integrable
      one_le_two
  rw [isSecondOrderStationary_iff]; intro r₁ r₂ a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [causalFiniteMA_apply, maAutocovariance, Matrix.of_apply]
  have hint_prod : ∀ j₁ j₂ : ℕ,
      Integrable (fun ω ↦ (coeff j₁ * X ((r₁ : ℤ) - j₁) ω) * (coeff j₂ * X ((r₂ : ℤ) - j₂) ω)) μ :=
    fun j₁ j₂ ↦ by
      rw [show (fun ω ↦ (coeff j₁ * X ((r₁ : ℤ) - j₁) ω) * (coeff j₂ * X ((r₂ : ℤ) - j₂) ω)) =
          fun ω ↦ (coeff j₁ * coeff j₂) * (X ((r₁ : ℤ) - j₁) ω * X ((r₂ : ℤ) - j₂) ω) by
        ext ω; ring]
      refine Integrable.const_mul ?_ _
      by_cases h12 : (r₁ : ℤ) - j₁ = (r₂ : ℤ) - j₂
      · rw [h12]; simpa [sq] using hX_int2 _
      · exact (hX_indep.indepFun h12).integrable_mul (hX1 _) (hX1 _)
  have hzero_term : ∀ j₁ j₂ : ℕ, (r₁ : ℤ) - j₁ ≠ (r₂ : ℤ) - j₂ →
      ∫ ω, (coeff j₁ * X ((r₁ : ℤ) - j₁) ω) * (coeff j₂ * X ((r₂ : ℤ) - j₂) ω) ∂μ = 0 :=
    fun j₁ j₂ hne ↦ by
      rw [show (fun ω ↦ (coeff j₁ * X ((r₁ : ℤ) - j₁) ω) * (coeff j₂ * X ((r₂ : ℤ) - j₂) ω)) =
          fun ω ↦ (coeff j₁ * coeff j₂) * (X ((r₁ : ℤ) - j₁) ω * X ((r₂ : ℤ) - j₂) ω) by
        ext ω; ring, integral_const_mul,
        (hX_indep.indepFun hne).integral_fun_mul_eq_mul_integral
          (hX_meas _).aestronglyMeasurable (hX_meas _).aestronglyMeasurable,
        hX_zero, zero_mul, mul_zero]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum (Finset.range L) fun j₁ _ ↦
    integrable_finsetSum (Finset.range L) fun j₂ _ ↦ hint_prod j₁ j₂]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finsetSum (Finset.range L) fun j₂ _ ↦ hint_prod j₁ j₂]
  let d : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
  split_ifs with hd
  · rw [Finset.sum_eq_single ((j₁ : ℤ) - d).toNat]
    · have heq_idx : (r₂ : ℤ) - (((j₁ : ℤ) - d).toNat : ℤ) = (r₁ : ℤ) - j₁ := by
        dsimp only [d]; omega
      rw [show (fun ω ↦ (coeff j₁ * X ((r₁ : ℤ) - j₁) ω) *
          (coeff ((j₁ : ℤ) - d).toNat * X ((r₂ : ℤ) - (((j₁ : ℤ) - d).toNat : ℤ)) ω)) =
          fun ω ↦ (coeff j₁ * coeff ((j₁ : ℤ) - d).toNat) * (X ((r₁ : ℤ) - j₁) ω) ^ 2 by
        ext ω; rw [heq_idx]; ring, integral_const_mul, hX_sq]; ring
    · intro j₂ _ hne; exact hzero_term j₁ j₂ (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun j₂ hj₂ ↦ by
      have := Finset.mem_range.mp hj₂; exact hzero_term j₁ j₂ (by omega)

private lemma causalFiniteMA_discMixingCoeff_of_ge {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (B : ℝ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_bdd : ∀ n ω, |X n ω| ≤ B) {q : ℝ} (_hq : 1 ≤ q) {τ : ℕ} (hτ : L ≤ τ) :
    discMixingCoeff μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1))
      (causalFiniteMA X coeff L) q τ = 0 := by
  let M_bd : ℝ := max B 0 * ∑ j ∈ Finset.range L, |coeff j|
  refine discMixingCoeff_eq_zero_of_stronglyMeasurable (fun k ↦ futureSigma_le hX_meas _) (fun r ↦
    Integrable.of_bound
      ((causalFiniteMA_adapted coeff L r).mono (pastSigma_le hX_meas _)).aestronglyMeasurable
      M_bd (Eventually.of_forall (causalFiniteMA_norm_le coeff L hX_bdd r))) fun r hr ↦ ?_
  refine realToEucl1.continuous.comp_stronglyMeasurable
    (Finset.stronglyMeasurable_fun_sum (Finset.range L) fun j hj ↦ ?_)
  have hjL : j < L := Finset.mem_range.mp hj
  exact (measurable_const.mul (measurable_futureSigma_of_le X (by omega))).stronglyMeasurable

/-- `causalFiniteMA` is discrete-time $L$-mixing. -/
lemma causalFiniteMA_isDiscLMixing {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (B : ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_bdd : ∀ n ω, |X n ω| ≤ B) :
    IsDiscLMixing μ (fun k : ℕ ↦ pastSigma X (k : ℤ))
      (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1)) (causalFiniteMA X coeff L) := by
  let M_bd : ℝ := max B 0 * ∑ j ∈ Finset.range L, |coeff j|
  have hM0 : 0 ≤ M_bd := mul_nonneg (le_max_right B 0) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmb : IsDiscMBounded μ (causalFiniteMA X coeff L) := by
    rw [isDiscMBounded_iff]; intro q hq; rw [discMomentBoundENN_def]
    refine (iSup_le fun r ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M_bd))
    refine (eLpNorm_mono_ae_real
      ((causalFiniteMA_adapted coeff L r).mono (pastSigma_le hX_meas _)).aestronglyMeasurable
      (Eventually.of_forall (causalFiniteMA_norm_le coeff L hX_bdd r))).trans ?_
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg hM0]
  refine ⟨causalFiniteMA_isDiscPastFuture hX_meas hX_indep, causalFiniteMA_adapted coeff L, hmb,
    fun q hq ↦ ?_⟩
  exact summable_of_ne_finset_zero (s := Finset.range L) fun τ hτ ↦
    causalFiniteMA_discMixingCoeff_of_ge coeff L B hX_meas hX_bdd hq
      (not_lt.mp fun h ↦ hτ (Finset.mem_range.mpr h))

private lemma causalFiniteMA_eLpNorm_two {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_bdd : ∃ B : ℝ, ∀ n ω, |X n ω| ≤ B)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) (hX_sq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ = σSq) (r : ℕ) :
    eLpNorm (causalFiniteMA X coeff L r) (ENNReal.ofReal 2) μ =
      ENNReal.ofReal (Real.sqrt (σSq * ∑ j ∈ Finset.range L, (coeff j) ^ 2)) := by
  obtain ⟨B, hX_bdd⟩ := hX_bdd
  let M_bd : ℝ := max B 0 * ∑ j ∈ Finset.range L, |coeff j|
  have hX_int2 : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ := fun n ↦
    Integrable.of_bound ((hX_meas n).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd n ω) 2)
  have hinj : Function.Injective (fun j : ℕ ↦ (r : ℤ) - (j : ℤ)) := fun a b hab ↦ by
    dsimp only at hab; omega
  let emb : ℕ ↪ ℤ := ⟨fun j : ℕ ↦ (r : ℤ) - (j : ℤ), hinj⟩
  let S : Finset ℤ := (Finset.range L).map emb
  let c : ℤ → ℝ := fun m ↦ coeff ((r : ℤ) - m).toNat
  have hmem : MemLp (causalFiniteMA X coeff L r) 2 μ := MemLp.of_bound
    ((causalFiniteMA_adapted coeff L r).mono (pastSigma_le hX_meas _)).aestronglyMeasurable M_bd
    (Eventually.of_forall (causalFiniteMA_norm_le coeff L hX_bdd r))
  refine eLpNorm_two_eq_ofReal_of_memLp hmem ?_
  have hsum_eq : ∀ ω, (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - j) ω) =
      ∑ m ∈ S, c m * X m ω := fun ω ↦ by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change coeff j * X ((r : ℤ) - j) ω = coeff ((r : ℤ) - ((r : ℤ) - j)).toNat * X ((r : ℤ) - j) ω
    rw [sub_sub_cancel, Int.toNat_natCast]
  simp_rw [causalFiniteMA, realToEucl1.norm_map, Real.norm_eq_abs, sq_abs, hsum_eq]
  rw [integral_sq_sum_indep hX_meas hX_indep hX_int2 hX_zero σSq hX_sq, Finset.sum_map]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (coeff ((r : ℤ) - ((r : ℤ) - j)).toNat) ^ 2 = (coeff j) ^ 2
  rw [sub_sub_cancel, Int.toNat_natCast]

/-- Exact `L²` mixing coefficients of `causalFiniteMA`. -/
lemma causalFiniteMA_discMixingCoeff_two {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_bdd : ∃ B : ℝ, ∀ n ω, |X n ω| ≤ B)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) (hX_sq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ = σSq) (τ : ℕ) :
    discMixingCoeff μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1))
        (causalFiniteMA X coeff L) 2 τ =
      Real.sqrt (σSq * ∑ j ∈ Finset.Ico τ L, (coeff j) ^ 2) := by
  obtain ⟨B, hX_bdd⟩ := hX_bdd
  have hX_int2 : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ := fun n ↦
    Integrable.of_bound ((hX_meas n).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd n ω) 2)
  have hX1 : ∀ n, Integrable (X n) μ := fun n ↦
    ((memLp_two_iff_integrable_sq (hX_meas n).aestronglyMeasurable).mpr (hX_int2 n)).integrable
      one_le_two
  have hval : ∀ r : {r : ℕ // τ ≤ r},
      eLpNorm (fun ω ↦ causalFiniteMA X coeff L r.1 ω -
        (μ[causalFiniteMA X coeff L r.1 | futureSigma X (((r.1 - τ : ℕ) : ℤ) + 1)]) ω)
        (ENNReal.ofReal 2) μ =
        ENNReal.ofReal (Real.sqrt (σSq * ∑ j ∈ Finset.Ico τ L, (coeff j) ^ 2)) := by
    intro ⟨r, hr⟩
    have hinj : Function.Injective (fun j : ℕ ↦ (r : ℤ) - (j : ℤ)) := fun a b hab ↦ by
      dsimp only at hab; omega
    let emb : ℕ ↪ ℤ := ⟨fun j : ℕ ↦ (r : ℤ) - (j : ℤ), hinj⟩
    let S : Finset ℤ := (Finset.range L).map emb
    let c : ℤ → ℝ := fun m ↦ coeff ((r : ℤ) - m).toNat
    have hsum_eq : ∀ ω, (∑ j ∈ Finset.range L, coeff j * X ((r : ℤ) - (j : ℤ)) ω) =
        ∑ m ∈ S, c m * X m ω := fun ω ↦ by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change coeff j * X ((r : ℤ) - j) ω = coeff ((r : ℤ) - ((r : ℤ) - j)).toNat * X ((r : ℤ) - j) ω
      rw [sub_sub_cancel, Int.toNat_natCast]
    have hS_int : Integrable (fun ω ↦ ∑ m ∈ S, c m * X m ω) μ :=
      integrable_finsetSum S fun m _ ↦ (hX1 m).const_mul (c m)
    have hcomp := realToEucl1.toContinuousLinearMap.comp_condExp_comm
      (m := futureSigma X (((r - τ : ℕ) : ℤ) + 1)) hS_int
    have hce_sc := condExp_finset_sum_futureSigma hX_meas hX_indep hX1 hX_zero S c
      (((r - τ : ℕ) : ℤ) + 1)
    have hdiff_ae : (fun ω ↦ causalFiniteMA X coeff L r ω -
        (μ[causalFiniteMA X coeff L r | futureSigma X (((r - τ : ℕ) : ℤ) + 1)]) ω) =ᵐ[μ]
        fun ω ↦ realToEucl1 (∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), c m * X m ω) := by
      have hma_eq : causalFiniteMA X coeff L r =
          fun ω ↦ realToEucl1.toContinuousLinearMap (∑ m ∈ S, c m * X m ω) :=
        funext fun ω ↦ congrArg realToEucl1 (hsum_eq ω)
      filter_upwards [hcomp, hce_sc] with ω h1 h2
      have h1' : realToEucl1 (μ[fun ω' ↦ ∑ m ∈ S, c m * X m ω' |
          futureSigma X (((r - τ : ℕ) : ℤ) + 1)] ω) =
          μ[fun ω' ↦ realToEucl1.toContinuousLinearMap (∑ m ∈ S, c m * X m ω') |
            futureSigma X (((r - τ : ℕ) : ℤ) + 1)] ω := h1
      rw [hma_eq]
      change realToEucl1 (∑ m ∈ S, c m * X m ω) -
        μ[fun ω' ↦ realToEucl1.toContinuousLinearMap (∑ m ∈ S, c m * X m ω') |
          futureSigma X (((r - τ : ℕ) : ℤ) + 1)] ω = _
      rw [← h1', ← map_sub, h2]
    have hmap_sub : S.filter (· < ((r - τ : ℕ) : ℤ) + 1) = (Finset.Ico τ L).map emb := by
      ext m; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Finset.mem_Ico, S]
      constructor
      · rintro ⟨⟨j, hjL, rfl⟩, hlt⟩; exact ⟨j, ⟨by change (r : ℤ) - j < _ at hlt; omega, hjL⟩, rfl⟩
      · rintro ⟨j, ⟨hτj, hjL⟩, rfl⟩; exact ⟨⟨j, hjL, rfl⟩, by change (r : ℤ) - j < _; omega⟩
    have hmem_rhs : MemLp
        (fun ω ↦ realToEucl1 (∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), c m * X m ω)) 2 μ := by
      refine MemLp.of_bound (realToEucl1.continuous.comp_stronglyMeasurable
        (Finset.stronglyMeasurable_fun_sum _ fun m _ ↦
          (measurable_const.mul (hX_meas m)).stronglyMeasurable)).aestronglyMeasurable
        (max B 0 * ∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), |c m|)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [realToEucl1.norm_map, Real.norm_eq_abs]
      calc |∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), c m * X m ω|
          ≤ ∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), |c m * X m ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), |c m| * max B 0 :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((hX_bdd m ω).trans (le_max_left B 0)) (abs_nonneg _)
        _ = max B 0 * ∑ m ∈ S.filter (· < ((r - τ : ℕ) : ℤ) + 1), |c m| := by
            rw [← Finset.sum_mul, mul_comm]
    refine eLpNorm_two_eq_ofReal_of_memLp (hmem_rhs.ae_eq hdiff_ae.symm) ?_
    rw [integral_congr_ae (hdiff_ae.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω)]
    simp_rw [realToEucl1.norm_map, Real.norm_eq_abs, sq_abs]
    rw [integral_sq_sum_indep hX_meas hX_indep hX_int2 hX_zero σSq hX_sq,
      hmap_sub, Finset.sum_map]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (coeff ((r : ℤ) - ((r : ℤ) - j)).toNat) ^ 2 = (coeff j) ^ 2
    rw [sub_sub_cancel, Int.toNat_natCast]
  rw [discMixingCoeff_def, discMixingCoeffENN_def]
  have : Nonempty {r : ℕ // τ ≤ r} := ⟨⟨τ, le_rfl⟩⟩
  simp_rw [hval, ciSup_const, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Pairwise integrability of coordinate products of `causalFiniteMA`. -/
lemma causalFiniteMA_integrable_mul {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) {B : ℝ}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_bdd : ∀ n ω, |X n ω| ≤ B) (i j : ℕ) (a b : Fin 1) :
    Integrable (fun ω ↦ causalFiniteMA X coeff L i ω a * causalFiniteMA X coeff L j ω b) μ := by
  let M_bd : ℝ := max B 0 * ∑ j ∈ Finset.range L, |coeff j|
  have hm_sm : ∀ r (c : Fin 1), StronglyMeasurable (fun ω ↦ causalFiniteMA X coeff L r ω c) :=
    fun r c ↦ (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) c).comp_stronglyMeasurable
      ((causalFiniteMA_adapted coeff L r).mono (pastSigma_le hX_meas _))
  refine Integrable.of_bound
    ((hm_sm i a).measurable.mul (hm_sm j b).measurable).aestronglyMeasurable
    (M_bd ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  have hpt : ∀ r (c : Fin 1), |causalFiniteMA X coeff L r ω c| ≤ M_bd := fun r c ↦ by
    have hnorm := causalFiniteMA_norm_le coeff L hX_bdd r ω
    have heq : |causalFiniteMA X coeff L r ω c| = ‖causalFiniteMA X coeff L r ω‖ := by
      rw [causalFiniteMA, realToEucl1.norm_map, Real.norm_eq_abs]; rfl
    exact heq.trans_le hnorm
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (hpt i a) (hpt j b) (abs_nonneg _)
    (mul_nonneg (le_max_right B 0) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Bi-infinite i.i.d. fair coin-flip probability measure on `ℤ → Bool`. -/
noncomputable def fairCoinProduct : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `fairCoinProduct`. -/
lemma fairCoinProduct_def :
    fairCoinProduct = Measure.infinitePi fun _ : ℤ ↦
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `fairCoinProduct` is a probability measure. -/
lemma isProbabilityMeasure_fairCoinProduct : IsProbabilityMeasure fairCoinProduct := by
  have : ∀ _ : ℤ, IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    fun _ ↦ isProbabilityMeasure_fairCoinBool
  rw [fairCoinProduct_def]
  infer_instance

/-- Rademacher sequence taking values `±1` on `ℤ → Bool`. -/
def rademacherSeq (n : ℤ) (ω : ℤ → Bool) : ℝ := if ω n then 1 else -1

/-- Definitional unfolding of `rademacherSeq`. -/
lemma rademacherSeq_def :
    rademacherSeq = fun (n : ℤ) (ω : ℤ → Bool) ↦ if ω n then (1 : ℝ) else -1 := by rfl

/-- Pointwise evaluation of `rademacherSeq`. -/
@[simp] lemma rademacherSeq_apply (n : ℤ) (ω : ℤ → Bool) :
    rademacherSeq n ω = if ω n then 1 else -1 := by rfl

/-- Measurability of each Rademacher coordinate `rademacherSeq n`. -/
lemma rademacherSeq_measurable (n : ℤ) : Measurable (rademacherSeq n) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply n)

/-- Mutual independence of `rademacherSeq` under `fairCoinProduct`. -/
lemma rademacherSeq_iIndepFun : iIndepFun rademacherSeq fairCoinProduct := by
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    isProbabilityMeasure_fairCoinBool
  rw [rademacherSeq_def, fairCoinProduct_def]
  exact iIndepFun_infinitePi
    (P := fun _ : ℤ ↦ ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false))
    (X := fun (_ : ℤ) (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)

/-- Pointwise absolute-value bound `|rademacherSeq n ω| ≤ 1`. -/
lemma rademacherSeq_abs_le (n : ℤ) (ω : ℤ → Bool) : |rademacherSeq n ω| ≤ 1 := by
  rw [rademacherSeq_apply]; split_ifs <;> norm_num

/-- Unit square identity `(rademacherSeq n ω) ^ 2 = 1`. -/
lemma rademacherSeq_sq (n : ℤ) (ω : ℤ → Bool) : (rademacherSeq n ω) ^ 2 = 1 := by
  rw [rademacherSeq_apply]; split_ifs <;> norm_num

/-- Zero expectation of `rademacherSeq n` under `fairCoinProduct`. -/
lemma rademacherSeq_integral_zero (n : ℤ) :
    ∫ ω, rademacherSeq n ω ∂fairCoinProduct = 0 := by
  have := isProbabilityMeasure_fairCoinProduct
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    isProbabilityMeasure_fairCoinBool
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  change ∫ ω, f (ω n) ∂fairCoinProduct = 0
  rw [← integral_map (measurable_pi_apply n).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable, fairCoinProduct_def,
    Measure.infinitePi_map_eval, integral_add_measure (.of_finite) (.of_finite),
    integral_smul_measure, integral_smul_measure]
  simp [f]

/-- Unit variance of `rademacherSeq n` under `fairCoinProduct`. -/
lemma rademacherSeq_integral_sq (n : ℤ) :
    ∫ ω, (rademacherSeq n ω) ^ 2 ∂fairCoinProduct = 1 := by
  have := isProbabilityMeasure_fairCoinProduct
  rw [show (fun ω ↦ (rademacherSeq n ω) ^ 2) = fun _ ↦ (1 : ℝ) by ext ω; exact rademacherSeq_sq n ω,
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma rademacherSeq_integrable_sq (n : ℤ) :
    Integrable (fun ω ↦ (rademacherSeq n ω) ^ 2) fairCoinProduct := by
  have := isProbabilityMeasure_fairCoinProduct
  rw [show (fun ω ↦ (rademacherSeq n ω) ^ 2) = fun _ ↦ (1 : ℝ) by ext ω; exact rademacherSeq_sq n ω]
  exact integrable_const 1

/-- Integrability of `rademacherSeq n` under `fairCoinProduct`. -/
lemma rademacherSeq_integrable (n : ℤ) :
    Integrable (rademacherSeq n) fairCoinProduct := by
  have := isProbabilityMeasure_fairCoinProduct
  exact ((memLp_two_iff_integrable_sq (rademacherSeq_measurable n).aestronglyMeasurable).mpr
    (rademacherSeq_integrable_sq n)).integrable one_le_two

/-- Mixing, zero-mean, and stationarity facts for Rademacher `causalFiniteMA`. -/
lemma rademacherMA_facts (coeff : ℕ → ℝ) (L : ℕ) :
    IsDiscLMixing fairCoinProduct (fun k : ℕ ↦ pastSigma rademacherSeq (k : ℤ))
        (fun k : ℕ ↦ futureSigma rademacherSeq ((k : ℤ) + 1))
        (causalFiniteMA rademacherSeq coeff L) ∧
      IsZeroMeanDisc fairCoinProduct (causalFiniteMA rademacherSeq coeff L) ∧
      IsSecondOrderStationary fairCoinProduct (causalFiniteMA rademacherSeq coeff L)
        (maAutocovariance coeff L 1) := by
  have := isProbabilityMeasure_fairCoinProduct
  exact ⟨causalFiniteMA_isDiscLMixing coeff L 1 rademacherSeq_measurable rademacherSeq_iIndepFun
      rademacherSeq_abs_le,
    causalFiniteMA_isZeroMeanDisc coeff L rademacherSeq_integrable rademacherSeq_integral_zero,
    causalFiniteMA_isSecondOrderStationary coeff L 1 rademacherSeq_measurable
      rademacherSeq_iIndepFun rademacherSeq_integrable_sq rademacherSeq_integral_zero
      rademacherSeq_integral_sq⟩

end Helpers

/-! ### Section 2: Non-vacuity witness for standing hypotheses -/

/-- Non-vacuity of all standing assumptions on `fairCoinProduct`: the `Fin 1`-valued i.i.d.
Rademacher process satisfies `IsDiscLMixing`, `IsZeroMeanDisc`, `IsSecondOrderStationary`, and has
positive second moment bound `discMomentBound fairCoinProduct y 2 = 1 > 0` for all `M, K ≥ 1`. -/
theorem nonvacuity_standing_hypotheses :
    let ℱ : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ pastSigma rademacherSeq (k : ℤ)
    let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) :=
      fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
    let y : ℕ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun r ω ↦ WithLp.toLp 2 (fun _ ↦ rademacherSeq (r : ℤ) ω)
    let R : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun d ↦ if d = 0 then 1 else 0
    IsProbabilityMeasure fairCoinProduct ∧
    IsDiscLMixing fairCoinProduct ℱ ℱplus y ∧
    IsZeroMeanDisc fairCoinProduct y ∧
    IsSecondOrderStationary fairCoinProduct y R ∧
    (∀ M K : ℕ, 1 ≤ M → 1 ≤ K → 0 < discMomentBound fairCoinProduct y 2) := by
  have hprob : IsProbabilityMeasure fairCoinProduct := isProbabilityMeasure_fairCoinProduct
  let y_ma := causalFiniteMA rademacherSeq (fun _ ↦ 1) 1
  have hy_eq :
      (fun (r : ℕ) ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ rademacherSeq (r : ℤ) ω)) = y_ma := by
    ext r ω a; simp [y_ma, causalFiniteMA_apply]
  have hR_eq : (fun d : ℤ ↦ if d = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) =
      maAutocovariance (fun _ ↦ 1) 1 1 := by
    ext d a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [maAutocovariance, Matrix.of_apply, Finset.sum_range_one, CharP.cast_eq_zero,
      zero_sub, neg_nonneg, neg_lt_iff_pos_add, one_mul, mul_one]
    split_ifs <;> first | rfl | omega
  obtain ⟨hmix, hzero, hstat⟩ := rademacherMA_facts (fun _ ↦ 1) 1
  refine ⟨hprob, hy_eq ▸ hmix, hy_eq ▸ hzero, hy_eq ▸ hR_eq ▸ hstat, fun _ _ _ _ ↦ ?_⟩
  have h0 := lpNorm_le_discMomentBound hmix.mBounded one_le_two 0
  have hnorm1 : ∀ ω, ‖y_ma 0 ω‖ ^ 2 = 1 := fun ω ↦ by
    dsimp only [y_ma]; rw [causalFiniteMA, realToEucl1.norm_map, Real.norm_eq_abs, sq_abs]
    simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, one_mul, rademacherSeq_sq]
  have hmem0 : MemLp (y_ma 0) 2 fairCoinProduct :=
    MemLp.of_bound ((hmix.adapted 0).mono (hmix.pastFuture.le_past 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by nlinarith [hnorm1 ω, norm_nonneg (y_ma 0 ω)])
  have hlp1 : lpNorm fairCoinProduct 2 (y_ma 0) = 1 := by
    rw [lpNorm_two_eq_sqrt_integral_sq hmem0]
    simp_rw [hnorm1, integral_const, probReal_univ, smul_eq_mul, mul_one, Real.sqrt_one]
  rw [hy_eq]; linarith

/-! ### Section 3: Shared disproof helpers -/

section DisproofHelpers

private lemma eLpNorm_finset_sum_le {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {s : Finset ι} (f : ι → Ω → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]; exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

private lemma lpNorm_two_realToEucl1C_rademacherSum (S : Finset ℤ) (c : ℤ → ℝ) :
    lpNorm fairCoinProduct 2
        (fun ω ↦ realToEucl1C (∑ m ∈ S, c m * rademacherSeq m ω)) =
      Real.sqrt (∑ m ∈ S, (c m) ^ 2) := by
  have := isProbabilityMeasure_fairCoinProduct
  have hsm : StronglyMeasurable (fun ω ↦ ∑ m ∈ S, c m * rademacherSeq m ω) :=
    Finset.stronglyMeasurable_fun_sum S fun m _ ↦
      (measurable_const.mul (rademacherSeq_measurable m)).stronglyMeasurable
  have hmem : MemLp (fun ω ↦ realToEucl1C (∑ m ∈ S, c m * rademacherSeq m ω)) 2
      fairCoinProduct := by
    refine MemLp.of_bound (realToEucl1C.continuous.comp_stronglyMeasurable hsm).aestronglyMeasurable
      (∑ m ∈ S, |c m|) (Eventually.of_forall fun ω ↦ ?_)
    rw [realToEucl1C.norm_map, Real.norm_eq_abs]
    calc |∑ m ∈ S, c m * rademacherSeq m ω|
        ≤ ∑ m ∈ S, |c m * rademacherSeq m ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S, |c m| := Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (rademacherSeq_abs_le m ω)
  rw [lpNorm_two_eq_sqrt_integral_sq hmem]
  simp_rw [realToEucl1C.norm_map, Real.norm_eq_abs, sq_abs]
  rw [integral_sq_sum_indep rademacherSeq_measurable rademacherSeq_iIndepFun
    rademacherSeq_integrable_sq rademacherSeq_integral_zero 1 rademacherSeq_integral_sq, one_mul]

/-- Exact `L²` moment bound of `causalFiniteMA`. -/
lemma causalFiniteMA_discMomentBound_two {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (coeff : ℕ → ℝ) (L : ℕ) (σSq : ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_bdd : ∃ B : ℝ, ∀ n ω, |X n ω| ≤ B)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) (hX_sq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ = σSq) :
    discMomentBound μ (causalFiniteMA X coeff L) 2 =
      Real.sqrt (σSq * ∑ j ∈ Finset.range L, (coeff j) ^ 2) := by
  have hval := causalFiniteMA_eLpNorm_two coeff L σSq hX_meas hX_indep hX_bdd hX_zero hX_sq
  rw [discMomentBound_def, discMomentBoundENN_def]
  simp_rw [hval, ciSup_const, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Moment and mixing-sum bounds for order-`1` `causalFiniteMA`. -/
lemma causalFiniteMA_one_bounds {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ)
    (hX_bdd : ∀ n ω, |X n ω| ≤ 1)
    (hX_zero : ∀ n, ∫ ω, X n ω ∂μ = 0) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (causalFiniteMA X (fun _ ↦ lam) 1) q ≤ lam ∧
      discMixingSum μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1))
        (causalFiniteMA X (fun _ ↦ lam) 1) q ≤ lam := by
  let y := causalFiniteMA X (fun _ ↦ lam) 1
  have hnorm_le : ∀ r ω, ‖y r ω‖ ≤ lam := fun r ω ↦ by
    dsimp only [y]; rw [causalFiniteMA, realToEucl1.norm_map, Real.norm_eq_abs]
    simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, abs_mul, abs_of_nonneg hlam]
    exact mul_le_of_le_one_right hlam (hX_bdd r ω)
  have hsm : ∀ r, AEStronglyMeasurable (y r) μ := fun r ↦
    ((causalFiniteMA_adapted (fun _ ↦ lam) 1 r).mono (pastSigma_le hX_meas _)).aestronglyMeasurable
  have hel_le : ∀ r, eLpNorm (y r) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal lam := fun r ↦ by
    refine (eLpNorm_mono_ae_real (hsm r) (Eventually.of_forall (hnorm_le r))).trans ?_
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg hlam]
  have hM : discMomentBound μ y q ≤ lam := by
    rw [discMomentBound_def, discMomentBoundENN_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hel_le)).trans_eq
      (ENNReal.toReal_ofReal hlam)
  have hce0 : ∀ r : ℕ, μ[y r | futureSigma X ((r : ℤ) + 1)] =ᵐ[μ] 0 := fun r ↦ by
    have hint_r : Integrable (y r) μ :=
      Integrable.of_bound (hsm r) lam (Eventually.of_forall (hnorm_le r))
    have hX_int : ∀ n, Integrable (X n) μ := fun n ↦
      Integrable.of_bound (hX_meas n).aestronglyMeasurable 1 (Eventually.of_forall (hX_bdd n))
    have hzero_r : ∫ ω, y r ω ∂μ = 0 :=
      (isZeroMeanDisc_iff.mp (causalFiniteMA_isZeroMeanDisc (fun _ ↦ lam) 1 hX_int hX_zero)) r
    filter_upwards [condExp_eq_const_of_indep (futureSigma_le hX_meas _)
      (indep_pastSigma_futureSigma hX_meas hX_indep r)
      (causalFiniteMA_adapted (fun _ ↦ lam) 1 r) hint_r] with ω hω
    rw [hω, hzero_r, Pi.zero_apply]
  have hg0 : discMixingCoeff μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1)) y q 0 ≤ lam := by
    rw [discMixingCoeff_def, discMixingCoeffENN_def]
    have h0 : ∀ r : {r : ℕ // 0 ≤ r},
        eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | futureSigma X (((r.1 - 0 : ℕ) : ℤ) + 1)]) ω)
          (ENNReal.ofReal q) μ ≤ ENNReal.ofReal lam := fun r ↦ by
      have hae : (fun ω ↦ y r.1 ω - (μ[y r.1 | futureSigma X (((r.1 - 0 : ℕ) : ℤ) + 1)]) ω) =ᵐ[μ]
          y r.1 := by
        filter_upwards [hce0 r.1] with ω hω; rw [Nat.sub_zero, hω, Pi.zero_apply, sub_zero]
      rw [eLpNorm_congr_ae hae]; exact hel_le r.1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le h0)).trans_eq
      (ENNReal.toReal_ofReal hlam)
  have hgtail : ∀ τ : ℕ, τ ≠ 0 →
      discMixingCoeff μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1)) y q τ = 0 := fun τ hτ ↦
    causalFiniteMA_discMixingCoeff_of_ge (fun _ ↦ lam) 1 1 hX_meas hX_bdd hq
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hτ))
  have hG : discMixingSum μ (fun k : ℕ ↦ futureSigma X ((k : ℤ) + 1)) y q ≤ lam := by
    rw [discMixingSum_def, tsum_eq_single 0 hgtail]; exact hg0
  exact ⟨hM, hG⟩

end DisproofHelpers

/-! ### Section 4: Disproof of literal `\label{lem:transformMixing}` -/

/-- Disproof of the literal `discMixingSum` bound in `\label{lem:transformMixing}`
(`main.tex:605-606`): Welch window overlap multiplies the mixing sum by an extra factor of
`M / K` (`M = 25, K = 1, L = 400, q = 2`). -/
theorem not_lem_transformMixing_literal :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n M K : ℕ}, 1 ≤ n → 1 ≤ M → 1 ≤ K →
        ∀ (ℱ ℱplus : ℕ → MeasurableSpace Ω)
          (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (R : ℤ → Matrix (Fin n) (Fin n) ℝ),
          IsDiscLMixing μ ℱ ℱplus y → IsZeroMeanDisc μ y →
          IsSecondOrderStationary μ y R →
          ∀ (s : ℝ), s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ (v : Fin M → ℝ), v ≠ 0 → ∀ (q : ℝ), 1 ≤ q →
          let w := welchFourierWeight v s
          let ŷ := spectralVec y M K w
          discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) ŷ q ≤
            2 * ((M : ℝ) / K) * discMomentBound μ ŷ q +
              contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) q) := by
  intro h
  have := isProbabilityMeasure_fairCoinProduct
  let ℱ : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ pastSigma rademacherSeq (k : ℤ)
  let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
  let y := causalFiniteMA rademacherSeq (fun _ ↦ 1) 400
  let R := maAutocovariance (fun _ ↦ 1) 400 1
  let v : Fin 25 → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := by intro h0; simpa [v] using congr_fun h0 0
  obtain ⟨hy_mix, hy_zero, hy_stat⟩ := rademacherMA_facts (fun _ ↦ 1) 400
  have hbound := h fairCoinProduct (n := 1) (M := 25) (K := 1) le_rfl (by norm_num) le_rfl
    ℱ ℱplus y R hy_mix hy_zero hy_stat 0 ⟨by norm_num, by norm_num⟩ v hv 2 one_le_two
  dsimp only at hbound
  let w := welchFourierWeight v 0
  let ŷ := spectralVec y 25 1 w
  let 𝒢plus : ℕ → MeasurableSpace (ℤ → Bool) :=
    fun i ↦ futureSigma rademacherSeq ((i : ℤ) + 25)
  have h𝒢_eq : (fun i ↦ ℱplus (i * 1 + (25 - 1))) = 𝒢plus := by
    ext i : 1; dsimp only [ℱplus, 𝒢plus]; congr 1; omega
  have hv_norm : ‖WithLp.toLp 2 v‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show ((25 : ℕ) : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_val : ∀ k : Fin 25, w k = ((5⁻¹ : ℝ) : ℂ) := fun k ↦ by
    dsimp only [w]; rw [welchFourierWeight_def]; simp [v, hv_norm]
  have hy_lp2 : ∀ r : ℕ, eLpNorm (y r) (ENNReal.ofReal 2) fairCoinProduct = ENNReal.ofReal 20 :=
    fun r ↦ (causalFiniteMA_eLpNorm_two (fun _ ↦ 1) 400 1
      rademacherSeq_measurable rademacherSeq_iIndepFun ⟨1, rademacherSeq_abs_le⟩
      rademacherSeq_integral_zero rademacherSeq_integral_sq r).trans (by
      rw [show (1 : ℝ) * ∑ _j ∈ Finset.range 400, (1 : ℝ) ^ 2 = 20 ^ 2 by simp; norm_num,
        Real.sqrt_sq (by norm_num)])
  have hM_bound : discMomentBound fairCoinProduct ŷ 2 ≤ 100 := by
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
    have hel_i : ∀ i : ℕ, eLpNorm (ŷ i) (ENNReal.ofReal 2) fairCoinProduct ≤ ENNReal.ofReal 100 :=
      fun i ↦ by
        have hŷ_eq : ŷ i = fun ω ↦ ∑ k : Fin 25,
            ((5⁻¹ : ℝ) : ℂ) • toComplexVec (y (i * 1 + k) ω) := by
          ext ω a; simp [ŷ, spectralVec_def, hw_val]
        rw [hŷ_eq]
        refine (eLpNorm_finset_sum_le (s := Finset.univ)
          (fun (k : Fin 25) ω ↦ ((5⁻¹ : ℝ) : ℂ) • toComplexVec (y (i * 1 + k) ω)) h2).trans ?_
        have hterm : ∀ k : Fin 25,
            eLpNorm (fun ω ↦ ((5⁻¹ : ℝ) : ℂ) • toComplexVec (y (i * 1 + k) ω))
              (ENNReal.ofReal 2) fairCoinProduct ≤ ENNReal.ofReal 4 := fun k ↦ by
          have hsm_c : AEStronglyMeasurable
              (fun ω ↦ ((5⁻¹ : ℝ) : ℂ) • toComplexVec (y (i * 1 + k) ω)) fairCoinProduct := by
            have hsm0 : StronglyMeasurable
                (fun ω ↦ ((5⁻¹ : ℝ) : ℂ) • toComplexVecₗᵢ 1 (y (i * 1 + k) ω)) :=
              (((toComplexVecₗᵢ 1).continuous.const_smul
                  ((5⁻¹ : ℝ) : ℂ)).comp_stronglyMeasurable
                ((hy_mix.adapted (i * 1 + k)).mono (hy_mix.pastFuture.le_past (i * 1 + k))))
            simpa only [toComplexVecₗᵢ_apply] using
              hsm0.aestronglyMeasurable (μ := fairCoinProduct)
          have hsm_r : AEStronglyMeasurable (fun ω ↦ (5⁻¹ : ℝ) • y (i * 1 + k) ω)
              fairCoinProduct :=
            (((hy_mix.adapted (i * 1 + k)).mono
              (hy_mix.pastFuture.le_past (i * 1 + k))).const_smul (5⁻¹ : ℝ)).aestronglyMeasurable
          rw [eLpNorm_congr_norm_ae hsm_c hsm_r (Eventually.of_forall fun ω ↦ by
            rw [norm_smul, norm_smul, Complex.norm_real, norm_toComplexVec])]
          change eLpNorm ((5⁻¹ : ℝ) • y (i * 1 + k)) (ENNReal.ofReal 2) fairCoinProduct ≤ _
          rw [eLpNorm_const_smul, hy_lp2 (i * 1 + k), Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [discMomentBound_def, discMomentBoundENN_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hel_i)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hcont_bound : contMixingSum fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2 ≤ 8000 := by
    have hgamma_val : ∀ τ : ℕ, discMixingCoeff fairCoinProduct ℱplus y 2 τ =
        Real.sqrt (∑ j ∈ Finset.Ico τ 400, (1 : ℝ) ^ 2) := fun τ ↦ by
      simpa [y, one_mul] using causalFiniteMA_discMixingCoeff_two (fun _ ↦ 1) 400 1
        rademacherSeq_measurable rademacherSeq_iIndepFun
        ⟨1, rademacherSeq_abs_le⟩ rademacherSeq_integral_zero rademacherSeq_integral_sq τ
    have hcoeff_le : ∀ τ : ℝ, 0 ≤ τ →
        contMixingCoeff fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2 τ ≤
          discMixingCoeff fairCoinProduct ℱplus y 2 ⌊τ⌋₊ := fun τ hτ ↦
      (contMixingCoeff_floorEmbed_le hy_mix one_le_two hτ).trans_eq (max_eq_left (by
        rw [hgamma_val, hgamma_val]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (Nat.le_succ _) le_rfl) fun _ _ _ ↦ sq_nonneg _)))
    have hcoeff_zero : ∀ τ : ℝ, 400 ≤ τ →
        contMixingCoeff fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2 τ = 0 := fun τ hτ ↦
      le_antisymm ((hcoeff_le τ (by linarith)).trans_eq (by
        rw [hgamma_val, Finset.Ico_eq_empty_of_le (Nat.le_floor hτ)]; simp))
        (contMixingCoeff_nonneg _ _ _ _ _)
    have hind_eq : (Set.Ici (0 : ℝ)).indicator
          (contMixingCoeff fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2) =
        (Set.Ico (0 : ℝ) 400).indicator
          (contMixingCoeff fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2) := by
      ext τ; by_cases h0 : 0 ≤ τ <;> by_cases h400 : τ < 400 <;>
        simp [h0, h400, (fun h ↦ hcoeff_zero τ (not_lt.mp h))]
    rw [contMixingSum_def, ← integral_indicator measurableSet_Ici, hind_eq,
      integral_indicator measurableSet_Ico]
    calc ∫ τ in Set.Ico (0 : ℝ) 400,
          contMixingCoeff fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) 2 τ
        ≤ ∫ _τ in Set.Ico (0 : ℝ) 400, (20 : ℝ) := by
          refine setIntegral_mono_on
            ((integrableOn_contMixingCoeff_floorEmbed hy_mix one_le_two).mono_set
              Set.Ico_subset_Ici_self)
            (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun τ hτ ↦ ?_
          refine (hcoeff_le τ hτ.1).trans ?_
          rw [hgamma_val, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20), show (20 : ℝ) ^ 2 = 400 by
            norm_num]
          refine Real.sqrt_le_sqrt ?_
          simp only [one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le 400 ⌊τ⌋₊
      _ = 8000 := by
          rw [setIntegral_const, Real.volume_real_Ico_of_le (by norm_num), smul_eq_mul]; norm_num
  let winIdx (i : ℕ) : Finset ℤ := Finset.Ico ((i : ℤ) - 399) ((i : ℤ) + 25)
  let c (i : ℕ) (m : ℤ) : ℝ := (5 : ℝ)⁻¹ * ((Finset.univ : Finset (Fin 25)).filter
    fun k : Fin 25 ↦ (i : ℤ) + (k.1 : ℤ) - 399 ≤ m ∧ m ≤ (i : ℤ) + (k.1 : ℤ)).card
  have hŷ_sum_rep : ∀ (i : ℕ) (ω : ℤ → Bool),
      ŷ i ω = realToEucl1C (∑ m ∈ winIdx i, c i m * rademacherSeq m ω) := fun i ω ↦ by
    have htoC : ∀ x : ℝ, toComplexVec (realToEucl1 x) = realToEucl1C x := fun _ ↦ by ext; simp
    have hsmul : ∀ r x : ℝ, ((r : ℝ) : ℂ) • realToEucl1C x = realToEucl1C (r * x) := fun _ _ ↦ by
      ext; simp
    have hinner : ∀ k : Fin 25,
        (∑ j ∈ Finset.range 400, 1 * rademacherSeq (((i * 1 + (k : ℕ) : ℕ) : ℤ) - j) ω) =
          ∑ m ∈ winIdx i, (if (i : ℤ) + (k.1 : ℤ) - 399 ≤ m ∧ m ≤ (i : ℤ) + (k.1 : ℤ)
            then (1 : ℝ) else 0) * rademacherSeq m ω := fun k ↦ by
      have hinj : Function.Injective (fun j : ℕ ↦ (i : ℤ) + (k.1 : ℤ) - j) := fun a b hab ↦ by
        dsimp only at hab; omega
      let emb : ℕ ↪ ℤ := ⟨fun j : ℕ ↦ (i : ℤ) + (k.1 : ℤ) - j, hinj⟩
      have hemb : ∀ j : ℕ, emb j = (i : ℤ) + (k.1 : ℤ) - j := fun _ ↦ rfl
      have hmap : (Finset.range 400).map emb = (winIdx i).filter
          (fun m ↦ (i : ℤ) + (k.1 : ℤ) - 399 ≤ m ∧ m ≤ (i : ℤ) + (k.1 : ℤ)) := by
        ext m; simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico,
          winIdx, hemb]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have := k.isLt
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rintro ⟨_, h1, h2⟩; refine ⟨((i : ℤ) + (k.1 : ℤ) - m).toNat, by omega, ?_⟩
          omega
      have hl : (∑ j ∈ Finset.range 400, 1 * rademacherSeq (((i * 1 + (k : ℕ) : ℕ) : ℤ) - j) ω) =
          ∑ m ∈ (Finset.range 400).map emb, rademacherSeq m ω := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_mul, hemb]; congr 1; push_cast; ring
      rw [hl, hmap, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
    have hsum_comm : ((5 : ℝ)⁻¹ * ∑ k : Fin 25,
          ∑ j ∈ Finset.range 400, 1 * rademacherSeq (((i * 1 + (k : ℕ) : ℕ) : ℤ) - j) ω) =
          ∑ m ∈ winIdx i, c i m * rademacherSeq m ω := by
      simp_rw [hinner]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, c]
      ring
    rw [← hsum_comm]; dsimp only [ŷ]; rw [spectralVec_def]
    simp_rw [y, causalFiniteMA, htoC, hw_val, hsmul, ← map_sum realToEucl1C, Finset.mul_sum]
  have hŷ_bdd : ∀ (i : ℕ) (ω : ℤ → Bool), ‖ŷ i ω‖ ≤ 2120 := fun i ω ↦ by
    rw [hŷ_sum_rep i ω, realToEucl1C.norm_map, Real.norm_eq_abs]
    calc |∑ m ∈ winIdx i, c i m * rademacherSeq m ω|
        ≤ ∑ m ∈ winIdx i, |c i m * rademacherSeq m ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ winIdx i, (5 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine (mul_le_of_le_one_right (by positivity) (rademacherSeq_abs_le m ω)).trans ?_
          have hcard : (((Finset.univ : Finset (Fin 25)).filter (fun k : Fin 25 ↦
              (i : ℤ) + (k.1 : ℤ) - 399 ≤ m ∧ m ≤ (i : ℤ) + (k.1 : ℤ))).card : ℝ) ≤ 25 := by
            exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin 25)) _).trans_eq
              (by simp)
          dsimp only [c]; linarith
      _ ≤ 424 * 5 := by
          simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, winIdx]
          have : ((i : ℤ) + 25 - ((i : ℤ) - 399)).toNat = 424 := by omega
          rw [this]; norm_num
      _ = 2120 := by norm_num
  have hŷ_sm : ∀ i : ℕ, StronglyMeasurable[pastSigma rademacherSeq ((i : ℤ) + 24)] (ŷ i) :=
    fun i ↦ by
      rw [show ŷ i = fun ω ↦ realToEucl1C (∑ m ∈ winIdx i, c i m * rademacherSeq m ω) from
        funext (hŷ_sum_rep i)]
      refine realToEucl1C.continuous.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
        fun m hm ↦ (measurable_const.mul (measurable_pastSigma_of_le rademacherSeq (by
          have := (Finset.mem_Ico.mp hm).2; omega))).stronglyMeasurable)
  have hŷ_zero_tail : ∀ ℓ : ℕ, 424 ≤ ℓ → discMixingCoeff fairCoinProduct 𝒢plus ŷ 2 ℓ = 0 :=
    fun ℓ hℓ ↦ discMixingCoeff_eq_zero_of_stronglyMeasurable (fun k ↦ futureSigma_le
      rademacherSeq_measurable ((k : ℤ) + 25)) (fun r ↦ Integrable.of_bound
      ((hŷ_sm r).mono (pastSigma_le rademacherSeq_measurable _)).aestronglyMeasurable
      2120 (Eventually.of_forall (hŷ_bdd r))) fun r hr ↦ by
        rw [show ŷ r = fun ω ↦ realToEucl1C (∑ m ∈ winIdx r, c r m * rademacherSeq m ω) from
          funext (hŷ_sum_rep r)]
        exact realToEucl1C.continuous.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
          fun m hm ↦ (measurable_const.mul (measurable_futureSigma_of_le rademacherSeq (by
            have := (Finset.mem_Ico.mp hm).1; omega))).stronglyMeasurable)
  have hŷ_summable : Summable (discMixingCoeff fairCoinProduct 𝒢plus ŷ 2) :=
    summable_of_ne_finset_zero (s := Finset.range 424) fun ℓ hℓ ↦
      hŷ_zero_tail ℓ (not_lt.mp fun h ↦ hℓ (Finset.mem_range.mpr h))
  have hŷ_lower : ∀ ℓ ∈ Finset.Ico 25 300, 50 ≤ discMixingCoeff fairCoinProduct 𝒢plus ŷ 2 ℓ := by
    intro ℓ hℓ
    have hℓ_lo : 25 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
    have hℓ_hi : ℓ < 300 := (Finset.mem_Ico.mp hℓ).2
    have hS_int : Integrable (fun ω ↦ ∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω) fairCoinProduct :=
      integrable_finsetSum (winIdx ℓ) fun m _ ↦ (rademacherSeq_integrable m).const_mul (c ℓ m)
    have h𝒢0 : 𝒢plus (ℓ - ℓ) = futureSigma rademacherSeq 25 := by
      dsimp only [𝒢plus]; congr 1; omega
    have hcomp := realToEucl1C.toContinuousLinearMap.comp_condExp_comm (m := 𝒢plus (ℓ - ℓ)) hS_int
    have hce_sc := condExp_finset_sum_futureSigma rademacherSeq_measurable rademacherSeq_iIndepFun
      rademacherSeq_integrable rademacherSeq_integral_zero (winIdx ℓ) (c ℓ) 25
    have hdiff_ae : (fun ω ↦ ŷ ℓ ω - (fairCoinProduct[ŷ ℓ | 𝒢plus (ℓ - ℓ)]) ω) =ᵐ[fairCoinProduct]
        fun ω ↦ realToEucl1C (∑ m ∈ (winIdx ℓ).filter (· < 25), c ℓ m * rademacherSeq m ω) := by
      have hma_eq : ŷ ℓ = fun ω ↦
          realToEucl1C.toContinuousLinearMap (∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω) :=
        funext (hŷ_sum_rep ℓ)
      rw [h𝒢0] at hcomp ⊢
      filter_upwards [hcomp, hce_sc] with ω h1 h2
      have h1' : realToEucl1C (fairCoinProduct[fun ω' ↦ ∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω' |
          futureSigma rademacherSeq 25] ω) =
          fairCoinProduct[fun ω' ↦ realToEucl1C.toContinuousLinearMap
            (∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω') | futureSigma rademacherSeq 25] ω := h1
      rw [hma_eq]
      change realToEucl1C (∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω) -
        fairCoinProduct[fun ω' ↦ realToEucl1C.toContinuousLinearMap
          (∑ m ∈ winIdx ℓ, c ℓ m * rademacherSeq m ω') | futureSigma rademacherSeq 25] ω = _
      rw [← h1', ← map_sub, h2]
    have hlp_eq : lpNorm fairCoinProduct 2
        (fun ω ↦ ŷ ℓ ω - (fairCoinProduct[ŷ ℓ | 𝒢plus (ℓ - ℓ)]) ω) =
        Real.sqrt (∑ m ∈ (winIdx ℓ).filter (· < 25), (c ℓ m) ^ 2) := by
      rw [lpNorm_def, eLpNorm_congr_ae hdiff_ae, ← lpNorm_def,
        lpNorm_two_realToEucl1C_rademacherSum]
    have hsum_ge : (2500 : ℝ) ≤ ∑ m ∈ (winIdx ℓ).filter (· < 25), (c ℓ m) ^ 2 := by
      have hsub : Finset.Ico ((ℓ : ℤ) - 375) 25 ⊆ (winIdx ℓ).filter (· < 25) := fun m hm ↦ by
        simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_filter, Finset.mem_Ico, winIdx]
        exact ⟨⟨by omega, by omega⟩, hm.2⟩
      have hc_eq : ∀ m ∈ Finset.Ico ((ℓ : ℤ) - 375) 25, c ℓ m = 5 := fun m hm ↦ by
        simp only [Finset.mem_Ico] at hm
        have hflt : (Finset.univ : Finset (Fin 25)).filter (fun k : Fin 25 ↦
            (ℓ : ℤ) + (k.1 : ℤ) - 399 ≤ m ∧ m ≤ (ℓ : ℤ) + (k.1 : ℤ)) = Finset.univ := by
          ext k; have := k.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨by omega, by omega⟩
        simp only [c, hflt, Finset.card_univ, Fintype.card_fin]; norm_num
      calc (2500 : ℝ) ≤ ((Finset.Ico ((ℓ : ℤ) - 375) 25).card : ℝ) * 25 := by
            have hcard : (Finset.Ico ((ℓ : ℤ) - 375) 25).card = 400 - ℓ := by
              simp only [Int.card_Ico]; omega
            rw [hcard]
            have : (100 : ℝ) ≤ ((400 - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 100 ≤ 400 - ℓ)
            linarith
        _ = ∑ _m ∈ Finset.Ico ((ℓ : ℤ) - 375) 25, (25 : ℝ) := by simp [Finset.sum_const]
        _ = ∑ m ∈ Finset.Ico ((ℓ : ℤ) - 375) 25, (c ℓ m) ^ 2 :=
            Finset.sum_congr rfl fun m hm ↦ by rw [hc_eq m hm]; norm_num
        _ ≤ ∑ m ∈ (winIdx ℓ).filter (· < 25), (c ℓ m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have h50 : 50 ≤ lpNorm fairCoinProduct 2
        (fun ω ↦ ŷ ℓ ω - (fairCoinProduct[ŷ ℓ | 𝒢plus (ℓ - ℓ)]) ω) := by
      rw [hlp_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50), show (50 : ℝ) ^ 2 = 2500 by norm_num]
      exact Real.sqrt_le_sqrt hsum_ge
    exact h50.trans (lpNorm_sub_condExp_le_discMixingCoeff_of_bound
      (fun r ↦ ((hŷ_sm r).mono (pastSigma_le rademacherSeq_measurable _)).aestronglyMeasurable)
      2120 (by norm_num) hŷ_bdd one_le_two le_rfl)
  have hG_lower : 13750 ≤ discMixingSum fairCoinProduct 𝒢plus ŷ 2 := by
    rw [discMixingSum_def]
    calc (13750 : ℝ) = ∑ _ℓ ∈ Finset.Ico 25 300, (50 : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; norm_num
      _ ≤ ∑ ℓ ∈ Finset.Ico 25 300, discMixingCoeff fairCoinProduct 𝒢plus ŷ 2 ℓ :=
          Finset.sum_le_sum hŷ_lower
      _ ≤ ∑' ℓ : ℕ, discMixingCoeff fairCoinProduct 𝒢plus ŷ 2 ℓ :=
          hŷ_summable.sum_le_tsum (Finset.Ico 25 300) (fun _ _ ↦ discMixingCoeff_nonneg _ _ _ _ _)
  rw [h𝒢_eq] at hbound; norm_num at hbound; linarith


end Papers.arxiv_2410_02951
