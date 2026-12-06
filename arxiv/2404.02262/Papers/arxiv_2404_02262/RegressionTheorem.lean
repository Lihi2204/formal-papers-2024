module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.RegressionConcentration

/-!
# Universal $k$-NN Regression Consistency (`arXiv:2404.02262v1`)

This module establishes universal $L^2$ consistency of the inhomogeneous $k$-nearest neighbour
($k$-NN) regressor (Theorem 2.1) from Section 2 of Ghurumuruhan Ganesan,
*Classification and Regression Error Bounds for Inhomogenous Data With Applications to Wireless
Networks* (`arXiv:2404.02262v1`).

## Main declarations

- `canonicalKnnCount`, `canonicalKnnCount_pos`, `tendsto_canonicalKnnCount_atTop`,
  `tendsto_canonicalKnnCount_div_atTop_zero`: canonical schedule `k(n) = max 1 (Nat.sqrt n)` and
  its asymptotic growth properties.
- `regPointwiseMSE_knnUniversalRegressor_le_four_mul_sq`,
  `integrable_regPointwiseMSE_knnUniversalRegressor_mul_density`,
  `tendsto_setIntegral_compl_regGoodSet_inv_zero`: global pointwise MSE bound, integrability
  against `f n`, and vanishing tail density mass outside `regGoodSet`.
- `tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto`, `tendsto_regAvgMSE_knnUniversalRegressor`,
  `isConsistentRegressor_knnUniversalRegressor`, `exists_universalRegressor_tendsto_regAvgMSE`:
  Theorem 2.1 proving Cesàro average MSE convergence to the noise variance `σSq`.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 2, Theorem 2.1: `canonicalKnnCount`,
    `tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto`,
    `tendsto_regAvgMSE_knnUniversalRegressor`, `isConsistentRegressor_knnUniversalRegressor`,
    `exists_universalRegressor_tendsto_regAvgMSE`.

## Formalization notes

- Theorem 2.1 requires a boundedness or moment hypothesis on `h`; see
  `Papers/arxiv_2404_02262/RegressionCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Canonical neighbour-count schedule and Theorem 2.1 -/

section MainTheorem

/-- Canonical universal nearest-neighbour count schedule `k(n) = max 1 (Nat.sqrt n)`. -/
@[nolint defsWithUnderscore]
def canonicalKnnCount (n : ℕ) : ℕ := max 1 (Nat.sqrt n)

/-- Function-level definitional expansion of `canonicalKnnCount`. -/
theorem canonicalKnnCount_def : canonicalKnnCount = fun n : ℕ ↦ max 1 (Nat.sqrt n) := by rfl

/-- Pointwise evaluation of `canonicalKnnCount n`. -/
@[simp, grind =]
theorem canonicalKnnCount_apply (n : ℕ) : canonicalKnnCount n = max 1 (Nat.sqrt n) := by rfl

/-- Positivity of `canonicalKnnCount n` for every `n : ℕ`. -/
theorem canonicalKnnCount_pos (n : ℕ) : 0 < canonicalKnnCount n := by
  rw [canonicalKnnCount_apply]
  exact lt_max_of_lt_left Nat.zero_lt_one

/-- Divergence `canonicalKnnCount n → ∞` as `n → ∞`. -/
theorem tendsto_canonicalKnnCount_atTop : Tendsto canonicalKnnCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn ↦ ?_⟩
  rw [canonicalKnnCount_apply]
  exact (Nat.le_sqrt.mpr hn).trans (le_max_right 1 _)

/-- Sublinear growth `(canonicalKnnCount n : ℝ) / (n : ℝ) → 0` as `n → ∞`. -/
theorem tendsto_canonicalKnnCount_div_atTop_zero :
    Tendsto (fun n ↦ (canonicalKnnCount n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (canonicalKnnCount n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_canonicalKnnCount_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hinv
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have hkeq : canonicalKnnCount n = Nat.sqrt n := max_eq_right hsqrt_pos
  have hsq_le : (canonicalKnnCount n : ℝ) * (canonicalKnnCount n : ℝ) ≤ (n : ℝ) := by
    rw [hkeq]
    exact_mod_cast Nat.sqrt_le n
  have hk_pos : (0 : ℝ) < (canonicalKnnCount n : ℝ) :=
    Nat.cast_pos.mpr (canonicalKnnCount_pos n)
  exact (div_le_div_of_nonneg_left hk_pos.le (mul_pos hk_pos hk_pos) hsq_le).trans_eq
    (by field_simp [hk_pos.ne'])

/-- Global pointwise bound
`regPointwiseMSE (knnUniversalRegressor d k) f h ν n x ≤ (2 * (M + C)) ^ 2` for bounded regression
function `h` and bounded noise. -/
theorem regPointwiseMSE_knnUniversalRegressor_le_four_mul_sq {d : ℕ} (k : ℕ → ℕ)
    {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h) (hM : ∀ y, |h y| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (n : ℕ) (x : Euc d) :
    regPointwiseMSE (knnUniversalRegressor d k) f h ν n x ≤ (2 * (M + C)) ^ 2 := by
  have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  rw [regPointwiseMSE_apply]
  refine (integral_mono_ae (integrable_sq_knnUniversalRegressor_sub k hf hh hM hν n x)
    (integrable_const _) (ae_sq_knnUniversalRegressor_sub_le k hf hh hM hν n x)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Lebesgue integrability of `x ↦ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x * f n x`
against `volume`. -/
theorem integrable_regPointwiseMSE_knnUniversalRegressor_mul_density {d : ℕ} (k : ℕ → ℕ)
    {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h) (hM : ∀ y, |h y| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (n : ℕ) :
    Integrable (fun x ↦ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x * f n x)
      volume := by
  have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  simp_rw [regPointwiseMSE_apply]
  have hmeas : StronglyMeasurable (Function.uncurry
      fun (smp : Fin n → Euc d × ℝ) (x : Euc d) ↦
        (knnUniversalRegressor d k n smp x - h x) ^ 2) :=
    (((measurable_knnUniversalRegressor_uncurry k n).sub
      (hh.comp measurable_snd)).pow_const 2).stronglyMeasurable
  refine ((hf n).integrable.const_mul ((2 * (M + C)) ^ 2)).mono'
    (hmeas.integral_prod_left.aestronglyMeasurable.mul
      (hf n).measurable.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x :=
    regPointwiseMSE_nonneg _ _ _ _ _ _
  rw [regPointwiseMSE_apply] at hnn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg ((hf n).nonneg x)]
  have hle := regPointwiseMSE_knnUniversalRegressor_le_four_mul_sq k hf hh hM hν n x
  rw [regPointwiseMSE_apply] at hle
  exact mul_le_mul_of_nonneg_right hle ((hf n).nonneg x)

/-- **Vanishing tail density mass outside `regGoodSet`**: as `m → ∞`, the `fLim`-integral over the
complement of `regGoodSet fLim ((m + 1)⁻¹)` converges to `0`. -/
theorem tendsto_setIntegral_compl_regGoodSet_inv_zero {d : ℕ} {fLim : Euc d → ℝ}
    (hfLim : IsProbDensityOn volume fLim) :
    Tendsto (fun m : ℕ ↦ ∫ x in (regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ, fLim x) atTop (𝓝 0) := by
  let F : ℕ → Euc d → ℝ := fun m ↦ ((regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ).indicator fLim
  have hS_meas : ∀ m : ℕ, MeasurableSet ((regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ) := by
    intro m
    rw [regGoodSet_def]
    exact ((measurableSet_lt measurable_const hfLim.measurable).inter
      (measurableSet_lt hfLim.measurable measurable_const)).compl
  have hF_eq : ∀ m : ℕ, ∫ x in (regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ, fLim x = ∫ x, F m x :=
    fun m ↦ (integral_indicator (hS_meas m)).symm
  simp_rw [hF_eq]
  rw [← integral_zero (Euc d) ℝ]
  refine tendsto_integral_of_dominated_convergence fLim
    (fun m ↦ (hfLim.measurable.indicator (hS_meas m)).aestronglyMeasurable)
    hfLim.integrable (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · dsimp [F]
    by_cases hx : x ∈ (regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ
    · simp [hx, abs_of_nonneg (hfLim.nonneg x)]
    · simp [hx, hfLim.nonneg x]
  · refine tendsto_const_nhds.congr' ?_
    by_cases hfx0 : fLim x = 0
    · refine Eventually.of_forall fun m ↦ ?_
      dsimp [F]
      by_cases hx : x ∈ (regGoodSet fLim (((m : ℝ) + 1)⁻¹))ᶜ <;> simp [hx, hfx0]
    · have hfx_pos : 0 < fLim x := (hfLim.nonneg x).lt_of_ne' hfx0
      filter_upwards [eventually_gt_atTop ⌈max ((fLim x)⁻¹) (fLim x)⌉₊] with m hm
      have hm_gt : max ((fLim x)⁻¹) (fLim x) < (m : ℝ) + 1 :=
        (Nat.le_ceil _).trans_lt ((Nat.cast_lt.mpr hm).trans (lt_add_one _))
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      have hgood : x ∈ regGoodSet fLim (((m : ℝ) + 1)⁻¹) := by
        rw [mem_regGoodSet_iff, inv_inv]
        exact ⟨(inv_lt_comm₀ hm_pos hfx_pos).mpr
          ((le_max_left ((fLim x)⁻¹) (fLim x)).trans_lt hm_gt),
          (le_max_right _ _).trans_lt hm_gt⟩
      dsimp [F]
      simp [hgood]

/-- **Universal $k$-NN regression consistency for any admissible neighbour-count schedule `k`**:
if `k(n) → ∞` and `k(n) / n → 0`, then the Cesàro average MSE of `knnUniversalRegressor d k`
converges to the noise variance `σSq`. -/
theorem tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ} {M C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim : IsProbDensityOn volume fLim)
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n) :
    Tendsto (regAvgMSE (knnUniversalRegressor d k) f h ν) atTop (𝓝 σSq) := by
  let g := knnUniversalRegressor d k
  have hh_meas : Measurable h := hh_uc.continuous.measurable
  let K : ℝ := (2 * (M + C)) ^ 2
  have hK1_pos : 0 < K + 1 := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_order.mp (tendsto_setIntegral_compl_regGoodSet_inv_zero hfLim)).2
    (ε / (4 * (K + 1))) (by positivity)).exists
  let ζ : ℝ := ((m : ℝ) + 1)⁻¹
  let S := (regGoodSet fLim ζ)ᶜ
  have hζ_pos : 0 < ζ := by positivity
  have hS_meas : MeasurableSet S := by
    dsimp [S]
    rw [regGoodSet_def]
    exact ((measurableSet_lt measurable_const hfLim.measurable).inter
      (measurableSet_lt hfLim.measurable measurable_const)).compl
  have hunif := tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet hd hf
    hfLim_uc h_cesaro hh_uc hM hν hk_top hk_ratio hkn hζ_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendstoUniformlyOn_iff.mp hunif) (ε / 4) (by positivity))
  let b : ℕ → ℝ := fun i ↦ if i < N₀ then K else ε / 4
  have hb_cesaro : Tendsto (inhomCesaroMean b) atTop (𝓝 (ε / 4)) := by
    refine tendsto_inhomCesaroMean_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N₀] with i hi
    simp [b, Nat.not_lt.mpr hi]
  have hcesaro_compl :
      Tendsto (fun n ↦ ∫ x in S, inhomCesaroMean (fun i ↦ f i x) n)
        atTop (𝓝 (∫ x in S, fLim x)) :=
    tendsto_setIntegral_inhomCesaroMean_of_isProbDensityOn hf hfLim h_cesaro S
  have hstep_eq : ∀ i : ℕ, regStepMSE g f h ν i =
      (∫ x, regPointwiseMSE g f h ν i x * f i x) + σSq := fun i ↦
    regStepMSE_eq_integral_add_sigmaSq g hf hh_meas hν
      (integrable_sq_knnUniversalRegressor_sub k hf hh_meas hM hν i)
      (integrable_regPointwiseMSE_knnUniversalRegressor_mul_density k hf hh_meas hM hν i)
  have hstep_low : ∀ i : ℕ, σSq ≤ regStepMSE g f h ν i := fun i ↦
    sigmaSq_le_regStepMSE g hf hh_meas hν
      (integrable_sq_knnUniversalRegressor_sub k hf hh_meas hM hν i)
      (integrable_regPointwiseMSE_knnUniversalRegressor_mul_density k hf hh_meas hM hν i)
  have hstep_up : ∀ i : ℕ, regStepMSE g f h ν i ≤ (b i + K * (∫ x in S, f i x)) + σSq := by
    intro i
    rw [hstep_eq i]
    have hpt : ∀ x,
        regPointwiseMSE g f h ν i x * f i x ≤ b i * f i x + K * S.indicator (f i) x := by
      intro x
      have hbi_nn : 0 ≤ b i := by dsimp [b]; split_ifs <;> positivity
      by_cases hx : x ∈ regGoodSet fLim ζ
      · have hbi_le : regPointwiseMSE g f h ν i x ≤ b i := by
          dsimp [b]
          split_ifs with hi
          · exact regPointwiseMSE_knnUniversalRegressor_le_four_mul_sq k hf hh_meas hM hν i x
          · have hlt := hN₀ i (Nat.le_of_not_lt hi) x hx
            have hnn : 0 ≤ regPointwiseMSE g f h ν i x := regPointwiseMSE_nonneg _ _ _ _ _ _
            rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at hlt
            exact hlt.le
        have h1 := mul_le_mul_of_nonneg_right hbi_le ((hf i).nonneg x)
        have h2 : 0 ≤ K * S.indicator (f i) x := by dsimp [S]; simp [hx]
        linarith
      · have h1 := mul_le_mul_of_nonneg_right
          (regPointwiseMSE_knnUniversalRegressor_le_four_mul_sq k hf hh_meas hM hν i x)
          ((hf i).nonneg x)
        have h2 : 0 ≤ b i * f i x := mul_nonneg hbi_nn ((hf i).nonneg x)
        have hxS : x ∈ S := hx
        rw [indicator_of_mem hxS]
        linarith
    have hint1 : Integrable (fun x ↦ b i * f i x) volume := (hf i).integrable.const_mul (b i)
    have hint2 : Integrable (fun x ↦ K * S.indicator (f i) x) volume :=
      ((hf i).integrable.indicator hS_meas).const_mul K
    have hint12 : Integrable (fun x ↦ b i * f i x + K * S.indicator (f i) x) volume :=
      hint1.add hint2
    have hint_le := integral_mono
      (integrable_regPointwiseMSE_knnUniversalRegressor_mul_density k hf hh_meas hM hν i)
      hint12 hpt
    rw [integral_add hint1 hint2, integral_const_mul, (hf i).integral_eq_one, mul_one,
      integral_const_mul, integral_indicator hS_meas] at hint_le
    linarith
  have hcompl_lt := (tendsto_order.mp hcesaro_compl).2 (ε / (4 * (K + 1))) hm
  have hb_lt := (tendsto_order.mp hb_cesaro).2 (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcompl_lt.and (hb_lt.and (eventually_ne_atTop 0)))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rcases hN₁ n hn with ⟨hn_compl, hn_b, hn0⟩
  have havg_low : σSq ≤ regAvgMSE g f h ν n := sigmaSq_le_regAvgMSE g hn0 (fun i _ ↦ hstep_low i)
  have havg_up : regAvgMSE g f h ν n ≤
      inhomCesaroMean b n + K * (∫ x in S, inhomCesaroMean (fun i ↦ f i x) n) + σSq := by
    rw [regAvgMSE_apply]
    have hle := inhomCesaroMean_le_of_forall_le (n := n) (a := regStepMSE g f h ν)
      (b := fun i ↦ (b i + K * (∫ x in S, f i x)) + σSq) (fun i _ ↦ hstep_up i)
    rw [inhomCesaroMean_add, inhomCesaroMean_const hn0, inhomCesaroMean_add] at hle
    have hK_int : inhomCesaroMean (fun i ↦ K * (∫ x in S, f i x)) n =
        K * (∫ x in S, inhomCesaroMean (fun i ↦ f i x) n) := by
      simp only [inhomCesaroMean_apply, ← Finset.mul_sum]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf i).integrable.integrableOn]
      ring
    linarith
  have hK_term : K * (∫ x in S, inhomCesaroMean (fun i ↦ f i x) n) ≤ ε / 4 := by
    have h1 := mul_le_mul (by linarith : K ≤ K + 1) hn_compl.le
      (integral_nonneg fun x ↦ inhomCesaroMean_nonneg fun i _ ↦ (hf i).nonneg x) (by positivity)
    have h2 : (K + 1) * (ε / (4 * (K + 1))) = ε / 4 := by field_simp [hK1_pos.ne']
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr havg_low)]
  linarith

/-- **Universal $k$-NN regression consistency** for the canonical schedule
`knnUniversalRegressor d canonicalKnnCount`. -/
theorem tendsto_regAvgMSE_knnUniversalRegressor {d : ℕ} (hd : 0 < d) {f : ℕ → Euc d → ℝ}
    {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim : IsProbDensityOn volume fLim)
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) :
    Tendsto (regAvgMSE (knnUniversalRegressor d canonicalKnnCount) f h ν) atTop (𝓝 σSq) := by
  refine tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto hd hf hfLim hfLim_uc h_cesaro
    hh_uc hM hν tendsto_canonicalKnnCount_atTop tendsto_canonicalKnnCount_div_atTop_zero ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalKnnCount_apply]
  exact max_le hn (Nat.sqrt_le_self n)

/-- **Consistency predicate `IsConsistentRegressor`** for
`knnUniversalRegressor d canonicalKnnCount`. -/
theorem isConsistentRegressor_knnUniversalRegressor {d : ℕ} (hd : 0 < d) {f : ℕ → Euc d → ℝ}
    {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim : IsProbDensityOn volume fLim)
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) :
    IsConsistentRegressor (knnUniversalRegressor d canonicalKnnCount) f h ν σSq :=
  isConsistentRegressor_of_integrable hf hh_uc.continuous.measurable hν
    (measurable_knnUniversalRegressor_uncurry canonicalKnnCount)
    (integrable_sq_knnUniversalRegressor_sub canonicalKnnCount hf hh_uc.continuous.measurable hM hν)
    (integrable_regPointwiseMSE_knnUniversalRegressor_mul_density canonicalKnnCount hf
      hh_uc.continuous.measurable hM hν)
    (tendsto_regAvgMSE_knnUniversalRegressor hd hf hfLim hfLim_uc h_cesaro hh_uc hM hν)

/-- **Existential universal regression consistency**: in every positive dimension `d > 0`, there
exists a jointly measurable universal regressor `g` (instantiated by
`knnUniversalRegressor d canonicalKnnCount`) that is `IsConsistentRegressor` (including `L^2`
integrability of all step expectations) and whose Cesàro average MSE converges to `σSq` across all
admissible inhomogeneous density sequences, bounded uniformly continuous regression functions, and
bounded zero-mean noise sequences. -/
theorem exists_universalRegressor_tendsto_regAvgMSE {d : ℕ} (hd : 0 < d) :
    ∃ g : UniversalRegressor d, (∀ n, Measurable (Function.uncurry (g n))) ∧
      ∀ (f : ℕ → Euc d → ℝ) (fLim : Euc d → ℝ) (h : Euc d → ℝ)
        (ν : ℕ → Measure ℝ) (M C σSq : ℝ),
        (∀ i, IsProbDensityOn volume (f i)) → IsProbDensityOn volume fLim →
        UniformContinuous fLim → HasUniformCesaroConvergence f fLim → UniformContinuous h →
        (∀ x, |h x| ≤ M) → (∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) →
        Tendsto (regAvgMSE g f h ν) atTop (𝓝 σSq) ∧ IsConsistentRegressor g f h ν σSq :=
  ⟨knnUniversalRegressor d canonicalKnnCount,
    measurable_knnUniversalRegressor_uncurry canonicalKnnCount,
    fun _ _ _ _ _ _ _ hf hfLim hfLim_uc h_cesaro hh_uc hM hν ↦
      ⟨tendsto_regAvgMSE_knnUniversalRegressor hd hf hfLim hfLim_uc h_cesaro hh_uc hM hν,
       isConsistentRegressor_knnUniversalRegressor hd hf hfLim hfLim_uc h_cesaro hh_uc hM hν⟩⟩

end MainTheorem

end Papers.arxiv_2404_02262
