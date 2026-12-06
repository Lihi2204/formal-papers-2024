module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayue Wang, Ben Boukai, "Early Detection
   of Treatment's Side Effect: A Sequential Approach", arXiv:2401.13760 (v1),
   https://arxiv.org/abs/2401.13760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13760.PostTestMoments
public import Papers.arxiv_2401_13760.LocalAsymptotics
public import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi

import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Post-Test Asymptotics, Relative ASN Savings, and Confidence-Interval Coverage

Formalizes under standard Lean axioms the local-alternative asymptotic theory ($\delta \to 0^+$)
for the curtailed sequential test $\mathrm{T}^*_{\mathrm{seq}}$, its Average Sample Number
($\mathrm{ASN}^*$), the post-test proportion estimator $\hat{\theta}_{M^*_\delta}$, and the
Wald-type confidence interval for Jiayue Wang and Ben Boukai, *Early Detection of Treatment's Side
Effect: A Sequential Approach* (`arXiv:2401.13760v1`).

## Main results

* `Papers.arxiv_2401_13760.tendsto_curtailedSequentialPower_local`: three-regime limiting power
  of $\mathrm{T}^*_{\mathrm{seq}}$ ($0$ for $\theta < \theta_0$, $\alpha$ for $\theta = \theta_0$,
  and $1$ for $\theta > \theta_0$).
* `Papers.arxiv_2401_13760.sub_asn_eq_regularizedIncompleteBeta`,
  `Papers.arxiv_2401_13760.tendsto_integral_relativeSavings`: incomplete-beta savings identity
  and asymptotic relative $\mathrm{ASN}$ savings $(1 - \theta_0 / \theta)^+$ for every
  $\theta \in (0, 1)$.
* `Papers.arxiv_2401_13760.tendsto_integral_postTestEstimator`,
  `Papers.arxiv_2401_13760.tendsto_variance_postTestEstimator`,
  `Papers.arxiv_2401_13760.tendstoInMeasure_postTestEstimator`: asymptotic unbiasedness,
  vanishing variance, and convergence in probability $\hat{\theta}_{M^*_\delta} \xrightarrow{P}
  \theta$.
* `Papers.arxiv_2401_13760.renyi_anscombe_clt`,
  `Papers.arxiv_2401_13760.tendstoInDistribution_fixedSample_pivot`,
  `Papers.arxiv_2401_13760.tendstoInDistribution_stoppingTime_pivot`,
  `Papers.arxiv_2401_13760.tendstoInDistribution_localStandardizedPivot`: Rényi–Anscombe
  random-index central limit theorem and asymptotic normality
  $\sqrt{M^*_\delta}(\hat{\theta}_{M^*_\delta} - \theta) \xrightarrow{D}
  \mathcal{N}(0, \theta(1 - \theta))$ for all $\theta \in (0, 1)$.
* `Papers.arxiv_2401_13760.tendsto_coverage_waldConfidenceInterval`: asymptotic $(1 - \gamma)$
  coverage probability of the post-test Wald confidence interval.
* `Papers.arxiv_2401_13760.exists_curtailedSequential_benchmark`: joint non-vacuity and
  simultaneous verification at benchmark design parameters.

## Source correspondence

* `1-d_c.tex:910-920` (Lemma 2, Equation `(42)`): Lemma 2 limiting power of
  $\mathrm{T}^*_{\mathrm{seq}}$.
* `1-d_c.tex:653-686` (Theorem 3, Equations `(35)`, `(36)`): Theorem 3 (incomplete-beta
  savings identity and asymptotic relative $\mathrm{ASN}$ savings).
* `1-d_c.tex:715-722, 953-1025` (Theorem 4, Equations `(37)`, `(43)`–`(48)`):
  Theorem 4 (asymptotic mean, variance, and consistency of $\hat{\theta}_{M^*_\delta}$).
* `1-d_c.tex:757-793, 1029-1068` (Theorem 5, Lemma 3, Equations `(38)`–`(40)`):
  Lemma 3 (Rényi–Anscombe random-index CLT), fixed-sample and stopping-time pivot asymptotics,
  and Theorem 5 (asymptotic normality of $\mathcal{U}_\delta$).
* `1-d_c.tex:797-800` (Equation `(41)`): asymptotic $(1 - \gamma)$ coverage of the Wald confidence
  interval.
-/

public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Limiting Power of the Curtailed Sequential Test -/

/-- Under the null interior $\theta \in (0, \theta_0)$, the curtailed sequential power under the
local design $(N^*_\delta, k^*_\delta)$ converges to $0$ as $\delta \to 0^+$. -/
theorem tendsto_curtailedSequentialPower_local_of_lt {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ0 : 0 < θ) (hθlt : θ < θ₀) :
    Tendsto (fun δ ↦
      curtailedSequentialPower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 0) := by
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact tendsto_fixedSamplePower_local_of_lt hθ₀ hα hβ hsum hθ0 hθlt

/-- At the boundary parameter $\theta = \theta_0$, the curtailed sequential power under the local
design $(N^*_\delta, k^*_\delta)$ converges to the nominal level $\alpha$ as $\delta \to 0^+$. -/
theorem tendsto_curtailedSequentialPower_local_eq {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      curtailedSequentialPower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ₀)
      (𝓝[>] 0) (𝓝 α) := by
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact tendsto_fixedSamplePower_local_eq hθ₀ hα hβ hsum

/-- Under the alternative $\theta \in (\theta_0, 1)$, the curtailed sequential power under the
local design $(N^*_\delta, k^*_\delta)$ converges to $1$ as $\delta \to 0^+$. -/
theorem tendsto_curtailedSequentialPower_local_of_gt {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθgt : θ₀ < θ) (hθ1 : θ < 1) :
    Tendsto (fun δ ↦
      curtailedSequentialPower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 1) := by
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact tendsto_fixedSamplePower_local_of_gt hθ₀ hα hβ hsum hθgt hθ1

/-- Combined three-regime limiting power of the curtailed sequential test
$\mathrm{T}^*_{\mathrm{seq}}$ under the local design $(N^*_\delta, k^*_\delta)$ for every
$\theta \in (0, 1)$ as $\delta \to 0^+$. -/
theorem tendsto_curtailedSequentialPower_local {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      curtailedSequentialPower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact tendsto_fixedSamplePower_local hθ₀ hα hβ hsum hθ

/-! ### 2. Asymptotic Relative ASN Savings -/

/-- Exact regularized incomplete-beta savings formula
$N - \mathrm{ASN}^*(\theta) = N \mathcal{I}_\theta(k + 1, N - k) -
\frac{k + 1}{\theta} \mathcal{I}_\theta(k + 2, N - k)$ for $k \le N$ and $\theta \in (0, 1]$. -/
theorem sub_asn_eq_regularizedIncompleteBeta {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (N : ℝ) - asn N k θ =
      (N : ℝ) * TauCeti.regularizedIncompleteBeta (k + 1 : ℝ) ((N : ℝ) - k) θ -
        ((k + 1 : ℕ) : ℝ) / θ *
          TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ := by
  rw [asn_eq_regularizedIncompleteBeta hkN hθ0 hθ1]
  rcases hkN.eq_or_lt with rfl | hlt
  · rw [sub_self, TauCeti.regularizedIncompleteBeta_zero_left (by positivity) (sub_nonneg.mpr hθ1),
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl]
    ring
  · have hsym := TauCeti.regularizedIncompleteBeta_symm (by positivity : (0 : ℝ) < (k + 1 : ℝ))
      (sub_pos.mpr (Nat.cast_lt.mpr hlt)) θ
    linear_combination -(N : ℝ) * hsym

/-- Exact expectation identity $E_\theta((N - M^*) / N) = (N - \mathrm{ASN}^*(\theta)) / N$. -/
theorem integral_relativeSavings (N k : ℕ) (θ : ℝ) :
    ∫ ω, relativeSavings N k ω ∂bernoulliSeqMeasure θ = ((N : ℝ) - asn N k θ) / (N : ℝ) := by
  have heq : relativeSavings N k =
      fun ω ↦ ((N : ℝ) - (curtailedSampleSize N k ω : ℝ)) * (N : ℝ)⁻¹ := by
    ext ω
    rw [relativeSavings_def, div_eq_mul_inv]
  rw [heq, integral_mul_const,
    integral_sub (integrable_const _) (integrable_curtailedSampleSize N k θ),
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← asn_def, ← div_eq_mul_inv]

private lemma tendsto_localCriticalValue_add_one_div_localSampleSize {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) + 1) / (localSampleSize α β θ₀ δ : ℝ))
      (𝓝[>] 0) (𝓝 θ₀) := by
  have hrat := tendsto_localCriticalValue_div_localSampleSize hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_localSampleSize_atTop hθ₀ hα hβ hsum)
  have hinv : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN_real
  have hsum_lim := hrat.add hinv
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun δ ↦ ?_
  ring

private lemma tendsto_localCriticalValue_add_one_div_self {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) + 1) / (localCriticalValue α β θ₀ δ : ℝ))
      (𝓝[>] 0) (𝓝 1) := by
  have hk := tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hk_real : Tendsto (fun δ ↦ (localCriticalValue α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hinv : Tendsto (fun δ ↦ (localCriticalValue α β θ₀ δ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hk_real
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  rw [add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with δ hδ
  have hk_ne : (localCriticalValue α β θ₀ δ : ℝ) ≠ 0 := by positivity
  field_simp [hk_ne]

/-- Asymptotic normalized ASN savings $(N^*_\delta - \mathrm{ASN}^*(\theta)) / N^*_\delta \to
\max\{0, 1 - \theta_0 / \theta\}$ as $\delta \to 0^+$ for every $\theta \in (0, 1)$. -/
theorem tendsto_sub_asn_div_localSampleSize {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      ((localSampleSize α β θ₀ δ : ℝ) -
        asn (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ) /
        (localSampleSize α β θ₀ δ : ℝ))
      (𝓝[>] 0) (𝓝 (max 0 (1 - θ₀ / θ))) := by
  let N := localSampleSize α β θ₀
  let k := localCriticalValue α β θ₀
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hk := tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hNk := tendsto_localSampleSize_sub_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hpow := tendsto_curtailedSequentialPower_local hθ₀ hα hβ hsum hθ
  have hratio := (tendsto_localCriticalValue_add_one_div_localSampleSize hθ₀ hα hβ hsum).div_const θ
  have hshift := tendsto_regularizedIncompleteBeta_shift_sub_zero hθ 2 0 hk hNk
  have hlim : Tendsto (fun δ ↦
      (1 - ((k δ : ℝ) + 1) / (N δ : ℝ) / θ) * curtailedSequentialPower (N δ) (k δ) θ -
      (((k δ : ℝ) + 1) / (N δ : ℝ) / θ) *
        (TauCeti.regularizedIncompleteBeta ((k δ : ℝ) + (2 : ℤ))
          ((N δ : ℝ) - (k δ : ℝ) + (0 : ℤ)) θ -
          TauCeti.regularizedIncompleteBeta ((k δ : ℝ) + 1) ((N δ : ℝ) - (k δ : ℝ)) θ))
      (𝓝[>] 0)
      (𝓝 ((1 - θ₀ / θ) * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1) - (θ₀ / θ) * 0)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).mul hpow).sub (hratio.mul hshift)
  have htarget : (1 - θ₀ / θ) * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1) - (θ₀ / θ) * 0 =
      max 0 (1 - θ₀ / θ) := by
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · have hle : 1 - θ₀ / θ ≤ 0 := by
        have : 1 ≤ θ₀ / θ := (one_le_div hθ.1).mpr hlt.le
        linarith
      simp [hlt, max_eq_left hle]
    · simp [hθ.1.ne']
    · have hnonneg : 0 ≤ 1 - θ₀ / θ := by
        have : θ₀ / θ ≤ 1 := (div_le_one hθ.1).mpr hgt.le
        linarith
      have hnotlt : ¬ θ < θ₀ := not_lt.mpr hgt.le
      simp [hnotlt, hgt.ne', max_eq_right hnonneg]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum,
    hN.eventually (eventually_ge_atTop 1)] with δ hbounds hN1
  dsimp only [N, k]
  have hkN : localCriticalValue α β θ₀ δ ≤ localSampleSize α β θ₀ δ := by omega
  have hN_ne : (localSampleSize α β θ₀ δ : ℝ) ≠ 0 := by positivity
  rw [sub_asn_eq_regularizedIncompleteBeta hkN hθ.1 hθ.2.le,
    curtailedSequentialPower_eq_regularizedIncompleteBeta _ _ ⟨hθ.1.le, hθ.2.le⟩]
  push_cast
  simp only [add_zero]
  field_simp [hN_ne, hθ.1.ne']
  ring

/-- Asymptotic relative sample-size savings
$E_\theta((N^*_\delta - M^*_\delta) / N^*_\delta) \to \max\{0, 1 - \theta_0 / \theta\}$ as
$\delta \to 0^+$ for every $\theta \in (0, 1)$. -/
theorem tendsto_integral_relativeSavings {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ ∫ ω,
      relativeSavings (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω
        ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (max 0 (1 - θ₀ / θ))) := by
  simp_rw [integral_relativeSavings]
  exact tendsto_sub_asn_div_localSampleSize hθ₀ hα hβ hsum hθ

/-! ### 3. Asymptotic Mean, Vanishing Variance, and Consistency of $\hat{\theta}_{M^*_\delta}$ -/

private lemma tendsto_regularizedIncompleteBeta_local {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) (a b : ℤ) :
    Tendsto (fun δ ↦ TauCeti.regularizedIncompleteBeta
      ((localCriticalValue α β θ₀ δ : ℝ) + (a : ℝ))
      ((localSampleSize α β θ₀ δ : ℝ) - (localCriticalValue α β θ₀ δ : ℝ) + (b : ℝ)) θ)
      (𝓝[>] 0) (𝓝 (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by
  have hk := tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hNk := tendsto_localSampleSize_sub_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hsum_lim := (tendsto_regularizedIncompleteBeta_shift_sub_zero hθ a b hk hNk).add
    (tendsto_curtailedSequentialPower_local hθ₀ hα hβ hsum hθ)
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr fun δ ↦ ?_
  rw [curtailedSequentialPower_eq_regularizedIncompleteBeta _ _ ⟨hθ.1.le, hθ.2.le⟩]
  ring

/-- Limiting non-rejection shifted binomial tail $P_\theta(S_{N^*_\delta - 1} \le k^*_\delta - 1)
\to 1 - \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$. -/
theorem tendsto_measureReal_partialSum_pred_le_local {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ (bernoulliSeqMeasure θ).real
      {ω | (partialSum (localSampleSize α β θ₀ δ - 1) ω : ℤ) ≤
        (localCriticalValue α β θ₀ δ : ℤ) - 1})
      (𝓝[>] 0) (𝓝 (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
  have hbeta := tendsto_regularizedIncompleteBeta_local hθ₀ hα hβ hsum hθ 0 0
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hbeta).congr' ?_
  filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
  rw [measureReal_partialSum_pred_le_eq_one_sub_regularizedIncompleteBeta (by omega) (by omega)
    ⟨hθ.1.le, hθ.2.le⟩]
  simp only [Int.cast_zero, add_zero]

/-- Limiting truncated non-rejection first moment
$E_\theta(\frac{S_{N^*_\delta}}{N^*_\delta} \mathbf{1}[S_{N^*_\delta} \le k^*_\delta]) \to
\theta(1 - \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta))$. -/
theorem tendsto_integral_nonstopped_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ ∫ ω,
      ({ω' : ℕ → ℕ | partialSum (localSampleSize α β θ₀ δ) ω' ≤
        localCriticalValue α β θ₀ δ}).indicator
        (fun ω' ↦ (partialSum (localSampleSize α β θ₀ δ) ω' : ℝ) /
          (localSampleSize α β θ₀ δ : ℝ)) ω ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (θ * (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)))) := by
  have hpred := tendsto_measureReal_partialSum_pred_le_local hθ₀ hα hβ hsum hθ
  refine (hpred.const_mul θ).congr' ?_
  filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
  exact (integral_nonstopped_postTestEstimator (by omega) _ ⟨hθ.1.le, hθ.2.le⟩).symm

/-- Limiting truncated stopped first moment
$E_\theta(\frac{k^*_\delta + 1}{M_{k^*_\delta}} \mathbf{1}[M_{k^*_\delta} \le N^*_\delta]) \to
\theta \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$. -/
theorem tendsto_integral_stopped_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ ∫ ω,
      ({ω' : ℕ → ℕ | stopsBy (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω'}).indicator
        (fun ω' ↦ ((localCriticalValue α β θ₀ δ + 1 : ℕ) : ℝ) /
          (stoppingTime (localCriticalValue α β θ₀ δ) ω' : ℝ)) ω ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (θ * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
  let N := localSampleSize α β θ₀
  let k := localCriticalValue α β θ₀
  have hbeta_lim : Tendsto (fun δ ↦
      TauCeti.regularizedIncompleteBeta (k δ : ℝ) ((N δ : ℝ) - (k δ : ℝ)) θ)
      (𝓝[>] 0) (𝓝 (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by
    simpa only [Int.cast_zero, add_zero] using
      tendsto_regularizedIncompleteBeta_local hθ₀ hα hβ hsum hθ 0 0
  have hlow_lim := hbeta_lim.const_mul θ
  have hhigh_lim : Tendsto (fun δ ↦
      (((k δ : ℝ) + 1) / (k δ : ℝ)) *
        (θ * TauCeti.regularizedIncompleteBeta (k δ : ℝ) ((N δ : ℝ) - (k δ : ℝ)) θ))
      (𝓝[>] 0) (𝓝 (θ * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
    simpa only [one_mul] using
      (tendsto_localCriticalValue_add_one_div_self hθ₀ hα hβ hsum).mul hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
    change 2 ≤ k δ ∧ k δ + 2 ≤ N δ at hbounds
    rw [integral_stopped_postTestEstimator]
    have hsum_eq := sum_Icc_inv_pred_stoppingTime_measureReal (N := N δ) (k := k δ)
      (by omega) (by omega) hθ.1 hθ.2.le
    have hk_pos : (0 : ℝ) < (k δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow_eq : θ * TauCeti.regularizedIncompleteBeta (k δ : ℝ) ((N δ : ℝ) - (k δ : ℝ)) θ =
        ((k δ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc (k δ + 1) (N δ),
          ((k δ : ℝ) / ((k δ : ℝ) + 1)) * (1 / ((j : ℝ) - 1)) *
            (bernoulliSeqMeasure θ).real {ω | stoppingTime (k δ) ω = j} := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hsum_eq]
      have hk1_ne : (k δ : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hk_pos.ne', hk1_ne]
    rw [hlow_eq]
    dsimp only [N, k]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj_real : (k δ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hcoeff_le : ((k δ : ℝ) / ((k δ : ℝ) + 1)) * (1 / ((j : ℝ) - 1)) ≤ 1 / (j : ℝ) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hj_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg
  · filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
    change 2 ≤ k δ ∧ k δ + 2 ≤ N δ at hbounds
    rw [integral_stopped_postTestEstimator]
    have hsum_eq := sum_Icc_inv_pred_stoppingTime_measureReal (N := N δ) (k := k δ)
      (by omega) (by omega) hθ.1 hθ.2.le
    have hk_pos : (0 : ℝ) < (k δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhigh_eq : (((k δ : ℝ) + 1) / (k δ : ℝ)) *
        (θ * TauCeti.regularizedIncompleteBeta (k δ : ℝ) ((N δ : ℝ) - (k δ : ℝ)) θ) =
        ((k δ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc (k δ + 1) (N δ),
          (1 / ((j : ℝ) - 1)) * (bernoulliSeqMeasure θ).real {ω | stoppingTime (k δ) ω = j} := by
      rw [hsum_eq]
      push_cast
      field_simp [hk_pos.ne']
    rw [hhigh_eq]
    dsimp only [N, k]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj_real : (k δ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hj1_pos (by linarith))
      measureReal_nonneg

/-- Asymptotic unbiasedness $\lim_{\delta \to 0^+} E_\theta(\hat{\theta}_{M^*_\delta}) = \theta$
for every $\theta \in (0, 1)$. -/
theorem tendsto_integral_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      ∫ ω, postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω
        ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 θ) := by
  simp_rw [integral_postTestEstimator_eq_add]
  have hadd := (tendsto_integral_nonstopped_postTestEstimator hθ₀ hα hβ hsum hθ).add
    (tendsto_integral_stopped_postTestEstimator hθ₀ hα hβ hsum hθ)
  rwa [show θ * (1 - if θ < θ₀ then 0 else if θ = θ₀ then α else 1) +
      θ * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1) = θ by ring] at hadd

/-- Limiting second-order non-rejection shifted binomial tail
$P_\theta(S_{N^*_\delta - 2} \le k^*_\delta - 2) \to
1 - \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$. -/
theorem tendsto_measureReal_partialSum_sub_two_le_local {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ (bernoulliSeqMeasure θ).real
      {ω | (partialSum (localSampleSize α β θ₀ δ - 2) ω : ℤ) ≤
        (localCriticalValue α β θ₀ δ : ℤ) - 2})
      (𝓝[>] 0) (𝓝 (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
  have hbeta := tendsto_regularizedIncompleteBeta_local hθ₀ hα hβ hsum hθ (-1) 0
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hbeta).congr' ?_
  filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
  rw [measureReal_partialSum_sub_two_le_eq_one_sub_regularizedIncompleteBeta (by omega) (by omega)
    (by omega) ⟨hθ.1.le, hθ.2.le⟩]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero, sub_eq_add_neg]

/-- Limiting truncated non-rejection second moment
$E_\theta(\frac{S_{N^*_\delta}^2}{{N^*_\delta}^2} \mathbf{1}[S_{N^*_\delta} \le k^*_\delta]) \to
\theta^2(1 - \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta))$. -/
theorem tendsto_integral_sq_nonstopped_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ ∫ ω,
      ({ω' : ℕ → ℕ | partialSum (localSampleSize α β θ₀ δ) ω' ≤
        localCriticalValue α β θ₀ δ}).indicator
        (fun ω' ↦ (partialSum (localSampleSize α β θ₀ δ) ω' : ℝ) ^ 2 /
          (localSampleSize α β θ₀ δ : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (θ ^ 2 * (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)))) := by
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hinv : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN_real
  have hcoeff1 : Tendsto (fun δ ↦ ((localSampleSize α β θ₀ δ : ℝ) - 1) /
      (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hδ
    have hN_ne : (localSampleSize α β θ₀ δ : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne]
  have hp1 := tendsto_measureReal_partialSum_pred_le_local hθ₀ hα hβ hsum hθ
  have hp2 := tendsto_measureReal_partialSum_sub_two_le_local hθ₀ hα hβ hsum hθ
  have hlim := ((hcoeff1.mul_const (θ ^ 2)).mul hp2).add ((hinv.const_mul θ).mul hp1)
  have htarget : 1 * θ ^ 2 * (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) +
      θ * 0 * (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) =
      θ ^ 2 * (1 - (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hbounds
  rw [integral_sq_nonstopped_postTestEstimator (by omega) _ ⟨hθ.1.le, hθ.2.le⟩]
  ring

/-- Limiting truncated stopped second moment
$E_\theta(\frac{(k^*_\delta + 1)^2}{M_{k^*_\delta}^2}
\mathbf{1}[M_{k^*_\delta} \le N^*_\delta]) \to
\theta^2 \lim_{\delta \to 0^+} \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$. -/
theorem tendsto_integral_sq_stopped_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ ∫ ω,
      ({ω' : ℕ → ℕ | stopsBy (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω'}).indicator
        (fun ω' ↦ ((localCriticalValue α β θ₀ δ + 1 : ℕ) : ℝ) ^ 2 /
          (stoppingTime (localCriticalValue α β θ₀ δ) ω' : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (θ ^ 2 * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
  let N := localSampleSize α β θ₀
  let k := localCriticalValue α β θ₀
  have hk := tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hbeta_lim : Tendsto (fun δ ↦
      TauCeti.regularizedIncompleteBeta ((k δ : ℝ) - 1) ((N δ : ℝ) - (k δ : ℝ)) θ)
      (𝓝[>] 0) (𝓝 (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero, sub_eq_add_neg] using
      tendsto_regularizedIncompleteBeta_local hθ₀ hα hβ hsum hθ (-1) 0
  have hlow_lim := hbeta_lim.const_mul (θ ^ 2)
  have hk_real : Tendsto (fun δ ↦ (k δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hk_inv : Tendsto (fun δ ↦ (k δ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hk_real
  have hratio_sq_lim : Tendsto (fun δ ↦ ((k δ : ℝ) + 1) ^ 2 / ((k δ : ℝ) * ((k δ : ℝ) - 1)))
      (𝓝[>] 0) (𝓝 1) := by
    have hsub_lim : Tendsto (fun δ ↦ 1 - (k δ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hk_inv
    have hquot := ((tendsto_localCriticalValue_add_one_div_self hθ₀ hα hβ hsum).pow 2).div
      hsub_lim one_ne_zero
    rw [one_pow, div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 2)] with δ hk2
    have hk_ne : (k δ : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k δ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k δ : ℝ) := by exact_mod_cast hk2
      linarith
    dsimp only [Pi.div_apply, k]
    field_simp [hk_ne, hk1_ne]
  have hhigh_lim : Tendsto (fun δ ↦
      (((k δ : ℝ) + 1) ^ 2 / ((k δ : ℝ) * ((k δ : ℝ) - 1))) *
        (θ ^ 2 * TauCeti.regularizedIncompleteBeta ((k δ : ℝ) - 1) ((N δ : ℝ) - (k δ : ℝ)) θ))
      (𝓝[>] 0) (𝓝 (θ ^ 2 * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1))) := by
    simpa only [one_mul] using hratio_sq_lim.mul hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hk.eventually (eventually_ge_atTop 3),
      eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hk3 hbounds
    change 3 ≤ k δ at hk3
    change 2 ≤ k δ ∧ k δ + 2 ≤ N δ at hbounds
    rw [integral_sq_stopped_postTestEstimator]
    have hsum_eq := sum_Icc_inv_pred_mul_sub_two_stoppingTime_measureReal (N := N δ) (k := k δ)
      (by omega) (by omega) hθ.1 hθ.2.le
    have hk_real2 : (3 : ℝ) ≤ (k δ : ℝ) := by exact_mod_cast hk3
    have hk1_pos : (0 : ℝ) < (k δ : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < (k δ : ℝ) := by linarith
    have hk_add_pos : (0 : ℝ) < (k δ : ℝ) + 1 := by linarith
    have hlow_eq : θ ^ 2 * TauCeti.regularizedIncompleteBeta ((k δ : ℝ) - 1)
          ((N δ : ℝ) - (k δ : ℝ)) θ =
        ((k δ + 1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.Icc (k δ + 1) (N δ),
          (((k δ : ℝ) * ((k δ : ℝ) - 1) / ((k δ : ℝ) + 1) ^ 2) *
            (1 / (((j : ℝ) - 1) * ((j : ℝ) - 2)))) *
            (bernoulliSeqMeasure θ).real {ω | stoppingTime (k δ) ω = j} := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hsum_eq]
      push_cast
      field_simp [hk_pos.ne', hk1_pos.ne', hk_add_pos.ne']
    rw [hlow_eq]
    dsimp only [N, k]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj_real : (k δ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hj2_pos : (0 : ℝ) < (j : ℝ) - 2 := by linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hmul1 : (k δ : ℝ) * (j : ℝ) ≤ ((j : ℝ) - 1) * ((k δ : ℝ) + 1) := by nlinarith
    have hmul2 : ((k δ : ℝ) - 1) * (j : ℝ) ≤ ((j : ℝ) - 2) * ((k δ : ℝ) + 1) := by nlinarith
    have hmul12 : (k δ : ℝ) * ((k δ : ℝ) - 1) * (j : ℝ) ^ 2 ≤
        ((j : ℝ) - 1) * ((j : ℝ) - 2) * ((k δ : ℝ) + 1) ^ 2 := by
      have hp := mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
      linarith
    have hcoeff_le : ((k δ : ℝ) * ((k δ : ℝ) - 1) / ((k δ : ℝ) + 1) ^ 2) *
        (1 / (((j : ℝ) - 1) * ((j : ℝ) - 2))) ≤ 1 / (j : ℝ) ^ 2 := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg
  · filter_upwards [hk.eventually (eventually_ge_atTop 3),
      eventually_localCriticalValue_bounds hθ₀ hα hβ hsum] with δ hk3 hbounds
    change 3 ≤ k δ at hk3
    change 2 ≤ k δ ∧ k δ + 2 ≤ N δ at hbounds
    rw [integral_sq_stopped_postTestEstimator]
    have hsum_eq := sum_Icc_inv_pred_mul_sub_two_stoppingTime_measureReal (N := N δ) (k := k δ)
      (by omega) (by omega) hθ.1 hθ.2.le
    have hk_real2 : (3 : ℝ) ≤ (k δ : ℝ) := by exact_mod_cast hk3
    have hk1_pos : (0 : ℝ) < (k δ : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < (k δ : ℝ) := by linarith
    have hhigh_eq : (((k δ : ℝ) + 1) ^ 2 / ((k δ : ℝ) * ((k δ : ℝ) - 1))) *
        (θ ^ 2 * TauCeti.regularizedIncompleteBeta ((k δ : ℝ) - 1) ((N δ : ℝ) - (k δ : ℝ)) θ) =
        ((k δ + 1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.Icc (k δ + 1) (N δ),
          (1 / (((j : ℝ) - 1) * ((j : ℝ) - 2))) *
            (bernoulliSeqMeasure θ).real {ω | stoppingTime (k δ) ω = j} := by
      rw [hsum_eq]
      push_cast
      field_simp [hk_pos.ne', hk1_pos.ne']
    rw [hhigh_eq]
    dsimp only [N, k]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj_real : (k δ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hj2_pos : (0 : ℝ) < (j : ℝ) - 2 := by linarith
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (mul_pos hj1_pos hj2_pos) (by nlinarith)) measureReal_nonneg

/-- Second-moment convergence $\lim_{\delta \to 0^+} E_\theta(\hat{\theta}_{M^*_\delta}^2) =
\theta^2$ for every $\theta \in (0, 1)$. -/
theorem tendsto_integral_sq_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      ∫ ω, (postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω) ^ 2
        ∂bernoulliSeqMeasure θ)
      (𝓝[>] 0) (𝓝 (θ ^ 2)) := by
  simp_rw [integral_sq_postTestEstimator_eq_add]
  have hadd := (tendsto_integral_sq_nonstopped_postTestEstimator hθ₀ hα hβ hsum hθ).add
    (tendsto_integral_sq_stopped_postTestEstimator hθ₀ hα hβ hsum hθ)
  rwa [show θ ^ 2 * (1 - if θ < θ₀ then 0 else if θ = θ₀ then α else 1) +
      θ ^ 2 * (if θ < θ₀ then 0 else if θ = θ₀ then α else 1) = θ ^ 2 by ring] at hadd

/-- Vanishing asymptotic variance
$\lim_{\delta \to 0^+} \mathrm{Var}_\theta(\hat{\theta}_{M^*_\delta}) = 0$ for every
$\theta \in (0, 1)$. -/
theorem tendsto_variance_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      Var[postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ);
        bernoulliSeqMeasure θ])
      (𝓝[>] 0) (𝓝 0) := by
  have hvar_eq : ∀ δ,
      Var[postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ);
        bernoulliSeqMeasure θ] =
      (∫ ω, (postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω) ^ 2
        ∂bernoulliSeqMeasure θ) -
      (∫ ω, postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω
        ∂bernoulliSeqMeasure θ) ^ 2 := fun δ ↦ by
    rw [variance_eq_sub (memLp_postTestEstimator _ _ θ 2)]
    rfl
  simp_rw [hvar_eq]
  have hsub := (tendsto_integral_sq_postTestEstimator hθ₀ hα hβ hsum hθ).sub
    ((tendsto_integral_postTestEstimator hθ₀ hα hβ hsum hθ).pow 2)
  rwa [sub_self] at hsub

/-- Consistency in $P_\theta$-probability
$\hat{\theta}_{M^*_\delta} \xrightarrow{P} \theta$ as $\delta \to 0^+$ for every
$\theta \in (0, 1)$. -/
theorem tendstoInMeasure_postTestEstimator {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure (bernoulliSeqMeasure θ)
      (fun δ ω ↦ postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω)
      (𝓝[>] 0) (fun _ ↦ θ) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let mse : ℝ → ℝ := fun δ ↦
    (∫ ω, (postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω) ^ 2
      ∂bernoulliSeqMeasure θ) -
    2 * θ * (∫ ω, postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω
      ∂bernoulliSeqMeasure θ) + θ ^ 2
  have hmse_lim : Tendsto (fun δ ↦ mse δ / ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto mse (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_integral_sq_postTestEstimator hθ₀ hα hβ hsum hθ).sub
        ((tendsto_integral_postTestEstimator hθ₀ hα hβ hsum hθ).const_mul (2 * θ))).add_const
        (θ ^ 2)
      rwa [show θ ^ 2 - 2 * θ * θ + θ ^ 2 = 0 by ring] at h
    simpa only [zero_div] using hm.div_const (ε ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun δ ↦ ?_) hmse_lim
  let N := localSampleSize α β θ₀ δ
  let k := localCriticalValue α β θ₀ δ
  have hint1 := integrable_postTestEstimator N k θ
  have hint2 := integrable_sq_postTestEstimator N k θ
  have hint_sq :
      Integrable (fun ω ↦ (postTestEstimator N k ω - θ) ^ 2) (bernoulliSeqMeasure θ) := by
    have heq : (fun ω ↦ (postTestEstimator N k ω - θ) ^ 2) =
        fun ω ↦ (postTestEstimator N k ω) ^ 2 - (2 * θ) * postTestEstimator N k ω + θ ^ 2 := by
      ext ω; ring
    rw [heq]
    exact (hint2.sub (hint1.const_mul (2 * θ))).add (integrable_const _)
  have hint_eq : ∫ ω, (postTestEstimator N k ω - θ) ^ 2 ∂bernoulliSeqMeasure θ = mse δ := by
    have heq : (fun ω ↦ (postTestEstimator N k ω - θ) ^ 2) =
        fun ω ↦ (postTestEstimator N k ω) ^ 2 - (2 * θ) * postTestEstimator N k ω + θ ^ 2 := by
      ext ω; ring
    have h1 : Integrable (fun ω ↦ (2 * θ) * postTestEstimator N k ω) (bernoulliSeqMeasure θ) :=
      hint1.const_mul (2 * θ)
    have hsub : Integrable (fun ω ↦ (postTestEstimator N k ω) ^ 2 -
        (2 * θ) * postTestEstimator N k ω) (bernoulliSeqMeasure θ) := hint2.sub h1
    rw [heq, integral_add hsub (integrable_const _), integral_sub hint2 h1, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsub_set : {ω | ε ≤ dist (postTestEstimator N k ω) θ} ⊆
      {ω | ε ^ 2 ≤ (postTestEstimator N k ω - θ) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    rw [← sq_abs (postTestEstimator N k ω - θ)]
    exact pow_le_pow_left₀ hε.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
    hint_sq (ε ^ 2)
  rw [hint_eq] at hmarkov
  exact (measureReal_mono hsub_set).trans ((le_div_iff₀' (sq_pos_of_pos hε)).mpr hmarkov)

/-! ### 4. Rényi–Anscombe CLT and Asymptotic Normality of the Standardized Pivot -/

private lemma memLp_real_obs (θ : ℝ) (i : ℕ) (q : ℝ≥0∞) :
    MemLp (fun ω : ℕ → ℕ ↦ (obs i ω : ℝ)) q (bernoulliSeqMeasure θ) := by
  refine MemLp.of_bound
    ((measurable_from_top.comp (measurable_obs i)).aestronglyMeasurable) 1 ?_
  filter_upwards [ae_obs_le_one θ i] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

private lemma iIndepFun_real_obs (θ : ℝ) :
    iIndepFun (fun i (ω : ℕ → ℕ) ↦ (obs i ω : ℝ)) (bernoulliSeqMeasure θ) :=
  (iIndepFun_obs θ).comp (fun _ ↦ Nat.cast) (fun _ ↦ measurable_from_top)

private lemma identDistrib_real_obs (θ : ℝ) (i j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ (obs i ω : ℝ)) (fun ω : ℕ → ℕ ↦ (obs j ω : ℝ))
      (bernoulliSeqMeasure θ) (bernoulliSeqMeasure θ) :=
  (identDistrib_obs θ i j).comp measurable_from_top

private lemma integral_real_obs {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    ∫ ω, (obs i ω : ℝ) ∂bernoulliSeqMeasure θ = θ := by
  rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hasLaw_real_obs θ i),
    coe_clampUnitInterval_of_mem_Ioo hθ]

private lemma variance_real_obs {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    Var[fun ω ↦ (obs i ω : ℝ); bernoulliSeqMeasure θ] = θ * (1 - θ) := by
  rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hasLaw_real_obs θ i),
    coe_clampUnitInterval_of_mem_Ioo hθ]

private lemma var_real_obs_toNNReal {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Var[fun ω : ℕ → ℕ ↦ (obs 0 ω : ℝ); bernoulliSeqMeasure θ].toNNReal =
      NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le)) := by
  apply NNReal.coe_injective
  rw [variance_real_obs hθ 0, Real.coe_toNNReal _ (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))]
  rfl

private lemma sum_range_real_obs_sub (N : ℕ) (θ : ℝ) (ω : ℕ → ℕ) :
    ∑ i ∈ Finset.range N, ((obs i ω : ℝ) - θ) = (partialSum N ω : ℝ) - (N : ℝ) * θ := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, partialSum_def]
  simp_rw [obs_apply, ← Nat.cast_sum]

/-- Rényi's adaptation of Anscombe's random-index central limit theorem for i.i.d. centered $L^2$
real sequences along continuous-time random horizons $\tau(t)$ satisfying
$\tau(t) / t \xrightarrow{P} \eta > 0$. -/
theorem renyi_anscombe_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {τ : ℝ → Ω → ℕ} {Z : Ω' → ℝ} {s η : ℝ}
    (hX : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hs : 0 < s)
    (hvar : Var[X 0; P] = s ^ 2) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hτ : ∀ t, AEMeasurable (τ t) P)
    (hη : 0 < η) (hτη : TendstoInMeasure P (fun t ω ↦ (τ t ω : ℝ) / t) atTop (fun _ ↦ η))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
        (fun (t : ℝ) ω ↦ (s * √(τ t ω : ℝ))⁻¹ * ∑ k ∈ Finset.range (τ t ω), X k ω)
        atTop Z (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun (t : ℝ) ω ↦ (s * √(η * t))⁻¹ * ∑ k ∈ Finset.range (τ t ω), X k ω)
        atTop Z (fun _ ↦ P) P' := by
  have hv_eq : Var[X 0; P].toNNReal = NNReal.mk (s ^ 2) (sq_nonneg s) := by
    apply NNReal.coe_injective
    rw [hvar, Real.coe_toNNReal _ (sq_nonneg s), NNReal.coe_mk]
  have hdiv_law : HasLaw (fun x : ℝ ↦ x / s) (gaussianReal 0 1)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
    rw [hv_eq]
    have hv_ne : NNReal.mk (s ^ 2) (sq_nonneg s) ≠ 0 :=
      NNReal.coe_ne_zero.mp (sq_pos_of_pos hs).ne'
    simpa only [id_eq, zero_div, div_self hv_ne] using
      gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)))) s
  have hlim_eq :
      (⟨(gaussianReal 0 Var[X 0; P].toNNReal).map ((fun x : ℝ ↦ x / s) ∘ id),
          inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hdiv_law.map_eq.trans hZ.map_eq.symm)
  have hrand := (tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub_filter
    (hv_eq ▸ HasLaw.id (μ := gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))))
    hX hindep hident tendsto_id hη hτ hτη).continuous_comp (g := fun x : ℝ ↦ x / s)
      (continuous_id.div_const s)
  have hdet := (tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter
    (hv_eq ▸ HasLaw.id (μ := gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))))
    hX hindep hident tendsto_id hη hτ hτη).continuous_comp (g := fun x : ℝ ↦ x / s)
      (continuous_id.div_const s)
  have hrand_Z : TendstoInDistribution
      (fun (t : ℝ) ω ↦ ((√(τ t ω : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (τ t ω), (X k ω - ∫ ω', X 0 ω' ∂P)) / s)
      atTop Z (fun _ ↦ P) P' :=
    ⟨hrand.forall_aemeasurable, hZ.aemeasurable, hlim_eq ▸ hrand.tendsto⟩
  have hdet_Z : TendstoInDistribution
      (fun (t : ℝ) ω ↦ ((√(η * t))⁻¹ *
        ∑ k ∈ Finset.range (τ t ω), (X k ω - ∫ ω', X 0 ω' ∂P)) / s)
      atTop Z (fun _ ↦ P) P' :=
    ⟨hdet.forall_aemeasurable, hZ.aemeasurable, hlim_eq ▸ hdet.tendsto⟩
  refine ⟨hrand_Z.congr (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl,
    hdet_Z.congr (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl⟩
  · simp only [hmean, sub_zero, div_eq_mul_inv, mul_inv]; ring
  · simp only [hmean, sub_zero, div_eq_mul_inv, mul_inv]; ring

/-- Convergence in $P_\theta$-probability of the scaled stopping time
$M_{k^*_\delta} / (k^*_\delta + 1) \xrightarrow{P} 1 / \theta$ as $\delta \to 0^+$ for every
$\theta \in (0, 1)$. -/
theorem tendstoInMeasure_stoppingTime_div {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure (bernoulliSeqMeasure θ)
      (fun δ ω ↦ (stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) /
        ((localCriticalValue α β θ₀ δ : ℝ) + 1))
      (𝓝[>] 0) (fun _ ↦ 1 / θ) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hk := tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum
  have hk_real : Tendsto (fun δ ↦ (localCriticalValue α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hden_atTop : Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) + 1) * (θ ^ 2 * ε ^ 2)) (𝓝[>] 0) atTop :=
    (hk_real.atTop_add tendsto_const_nhds).atTop_mul_const
      (mul_pos (sq_pos_of_pos hθ.1) (sq_pos_of_pos hε))
  have hbound_lim : Tendsto (fun δ ↦
      (1 - θ) / (((localCriticalValue α β θ₀ δ : ℝ) + 1) * (θ ^ 2 * ε ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun δ ↦
        (((localCriticalValue α β θ₀ δ : ℝ) + 1) * (θ ^ 2 * ε ^ 2))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (1 - θ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun δ ↦ ?_) hbound_lim
  let k := localCriticalValue α β θ₀ δ
  let P := bernoulliSeqMeasure θ
  let Y : (ℕ → ℕ) → ℝ := fun ω ↦ (stoppingTime k ω : ℝ) / ((k : ℝ) + 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hY_Lp : MemLp Y 2 P := by
    have heq : Y = fun ω ↦ ((k : ℝ) + 1)⁻¹ • (stoppingTime k ω : ℝ) := by
      ext ω; dsimp [Y]; rw [div_eq_inv_mul, ← smul_eq_mul]
    rw [heq]
    exact (memLp_stoppingTime k hθ.1 hθ.2.le 2).const_smul ((k : ℝ) + 1)⁻¹
  have hY_mean : P[Y] = 1 / θ := by
    dsimp [Y]
    rw [integral_div, integral_stoppingTime k hθ.1 hθ.2.le]
    push_cast
    field_simp [hk1_pos.ne', hθ.1.ne']
  have hY_var : Var[Y; P] = (1 - θ) / (((k : ℝ) + 1) * θ ^ 2) := by
    have heq : Y = fun ω ↦ ((k : ℝ) + 1)⁻¹ * (stoppingTime k ω : ℝ) := by
      ext ω; dsimp [Y]; rw [div_eq_inv_mul]
    rw [heq, variance_const_mul, variance_stoppingTime k hθ.1 hθ.2.le]
    push_cast
    field_simp [hk1_pos.ne', hθ.1.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_Lp hε
  rw [hY_mean, hY_var] at hcheb
  have hset : {ω | ε ≤ dist (Y ω) (1 / θ)} = {ω | ε ≤ |Y ω - 1 / θ|} := by
    ext ω; simp [Real.dist_eq]
  rw [hset, measureReal_def]
  have hnn : 0 ≤ (1 - θ) / (((k : ℝ) + 1) * θ ^ 2) / ε ^ 2 := by
    have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    positivity
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal hnn] at hle
  exact hle.trans_eq (by dsimp only [k]; field_simp [hk1_pos.ne', hθ.1.ne', hε.ne'])

/-- Fixed-sample asymptotic normality
$\sqrt{N^*_\delta}(S_{N^*_\delta} / N^*_\delta - \theta) \xrightarrow{D}
\mathcal{N}(0, \theta(1 - \theta))$ as $\delta \to 0^+$ for every $\theta \in (0, 1)$. -/
theorem tendstoInDistribution_fixedSample_pivot {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hZ : HasLaw Z
      (gaussianReal 0 (NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))))
      P') :
    TendstoInDistribution
      (fun δ ω ↦ √(localSampleSize α β θ₀ δ : ℝ) *
        ((partialSum (localSampleSize α β θ₀ δ) ω : ℝ) /
          (localSampleSize α β θ₀ δ : ℝ) - θ))
      (𝓝[>] 0) Z (fun _ ↦ bernoulliSeqMeasure θ) P' := by
  let P := bernoulliSeqMeasure θ
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hNa : TendstoInMeasure P
      (fun δ (_ : ℕ → ℕ) ↦ (localSampleSize α β θ₀ δ : ℝ) / (localSampleSize α β θ₀ δ : ℝ))
      (𝓝[>] 0) (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hN1
    have hne : (localSampleSize α β θ₀ δ : ℝ) ≠ 0 := by positivity
    rw [div_self hne]
    simp [hε.not_ge]
  have hclt := tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter (l := 𝓝[>] (0 : ℝ))
    ((var_real_obs_toNNReal hθ) ▸ hZ) (memLp_real_obs θ 0 2) (iIndepFun_real_obs θ)
    (fun k ↦ identDistrib_real_obs θ k 0) hN_real zero_lt_one (fun _ ↦ aemeasurable_const) hNa
  refine hclt.congr'
    (fun δ ↦ (by fun_prop : Measurable fun ω ↦ √(localSampleSize α β θ₀ δ : ℝ) *
      ((partialSum (localSampleSize α β θ₀ δ) ω : ℝ) /
        (localSampleSize α β θ₀ δ : ℝ) - θ)).aemeasurable)
    ?_ (EventuallyEq.of_eq rfl)
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hN1
  refine Eventually.of_forall fun ω ↦ ?_
  have hN_pos : (0 : ℝ) < (localSampleSize α β θ₀ δ : ℝ) := Nat.cast_pos.mpr hN1
  have hsqrt_ne : √(localSampleSize α β θ₀ δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  simp_rw [one_mul, integral_real_obs hθ 0, sum_range_real_obs_sub]
  field_simp [hN_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt hN_pos.le]

/-- Stopping-time asymptotic normality
$\sqrt{M_{k^*_\delta}}((k^*_\delta + 1) / M_{k^*_\delta} - \theta) \xrightarrow{D}
\mathcal{N}(0, \theta(1 - \theta))$ as $\delta \to 0^+$ for every $\theta \in (0, 1)$. -/
theorem tendstoInDistribution_stoppingTime_pivot {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hZ : HasLaw Z
      (gaussianReal 0 (NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))))
      P') :
    TendstoInDistribution
      (fun δ ω ↦ √(stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) *
        (((localCriticalValue α β θ₀ δ + 1 : ℕ) : ℝ) /
          (stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) - θ))
      (𝓝[>] 0) Z (fun _ ↦ bernoulliSeqMeasure θ) P' := by
  let P := bernoulliSeqMeasure θ
  have hk_real : Tendsto (fun δ ↦ (localCriticalValue α β θ₀ δ : ℝ) + 1) (𝓝[>] 0) atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum)).atTop_add
      tendsto_const_nhds
  have hclt := tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub_filter
    (l := 𝓝[>] (0 : ℝ)) ((var_real_obs_toNNReal hθ) ▸ hZ) (memLp_real_obs θ 0 2)
    (iIndepFun_real_obs θ) (fun k ↦ identDistrib_real_obs θ k 0) hk_real (one_div_pos.mpr hθ.1)
    (fun δ ↦ (measurable_stoppingTime (localCriticalValue α β θ₀ δ)).aemeasurable)
    (tendstoInMeasure_stoppingTime_div hθ₀ hα hβ hsum hθ)
  refine hclt.congr'
    (fun δ ↦ (by fun_prop : Measurable fun ω ↦
      √(stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) *
        (((localCriticalValue α β θ₀ δ + 1 : ℕ) : ℝ) /
          (stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) - θ)).aemeasurable)
    ?_ (EventuallyEq.of_eq rfl)
  refine Eventually.of_forall fun δ ↦ ?_
  have hae_bin : ∀ᵐ ω ∂P, ∀ i, obs i ω ≤ 1 := ae_all_iff.mpr (ae_obs_le_one θ)
  filter_upwards [ae_hitsThreshold (localCriticalValue α β θ₀ δ) hθ.1 hθ.2.le, hae_bin]
    with ω hhit hbin
  have hM_pos : (0 : ℝ) < (stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) :=
    Nat.cast_pos.mpr (hitsThreshold_iff_pos_stoppingTime.mp hhit)
  have hsqrt_ne : √(stoppingTime (localCriticalValue α β θ₀ δ) ω : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hM_pos).ne'
  have hsum_eq := (partialSum_stoppingTime_eq_of_hitsThreshold hhit
    (fun i _ ↦ (obs_apply i ω).symm ▸ hbin i)).1
  simp_rw [integral_real_obs hθ 0, sum_range_real_obs_sub, hsum_eq]
  field_simp [hM_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt hM_pos.le]

/-- Convergence in $P_\theta$-probability of the effective sample-size ratio
$M^*_\delta / N^*_\delta \xrightarrow{P} \min\{\theta_0 / \theta, 1\} > 0$ as $\delta \to 0^+$. -/
theorem tendstoInMeasure_curtailedSampleSize_div {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure (bernoulliSeqMeasure θ)
      (fun δ ω ↦ (curtailedSampleSize (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ) ω : ℝ) / (localSampleSize α β θ₀ δ : ℝ))
      (𝓝[>] 0) (fun _ ↦ min (θ₀ / θ) 1) := by
  let P := bernoulliSeqMeasure θ
  let N := localSampleSize α β θ₀
  let k := localCriticalValue α β θ₀
  have hθ₀_pos : 0 < θ₀ := hθ₀.1
  have hM := tendstoInMeasure_stoppingTime_div hθ₀ hα hβ hsum hθ
  have hrat := tendsto_localCriticalValue_add_one_div_localSampleSize hθ₀ hα hβ hsum
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hprod : TendstoInMeasure P
      (fun δ ω ↦ ((stoppingTime (k δ) ω : ℝ) / ((k δ : ℝ) + 1)) *
        (((k δ : ℝ) + 1) / (N δ : ℝ)))
      (𝓝[>] 0) (fun _ ↦ θ₀ / θ) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    have hM_dist :=
      (tendstoInMeasure_iff_measureReal_dist.mp hM) (ε / (2 * (θ₀ + 1))) (by positivity)
    have hev_rat1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        |((k δ : ℝ) + 1) / (N δ : ℝ) - θ₀| < ε / (2 * (1 / θ)) :=
      hrat.eventually (Metric.ball_mem_nhds θ₀
        (div_pos hε (mul_pos two_pos (one_div_pos.mpr hθ.1))))
    have hev_rat2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |((k δ : ℝ) + 1) / (N δ : ℝ)| < θ₀ + 1 := by
      filter_upwards [hrat.eventually (Metric.ball_mem_nhds θ₀ zero_lt_one)] with δ hδ
      rw [Real.dist_eq] at hδ
      linarith [abs_sub_abs_le_abs_sub (((k δ : ℝ) + 1) / (N δ : ℝ)) θ₀, abs_of_pos hθ₀_pos]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hM_dist
    filter_upwards [hev_rat1, hev_rat2] with δ hδ1 hδ2
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    let u := (stoppingTime (k δ) ω : ℝ) / ((k δ : ℝ) + 1)
    let c := ((k δ : ℝ) + 1) / (N δ : ℝ)
    have hsplit : |u * c - θ₀ / θ| ≤ |c| * |u - 1 / θ| + (1 / θ) * |c - θ₀| := by
      have hid : u * c - θ₀ / θ = c * (u - 1 / θ) + (1 / θ) * (c - θ₀) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hθ.1)]
    have h2 : (1 / θ) * |c - θ₀| < ε / 2 := by
      calc (1 / θ) * |c - θ₀| < (1 / θ) * (ε / (2 * (1 / θ))) :=
            mul_lt_mul_of_pos_left hδ1 (one_div_pos.mpr hθ.1)
        _ = ε / 2 := by field_simp [hθ.1.ne']
    have h1 : ε / 2 < (θ₀ + 1) * |u - 1 / θ| := by
      have : ε / 2 < |c| * |u - 1 / θ| := by linarith
      exact this.trans_le (mul_le_mul_of_nonneg_right hδ2.le (abs_nonneg _))
    have hε' : ε / (2 * (θ₀ + 1)) < |u - 1 / θ| := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact hε'.le
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendstoInMeasure_iff_measureReal_dist.mp hprod) ε hε)
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hN1
  have hN_pos : (0 : ℝ) < (N δ : ℝ) := Nat.cast_pos.mpr hN1
  have hk1_ne : (k δ : ℝ) + 1 ≠ 0 := by positivity
  have hae : ({ω | ε ≤ dist ((curtailedSampleSize (N δ) (k δ) ω : ℝ) / (N δ : ℝ))
        (min (θ₀ / θ) 1)} : Set (ℕ → ℕ)) ≤ᵐ[P]
      {ω | ε ≤ dist (min (((stoppingTime (k δ) ω : ℝ) / ((k δ : ℝ) + 1)) *
        (((k δ : ℝ) + 1) / (N δ : ℝ))) 1) (min (θ₀ / θ) 1)} := by
    filter_upwards [ae_hitsThreshold (k δ) hθ.1 hθ.2.le] with ω hhit
    intro hω
    have hcurt : (curtailedSampleSize (N δ) (k δ) ω : ℝ) / (N δ : ℝ) =
        min (((stoppingTime (k δ) ω : ℝ) / ((k δ : ℝ) + 1)) *
          (((k δ : ℝ) + 1) / (N δ : ℝ))) 1 := by
      rw [curtailedSampleSize_of_hits hhit, Nat.cast_min, ← min_div_div_right hN_pos.le,
        div_self hN_pos.ne']
      congr 1
      field_simp [hk1_ne]
    rwa [← hcurt]
  have hmeas_le := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae)
  rw [← measureReal_def, ← measureReal_def] at hmeas_le
  refine hmeas_le.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  exact hω.trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp [abs_sub_comm]))

private lemma ae_standardizedPivot_eq_inv_sqrt_mul_sum {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {θ : ℝ} :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ,
      standardizedPivot N k θ ω =
        (√(curtailedSampleSize N k ω : ℝ))⁻¹ *
          ∑ i ∈ Finset.range (curtailedSampleSize N k ω), ((obs i ω : ℝ) - θ) := by
  have hae_bin : ∀ᵐ ω ∂bernoulliSeqMeasure θ, ∀ i, obs i ω ≤ 1 := ae_all_iff.mpr (ae_obs_le_one θ)
  filter_upwards [ae_stopsBy_iff_lt_partialSum N k θ, hae_bin] with ω hiff hbin
  rw [standardizedPivot_def, sum_range_real_obs_sub]
  by_cases hstop : stopsBy N k ω
  · have hhit : hitsThreshold k ω := (stopsBy_iff.mp hstop).1
    have hM_pos : (0 : ℝ) < (stoppingTime k ω : ℝ) :=
      Nat.cast_pos.mpr (hitsThreshold_iff_pos_stoppingTime.mp hhit)
    have hsqrt_ne : √(stoppingTime k ω : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hsum_eq := (partialSum_stoppingTime_eq_of_hitsThreshold hhit
      (fun i _ ↦ (obs_apply i ω).symm ▸ hbin i)).1
    have hnotle : ¬ partialSum N ω ≤ k := not_le.mpr (hiff.mp hstop)
    rw [curtailedSampleSize_of_stopsBy hstop, postTestEstimator_of_stopsBy hnotle hstop, hsum_eq]
    push_cast
    field_simp [hM_pos.ne', hsqrt_ne]
    rw [Real.sq_sqrt hM_pos.le]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hle : partialSum N ω ≤ k := not_lt.mp fun hlt ↦ hstop (hiff.mpr hlt)
    rw [curtailedSampleSize_of_not_stopsBy hstop, postTestEstimator_of_not_stopsBy hle hstop]
    field_simp [hN_pos.ne', hsqrt_ne]
    rw [Real.sq_sqrt hN_pos.le]

/-- Asymptotic normality of the standardized post-test pivot
$\mathcal{U}_\delta = \sqrt{M^*_\delta}(\hat{\theta}_{M^*_\delta} - \theta) \xrightarrow{D}
\mathcal{N}(0, \theta(1 - \theta))$ as $\delta \to 0^+$ for every $\theta \in (0, 1)$. -/
theorem tendstoInDistribution_localStandardizedPivot {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hZ : HasLaw Z
      (gaussianReal 0 (NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))))
      P') :
    TendstoInDistribution (fun δ ω ↦ localStandardizedPivot α β θ₀ δ θ ω)
      (𝓝[>] 0) Z (fun _ ↦ bernoulliSeqMeasure θ) P' := by
  let P := bernoulliSeqMeasure θ
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hη_pos : 0 < min (θ₀ / θ) 1 := lt_min (div_pos hθ₀.1 hθ.1) zero_lt_one
  have hclt := tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub_filter
    (l := 𝓝[>] (0 : ℝ)) ((var_real_obs_toNNReal hθ) ▸ hZ) (memLp_real_obs θ 0 2)
    (iIndepFun_real_obs θ) (fun k ↦ identDistrib_real_obs θ k 0) hN_real hη_pos
    (fun δ ↦ (measurable_curtailedSampleSize (localSampleSize α β θ₀ δ)
      (localCriticalValue α β θ₀ δ)).aemeasurable)
    (tendstoInMeasure_curtailedSampleSize_div hθ₀ hα hβ hsum hθ)
  have hmeas_piv : ∀ δ, AEMeasurable (fun ω ↦ localStandardizedPivot α β θ₀ δ θ ω) P := fun δ ↦ by
    have heq : (fun ω ↦ localStandardizedPivot α β θ₀ δ θ ω) = fun ω ↦
        √(curtailedSampleSize (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω : ℝ) *
          (postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω - θ) := by
      ext ω; rw [localStandardizedPivot_def, standardizedPivot_def]
    rw [heq]
    have hM := measurable_curtailedSampleSize (localSampleSize α β θ₀ δ)
      (localCriticalValue α β θ₀ δ)
    have hE := measurable_postTestEstimator (localSampleSize α β θ₀ δ)
      (localCriticalValue α β θ₀ δ)
    fun_prop
  refine hclt.congr' hmeas_piv ?_ (EventuallyEq.of_eq rfl)
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hN1
  filter_upwards [ae_standardizedPivot_eq_inv_sqrt_mul_sum hN1 (localCriticalValue α β θ₀ δ)
    (θ := θ)] with ω hω
  rw [integral_real_obs hθ 0, localStandardizedPivot_def, hω]

/-- Specialization of asymptotic normality of the standardized post-test pivot $\mathcal{U}_\delta$
to the canonical Gaussian target measure $\mathcal{N}(0, \theta(1 - \theta))$. -/
theorem tendstoInDistribution_localStandardizedPivot_gaussianReal {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    TendstoInDistribution (fun δ ω ↦ localStandardizedPivot α β θ₀ δ θ ω)
      (𝓝[>] 0) (id : ℝ → ℝ) (fun _ ↦ bernoulliSeqMeasure θ)
      (gaussianReal 0 (NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le)))) :=
  tendstoInDistribution_localStandardizedPivot hθ₀ hα hβ hsum hθ HasLaw.id

/-! ### 5. Asymptotic Coverage of the Wald Confidence Interval -/

private lemma tendsto_measureReal_sqrt_postTestEstimator_sub {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ ↦ (bernoulliSeqMeasure θ).real
      {ω | ε ≤ |√(postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω *
        (1 - postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω)) -
        √(θ * (1 - θ))|})
      (𝓝[>] 0) (𝓝 0) := by
  have hcons := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_postTestEstimator hθ₀ hα hβ hsum hθ))
  let g : ℝ → ℝ := fun x ↦ √(x * (1 - x))
  have hg_cont : ContinuousAt g θ :=
    (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id))).continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun δ ↦ measureReal_mono fun ω hω ↦ ?_)
    (hcons ρ hρ_pos)
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra! hlt
  have hlt' := hρ hlt
  rw [Real.dist_eq] at hlt'
  exact not_lt_of_ge hω hlt'

/-- Studentized pivot $\mathcal{U}_\delta / \sqrt{\hat{\theta}_{M^*_\delta}
(1 - \hat{\theta}_{M^*_\delta})}$ converges in distribution along $\delta \to 0^+$ to the
standard normal law $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentizedPivot {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    TendstoInDistribution
      (fun δ ω ↦ localStandardizedPivot α β θ₀ δ θ ω /
        √(postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω *
          (1 - postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω)))
      (𝓝[>] 0) (id : ℝ → ℝ) (fun _ ↦ bernoulliSeqMeasure θ) (gaussianReal 0 1) := by
  let P := bernoulliSeqMeasure θ
  let c : ℝ := √(θ * (1 - θ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2]))
  have hc_sq : NNReal.mk (c ^ 2) (sq_nonneg c) =
      NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le)) := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))
  let s : ℝ → (ℕ → ℕ) → ℝ := fun δ ω ↦
    √(postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω *
      (1 - postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω))
  have hs_aem : ∀ δ, AEMeasurable (s δ) P := fun δ ↦ by
    have hE := measurable_postTestEstimator (localSampleSize α β θ₀ δ)
      (localCriticalValue α β θ₀ δ)
    dsimp [s]
    fun_prop
  exact ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hc_pos
    (tendstoInDistribution_localStandardizedPivot_gaussianReal hθ₀ hα hβ hsum hθ)
    (hc_sq ▸ HasLaw.id (μ := gaussianReal 0 (NNReal.mk (θ * (1 - θ))
      (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le)))))
    HasLaw.id hs_aem
    (fun ε hε ↦ tendsto_measureReal_sqrt_postTestEstimator_sub hθ₀ hα hβ hsum hθ hε)

/-- Asymptotic $(1 - \gamma)$ coverage probability of the post-test Wald confidence interval as
$\delta \to 0^+$ for all $\theta \in (0, 1)$ and $\gamma \in (0, 1)$. -/
theorem tendsto_coverage_waldConfidenceInterval {α β θ₀ θ γ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦ (bernoulliSeqMeasure θ).real
      {ω | θ ∈ waldConfidenceInterval (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ) γ ω})
      (𝓝[>] 0) (𝓝 (1 - γ)) := by
  let P := bernoulliSeqMeasure θ
  let c : ℝ := √(θ * (1 - θ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2]))
  let s : ℝ → (ℕ → ℕ) → ℝ := fun δ ω ↦
    √(postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω *
      (1 - postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω))
  let T : ℝ → (ℕ → ℕ) → ℝ := fun δ ω ↦ localStandardizedPivot α β θ₀ δ θ ω / s δ ω
  have hT_dist := tendstoInDistribution_studentizedPivot hθ₀ hα hβ hsum hθ
  have hT_sup := (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := (1 : ℝ≥0)) one_ne_zero hT_dist.forall_aemeasurable HasLaw.id).mp hT_dist
  let z : ℝ := normalCriticalValue (γ / 2)
  have hγ2_mem : γ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have hz_pos : 0 < z := normalCriticalValue_pos_of_lt_half hγ2_mem.1 (by linarith [hγ.2])
  have hcdf_z : stdNormalCdf z = 1 - γ / 2 := stdNormalCdf_normalCriticalValue hγ2_mem
  have hcdf_negz : stdNormalCdf (-z) = γ / 2 := by
    rw [stdNormalCdf_neg, hcdf_z]; ring
  have hT_lim : Tendsto (fun δ ↦ P.real {ω | -z ≤ T δ ω ∧ T δ ω ≤ z}) (𝓝[>] 0) (𝓝 (1 - γ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_negz : ContinuousAt stdNormalCdf (-z) := continuous_stdNormalCdf.continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_negz (ε / 3) (by positivity)
    have hcdf_eta : |stdNormalCdf (-z - η / 2) - stdNormalCdf (-z)| < ε / 3 := by
      apply hη
      rw [Real.dist_eq, show (-z - η / 2) - (-z) = -(η / 2) by ring, abs_neg,
        abs_of_pos (half_pos hη_pos)]
      exact half_lt_self hη_pos
    have hev_sup : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        sSup (Set.range fun x : ℝ ↦ |P.real {ω | T δ ω ≤ x} - cdf (gaussianReal 0 1) x|) <
          ε / 3 :=
      hT_sup.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev_sup] with δ hsup
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |P.real {ω | T δ ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hp0 : 0 ≤ P.real {ω | T δ ω ≤ x} := measureReal_nonneg
      have hp1 : P.real {ω | T δ ω ≤ x} ≤ 1 := measureReal_le_one
      have hc0 : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
      have hc1 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hunif : ∀ x : ℝ, |P.real {ω | T δ ω ≤ x} - stdNormalCdf x| < ε / 3 := fun x ↦ by
      rw [stdNormalCdf_def]
      exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
    have hT_meas : Measurable (T δ) := by
      have hM := measurable_curtailedSampleSize (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ)
      have hE := measurable_postTestEstimator (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ)
      have heq : T δ = fun ω ↦
          (√(curtailedSampleSize (localSampleSize α β θ₀ δ)
            (localCriticalValue α β θ₀ δ) ω : ℝ) *
            (postTestEstimator (localSampleSize α β θ₀ δ)
              (localCriticalValue α β θ₀ δ) ω - θ)) /
            √(postTestEstimator (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) ω *
              (1 - postTestEstimator (localSampleSize α β θ₀ δ)
                (localCriticalValue α β θ₀ δ) ω)) := by
        ext ω; dsimp [T, s]; rw [localStandardizedPivot_def, standardizedPivot_def]
      rw [heq]
      fun_prop
    have hmeas_le (x : ℝ) : MeasurableSet {ω | T δ ω ≤ x} :=
      measurableSet_le hT_meas measurable_const
    have hlo : P.real {ω | T δ ω ≤ z} - P.real {ω | T δ ω ≤ -z} ≤
        P.real {ω | -z ≤ T δ ω ∧ T δ ω ≤ z} := by
      have hsub1 : {ω | T δ ω ≤ -z} ⊆ {ω | T δ ω ≤ z} :=
        fun ω (h : T δ ω ≤ -z) ↦ show T δ ω ≤ z by linarith [hz_pos]
      have hsub2 : {ω | T δ ω ≤ z} \ {ω | T δ ω ≤ -z} ⊆ {ω | -z ≤ T δ ω ∧ T δ ω ≤ z} :=
        fun ω ⟨hz, hnot⟩ ↦ ⟨(not_le.mp hnot).le, hz⟩
      rw [← measureReal_sdiff hsub1 (hmeas_le (-z))]
      exact measureReal_mono hsub2
    have hhi : P.real {ω | -z ≤ T δ ω ∧ T δ ω ≤ z} ≤
        P.real {ω | T δ ω ≤ z} - P.real {ω | T δ ω ≤ -z - η / 2} := by
      have hsub1 : {ω | T δ ω ≤ -z - η / 2} ⊆ {ω | T δ ω ≤ z} :=
        fun ω (h : T δ ω ≤ -z - η / 2) ↦ show T δ ω ≤ z by linarith [hz_pos, hη_pos]
      have hsub2 : {ω | -z ≤ T δ ω ∧ T δ ω ≤ z} ⊆
          {ω | T δ ω ≤ z} \ {ω | T δ ω ≤ -z - η / 2} :=
        fun ω ⟨h1, h2⟩ ↦ ⟨h2, fun (hle : T δ ω ≤ -z - η / 2) ↦ by linarith [hη_pos]⟩
      rw [← measureReal_sdiff hsub1 (hmeas_le (-z - η / 2))]
      exact measureReal_mono hsub2
    have hz_err := abs_lt.mp (hunif z)
    have hnegz_err := abs_lt.mp (hunif (-z))
    have hnegz_eta_err := abs_lt.mp (hunif (-z - η / 2))
    have heta_err := abs_lt.mp hcdf_eta
    rw [Real.dist_eq, abs_lt]
    refine ⟨by linarith [hcdf_z, hcdf_negz], by linarith [hcdf_z, hcdf_negz]⟩
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hdiff_lim : Tendsto (fun δ ↦
      P.real {ω | θ ∈ waldConfidenceInterval (localSampleSize α β θ₀ δ)
          (localCriticalValue α β θ₀ δ) γ ω} -
        P.real {ω | -z ≤ T δ ω ∧ T δ ω ≤ z})
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_measureReal_sqrt_postTestEstimator_sub hθ₀ hα hβ hsum hθ (half_pos hc_pos))
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hN1
    let N := localSampleSize α β θ₀ δ
    let k := localCriticalValue α β θ₀ δ
    let E1 : Set (ℕ → ℕ) := {ω | θ ∈ waldConfidenceInterval N k γ ω}
    let E2 : Set (ℕ → ℕ) := {ω | -z ≤ T δ ω ∧ T δ ω ≤ z}
    let Ac : Set (ℕ → ℕ) := {ω | c / 2 ≤ |s δ ω - c|}
    have hequiv : ∀ ω, ω ∉ Ac → (ω ∈ E1 ↔ ω ∈ E2) := fun ω hω ↦ by
      have hs_lt : |s δ ω - c| < c / 2 := not_le.mp hω
      have hs_pos : 0 < s δ ω := by linarith [(abs_lt.mp hs_lt).1]
      have hM_pos : (0 : ℝ) < (curtailedSampleSize N k ω : ℝ) :=
        Nat.cast_pos.mpr (one_le_curtailedSampleSize hN1 k ω)
      have hsqrtM_pos : 0 < √(curtailedSampleSize N k ω : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hvar_pos : 0 < postTestEstimator N k ω * (1 - postTestEstimator N k ω) := by
        by_contra! hle
        have hzero : s δ ω = 0 := Real.sqrt_eq_zero_of_nonpos hle
        linarith
      have hsqrt_div : √(postTestEstimator N k ω * (1 - postTestEstimator N k ω) /
            (curtailedSampleSize N k ω : ℝ)) = s δ ω / √(curtailedSampleSize N k ω : ℝ) :=
        Real.sqrt_div hvar_pos.le _
      simp only [E1, E2, mem_ofPred_eq, waldConfidenceInterval_def, mem_Icc]
      change postTestEstimator N k ω - z * √(postTestEstimator N k ω *
            (1 - postTestEstimator N k ω) / (curtailedSampleSize N k ω : ℝ)) ≤ θ ∧
        θ ≤ postTestEstimator N k ω + z * √(postTestEstimator N k ω *
            (1 - postTestEstimator N k ω) / (curtailedSampleSize N k ω : ℝ)) ↔
        -z ≤ T δ ω ∧ T δ ω ≤ z
      rw [hsqrt_div]
      have hpiv : localStandardizedPivot α β θ₀ δ θ ω =
          √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ) := by
        rw [localStandardizedPivot_def, standardizedPivot_def]
      have hT_eq : T δ ω =
          √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ) / s δ ω := by
        dsimp [T]; rw [hpiv]
      rw [hT_eq, le_div_iff₀ hs_pos, div_le_iff₀ hs_pos, neg_mul]
      have h1 : postTestEstimator N k ω - z * (s δ ω / √(curtailedSampleSize N k ω : ℝ)) ≤ θ ↔
          √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ) ≤ z * s δ ω := by
        rw [← le_div_iff₀' hsqrtM_pos,
          show z * s δ ω / √(curtailedSampleSize N k ω : ℝ) =
            z * (s δ ω / √(curtailedSampleSize N k ω : ℝ)) by ring]
        constructor <;> intro h <;> linarith
      have h2 : θ ≤ postTestEstimator N k ω + z * (s δ ω / √(curtailedSampleSize N k ω : ℝ)) ↔
          -(z * s δ ω) ≤ √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ) := by
        rw [← div_le_iff₀' hsqrtM_pos,
          show -(z * s δ ω) / √(curtailedSampleSize N k ω : ℝ) =
            -(z * (s δ ω / √(curtailedSampleSize N k ω : ℝ))) by ring]
        constructor <;> intro h <;> linarith
      rw [h1, h2, and_comm]
    have hsub1 : E1 ⊆ E2 ∪ Ac := fun ω h1 ↦ by
      by_cases ha : ω ∈ Ac
      · exact Or.inr ha
      · exact Or.inl ((hequiv ω ha).mp h1)
    have hsub2 : E2 ⊆ E1 ∪ Ac := fun ω h2 ↦ by
      by_cases ha : ω ∈ Ac
      · exact Or.inr ha
      · exact Or.inl ((hequiv ω ha).mpr h2)
    have hm1 : P.real E1 ≤ P.real E2 + P.real Ac :=
      (measureReal_mono hsub1).trans (measureReal_union_le E2 Ac)
    have hm2 : P.real E2 ≤ P.real E1 + P.real Ac :=
      (measureReal_mono hsub2).trans (measureReal_union_le E1 Ac)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hfin := hdiff_lim.add hT_lim
  rw [zero_add] at hfin
  exact hfin.congr fun δ ↦ sub_add_cancel _ _

/-! ### 6. Intended-Domain Joint Non-Vacuity Theorem -/

/-- Joint intended-domain non-vacuity check at the benchmark clinical trial parameters
$(\alpha, \beta, \theta_0, \theta, \gamma) = (0.05, 0.10, 0.065, 0.10, 0.05)$, verifying
simultaneous applicability of fixed-sample UMP optimality, exact sequential/fixed power equality,
strict finite-sample $\mathrm{ASN}^*$ savings, limiting power $1$, asymptotic relative savings
$1 - 13 / 20 = 7 / 20$, consistency $\hat{\theta}_{M^*_\delta} \xrightarrow{P} 1 / 10$,
asymptotic normality $\mathcal{U}_\delta \xrightarrow{D} \mathcal{N}(0, 9 / 100)$, and $95\%$
asymptotic Wald confidence-interval coverage. -/
theorem exists_curtailedSequential_benchmark :
    let α : ℝ := 1 / 20
    let β : ℝ := 1 / 10
    let θ₀ : ℝ := 13 / 200
    let θ : ℝ := 1 / 10
    let γ : ℝ := 1 / 20
    θ₀ ∈ Ioo (0 : ℝ) 1 ∧ α ∈ Ioo (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) 1 ∧ α + β < 1 ∧
      θ ∈ Ioo (0 : ℝ) 1 ∧ γ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ δ : ℝ, IsUMPTest
        (fun p : Ioo (0 : ℝ) 1 ↦
          Bin(localSampleSize α β θ₀ δ, ⟨p.1, p.2.1.le, p.2.2.le⟩))
        {p | p.1 ≤ θ₀} {p | θ₀ < p.1}
        (testPower (statThresholdTest (fun j : ℕ ↦ (j : ℝ))
            (localCriticalValue α β θ₀ δ : ℝ) 0)
          Bin(localSampleSize α β θ₀ δ, ⟨θ₀, by norm_num, by norm_num⟩))
        (statThresholdTest (fun j : ℕ ↦ (j : ℝ)) (localCriticalValue α β θ₀ δ : ℝ) 0)) ∧
      (∀ δ : ℝ, curtailedSequentialPower (localSampleSize α β θ₀ δ)
          (localCriticalValue α β θ₀ δ) θ =
        fixedSamplePower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        asn (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ <
          (localSampleSize α β θ₀ δ : ℝ)) ∧
      Tendsto (fun δ ↦ curtailedSequentialPower (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ) θ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun δ ↦ ∫ ω, relativeSavings (localSampleSize α β θ₀ δ)
        (localCriticalValue α β θ₀ δ) ω ∂bernoulliSeqMeasure θ) (𝓝[>] 0) (𝓝 (7 / 20)) ∧
      TendstoInMeasure (bernoulliSeqMeasure θ)
        (fun δ ω ↦ postTestEstimator (localSampleSize α β θ₀ δ)
          (localCriticalValue α β θ₀ δ) ω) (𝓝[>] 0) (fun _ ↦ θ) ∧
      TendstoInDistribution (fun δ ω ↦ localStandardizedPivot α β θ₀ δ θ ω)
        (𝓝[>] 0) (id : ℝ → ℝ) (fun _ ↦ bernoulliSeqMeasure θ)
        (gaussianReal 0 (NNReal.mk (9 / 100) (by norm_num))) ∧
      Tendsto (fun δ ↦ (bernoulliSeqMeasure θ).real
        {ω | θ ∈ waldConfidenceInterval (localSampleSize α β θ₀ δ)
          (localCriticalValue α β θ₀ δ) γ ω}) (𝓝[>] 0) (𝓝 (19 / 20)) := by
  intro α β θ₀ θ γ
  have hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum : α + β < 1 := by norm_num
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv : NNReal.mk (θ * (1 - θ)) (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le)) =
      NNReal.mk (9 / 100) (by norm_num) := by
    apply NNReal.coe_injective; norm_num [θ]
  have hsav : max 0 (1 - θ₀ / θ) = (7 / 20 : ℝ) := by norm_num [θ₀, θ]
  have hcov : (1 - γ : ℝ) = 19 / 20 := by norm_num [γ]
  refine ⟨hθ₀, hα, hβ, hsum, hθ, hγ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun δ ↦ isUMPTest_binomialThreshold _ _ hθ₀
  · exact fun δ ↦ curtailedSequentialPower_eq_fixedSamplePower _ _ θ
  · filter_upwards [eventually_localCriticalValue_bounds hθ₀ hα hβ hsum.ne] with δ hbounds
    exact asn_lt_of_lt (by omega) hθ.1 hθ.2.le
  · exact tendsto_curtailedSequentialPower_local_of_gt hθ₀ hα hβ hsum.ne
      (by norm_num [θ₀, θ]) hθ.2
  · simpa only [hsav] using tendsto_integral_relativeSavings hθ₀ hα hβ hsum.ne hθ
  · exact tendstoInMeasure_postTestEstimator hθ₀ hα hβ hsum.ne hθ
  · exact hv ▸ tendstoInDistribution_localStandardizedPivot_gaussianReal hθ₀ hα hβ hsum.ne hθ
  · simpa only [hcov] using tendsto_coverage_waldConfidenceInterval hθ₀ hα hβ hsum.ne hθ hγ

end Papers.arxiv_2401_13760
