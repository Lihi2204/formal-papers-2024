module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayue Wang, Ben Boukai, "Early Detection
   of Treatment's Side Effect: A Sequential Approach", arXiv:2401.13760 (v2),
   https://arxiv.org/abs/2401.13760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13760.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate

/-!
# Local-Alternative Asymptotics, Limiting Power, and Normal-Quantile Discrepancies

Establishes standard normal quantile and critical-value properties, the local-alternative sample
size and critical-value asymptotics as $\delta \to 0^+$, uniform Berry–Esseen bounds for binomial
partial sums on the canonical Bernoulli product space, the three-regime limiting power function,
regularized incomplete-beta parameter-shift asymptotics, and machine-checked counterexamples on the
genuine binomial carrier under standard Lean axioms for Jiayue Wang and Ben Boukai, *Early
Detection of Treatment's Side Effect: A Sequential Approach* (`arXiv:2401.13760v2`).

## Main declarations

* `Papers.arxiv_2401_13760.stdNormalCdf_normalQuantile`,
  `Papers.arxiv_2401_13760.stdNormalCdf_normalCriticalValue`,
  `Papers.arxiv_2401_13760.one_sub_stdNormalCdf_normalCriticalValue`,
  `Papers.arxiv_2401_13760.normalCriticalValue_eq_neg_normalQuantile`,
  `Papers.arxiv_2401_13760.normalCriticalValue_add_pos_of_add_lt_one`,
  `Papers.arxiv_2401_13760.normalQuantile_add_ne_zero_of_add_ne_one`: standard normal quantile
  and upper critical-value inversion, reflection symmetry, and nonvanishing of
  $z_\alpha + z_\beta$ when $\alpha + \beta \ne 1$.
* `Papers.arxiv_2401_13760.abs_nearestNat_sub_le_half`,
  `Papers.arxiv_2401_13760.localSampleSize_eq_literalLocalSampleSize`,
  `Papers.arxiv_2401_13760.optimalSampleSizeApprox_local_eq`: nearest-integer rounding error
  bound, coincidence of `(33)` with `localSampleSize`, and algebraic equality of the
  normal-approximation sample size at $\theta_1 = \theta_0(1 + \delta)$ with `localSampleSize`.
* `Papers.arxiv_2401_13760.tendsto_localSampleSize_atTop`,
  `Papers.arxiv_2401_13760.tendsto_localCriticalValue_atTop`,
  `Papers.arxiv_2401_13760.tendsto_localCriticalValue_div_localSampleSize`,
  `Papers.arxiv_2401_13760.tendsto_centered_localCriticalValue`,
  `Papers.arxiv_2401_13760.eventually_localCriticalValue_bounds`: divergence of $N^*_\delta$,
  $k^*_\delta$, and $N^*_\delta - k^*_\delta$, first-order limit $k^*_\delta / N^*_\delta \to
  \theta_0$, and second-order standardized expansion as $\delta \to 0^+$.
* `Papers.arxiv_2401_13760.abs_measureReal_partialSum_le_sub_stdNormalCdf_le`,
  `Papers.arxiv_2401_13760.tendsto_fixedSamplePower_local`,
  `Papers.arxiv_2401_13760.tendsto_regularizedIncompleteBeta_shift_sub_zero`: uniform binomial
  Berry–Esseen approximation, limiting power across $\theta < \theta_0$, $\theta = \theta_0$, and
  $\theta > \theta_0$, and vanishing of integer-shifted incomplete-beta differences.
* `Papers.arxiv_2401_13760.errata_literalSampleSizeApprox_symmetric_eq_zero`,
  `Papers.arxiv_2401_13760.errata_not_tendsto_literalSampleSizeApprox_local`,
  `Papers.arxiv_2401_13760.errata_literalLocalSampleSize_half_eq_zero`,
  `Papers.arxiv_2401_13760.errata_not_tendsto_localSampleSize_of_add_eq_one`,
  `Papers.arxiv_2401_13760.errata_tendsto_literalLocalCriticalValue_power_eq_one_sub`: genuine
  binomial-carrier counterexamples for `(8)`, $\alpha + \beta = 1$, and lower-quantile critical
  values.

## Source correspondence

* `1-d_c.tex:630-649, 890-906` (Equations `(33)`, `(34)`, Lemma 1): local-alternative
  sample-size and critical-value formulas and Lemma 1 ($N^*_\delta \to \infty$,
  $k^*_\delta \to \infty$, $k^*_\delta / N^*_\delta \to \theta_0$).
* `1-d_c.tex:666-669, 966, 985, 1012`: asymptotic equivalence of integer-shifted regularized
  incomplete-beta evaluations $\mathcal{I}_\theta(k + a, N - k + b)$ and
  $\mathcal{I}_\theta(k + 1, N - k)$.
* `1-d_c.tex:910-950` (Lemma 2, Equation `(42)`): Lemma 2 limiting power regimes for
  $\theta < \theta_0$, $\theta = \theta_0$, and $\theta > \theta_0$.
* `1-d_c.tex:355, 361, 634, 638` (`README.md#formalization-notes`): lower-quantile versus
  upper-critical-value notation and the sharp $\alpha + \beta \ne 1$ design condition.
-/

public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Standard Normal Quantile, Critical Value, and Rounding Properties -/

/-- Continuity of the standard normal cumulative distribution function $\Phi$. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  have heq : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- Strict monotonicity of the standard normal cumulative distribution function $\Phi$ on
$\mathbb{R}$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  intro x y hxy
  rw [stdNormalCdf_def, stdNormalCdf_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy

/-- Reflection symmetry $\Phi(-x) = 1 - \Phi(x)$ of the standard normal cumulative distribution
function. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  rw [stdNormalCdf_def, stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Value $\Phi(0) = 1 / 2$ of the standard normal cumulative distribution function at the
origin. -/
@[simp]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Lower tail limit $\lim_{x \to -\infty} \Phi(x) = 0$. -/
theorem tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) := by
  have heq : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [heq]
  exact ProbabilityTheory.tendsto_cdf_atBot _

/-- Upper tail limit $\lim_{x \to +\infty} \Phi(x) = 1$. -/
theorem tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) := by
  have heq : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [heq]
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- Strict monotonicity of the standard normal quantile function $\Phi^{-1}$ on $(0, 1)$. -/
theorem strictMonoOn_normalQuantile : StrictMonoOn normalQuantile (Ioo 0 1) := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    have heq : cdf (gaussianReal 0 1) = stdNormalCdf := (funext stdNormalCdf_def).symm
    rw [heq]
    exact continuous_stdNormalCdf
  intro p hp q hq hpq
  rw [normalQuantile_def, normalQuantile_def]
  exact Measure.strictMonoOn_quantile (gaussianReal 0 1) hcont hp hq hpq

/-- Exact right-inverse identity $\Phi(\Phi^{-1}(p)) = p$ for $p \in (0, 1)$. -/
theorem stdNormalCdf_normalQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stdNormalCdf (normalQuantile p) = p := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    have heq : cdf (gaussianReal 0 1) = stdNormalCdf := (funext stdNormalCdf_def).symm
    rw [heq]
    exact continuous_stdNormalCdf
  rw [stdNormalCdf_def, normalQuantile_def]
  exact Measure.cdf_quantile (gaussianReal 0 1) hcont hp.1 hp.2

/-- Cumulative probability $\Phi(z^{(u)}_p) = 1 - p$ at the upper critical value
$z^{(u)}_p = \Phi^{-1}(1 - p)$ for $p \in (0, 1)$. -/
theorem stdNormalCdf_normalCriticalValue {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stdNormalCdf (normalCriticalValue p) = 1 - p := by
  rw [normalCriticalValue_def]
  exact stdNormalCdf_normalQuantile ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- Upper-tail probability identity $1 - \Phi(z^{(u)}_p) = p$ for $p \in (0, 1)$. -/
theorem one_sub_stdNormalCdf_normalCriticalValue {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 - stdNormalCdf (normalCriticalValue p) = p := by
  rw [stdNormalCdf_normalCriticalValue hp]
  ring

/-- Reflection symmetry $z^{(u)}_p = -z_p$ relating the upper critical value
$\Phi^{-1}(1 - p)$ and the lower quantile $\Phi^{-1}(p)$ for $p \in (0, 1)$. -/
theorem normalCriticalValue_eq_neg_normalQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalCriticalValue p = -normalQuantile p := by
  rw [normalCriticalValue_def, normalQuantile_def]
  have hmono : StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  have hcdf : cdf (gaussianReal 0 1) (-normalQuantile p) = 1 - p := by
    rw [← stdNormalCdf_def, stdNormalCdf_neg, stdNormalCdf_normalQuantile hp]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono hcdf
    ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- Median quantile $\Phi^{-1}(1 / 2) = 0$. -/
@[simp]
theorem normalQuantile_half : normalQuantile (2⁻¹ : ℝ) = 0 := by
  rw [normalQuantile_def]
  have hmono : StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  have hcdf : cdf (gaussianReal 0 1) 0 = (2⁻¹ : ℝ) := by
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, one_div]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono hcdf ⟨by norm_num, by norm_num⟩

/-- Median upper critical value $z^{(u)}_{1/2} = 0$. -/
@[simp]
theorem normalCriticalValue_half : normalCriticalValue (2⁻¹ : ℝ) = 0 := by
  rw [normalCriticalValue_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by ring, normalQuantile_half]

/-- Negativity of the lower normal quantile $\Phi^{-1}(p) < 0$ for $p \in (0, 1 / 2)$. -/
theorem normalQuantile_neg_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    normalQuantile p < 0 := by
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at hp
  rw [← normalQuantile_half]
  exact strictMonoOn_normalQuantile ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp

/-- Positivity of the upper critical value $z^{(u)}_p > 0$ for $p \in (0, 1 / 2)$. -/
theorem normalCriticalValue_pos_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < normalCriticalValue p := by
  rw [normalCriticalValue_eq_neg_normalQuantile ⟨hp0, by linarith⟩]
  linarith [normalQuantile_neg_of_lt_half hp0 hp]

/-- Sum positivity $z^{(u)}_\alpha + z^{(u)}_\beta > 0$ whenever $\alpha, \beta \in (0, 1)$
satisfy $\alpha + \beta < 1$. -/
theorem normalCriticalValue_add_pos_of_add_lt_one {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (hsum : α + β < 1) :
    0 < normalCriticalValue α + normalCriticalValue β := by
  rw [normalCriticalValue_def, normalCriticalValue_eq_neg_normalQuantile hβ]
  have hlt : normalQuantile β < normalQuantile (1 - α) :=
    strictMonoOn_normalQuantile hβ ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith)
  linarith

/-- Nonvanishing $z_\alpha + z_\beta \ne 0$ whenever $\alpha, \beta \in (0, 1)$ satisfy
$\alpha + \beta \ne 1$. -/
theorem normalQuantile_add_ne_zero_of_add_ne_one {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (hsum : α + β ≠ 1) :
    normalQuantile α + normalQuantile β ≠ 0 := by
  intro heq
  have h1 : normalQuantile α = normalQuantile (1 - β) := by
    rw [← normalCriticalValue_def β, normalCriticalValue_eq_neg_normalQuantile hβ]
    linarith
  have hmem : 1 - β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  rcases lt_trichotomy α (1 - β) with hlt | heq' | hgt
  · exact (strictMonoOn_normalQuantile hα hmem hlt).ne h1
  · exact hsum (by linarith)
  · exact (strictMonoOn_normalQuantile hmem hα hgt).ne' h1

/-- Nonnegative-integer rounding at $0$ evaluates to $0$. -/
@[simp]
theorem nearestNat_zero : nearestNat 0 = 0 := by
  rw [nearestNat_def]
  simp

/-- Rounding error bound $|[x] - x| \le 1 / 2$ for every nonnegative real $x \ge 0$. -/
theorem abs_nearestNat_sub_le_half {x : ℝ} (hx : 0 ≤ x) :
    |(nearestNat x : ℝ) - x| ≤ 1 / 2 := by
  rw [nearestNat_def]
  have hr_nonneg : 0 ≤ round x := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (add_nonneg hx (by norm_num))
  have hcast : ((round x).toNat : ℝ) = (round x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr_nonneg
  rw [hcast, abs_sub_comm]
  exact abs_sub_round x

private lemma le_nearestNat_of_le {x : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ x) :
    m ≤ nearestNat x := by
  rw [nearestNat_def]
  have hr : (m : ℤ) ≤ round x := by
    rw [round_eq]
    exact Int.le_floor.mpr (by push_cast; linarith)
  omega

private lemma nearestNat_le_of_le {x : ℝ} {m : ℕ} (hm : x ≤ (m : ℝ)) :
    nearestNat x ≤ m := by
  rw [nearestNat_def]
  have hr : round x ≤ (m : ℤ) := by
    rw [round_eq]
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  omega

private lemma tendsto_nearestNat_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun i ↦ nearestNat (f i)) l atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [hf.eventually (eventually_ge_atTop (m : ℝ))] with i hi
  exact le_nearestNat_of_le hi

/-! ### 2. Local-Alternative Formula Equivalence and Sample-Size / Critical-Value Asymptotics -/

/-- The local-alternative sample size `localSampleSize` coincides identically with the literal
Eq. `(33)` formula `literalLocalSampleSize`. -/
theorem localSampleSize_eq_literalLocalSampleSize (α β θ₀ δ : ℝ) :
    localSampleSize α β θ₀ δ = literalLocalSampleSize α β θ₀ δ := by
  rw [localSampleSize_def, localSampleSizeReal_def, literalLocalSampleSize_def]

/-- For $\alpha, \beta, \theta_0 \in (0, 1)$, $\delta > 0$, and $\theta_0(1 + \delta) < 1$, the
general normal-approximation sample size `optimalSampleSizeApprox α β θ₀ (θ₀ * (1 + δ))`
coincides identically with `localSampleSize α β θ₀ δ`. -/
theorem optimalSampleSizeApprox_local_eq {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) {θ₀ δ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hθ₁ : θ₀ * (1 + δ) < 1) :
    optimalSampleSizeApprox α β θ₀ (θ₀ * (1 + δ)) = localSampleSize α β θ₀ δ := by
  rw [optimalSampleSizeApprox_def, localSampleSize_def, localSampleSizeReal_def,
    normalCriticalValue_eq_neg_normalQuantile hα, normalCriticalValue_eq_neg_normalQuantile hβ]
  congr 1
  have hθ₀_pos : 0 < θ₀ := hθ₀.1
  have hθ₀_ne : θ₀ ≠ 0 := hθ₀_pos.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hsub : θ₀ * (1 + δ) - θ₀ = θ₀ * δ := by ring
  have hprod_pos : 0 < θ₀ * δ := mul_pos hθ₀_pos hδ
  have h1 : √(θ₀ * (1 - θ₀)) / (θ₀ * δ) = (1 / δ) * √((1 - θ₀) / θ₀) := by
    have hsq : θ₀ = √(θ₀ ^ 2) := (Real.sqrt_sq hθ₀_pos.le).symm
    calc √(θ₀ * (1 - θ₀)) / (θ₀ * δ)
        = (1 / δ) * (√(θ₀ * (1 - θ₀)) / √(θ₀ ^ 2)) := by
          rw [← hsq]; ring
      _ = (1 / δ) * √((θ₀ * (1 - θ₀)) / θ₀ ^ 2) := by
          rw [← Real.sqrt_div (mul_nonneg hθ₀_pos.le (by linarith [hθ₀.2]))]
      _ = (1 / δ) * √((1 - θ₀) / θ₀) := by
          congr 2; field_simp [hθ₀_ne]
  have h2 : √(θ₀ * (1 + δ) * (1 - θ₀ * (1 + δ))) / (θ₀ * δ) =
      √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) := by
    have hsq : θ₀ * δ = √((θ₀ * δ) ^ 2) := (Real.sqrt_sq hprod_pos.le).symm
    have hnum_nonneg : 0 ≤ θ₀ * (1 + δ) * (1 - θ₀ * (1 + δ)) :=
      mul_nonneg (mul_nonneg hθ₀_pos.le (by linarith)) (by linarith)
    calc √(θ₀ * (1 + δ) * (1 - θ₀ * (1 + δ))) / (θ₀ * δ)
        = √(θ₀ * (1 + δ) * (1 - θ₀ * (1 + δ))) / √((θ₀ * δ) ^ 2) := by rw [← hsq]
      _ = √((θ₀ * (1 + δ) * (1 - θ₀ * (1 + δ))) / (θ₀ * δ) ^ 2) := by
          rw [← Real.sqrt_div hnum_nonneg]
      _ = √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) := by
          congr 1; field_simp [hθ₀_ne, hδ_ne]; ring
  rw [hsub, add_div, mul_div_assoc, mul_div_assoc, h1, h2]
  ring

/-- Divergence $\lim_{\delta \to 0^+} N^*_\delta = +\infty$ of the optimal local-alternative sample
size when $\theta_0 \in (0, 1)$, $\alpha, \beta \in (0, 1)$, and $\alpha + \beta \ne 1$. -/
theorem tendsto_localSampleSize_atTop {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (localSampleSize α β θ₀) (𝓝[>] 0) atTop := by
  have heq : localSampleSize α β θ₀ = fun δ ↦ nearestNat (localSampleSizeReal α β θ₀ δ) :=
    funext (localSampleSize_def α β θ₀)
  rw [heq]
  apply tendsto_nearestNat_atTop
  let g : ℝ → ℝ := fun δ ↦
    normalQuantile α * √((1 - θ₀) / θ₀) +
      normalQuantile β * √((1 + δ) * (1 / θ₀ - 1 - δ))
  have hr_pos : 0 < (1 - θ₀) / θ₀ := div_pos (by linarith [hθ₀.2]) hθ₀.1
  have hg0_eq : g 0 = (normalQuantile α + normalQuantile β) * √((1 - θ₀) / θ₀) := by
    dsimp [g]
    have h1 : (1 + (0 : ℝ)) * (1 / θ₀ - 1 - 0) = (1 - θ₀) / θ₀ := by
      have : θ₀ ≠ 0 := hθ₀.1.ne'
      field_simp; ring
    rw [h1]
    ring
  have hg0_ne : g 0 ≠ 0 := by
    rw [hg0_eq]
    exact mul_ne_zero (normalQuantile_add_ne_zero_of_add_ne_one hα hβ hsum)
      (Real.sqrt_pos.mpr hr_pos).ne'
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    fun_prop
  have hg_sq_nhds : Tendsto (fun δ ↦ (g δ) ^ 2) (𝓝[>] 0) (𝓝 ((g 0) ^ 2)) :=
    (hg_cont.pow 2).tendsto.mono_left nhdsWithin_le_nhds
  have hinv_sq_atTop : Tendsto (fun δ : ℝ ↦ (δ⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hsq_atTop : Tendsto (fun δ : ℝ ↦ (g δ) ^ 2 * (δ⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop (sq_pos_of_ne_zero hg0_ne) hg_sq_nhds hinv_sq_atTop
  refine hsq_atTop.congr' ?_
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 ((1 - θ₀) / θ₀) :=
    Ioo_mem_nhdsGT hr_pos
  filter_upwards [hev] with δ hδ
  rw [localSampleSizeReal_def]
  have hδ_pos : 0 < δ := hδ.1
  have hterm_nonneg : 0 ≤ (1 + δ) * (1 / θ₀ - 1 - δ) := by
    have hsub_pos : 0 < 1 / θ₀ - 1 - δ := by
      have : 1 / θ₀ - 1 = (1 - θ₀) / θ₀ := by
        have : θ₀ ≠ 0 := hθ₀.1.ne'
        field_simp
      linarith [hδ.2]
    exact mul_nonneg (by linarith) hsub_pos.le
  have hsqrt : √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) =
      √((1 + δ) * (1 / θ₀ - 1 - δ)) / δ := by
    have hrew : (1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ) =
        ((1 + δ) * (1 / θ₀ - 1 - δ)) / δ ^ 2 := by ring
    rw [hrew, Real.sqrt_div hterm_nonneg, Real.sqrt_sq hδ_pos.le]
  dsimp [g]
  rw [hsqrt]
  ring

private lemma unrounded_criticalValue_eq {N : ℕ} (hN : 1 ≤ N) (z θ₀ : ℝ) :
    (N : ℝ) * (z * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2 =
      (N : ℝ) * θ₀ + z * √((N : ℝ) * θ₀ * (1 - θ₀)) - 1 / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt : (N : ℝ) * √(θ₀ * (1 - θ₀) / (N : ℝ)) = √((N : ℝ) * θ₀ * (1 - θ₀)) := by
    have hN_sq : (N : ℝ) = √((N : ℝ) ^ 2) := (Real.sqrt_sq hN_pos.le).symm
    calc (N : ℝ) * √(θ₀ * (1 - θ₀) / (N : ℝ))
        = √((N : ℝ) ^ 2) * √(θ₀ * (1 - θ₀) / (N : ℝ)) := by rw [← hN_sq]
      _ = √((N : ℝ) ^ 2 * (θ₀ * (1 - θ₀) / (N : ℝ))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = √((N : ℝ) * θ₀ * (1 - θ₀)) := by
          congr 1; field_simp [hN_pos.ne']
  calc (N : ℝ) * (z * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2
      = z * ((N : ℝ) * √(θ₀ * (1 - θ₀) / (N : ℝ))) + (N : ℝ) * θ₀ - 1 / 2 := by ring
    _ = (N : ℝ) * θ₀ + z * √((N : ℝ) * θ₀ * (1 - θ₀)) - 1 / 2 := by rw [hsqrt]; ring

private lemma tendsto_unrounded_criticalValue_atTop {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (z : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ (N i : ℝ) * (z * √(θ₀ * (1 - θ₀) / (N i : ℝ)) + θ₀) - 1 / 2) l atTop := by
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hsqrtN : Tendsto (fun i ↦ √(N i : ℝ)) l atTop := Real.tendsto_sqrt_atTop.comp hN_real
  have hlin : Tendsto (fun i ↦ √(N i : ℝ) * θ₀ + z * √(θ₀ * (1 - θ₀))) l atTop :=
    (hsqrtN.atTop_mul_const hθ₀.1).atTop_add tendsto_const_nhds
  have hprod : Tendsto (fun i ↦ √(N i : ℝ) * (√(N i : ℝ) * θ₀ + z * √(θ₀ * (1 - θ₀))) - 1 / 2)
      l atTop :=
    (hsqrtN.atTop_mul_atTop₀ hlin).atTop_add tendsto_const_nhds
  refine hprod.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with i hi
  rw [unrounded_criticalValue_eq hi z θ₀]
  have hNi_nonneg : (0 : ℝ) ≤ (N i : ℝ) := Nat.cast_nonneg _
  have hmul_sqrt : √((N i : ℝ) * θ₀ * (1 - θ₀)) = √(N i : ℝ) * √(θ₀ * (1 - θ₀)) := by
    rw [mul_assoc, Real.sqrt_mul hNi_nonneg]
  rw [hmul_sqrt]
  have hsq : √(N i : ℝ) * √(N i : ℝ) = (N i : ℝ) := Real.mul_self_sqrt hNi_nonneg
  linear_combination θ₀ * hsq

private lemma tendsto_centered_criticalValue_of_tendsto_atTop {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (z : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦
      ((nearestNat ((N i : ℝ) * (z * √(θ₀ * (1 - θ₀) / (N i : ℝ)) + θ₀) - 1 / 2) : ℝ) -
        (N i : ℝ) * θ₀) / √((N i : ℝ) * θ₀ * (1 - θ₀))) l (𝓝 z) := by
  let u : ι → ℝ := fun i ↦ (N i : ℝ) * (z * √(θ₀ * (1 - θ₀) / (N i : ℝ)) + θ₀) - 1 / 2
  have hu_atTop : Tendsto u l atTop := tendsto_unrounded_criticalValue_atTop hN z hθ₀
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hθ_pos : 0 < θ₀ * (1 - θ₀) := mul_pos hθ₀.1 (by linarith [hθ₀.2])
  have hdenom_atTop : Tendsto (fun i ↦ √((N i : ℝ) * θ₀ * (1 - θ₀))) l atTop := by
    have hmul : Tendsto (fun i ↦ (N i : ℝ) * (θ₀ * (1 - θ₀))) l atTop :=
      hN_real.atTop_mul_const hθ_pos
    simpa only [Function.comp_def, mul_assoc] using Real.tendsto_sqrt_atTop.comp hmul
  have hinv_zero : Tendsto (fun i ↦ (√((N i : ℝ) * θ₀ * (1 - θ₀)))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom_atTop
  have herr_zero : Tendsto (fun i ↦
      ((nearestNat (u i) : ℝ) - (N i : ℝ) * θ₀) / √((N i : ℝ) * θ₀ * (1 - θ₀)) - z) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinv_zero.const_mul (1 : ℝ))
    filter_upwards [hN.eventually (eventually_ge_atTop 1),
      hu_atTop.eventually (eventually_ge_atTop 0)] with i hi1 hui0
    have hNi_pos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr hi1
    have hd_pos : 0 < √((N i : ℝ) * θ₀ * (1 - θ₀)) :=
      Real.sqrt_pos.mpr (by nlinarith [hθ_pos, hNi_pos])
    have hu_eq : u i = (N i : ℝ) * θ₀ + z * √((N i : ℝ) * θ₀ * (1 - θ₀)) - 1 / 2 :=
      unrounded_criticalValue_eq hi1 z θ₀
    have hdiff : ((nearestNat (u i) : ℝ) - (N i : ℝ) * θ₀) / √((N i : ℝ) * θ₀ * (1 - θ₀)) - z =
        ((nearestNat (u i) : ℝ) - u i - 1 / 2) / √((N i : ℝ) * θ₀ * (1 - θ₀)) := by
      rw [hu_eq]
      field_simp [hd_pos.ne']
      ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
    have habs_round : |(nearestNat (u i) : ℝ) - u i| ≤ 1 / 2 := abs_nearestNat_sub_le_half hui0
    have habs_num : |(nearestNat (u i) : ℝ) - u i - 1 / 2| ≤ 1 := by
      rw [sub_eq_add_neg ((nearestNat (u i) : ℝ) - u i) (1 / 2)]
      linarith [abs_add_le ((nearestNat (u i) : ℝ) - u i) (-(1 / 2)),
        show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right habs_num (inv_nonneg.mpr hd_pos.le)
  have hfin := herr_zero.add_const z
  rw [zero_add] at hfin
  exact hfin.congr fun i ↦ sub_add_cancel _ z

/-- Divergence $\lim_{\delta \to 0^+} k^*_\delta = +\infty$ of the optimal local-alternative
critical value when $\theta_0, \alpha, \beta \in (0, 1)$ and $\alpha + \beta \ne 1$. -/
theorem tendsto_localCriticalValue_atTop {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (localCriticalValue α β θ₀) (𝓝[>] 0) atTop := by
  have heq : localCriticalValue α β θ₀ = fun δ ↦ nearestNat
      ((localSampleSize α β θ₀ δ : ℝ) *
        (normalCriticalValue α * √(θ₀ * (1 - θ₀) / (localSampleSize α β θ₀ δ : ℝ)) + θ₀) -
          1 / 2) := by
    ext δ
    rw [localCriticalValue_def, optimalCriticalValueApprox_def, ← normalCriticalValue_def α]
  rw [heq]
  exact tendsto_nearestNat_atTop (tendsto_unrounded_criticalValue_atTop
    (tendsto_localSampleSize_atTop hθ₀ hα hβ hsum) (normalCriticalValue α) hθ₀)

/-- Second-order standardized convergence
$\lim_{\delta \to 0^+} (k^*_\delta - N^*_\delta \theta_0) /
\sqrt{N^*_\delta \theta_0(1 - \theta_0)} = z^{(u)}_\alpha$ under $\theta_0 \in (0, 1)$,
$\alpha, \beta \in (0, 1)$, and $\alpha + \beta \ne 1$. -/
theorem tendsto_centered_localCriticalValue {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ₀) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)))
      (𝓝[>] 0) (𝓝 (normalCriticalValue α)) := by
  have heq : ∀ δ, localCriticalValue α β θ₀ δ = nearestNat
      ((localSampleSize α β θ₀ δ : ℝ) *
        (normalCriticalValue α * √(θ₀ * (1 - θ₀) / (localSampleSize α β θ₀ δ : ℝ)) + θ₀) -
          1 / 2) := fun δ ↦ by
    rw [localCriticalValue_def, optimalCriticalValueApprox_def, ← normalCriticalValue_def α]
  simp_rw [heq]
  exact tendsto_centered_criticalValue_of_tendsto_atTop
    (tendsto_localSampleSize_atTop hθ₀ hα hβ hsum) (normalCriticalValue α) hθ₀

/-- Continuity-corrected second-order standardized convergence
$\lim_{\delta \to 0^+} (k^*_\delta + 1 / 2 - N^*_\delta \theta_0) /
\sqrt{N^*_\delta \theta_0(1 - \theta_0)} = z^{(u)}_\alpha$. -/
theorem tendsto_centered_localCriticalValue_add_half {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) + 1 / 2 - (localSampleSize α β θ₀ δ : ℝ) * θ₀) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)))
      (𝓝[>] 0) (𝓝 (normalCriticalValue α)) := by
  have hbase := tendsto_centered_localCriticalValue hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_localSampleSize_atTop hθ₀ hα hβ hsum)
  have hθ_pos : 0 < θ₀ * (1 - θ₀) := mul_pos hθ₀.1 (by linarith [hθ₀.2])
  have hdenom : Tendsto (fun δ ↦ √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)))
      (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, mul_assoc] using
      Real.tendsto_sqrt_atTop.comp (hN_real.atTop_mul_const hθ_pos)
  have hhalf : Tendsto (fun δ ↦
      (1 / 2 : ℝ) / √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀))) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hdenom).const_mul (1 / 2 : ℝ)
  have hfin := hbase.add hhalf
  rw [add_zero] at hfin
  exact hfin.congr fun δ ↦ by ring

/-- First-order ratio limit $\lim_{\delta \to 0^+} k^*_\delta / N^*_\delta = \theta_0$ when
$\theta_0 \in (0, 1)$, $\alpha, \beta \in (0, 1)$, and $\alpha + \beta \ne 1$. -/
theorem tendsto_localCriticalValue_div_localSampleSize {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦ (localCriticalValue α β θ₀ δ : ℝ) / (localSampleSize α β θ₀ δ : ℝ))
      (𝓝[>] 0) (𝓝 θ₀) := by
  have hcent := tendsto_centered_localCriticalValue hθ₀ hα hβ hsum
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hN_real : Tendsto (fun δ ↦ (localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hinv_sqrt : Tendsto (fun δ ↦ √(θ₀ * (1 - θ₀)) * (√(localSampleSize α β θ₀ δ : ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_real)).const_mul
      √(θ₀ * (1 - θ₀))
  have hprod : Tendsto (fun δ ↦ θ₀ +
      (((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ₀) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀))) *
          (√(θ₀ * (1 - θ₀)) * (√(localSampleSize α β θ₀ δ : ℝ))⁻¹))
      (𝓝[>] 0) (𝓝 θ₀) := by
    have h := (tendsto_const_nhds (x := θ₀)).add (hcent.mul hinv_sqrt)
    simpa using h
  refine hprod.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hδ
  have hN_pos : (0 : ℝ) < (localSampleSize α β θ₀ δ : ℝ) := Nat.cast_pos.mpr hδ
  have hθ_pos : 0 < θ₀ * (1 - θ₀) := mul_pos hθ₀.1 (by linarith [hθ₀.2])
  have hsqrt_mul : √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)) =
      √(localSampleSize α β θ₀ δ : ℝ) * √(θ₀ * (1 - θ₀)) := by
    rw [mul_assoc, Real.sqrt_mul hN_pos.le]
  rw [hsqrt_mul]
  have hsqrtN_ne : √(localSampleSize α β θ₀ δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsqrtθ_ne : √(θ₀ * (1 - θ₀)) ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
  field_simp [hN_pos.ne', hsqrtN_ne, hsqrtθ_ne]
  rw [Real.sq_sqrt hN_pos.le]
  ring

/-- Divergence $\lim_{\delta \to 0^+} (N^*_\delta - k^*_\delta) = +\infty$ of the complementary
count margin when $\theta_0 \in (0, 1)$, $\alpha, \beta \in (0, 1)$, and $\alpha + \beta \ne 1$. -/
theorem tendsto_localSampleSize_sub_localCriticalValue_atTop {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦ localSampleSize α β θ₀ δ - localCriticalValue α β θ₀ δ)
      (𝓝[>] 0) atTop := by
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  have hratio := tendsto_localCriticalValue_div_localSampleSize hθ₀ hα hβ hsum
  have hmid_lt : θ₀ < (1 + θ₀) / 2 := by linarith [hθ₀.2]
  have hc_pos : 0 < 1 - (1 + θ₀) / 2 := by linarith [hθ₀.2]
  rw [tendsto_atTop]
  intro m
  have hev_ratio : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (localCriticalValue α β θ₀ δ : ℝ) / (localSampleSize α β θ₀ δ : ℝ) < (1 + θ₀) / 2 :=
    hratio.eventually (gt_mem_nhds hmid_lt)
  have hbound_N : ∃ M : ℕ, (m : ℝ) / (1 - (1 + θ₀) / 2) ≤ (M : ℝ) := exists_nat_ge _
  rcases hbound_N with ⟨M, hM⟩
  filter_upwards [hev_ratio, hN.eventually (eventually_ge_atTop (max M 1))] with δ hδ_rat hδ_N
  have hN1 : 1 ≤ localSampleSize α β θ₀ δ := le_trans (le_max_right M 1) hδ_N
  have hNM : (M : ℝ) ≤ (localSampleSize α β θ₀ δ : ℝ) := by
    exact_mod_cast le_trans (le_max_left M 1) hδ_N
  have hN_pos : (0 : ℝ) < (localSampleSize α β θ₀ δ : ℝ) := Nat.cast_pos.mpr hN1
  have hk_lt : (localCriticalValue α β θ₀ δ : ℝ) <
      ((1 + θ₀) / 2) * (localSampleSize α β θ₀ δ : ℝ) :=
    (div_lt_iff₀ hN_pos).mp hδ_rat
  have hm_le : (m : ℝ) ≤ (localSampleSize α β θ₀ δ : ℝ) - (localCriticalValue α β θ₀ δ : ℝ) := by
    have h1 : (m : ℝ) ≤ (M : ℝ) * (1 - (1 + θ₀) / 2) := (div_le_iff₀ hc_pos).mp hM
    have h2 : (1 - (1 + θ₀) / 2) * (M : ℝ) ≤
        (1 - (1 + θ₀) / 2) * (localSampleSize α β θ₀ δ : ℝ) :=
      mul_le_mul_of_nonneg_left hNM hc_pos.le
    linarith
  have hk_le_N : localCriticalValue α β θ₀ δ ≤ localSampleSize α β θ₀ δ := by
    have : (localCriticalValue α β θ₀ δ : ℝ) ≤ (localSampleSize α β θ₀ δ : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast this
  have hcast : ((localSampleSize α β θ₀ δ - localCriticalValue α β θ₀ δ : ℕ) : ℝ) =
      (localSampleSize α β θ₀ δ : ℝ) - (localCriticalValue α β θ₀ δ : ℝ) :=
    Nat.cast_sub hk_le_N
  rw [← hcast] at hm_le
  exact_mod_cast hm_le

/-- Eventual interior bounds $2 \le k^*_\delta$ and $k^*_\delta + 2 \le N^*_\delta$ as
$\delta \to 0^+$ when $\theta_0, \alpha, \beta \in (0, 1)$ satisfy $\alpha + \beta \ne 1$. -/
theorem eventually_localCriticalValue_bounds {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      2 ≤ localCriticalValue α β θ₀ δ ∧
        localCriticalValue α β θ₀ δ + 2 ≤ localSampleSize α β θ₀ δ := by
  filter_upwards [(tendsto_localCriticalValue_atTop hθ₀ hα hβ hsum).eventually
      (eventually_ge_atTop 2),
    (tendsto_localSampleSize_sub_localCriticalValue_atTop hθ₀ hα hβ hsum).eventually
      (eventually_ge_atTop 2)] with δ hk hsub
  omega

/-! ### 3. Uniform Binomial Berry–Esseen Bound, Limiting Power, and Incomplete-Beta Shifts -/

/-- Quantitative uniform Berry–Esseen bound on the canonical Bernoulli product space: for every
$\theta \in (0, 1)$, $n \ge 1$, and threshold $y \in \mathbb{R}$,
$|P_\theta(S_n \le y) - \Phi((y - n\theta) / \sqrt{n\theta(1 - \theta)})| \le
27 / (\sqrt{\theta(1 - \theta)}^3 \sqrt{n})$. -/
theorem abs_measureReal_partialSum_le_sub_stdNormalCdf_le {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    |(bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℝ) ≤ y} -
        stdNormalCdf ((y - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ)))| ≤
      27 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) := by
  let P : Measure (ℕ → ℕ) := bernoulliSeqMeasure θ
  let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (obs j ω : ℝ)
  have hind : iIndepFun X P :=
    (iIndepFun_obs θ).comp (fun _ ↦ Nat.cast) (fun _ ↦ measurable_from_top)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    (identDistrib_obs θ j 0).comp measurable_from_top
  have hlaw0 : HasLaw (X 0) Ber((1 : ℝ), 0, clampUnitInterval θ) P := hasLaw_real_obs θ 0
  have hmean0 : P[X 0] = θ := by
    rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw0,
      coe_clampUnitInterval_of_mem_Ioo hθ]
  have hvar0 : Var[X 0; P] = θ * (1 - θ) := by
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hlaw0,
      coe_clampUnitInterval_of_mem_Ioo hθ]
  have hθ_var_pos : 0 < θ * (1 - θ) := mul_pos hθ.1 (by linarith [hθ.2])
  have hvar0_pos : 0 < Var[X 0; P] := hvar0.symm ▸ hθ_var_pos
  have hae01 : ∀ᵐ ω ∂P, X 0 ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_obs_le_one θ 0] with ω hω
    dsimp [X]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hω⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P := by
    refine Integrable.of_mem_Icc 0 1
      (((continuous_abs.pow 3).measurable.comp
        (measurable_from_top.comp (measurable_obs 0)))).aemeasurable ?_
    filter_upwards [hae01] with ω hω
    refine ⟨pow_nonneg (abs_nonneg _) 3, ?_⟩
    rw [abs_of_nonneg hω.1]
    exact pow_le_one₀ hω.1 hω.2
  have hcube_le_one : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P ≤ 1 := by
    rw [hmean0]
    have hae_le : ∀ᵐ ω ∂P, |X 0 ω - θ| ^ 3 ≤ (1 : ℝ) := by
      filter_upwards [hae01] with ω hω
      have habs : |X 0 ω - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hω.1, hθ.2], by linarith [hω.2, hθ.1]⟩
      exact pow_le_one₀ (abs_nonneg _) habs
    calc ∫ ω, |X 0 ω - θ| ^ 3 ∂P
        ≤ ∫ _ : ℕ → ℕ, (1 : ℝ) ∂P := by
          refine integral_mono_ae ?_ (integrable_const 1) hae_le
          refine Integrable.of_mem_Icc 0 1
            (((continuous_abs.pow 3).measurable.comp
              ((measurable_from_top.comp (measurable_obs 0)).sub_const θ))).aemeasurable ?_
          filter_upwards [hae_le] with ω hω
          exact ⟨pow_nonneg (abs_nonneg _) 3, hω⟩
      _ = 1 := by simp [P]
  have hbe := ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
    hind hident hint3 hvar0_pos hn
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hp0 : 0 ≤ P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} := measureReal_nonneg
    have hp1 : P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} ≤ 1 := measureReal_le_one
    have hc0 : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
    have hc1 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let x₀ : ℝ := (y - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))
  have hpt : |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x₀} - cdf (gaussianReal 0 1) x₀| ≤
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
    le_trans (le_csSup hbdd ⟨x₀, rfl⟩) hbe
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsig_eq : √Var[X 0; P] * √(n : ℝ) = √((n : ℝ) * θ * (1 - θ)) := by
    rw [hvar0, mul_comm, ← Real.sqrt_mul hn_pos.le, mul_assoc]
  have hsig_pos : 0 < √((n : ℝ) * θ * (1 - θ)) :=
    Real.sqrt_pos.mpr (by nlinarith [hn_pos, hθ_var_pos])
  have hset_eq : {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x₀} =
      {ω | (partialSum n ω : ℝ) ≤ y} := by
    ext ω
    simp only [Set.mem_ofPred, hsig_eq, hmean0, x₀]
    have hsum_eq : ∑ j ∈ Finset.range n, (X j ω - θ) = (partialSum n ω : ℝ) - (n : ℝ) * θ := by
      simp [X, obs_apply, partialSum_def, Finset.sum_sub_distrib]
    rw [hsum_eq, inv_mul_eq_div, div_le_div_iff_of_pos_right hsig_pos, sub_le_sub_iff_right]
  rw [hset_eq, ← stdNormalCdf_def x₀] at hpt
  refine hpt.trans ?_
  rw [hvar0]
  have hden_pos : 0 < (√(θ * (1 - θ))) ^ 3 * √(n : ℝ) :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr hθ_var_pos) 3) (Real.sqrt_pos.mpr hn_pos)
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

private lemma abs_fixedSamplePower_sub_one_sub_stdNormalCdf_le {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    |fixedSamplePower N k θ -
        (1 - stdNormalCdf (((k : ℝ) - (N : ℝ) * θ) / √((N : ℝ) * θ * (1 - θ))))| ≤
      27 / ((√(θ * (1 - θ))) ^ 3 * √(N : ℝ)) := by
  have hpow : fixedSamplePower N k θ =
      1 - (bernoulliSeqMeasure θ).real {ω | (partialSum N ω : ℝ) ≤ (k : ℝ)} := by
    have h1 := actualTypeIIError_eq_measureReal_le N k θ
    rw [actualTypeIIError_def] at h1
    have hset : {ω | partialSum N ω ≤ k} = {ω | (partialSum N ω : ℝ) ≤ (k : ℝ)} := by
      ext ω; simp
    rw [hset] at h1
    linarith
  have hsub : fixedSamplePower N k θ -
      (1 - stdNormalCdf (((k : ℝ) - (N : ℝ) * θ) / √((N : ℝ) * θ * (1 - θ)))) =
      -( (bernoulliSeqMeasure θ).real {ω | (partialSum N ω : ℝ) ≤ (k : ℝ)} -
          stdNormalCdf (((k : ℝ) - (N : ℝ) * θ) / √((N : ℝ) * θ * (1 - θ))) ) := by
    rw [hpow]; ring
  rw [hsub, abs_neg]
  exact abs_measureReal_partialSum_le_sub_stdNormalCdf_le hθ hN (k : ℝ)

private lemma tendsto_fixedSamplePower_of_tendsto_threshold {ι : Type*} {l : Filter ι}
    {N k : ι → ℕ} {θ L : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hN : Tendsto N l atTop)
    (hΦ : Tendsto (fun i ↦ 1 - stdNormalCdf
      (((k i : ℝ) - (N i : ℝ) * θ) / √((N i : ℝ) * θ * (1 - θ)))) l (𝓝 L)) :
    Tendsto (fun i ↦ fixedSamplePower (N i) (k i) θ) l (𝓝 L) := by
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hrate : Tendsto (fun i ↦ 27 / ((√(θ * (1 - θ))) ^ 3 * √(N i : ℝ))) l (𝓝 0) := by
    have hθ_pos : 0 < (√(θ * (1 - θ))) ^ 3 :=
      pow_pos (Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2]))) 3
    have hden : Tendsto (fun i ↦ (√(θ * (1 - θ))) ^ 3 * √(N i : ℝ)) l atTop :=
      (Real.tendsto_sqrt_atTop.comp hN_real).const_mul_atTop hθ_pos
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul 27
  have hdiff : Tendsto (fun i ↦ fixedSamplePower (N i) (k i) θ -
      (1 - stdNormalCdf (((k i : ℝ) - (N i : ℝ) * θ) / √((N i : ℝ) * θ * (1 - θ)))))
      l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrate
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with i hi
    rw [Real.norm_eq_abs]
    exact abs_fixedSamplePower_sub_one_sub_stdNormalCdf_le hθ hi (k i)
  have hfin := hdiff.add hΦ
  rw [zero_add] at hfin
  exact hfin.congr fun i ↦ sub_add_cancel _ _

/-- Under the null interior $\theta \in (0, \theta_0)$, the fixed-sample power of the local
design $(N^*_\delta, k^*_\delta)$ converges to $0$ as $\delta \to 0^+$. -/
theorem tendsto_fixedSamplePower_local_of_lt {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ0 : 0 < θ) (hθlt : θ < θ₀) :
    Tendsto (fun δ ↦
      fixedSamplePower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 0) := by
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, lt_trans hθlt hθ₀.2⟩
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  refine tendsto_fixedSamplePower_of_tendsto_threshold hθ hN ?_
  have hcent := tendsto_centered_localCriticalValue hθ₀ hα hβ hsum
  let r : ℝ := √(θ₀ * (1 - θ₀)) / √(θ * (1 - θ))
  let c : ℝ := (θ₀ - θ) / √(θ * (1 - θ))
  have hc_pos : 0 < c :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2])))
  have hsqrtN : Tendsto (fun δ ↦ √(localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hB_atTop : Tendsto (fun δ ↦
      (((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ₀) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀))) * r +
          √(localSampleSize α β θ₀ δ : ℝ) * c) (𝓝[>] 0) atTop :=
    (hcent.mul_const r).add_atTop (hsqrtN.atTop_mul_const hc_pos)
  have hB_eq : Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ * (1 - θ))) (𝓝[>] 0) atTop := by
    refine hB_atTop.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hδ
    have hN_pos : (0 : ℝ) < (localSampleSize α β θ₀ δ : ℝ) := Nat.cast_pos.mpr hδ
    have hsqrt0 : √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)) =
        √(localSampleSize α β θ₀ δ : ℝ) * √(θ₀ * (1 - θ₀)) := by
      rw [mul_assoc, Real.sqrt_mul hN_pos.le]
    have hsqrt1 : √((localSampleSize α β θ₀ δ : ℝ) * θ * (1 - θ)) =
        √(localSampleSize α β θ₀ δ : ℝ) * √(θ * (1 - θ)) := by
      rw [mul_assoc, Real.sqrt_mul hN_pos.le]
    have hsN_ne : √(localSampleSize α β θ₀ δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hs0_ne : √(θ₀ * (1 - θ₀)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hθ₀.1 (by linarith [hθ₀.2]))).ne'
    have hs1_ne : √(θ * (1 - θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2]))).ne'
    dsimp [r, c]
    rw [hsqrt0, hsqrt1]
    field_simp [hsN_ne, hs0_ne, hs1_ne]
    rw [Real.sq_sqrt hN_pos.le]
    ring
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_stdNormalCdf_atTop.comp hB_eq)
  rwa [sub_self] at hfin

/-- At the boundary null parameter $\theta = \theta_0$, the fixed-sample power of the local
design $(N^*_\delta, k^*_\delta)$ converges to the nominal Type-I level $\alpha$ as
$\delta \to 0^+$. -/
theorem tendsto_fixedSamplePower_local_eq {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) :
    Tendsto (fun δ ↦
      fixedSamplePower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ₀)
      (𝓝[>] 0) (𝓝 α) := by
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  refine tendsto_fixedSamplePower_of_tendsto_threshold hθ₀ hN ?_
  have hcent := tendsto_centered_localCriticalValue hθ₀ hα hβ hsum
  have hcdf := (continuous_stdNormalCdf.tendsto (normalCriticalValue α)).comp hcent
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
  rwa [one_sub_stdNormalCdf_normalCriticalValue hα] at hfin

/-- Under the alternative $\theta \in (\theta_0, 1)$, the fixed-sample power of the local
design $(N^*_\delta, k^*_\delta)$ converges to $1$ as $\delta \to 0^+$. -/
theorem tendsto_fixedSamplePower_local_of_gt {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθgt : θ₀ < θ) (hθ1 : θ < 1) :
    Tendsto (fun δ ↦
      fixedSamplePower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 1) := by
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hθ₀.1 hθgt, hθ1⟩
  have hN := tendsto_localSampleSize_atTop hθ₀ hα hβ hsum
  refine tendsto_fixedSamplePower_of_tendsto_threshold hθ hN ?_
  have hcent := tendsto_centered_localCriticalValue hθ₀ hα hβ hsum
  let r : ℝ := √(θ₀ * (1 - θ₀)) / √(θ * (1 - θ))
  let c : ℝ := (θ - θ₀) / √(θ * (1 - θ))
  have hc_pos : 0 < c :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2])))
  have hsqrtN : Tendsto (fun δ ↦ √(localSampleSize α β θ₀ δ : ℝ)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hnegB_atTop : Tendsto (fun δ ↦
      √(localSampleSize α β θ₀ δ : ℝ) * c -
        (((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ₀) /
          √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀))) * r) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      (hsqrtN.atTop_mul_const hc_pos).atTop_add (hcent.mul_const r).neg
  have hB_atBot : Tendsto (fun δ ↦
      ((localCriticalValue α β θ₀ δ : ℝ) - (localSampleSize α β θ₀ δ : ℝ) * θ) /
        √((localSampleSize α β θ₀ δ : ℝ) * θ * (1 - θ))) (𝓝[>] 0) atBot := by
    refine (tendsto_neg_atTop_atBot.comp hnegB_atTop).congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with δ hδ
    have hN_pos : (0 : ℝ) < (localSampleSize α β θ₀ δ : ℝ) := Nat.cast_pos.mpr hδ
    have hsqrt0 : √((localSampleSize α β θ₀ δ : ℝ) * θ₀ * (1 - θ₀)) =
        √(localSampleSize α β θ₀ δ : ℝ) * √(θ₀ * (1 - θ₀)) := by
      rw [mul_assoc, Real.sqrt_mul hN_pos.le]
    have hsqrt1 : √((localSampleSize α β θ₀ δ : ℝ) * θ * (1 - θ)) =
        √(localSampleSize α β θ₀ δ : ℝ) * √(θ * (1 - θ)) := by
      rw [mul_assoc, Real.sqrt_mul hN_pos.le]
    have hsN_ne : √(localSampleSize α β θ₀ δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hs0_ne : √(θ₀ * (1 - θ₀)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hθ₀.1 (by linarith [hθ₀.2]))).ne'
    have hs1_ne : √(θ * (1 - θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hθ.1 (by linarith [hθ.2]))).ne'
    dsimp [r, c]
    rw [hsqrt0, hsqrt1]
    field_simp [hsN_ne, hs0_ne, hs1_ne]
    rw [Real.sq_sqrt hN_pos.le]
    ring
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_stdNormalCdf_atBot.comp hB_atBot)
  rwa [sub_zero] at hfin

/-- Combined three-regime limiting fixed-sample power of the local design $(N^*_\delta, k^*_\delta)$
for every $\theta \in (0, 1)$ as $\delta \to 0^+$. -/
theorem tendsto_fixedSamplePower_local {α β θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β ≠ 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun δ ↦
      fixedSamplePower (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ)
      (𝓝[>] 0) (𝓝 (if θ < θ₀ then 0 else if θ = θ₀ then α else 1)) := by
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact tendsto_fixedSamplePower_local_of_lt hθ₀ hα hβ hsum hθ.1 hlt
  · simp [tendsto_fixedSamplePower_local_eq hθ₀ hα hβ hsum]
  · have hnotlt : ¬ θ < θ₀ := not_lt.mpr hgt.le
    have hne : θ ≠ θ₀ := hgt.ne'
    simp [hnotlt, hne, tendsto_fixedSamplePower_local_of_gt hθ₀ hα hβ hsum hgt hθ.2]

private lemma stdNormalCdf_sub_le {a b : ℝ} (hab : a ≤ b) :
    stdNormalCdf b - stdNormalCdf a ≤ b - a := by
  rw [stdNormalCdf_def, stdNormalCdf_def,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hint_eq := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) a b
  simp only [NNReal.coe_one, mul_one, sub_zero] at hint_eq
  have hsub_erf : (1 + TauCeti.Real.erf (b / √2)) / 2 - (1 + TauCeti.Real.erf (a / √2)) / 2 =
      ∫ t in a..b, gaussianPDFReal 0 1 t := by
    linarith
  rw [hsub_erf]
  have hpdf_le_one : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ 1 := fun t ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi) := by
      simpa using Real.sqrt_le_sqrt hpi
    have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg t) zero_le_two))
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))
        ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  calc (∫ t in a..b, gaussianPDFReal 0 1 t)
      ≤ ∫ _ in a..b, (1 : ℝ) := intervalIntegral.integral_mono hab
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
          intervalIntegrable_const hpdf_le_one
    _ = b - a := by simp

private lemma measureReal_partialSum_Ioc_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (bernoulliSeqMeasure θ).real {ω | a < (partialSum n ω : ℝ) ∧ (partialSum n ω : ℝ) ≤ b} ≤
      (b - a) / √((n : ℝ) * θ * (1 - θ)) +
        54 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) := by
  have hsub_set : {ω | (partialSum n ω : ℝ) ≤ a} ⊆ {ω | (partialSum n ω : ℝ) ≤ b} :=
    fun _ hω ↦ le_trans hω hab
  have hmeas_a : MeasurableSet {ω : ℕ → ℕ | (partialSum n ω : ℝ) ≤ a} :=
    measurableSet_le (measurable_from_top.comp (measurable_partialSum n)) measurable_const
  have hdiff_eq : {ω | a < (partialSum n ω : ℝ) ∧ (partialSum n ω : ℝ) ≤ b} =
      {ω | (partialSum n ω : ℝ) ≤ b} \ {ω | (partialSum n ω : ℝ) ≤ a} := by
    ext ω; simp [and_comm]
  rw [hdiff_eq, measureReal_sdiff hsub_set hmeas_a]
  have hbe_b := abs_measureReal_partialSum_le_sub_stdNormalCdf_le hθ hn b
  have hbe_a := abs_measureReal_partialSum_le_sub_stdNormalCdf_le hθ hn a
  have hs_pos : 0 < √((n : ℝ) * θ * (1 - θ)) := Real.sqrt_pos.mpr
    (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hθ.1) (by linarith [hθ.2]))
  have hxa_le_xb : (a - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ)) ≤
      (b - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ)) :=
    div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hcdf_diff : stdNormalCdf ((b - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) -
      stdNormalCdf ((a - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) ≤
        (b - a) / √((n : ℝ) * θ * (1 - θ)) := by
    refine (stdNormalCdf_sub_le hxa_le_xb).trans_eq ?_
    ring
  have hb_upper : (bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℝ) ≤ b} ≤
      stdNormalCdf ((b - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) +
        27 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) := by
    linarith [(abs_le.mp hbe_b).2]
  have ha_lower : stdNormalCdf ((a - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) -
      27 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) ≤
        (bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℝ) ≤ a} := by
    linarith [(abs_le.mp hbe_a).1]
  calc (bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℝ) ≤ b} -
          (bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℝ) ≤ a}
      ≤ (stdNormalCdf ((b - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) +
            27 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ))) -
          (stdNormalCdf ((a - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) -
            27 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ))) := sub_le_sub hb_upper ha_lower
    _ = (stdNormalCdf ((b - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ))) -
            stdNormalCdf ((a - (n : ℝ) * θ) / √((n : ℝ) * θ * (1 - θ)))) +
          54 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) := by ring
    _ ≤ (b - a) / √((n : ℝ) * θ * (1 - θ)) +
          54 / ((√(θ * (1 - θ))) ^ 3 * √(n : ℝ)) := add_le_add hcdf_diff le_rfl

private lemma ae_partialSum_add_le (θ : ℝ) (n d : ℕ) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, partialSum (n + d) ω ≤ partialSum n ω + d := by
  induction d with
  | zero => simp
  | succ d ih =>
      filter_upwards [ih, ae_partialSum_succ_le θ (n + d)] with ω h1 h2
      rw [← Nat.add_assoc]
      omega

/-- Integer-shift asymptotic equivalence for the regularized incomplete beta function: for any
$\theta \in (0, 1)$, fixed integer shifts $a, b \in \mathbb{Z}$, and index sequences
$k_i, N_i \in \mathbb{N}$ with $k_i \to \infty$ and $N_i - k_i \to \infty$,
$\mathcal{I}_\theta(k_i + a, N_i - k_i + b) - \mathcal{I}_\theta(k_i + 1, N_i - k_i) \to 0$. -/
theorem tendsto_regularizedIncompleteBeta_shift_sub_zero {ι : Type*} {l : Filter ι}
    {k N : ι → ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (a b : ℤ)
    (hk : Tendsto k l atTop) (hNk : Tendsto (fun i ↦ N i - k i) l atTop) :
    Tendsto (fun i ↦
      TauCeti.regularizedIncompleteBeta ((k i : ℝ) + (a : ℝ))
        ((N i : ℝ) - (k i : ℝ) + (b : ℝ)) θ -
          TauCeti.regularizedIncompleteBeta ((k i : ℝ) + 1) ((N i : ℝ) - (k i : ℝ)) θ)
      l (𝓝 0) := by
  let B : ℕ := a.natAbs + b.natAbs + 2
  have hN_atTop' : Tendsto N l atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [hk.eventually (eventually_ge_atTop M),
      hNk.eventually (eventually_ge_atTop 1)] with i hki hNki
    omega
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN_atTop'
  have hθ_pos : 0 < θ * (1 - θ) := mul_pos hθ.1 (by linarith [hθ.2])
  have hrate1 : Tendsto (fun i ↦ ((4 * (B : ℝ) + 2) / √(θ * (1 - θ))) * (√(N i : ℝ))⁻¹)
      l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_real)).const_mul
      ((4 * (B : ℝ) + 2) / √(θ * (1 - θ)))
  have hrate2 : Tendsto (fun i ↦ (54 / (√(θ * (1 - θ))) ^ 3) * (√(N i : ℝ))⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_real)).const_mul
      (54 / (√(θ * (1 - θ))) ^ 3)
  refine squeeze_zero_norm' ?_ (by simpa using hrate1.add hrate2)
  filter_upwards [hk.eventually (eventually_ge_atTop B),
    hNk.eventually (eventually_ge_atTop B)] with i hki hNki
  have hNi1 : 1 ≤ N i := by omega
  let m_i : ℕ := ((k i : ℤ) + a).toNat
  let n_i : ℕ := ((N i : ℤ) + a + b - 1).toNat
  have hmi_int : (m_i : ℤ) = (k i : ℤ) + a := by
    dsimp [m_i, B] at hki ⊢
    omega
  have hni_int : (n_i : ℤ) = (N i : ℤ) + a + b - 1 := by
    dsimp [n_i, B] at hki hNki ⊢
    omega
  have hmi_real : (m_i : ℝ) = (k i : ℝ) + (a : ℝ) := by exact_mod_cast hmi_int
  have hni_sub_real : (n_i : ℝ) - (m_i : ℝ) + 1 = (N i : ℝ) - (k i : ℝ) + (b : ℝ) := by
    have hint : (n_i : ℤ) - (m_i : ℤ) + 1 = (N i : ℤ) - (k i : ℤ) + b := by omega
    exact_mod_cast hint
  let P := bernoulliSeqMeasure θ
  have hbeta1 : TauCeti.regularizedIncompleteBeta ((k i : ℝ) + (a : ℝ))
      ((N i : ℝ) - (k i : ℝ) + (b : ℝ)) θ = P.real {ω | m_i ≤ partialSum n_i ω} := by
    rw [← hmi_real, ← hni_sub_real, ← coe_clampUnitInterval_of_mem_Ioo hθ,
      ← TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
    exact ((hasLaw_partialSum θ n_i).measureReal_eq (p := fun j : ℕ ↦ m_i ≤ j) .of_discrete).symm
  have hbeta0 : TauCeti.regularizedIncompleteBeta ((k i : ℝ) + 1) ((N i : ℝ) - (k i : ℝ)) θ =
      P.real {ω | k i + 1 ≤ partialSum (N i) ω} := by
    rw [← fixedSamplePower_eq_regularizedIncompleteBeta (N i) (k i) ⟨hθ.1.le, hθ.2.le⟩,
      fixedSamplePower_def]
    rfl
  rw [hbeta1, hbeta0, Real.norm_eq_abs]
  let n_min : ℕ := min n_i (N i)
  let n_max : ℕ := max n_i (N i)
  have hdiff_n : n_max - n_min ≤ B := by
    dsimp [n_max, n_min, B]
    omega
  have hae_step : ∀ᵐ ω ∂P, partialSum n_max ω ≤ partialSum n_min ω + B := by
    have hrew : n_max = n_min + (n_max - n_min) := (Nat.add_sub_of_le (min_le_max)).symm
    filter_upwards [ae_partialSum_add_le θ n_min (n_max - n_min)] with ω hω
    rw [hrew]
    omega
  let E₁ : Set (ℕ → ℕ) := {ω | m_i ≤ partialSum n_i ω}
  let E₀ : Set (ℕ → ℕ) := {ω | k i + 1 ≤ partialSum (N i) ω}
  let J : Set (ℕ → ℕ) := {ω |
    ((k i : ℝ) - 2 * (B : ℝ) - 1) < (partialSum (N i) ω : ℝ) ∧
      (partialSum (N i) ω : ℝ) ≤ ((k i : ℝ) + 1 + 2 * (B : ℝ))}
  have hae_sub1 : E₁ \ E₀ ≤ᵐ[P] J := by
    filter_upwards [hae_step] with ω hω
    intro hmem
    simp only [E₁, E₀, J, Set.mem_sdiff, Set.mem_ofPred, not_le] at hmem ⊢
    have hlow_ni : partialSum n_min ω ≤ partialSum n_i ω :=
      monotone_partialSum ω (min_le_left _ _)
    have hhigh_ni : partialSum n_i ω ≤ partialSum n_max ω :=
      monotone_partialSum ω (le_max_left _ _)
    have hlow_Ni : partialSum n_min ω ≤ partialSum (N i) ω :=
      monotone_partialSum ω (min_le_right _ _)
    have hhigh_Ni : partialSum (N i) ω ≤ partialSum n_max ω :=
      monotone_partialSum ω (le_max_right _ _)
    have hint_lo : (k i : ℤ) - 2 * (B : ℤ) ≤ (partialSum (N i) ω : ℤ) := by
      dsimp [B] at hmi_int hω ⊢
      omega
    have hint_hi : (partialSum (N i) ω : ℤ) ≤ (k i : ℤ) + 1 + 2 * (B : ℤ) := by omega
    have hr_lo : (k i : ℝ) - 2 * (B : ℝ) ≤ (partialSum (N i) ω : ℝ) := by exact_mod_cast hint_lo
    have hr_hi : (partialSum (N i) ω : ℝ) ≤ (k i : ℝ) + 1 + 2 * (B : ℝ) := by
      exact_mod_cast hint_hi
    exact ⟨by linarith, hr_hi⟩
  have hae_sub0 : E₀ \ E₁ ≤ᵐ[P] J := by
    filter_upwards [hae_step] with ω hω
    intro hmem
    simp only [E₁, E₀, J, Set.mem_sdiff, Set.mem_ofPred, not_le] at hmem ⊢
    have hlow_ni : partialSum n_min ω ≤ partialSum n_i ω :=
      monotone_partialSum ω (min_le_left _ _)
    have hhigh_ni : partialSum n_i ω ≤ partialSum n_max ω :=
      monotone_partialSum ω (le_max_left _ _)
    have hlow_Ni : partialSum n_min ω ≤ partialSum (N i) ω :=
      monotone_partialSum ω (min_le_right _ _)
    have hhigh_Ni : partialSum (N i) ω ≤ partialSum n_max ω :=
      monotone_partialSum ω (le_max_right _ _)
    have hint_lo : (k i : ℤ) - 2 * (B : ℤ) ≤ (partialSum (N i) ω : ℤ) := by omega
    have hint_hi : (partialSum (N i) ω : ℤ) ≤ (k i : ℤ) + 1 + 2 * (B : ℤ) := by
      dsimp [B] at hmi_int hω ⊢
      omega
    have hr_lo : (k i : ℝ) - 2 * (B : ℝ) ≤ (partialSum (N i) ω : ℝ) := by exact_mod_cast hint_lo
    have hr_hi : (partialSum (N i) ω : ℝ) ≤ (k i : ℝ) + 1 + 2 * (B : ℝ) := by
      exact_mod_cast hint_hi
    exact ⟨by linarith, hr_hi⟩
  have hdiff_le_J : |P.real E₁ - P.real E₀| ≤ P.real J := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : P.real E₁ ≤ P.real (E₀ ∪ (E₁ \ E₀)) :=
        measureReal_mono (fun ω hω ↦ by by_cases h0 : ω ∈ E₀ <;> simp [hω, h0])
      have h2 : P.real (E₀ ∪ (E₁ \ E₀)) ≤ P.real E₀ + P.real (E₁ \ E₀) :=
        measureReal_union_le E₀ (E₁ \ E₀)
      have h3 : P.real (E₁ \ E₀) ≤ P.real J := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top P J) (measure_mono_ae hae_sub1)
      linarith
    · have h1 : P.real E₀ ≤ P.real (E₁ ∪ (E₀ \ E₁)) :=
        measureReal_mono (fun ω hω ↦ by by_cases h1 : ω ∈ E₁ <;> simp [hω, h1])
      have h2 : P.real (E₁ ∪ (E₀ \ E₁)) ≤ P.real E₁ + P.real (E₀ \ E₁) :=
        measureReal_union_le E₁ (E₀ \ E₁)
      have h3 : P.real (E₀ \ E₁) ≤ P.real J := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top P J) (measure_mono_ae hae_sub0)
      linarith
  have hJ_bound := measureReal_partialSum_Ioc_le hθ hNi1
    (a := (k i : ℝ) - 2 * (B : ℝ) - 1) (b := (k i : ℝ) + 1 + 2 * (B : ℝ))
    (by have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B; linarith)
  have hNi_pos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr hNi1
  have hrew_bound : (((k i : ℝ) + 1 + 2 * (B : ℝ)) - ((k i : ℝ) - 2 * (B : ℝ) - 1)) /
        √((N i : ℝ) * θ * (1 - θ)) + 54 / ((√(θ * (1 - θ))) ^ 3 * √(N i : ℝ)) =
      ((4 * (B : ℝ) + 2) / √(θ * (1 - θ))) * (√(N i : ℝ))⁻¹ +
        (54 / (√(θ * (1 - θ))) ^ 3) * (√(N i : ℝ))⁻¹ := by
    have hsqrt_split : √((N i : ℝ) * θ * (1 - θ)) = √(N i : ℝ) * √(θ * (1 - θ)) := by
      rw [mul_assoc, Real.sqrt_mul hNi_pos.le]
    rw [hsqrt_split]
    have hsN_ne : √(N i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNi_pos).ne'
    have hsθ_ne : √(θ * (1 - θ)) ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
    field_simp [hsN_ne, hsθ_ne]
    ring
  exact hdiff_le_J.trans (hJ_bound.trans_eq hrew_bound)

/-! ### 4. Genuine-Carrier Counterexamples for Boundary $\alpha + \beta = 1$ and Lower Quantiles -/

/-- At $\alpha = \beta = 1 / 2$ (where $\alpha, \beta \in (0, 1)$ with $\alpha + \beta = 1$), both
`literalLocalSampleSize` and `localSampleSize` vanish identically for every $\theta_0$ and
$\delta$. -/
theorem errata_literalLocalSampleSize_half_eq_zero (θ₀ δ : ℝ) :
    literalLocalSampleSize (1 / 2) (1 / 2) θ₀ δ = 0 ∧
      localSampleSize (1 / 2) (1 / 2) θ₀ δ = 0 := by
  rw [literalLocalSampleSize_def, localSampleSize_def, localSampleSizeReal_def,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, normalQuantile_half]
  simp [nearestNat_zero]

/-- Whenever $\alpha, \beta \in (0, 1)$ satisfy $\alpha + \beta = 1$ and $\theta_0 \in (0, 1)$,
neither `localSampleSize α β θ₀` nor `literalLocalSampleSize α β θ₀` diverges to $+\infty$ as
$\delta \to 0^+$: the $O(1 / \delta)$ singular terms cancel because $z_\beta = -z_\alpha$, leaving
a bounded limit. -/
theorem errata_not_tendsto_localSampleSize_of_add_eq_one {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (_hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsum : α + β = 1) :
    ¬ Tendsto (localSampleSize α β θ₀) (𝓝[>] 0) atTop ∧
      ¬ Tendsto (literalLocalSampleSize α β θ₀) (𝓝[>] 0) atTop := by
  have hβ_eq : β = 1 - α := by linarith
  have ha_pos : 0 < (1 - θ₀) / θ₀ := div_pos (by linarith [hθ₀.2]) hθ₀.1
  let a : ℝ := (1 - θ₀) / θ₀
  have ha_alt : 1 / θ₀ - 1 = a := by
    dsimp [a]; have : θ₀ ≠ 0 := hθ₀.1.ne'; field_simp
  let C : ℝ := (|normalCriticalValue α| * (|2 - 1 / θ₀| + 1) / √a) ^ 2
  obtain ⟨M, hM⟩ := exists_nat_ge C
  have hbound_sq : ∀ z : ℝ, |z| = |normalCriticalValue α| →
      ∀ δ ∈ Ioo (0 : ℝ) (min 1 a),
        (z / δ * √((1 - θ₀) / θ₀) +
          (-z) * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ))) ^ 2 ≤ (M : ℝ) := by
    intro z hz δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_left 1 a)
    have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_right 1 a)
    let b_δ : ℝ := (1 + δ) * (1 / θ₀ - 1 - δ)
    have hb_nonneg : 0 ≤ b_δ := by
      dsimp [b_δ]; rw [ha_alt]; exact mul_nonneg (by linarith) (by linarith)
    have hsqrt_b : √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) = √b_δ / δ := by
      have hrew : (1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ) = b_δ / δ ^ 2 := by dsimp [b_δ]; ring
      rw [hrew, Real.sqrt_div hb_nonneg, Real.sqrt_sq hδ_pos.le]
    have hdiff_ab : a - b_δ = δ * (2 - 1 / θ₀ + δ) := by
      dsimp [b_δ]; rw [← ha_alt]; ring
    have hsum_sqrt_pos : 0 < √a + √b_δ :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr ha_pos) (Real.sqrt_nonneg _)
    have hquot_eq : (√a - √b_δ) / δ = (2 - 1 / θ₀ + δ) / (√a + √b_δ) := by
      have hmul_sq : (√a - √b_δ) * (√a + √b_δ) = a - b_δ := by
        have hsa : √a * √a = a := Real.mul_self_sqrt ha_pos.le
        have hsb : √b_δ * √b_δ = b_δ := Real.mul_self_sqrt hb_nonneg
        linear_combination hsa - hsb
      rw [div_eq_div_iff hδ_pos.ne' hsum_sqrt_pos.ne']
      linear_combination hmul_sq + hdiff_ab
    have hexpr : z / δ * √((1 - θ₀) / θ₀) +
        (-z) * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) =
        z * ((2 - 1 / θ₀ + δ) / (√a + √b_δ)) := by
      change z / δ * √a + (-z) * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ)) = _
      rw [hsqrt_b, ← hquot_eq]
      ring
    rw [hexpr]
    have habs_le : |z * ((2 - 1 / θ₀ + δ) / (√a + √b_δ))| ≤
        |normalCriticalValue α| * (|2 - 1 / θ₀| + 1) / √a := by
      rw [abs_mul, hz, abs_div, abs_of_pos hsum_sqrt_pos, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hnum : |2 - 1 / θ₀ + δ| ≤ |2 - 1 / θ₀| + 1 := by
        have h1 := abs_add_le (2 - 1 / θ₀) δ
        rw [abs_of_pos hδ_pos] at h1
        linarith
      have hden : √a ≤ √a + √b_δ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      exact div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr ha_pos) hden
    have hsq_le : (z * ((2 - 1 / θ₀ + δ) / (√a + √b_δ))) ^ 2 ≤ C := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    exact hsq_le.trans hM
  have hev_Ioo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min 1 a) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one ha_pos)
  refine ⟨?_, ?_⟩
  · intro h_atTop
    have hev_ge := h_atTop.eventually (eventually_ge_atTop (M + 1))
    have hz : |normalQuantile α| = |normalCriticalValue α| := by
      rw [normalCriticalValue_eq_neg_normalQuantile hα, abs_neg]
    have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ), localSampleSize α β θ₀ δ ≤ M := by
      filter_upwards [hev_Ioo] with δ hδ
      rw [localSampleSize_def, localSampleSizeReal_def, hβ_eq, ← normalCriticalValue_def α,
        normalCriticalValue_eq_neg_normalQuantile hα]
      exact nearestNat_le_of_le (hbound_sq (normalQuantile α) hz δ hδ)
    rcases (hev_ge.and hev_le).exists with ⟨δ, h1, h2⟩
    omega
  · intro h_atTop
    have hev_ge := h_atTop.eventually (eventually_ge_atTop (M + 1))
    have hz : |normalQuantile α| = |normalCriticalValue α| := by
      rw [normalCriticalValue_eq_neg_normalQuantile hα, abs_neg]
    have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ), literalLocalSampleSize α β θ₀ δ ≤ M := by
      filter_upwards [hev_Ioo] with δ hδ
      rw [literalLocalSampleSize_def, hβ_eq, ← normalCriticalValue_def α,
        normalCriticalValue_eq_neg_normalQuantile hα]
      exact nearestNat_le_of_le (hbound_sq (normalQuantile α) hz δ hδ)
    rcases (hev_ge.and hev_le).exists with ⟨δ, h1, h2⟩
    omega

/-- For $\alpha, \beta \in (0, 1 / 2)$ and $\theta_0 \in (0, 1)$, using the literal lower quantile
$z_\alpha = \Phi^{-1}(\alpha) < 0$ in the critical-value formula makes `literalLocalSampleSize`
diverge to $+\infty$ as $\delta \to 0^+$, while the exact binomial fixed-sample power at
$\theta = \theta_0$ under `literalLocalCriticalValue` converges to $1 - \alpha \ne \alpha$. -/
theorem errata_tendsto_literalLocalCriticalValue_power_eq_one_sub {α β θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (literalLocalSampleSize α β θ₀) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ ↦ fixedSamplePower (literalLocalSampleSize α β θ₀ δ)
        (literalLocalCriticalValue (literalLocalSampleSize α β θ₀ δ) α θ₀) θ₀)
        (𝓝[>] 0) (𝓝 (1 - α)) ∧
      1 - α ≠ α := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hβ01 : β ∈ Ioo (0 : ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
  have hN_atTop : Tendsto (literalLocalSampleSize α β θ₀) (𝓝[>] 0) atTop := by
    have h_symm : literalLocalSampleSize α β θ₀ = localSampleSize α β θ₀ :=
      funext fun δ ↦ (localSampleSize_eq_literalLocalSampleSize α β θ₀ δ).symm
    rw [h_symm]
    exact tendsto_localSampleSize_atTop hθ₀ hα01 hβ01 (by linarith [hα.2, hβ.2])
  refine ⟨hN_atTop, ?_, by linarith [hα.2]⟩
  refine tendsto_fixedSamplePower_of_tendsto_threshold hθ₀ hN_atTop ?_
  have hk_eq : ∀ δ, literalLocalCriticalValue (literalLocalSampleSize α β θ₀ δ) α θ₀ =
      nearestNat ((literalLocalSampleSize α β θ₀ δ : ℝ) *
        (normalQuantile α * √(θ₀ * (1 - θ₀) / (literalLocalSampleSize α β θ₀ δ : ℝ)) + θ₀) -
          1 / 2) := fun δ ↦ literalLocalCriticalValue_def _ _ _
  simp_rw [hk_eq]
  have hcent := tendsto_centered_criticalValue_of_tendsto_atTop hN_atTop (normalQuantile α) hθ₀
  have hcdf := (continuous_stdNormalCdf.tendsto (normalQuantile α)).comp hcent
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
  rwa [stdNormalCdf_normalQuantile hα01] at hfin

private lemma three_mul_sq_normalCriticalValue_gt_half :
    1 / 2 < 3 * (normalCriticalValue (1 / 4)) ^ 2 := by
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_inv_gt : (5 / 12 : ℝ) < normalCriticalValue (1 / 4) := by
    have hcdf_lt : stdNormalCdf (5 / 12 : ℝ) < 3 / 4 := by
      rw [stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
      have herf_lt : TauCeti.Real.erf ((5 / 12 : ℝ) / Real.sqrt 2) < 1 / 2 := by
        have hpos : (0 : ℝ) < (5 / 12 : ℝ) / Real.sqrt 2 := by positivity
        rw [TauCeti.Real.erf_def]
        have hint_le : (∫ t in (0 : ℝ)..(5 / 12 : ℝ) / Real.sqrt 2, Real.exp (-t ^ 2)) ≤
            (5 / 12 : ℝ) / Real.sqrt 2 := by
          have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0
              ((5 / 12 : ℝ) / Real.sqrt 2) :=
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0
              ((5 / 12 : ℝ) / Real.sqrt 2) :=
            continuous_const.intervalIntegrable _ _
          have hmono := intervalIntegral.integral_mono_on hpos.le hint1 hint2 fun t _ ↦
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
          simpa using hmono
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hnum : (2 / Real.sqrt Real.pi) * ((5 / 12 : ℝ) / Real.sqrt 2) < 1 / 2 := by
          have hsq : (2 : ℝ) ≤ Real.sqrt 2 * Real.sqrt Real.pi := by
            rw [← Real.sqrt_mul (by norm_num)]
            calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)
          have hden_pos : 0 < 6 * (Real.sqrt 2 * Real.sqrt Real.pi) := by positivity
          calc (2 / Real.sqrt Real.pi) * ((5 / 12 : ℝ) / Real.sqrt 2)
              = 5 / (6 * (Real.sqrt 2 * Real.sqrt Real.pi)) := by ring
            _ ≤ 5 / (6 * 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            _ < 1 / 2 := by norm_num
        have hbound : (2 / Real.sqrt Real.pi) *
            (∫ t in (0 : ℝ)..(5 / 12 : ℝ) / Real.sqrt 2, Real.exp (-t ^ 2)) ≤
            (2 / Real.sqrt Real.pi) * ((5 / 12 : ℝ) / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
        linarith
      linarith
    have hcdf_eq : stdNormalCdf (normalCriticalValue (1 / 4)) = 3 / 4 := by
      rw [stdNormalCdf_normalCriticalValue h14]; norm_num
    by_contra hnot
    exact absurd (strictMono_stdNormalCdf.monotone (not_lt.mp hnot)) (not_le.mpr (by linarith))
  nlinarith

/-- Counterexample refuting the literal Eq. `(8)` formula `literalSampleSizeApprox`
(`1-d_c.tex:355, 361`): for any symmetric error level $\alpha = \beta \in (0, 1 / 2)$ and
$(\theta_0, \theta_1) = (1 / 4, 3 / 4)$ (with $\alpha, \beta \in (0, 1)$, $\alpha + \beta < 1$,
and $0 < \theta_0 < \theta_1 < 1$), `literalSampleSizeApprox` collapses to `0` because
$z_{1 - \alpha} + z_\alpha = 0$ and $\sqrt{(1/4)(3/4)} = \sqrt{(3/4)(1/4)}$. Moreover, at sample
size $N = 0$ no critical value $k \in \mathbb{N}$ can satisfy `(6)`–`(7)` since
$\Pi_{\mathrm{T}_{\mathrm{fix}}}(1 / 4) + \tilde{\beta}(3 / 4) = 1 > 2\alpha$, whereas the
repaired formula satisfies $0 < \mathrm{optimalSampleSizeApprox}\,\alpha\,\alpha\,(1/4)\,(3/4)$
whenever $\alpha \le 1 / 4$. -/
theorem errata_literalSampleSizeApprox_symmetric_eq_zero {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) :
    literalSampleSizeApprox α α (1 / 4) (3 / 4) = 0 ∧
      (∀ k : ℕ, fixedSamplePower 0 k (1 / 4) + actualTypeIIError 0 k (3 / 4) = 1 ∧
        2 * α < 1) ∧
      (α ≤ 1 / 4 → 0 < optimalSampleSizeApprox α α (1 / 4) (3 / 4)) := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hlit : literalSampleSizeApprox α α (1 / 4) (3 / 4) = 0 := by
    rw [literalSampleSizeApprox_def, ← normalCriticalValue_def α,
      normalCriticalValue_eq_neg_normalQuantile hα01]
    have hrad : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 4 * (1 - 3 / 4) := by norm_num
    rw [hrad]
    have hzero : ((-normalQuantile α * Real.sqrt (3 / 4 * (1 - 3 / 4)) +
        normalQuantile α * Real.sqrt (3 / 4 * (1 - 3 / 4))) / (3 / 4 - 1 / 4)) ^ 2 = 0 := by
      ring
    rw [hzero, nearestNat_zero]
  refine ⟨hlit, fun k ↦ ?_, fun hle ↦ ?_⟩
  · have hp0 : fixedSamplePower 0 k (1 / 4) = 0 := by
      rw [fixedSamplePower_eq_regularizedIncompleteBeta 0 k ⟨by norm_num, by norm_num⟩]
      simp
    have hb0 : actualTypeIIError 0 k (3 / 4) = 1 := by
      rw [actualTypeIIError_def,
        fixedSamplePower_eq_regularizedIncompleteBeta 0 k ⟨by norm_num, by norm_num⟩]
      simp
    exact ⟨by linarith, by linarith [hα.2]⟩
  · rw [optimalSampleSizeApprox_def, nearestNat_def]
    have hcrit_ge : normalCriticalValue (1 / 4) ≤ normalCriticalValue α := by
      rw [normalCriticalValue_def, normalCriticalValue_def]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_normalQuantile ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith)).le
    have hcrit_pos : 0 < normalCriticalValue (1 / 4) :=
      normalCriticalValue_pos_of_lt_half (by norm_num) (by norm_num)
    have harg :
        (((normalCriticalValue α * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) +
            normalCriticalValue α * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4))) /
            ((3 / 4 : ℝ) - 1 / 4)) ^ 2) =
          3 * (normalCriticalValue α) ^ 2 := by
      have hrad1 : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num
      have hrad2 : (3 / 4 : ℝ) * (1 - 3 / 4) = 3 / 16 := by norm_num
      rw [hrad1, hrad2]
      calc ((normalCriticalValue α * Real.sqrt (3 / 16 : ℝ) +
              normalCriticalValue α * Real.sqrt (3 / 16 : ℝ)) / (3 / 4 - 1 / 4)) ^ 2
          = 16 * (Real.sqrt (3 / 16 : ℝ) ^ 2 * (normalCriticalValue α) ^ 2) := by ring
        _ = 16 * ((3 / 16 : ℝ) * (normalCriticalValue α) ^ 2) := by
            rw [Real.sq_sqrt (by norm_num)]
        _ = 3 * (normalCriticalValue α) ^ 2 := by ring
    rw [harg]
    have hgt : (1 / 2 : ℝ) < 3 * (normalCriticalValue α) ^ 2 := by
      have hsq_le : (normalCriticalValue (1 / 4)) ^ 2 ≤ (normalCriticalValue α) ^ 2 :=
        sq_le_sq' (by linarith) hcrit_ge
      linarith [three_mul_sq_normalCriticalValue_gt_half]
    have hr : (1 : ℤ) ≤ round (3 * (normalCriticalValue α) ^ 2) := by
      rw [round_eq]
      exact Int.le_floor.mpr (by push_cast; linarith)
    omega

/-- Non-divergence of the literal Eq. `(8)` formula `literalSampleSizeApprox` along the local
alternative $\theta_1 = \theta_0(1 + \delta)$: whenever $\alpha \in (0, 1 / 2)$ and
$\theta_0 \in (0, 1)$, `fun δ ↦ literalSampleSizeApprox α α θ₀ (θ₀ * (1 + δ))` stays bounded as
$\delta \to 0^+$ (and hence fails to specialize to `(33)` or diverge to $+\infty$), because
$z_{1 - \alpha} + z_\alpha = 0$ cancels the $O(1 / \delta)$ singularity. -/
theorem errata_not_tendsto_literalSampleSizeApprox_local {α θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) :
    ¬ Tendsto (fun δ ↦ literalSampleSizeApprox α α θ₀ (θ₀ * (1 + δ))) (𝓝[>] 0) atTop := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hβ01 : (1 - α) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      literalSampleSizeApprox α α θ₀ (θ₀ * (1 + δ)) =
        localSampleSize α (1 - α) θ₀ δ := by
    have hrad : 0 < (1 - θ₀) / θ₀ := div_pos (by linarith [hθ₀.2]) hθ₀.1
    filter_upwards [Ioo_mem_nhdsGT hrad] with δ hδ
    have hθ₁ : θ₀ * (1 + δ) < 1 := by
      have h1 : δ * θ₀ < 1 - θ₀ := (lt_div_iff₀ hθ₀.1).mp hδ.2
      linarith
    rw [← optimalSampleSizeApprox_local_eq hα01 hβ01 hθ₀ hδ.1 hθ₁,
      literalSampleSizeApprox_def, optimalSampleSizeApprox_def,
      ← normalCriticalValue_def α,
      show normalCriticalValue (1 - α) = normalQuantile α by
        rw [normalCriticalValue_def, show (1 : ℝ) - (1 - α) = α by ring]]
  intro htop
  exact (errata_not_tendsto_localSampleSize_of_add_eq_one hθ₀ hα01 hβ01 (by ring)).1
    (htop.congr' heq)

end Papers.arxiv_2401_13760
