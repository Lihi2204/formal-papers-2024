module

/-
Source paper attribution (adapted work):
Title: Bohr type inequality for certain integral operators and Fourier transform on shifted disks
Authors: Vasudevarao Allu, Raju Biswas, and Rajib Mandal
Source: arXiv:2411.01674v1, https://arxiv.org/abs/2411.01674v1;
  Anal. Math. Phys. 16 (2026), article no. 15, https://doi.org/10.1007/s13324-026-01163-0
Copyright © 2024 Vasudevarao Allu, Raju Biswas, and Rajib Mandal.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (see Section 5 disclaimer of warranties in CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the authors is implied. See Papers/arxiv_2411_01674/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_01674.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Sharp Bohr-Type Inequalities for the Cesàro Operator on Unit and Shifted Disks

This module formalizes the classical Cesàro operator
$$\mathcal{C}f(z) = \sum_{n=0}^\infty \frac{1}{n + 1} \left(\sum_{k=0}^n a_k\right) z^n
  = \int_0^1 \frac{f(t z)}{1 - t z}\,dt$$
on the open unit disk $\mathbb{D}$, its logarithmic norm bound on $\mathcal{B}(\mathbb{D})$, the
root equation $(3 + \gamma)(1 - x)\log\frac{1}{1 - x} = 2x$ defining the shifted Cesàro Bohr radius
$R_\gamma \in (0, 1)$ (specializing at $\gamma = 0$ to the classical Cesàro Bohr radius
$R = \rho_0 \approx 0.533589$), and the sharp Bohr-type inequalities for the Cesàro majorant on
shifted disks $\Omega_\gamma$ (both for shifted power series centered at $-\gamma / (1 - \gamma)$
and for Maclaurin series restricted to $\mathbb{D}$) as well as on the unit disk $\mathbb{D}$.

## Main declarations

* `Papers.arxiv_2411_01674.cesaroIntegral`, `Papers.arxiv_2411_01674.cesaroSeries`: integral and
  power-series representations of the classical Cesàro operator $\mathcal{C}f(z)$, proved equal on
  $\mathbb{D}$ in `Papers.arxiv_2411_01674.hasSum_cesaroIntegral` and
  `Papers.arxiv_2411_01674.cesaroSeries_eq_cesaroIntegral`, with unit-disk norm bound
  `Papers.arxiv_2411_01674.norm_cesaroIntegral_le` and
  `Papers.arxiv_2411_01674.norm_cesaroSeries_le` (and the inner-modulus witness
  `Papers.arxiv_2411_01674.exists_norm_cesaroMajorant_series_gt`).
* `Papers.arxiv_2411_01674.cesaroAuxFun`, `Papers.arxiv_2411_01674.cesaroShiftedRoot`,
  `Papers.arxiv_2411_01674.cesaroRoot`: the auxiliary function
  $\Phi_\gamma(x) = (3 + \gamma)(1 - x)\log(1 - x) + 2x$, the unique root $R_\gamma \in (0, 1)$ for
  $\gamma \ge 0$ (`Papers.arxiv_2411_01674.existsUnique_cesaroShiftedRoot`), its specialization
  $\rho_0 = R = R_0$ (`Papers.arxiv_2411_01674.cesaroRoot_spec`), and the tight enclosure
  $0.53358 < \rho_0 < 0.53360$ (`Papers.arxiv_2411_01674.cesaroRoot_bounds`).
* `Papers.arxiv_2411_01674.cesaroMajorant`, `Papers.arxiv_2411_01674.shiftedCesaroMajorant`:
  classical and shifted-disk Cesàro majorant series, with summability
  `Papers.arxiv_2411_01674.summable_cesaroMajorant` and
  `Papers.arxiv_2411_01674.summable_shiftedCesaroMajorant`.
* `Papers.arxiv_2411_01674.shiftedCesaroMajorant_le`,
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_norm_le`,
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_le_tsum`,
  `Papers.arxiv_2411_01674.exists_lt_shiftedCesaroMajorant`: sharp shifted-disk Cesàro Bohr
  inequality up to $\rho_0$ and optimality of $\rho_0$ via
  `Papers.arxiv_2411_01674.shiftedExtremal`.
* `Papers.arxiv_2411_01674.cesaroMajorant_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.exists_lt_cesaroMajorant_unitDisk`: sharp classical Cesàro Bohr
  inequality on $\mathcal{B}(\mathbb{D})$ up to $R = \rho_0$ (deduced directly as the $\gamma = 0$
  specialization of `Papers.arxiv_2411_01674.shiftedCesaroMajorant_le`).
* `Papers.arxiv_2411_01674.cesaroMajorant_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.exists_lt_cesaroMajorant_shiftedDisk_origin`: sharp origin-centered
  Cesàro Bohr inequality for $f \in \mathcal{B}(\Omega_\gamma)$ up to $R_\gamma$ and optimality
  via `Papers.arxiv_2411_01674.originShiftedExtremal`.

## Source correspondence

Corresponds to Section 1 (`Allu-Biswas-Mandal.tex`, lines 124--133, 146--152), Section 2
(`lines 195--201`), and Section 3 (`lines 215--266`) of `arXiv:2411.01674v1`:
* Line 125 ($\mathcal{C}f(z)$ series and integral equivalence):
  `Papers.arxiv_2411_01674.cesaroIntegral`, `Papers.arxiv_2411_01674.cesaroSeries`,
  `Papers.arxiv_2411_01674.hasSum_cesaroIntegral`,
  `Papers.arxiv_2411_01674.cesaroSeries_eq_cesaroIntegral`.
* Line 127 ($|\mathcal{C}f(z)| \le \rho^{-1}\log(1 / (1 - \rho))$):
  `Papers.arxiv_2411_01674.norm_cesaroIntegral_le`,
  `Papers.arxiv_2411_01674.norm_cesaroSeries_le`,
  `Papers.arxiv_2411_01674.exists_norm_cesaroMajorant_series_gt`.
* Theorem B (lines 129--133) and Remark 2.1 (lines 200--201):
  `Papers.arxiv_2411_01674.cesaroMajorant_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.cesaroMajorant_norm_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.exists_lt_cesaroMajorant_unitDisk`.
* Theorem D (lines 147--152):
  `Papers.arxiv_2411_01674.cesaroMajorant_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.cesaroMajorant_norm_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.exists_lt_cesaroMajorant_shiftedDisk_origin`.
* Theorem 2.1 (lines 195--199; proof and Eqs. (3.2)--(3.3), lines 215--266):
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_le`,
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_norm_le`,
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_le_tsum`,
  `Papers.arxiv_2411_01674.shiftedCesaroMajorant_shiftedExtremalCoeff`,
  `Papers.arxiv_2411_01674.exists_lt_shiftedCesaroMajorant`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2411_01674

open Complex

/-! ### Classical Cesàro operator on the open unit disk -/

/-- Integral representation of the classical Cesàro operator
$$\mathcal{C}f(z) = \int_0^1 \frac{f(t z)}{1 - t z}\,dt$$
for a complex function $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def cesaroIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z)

theorem cesaroIntegral_def (f : ℂ → ℂ) (z : ℂ) :
    cesaroIntegral f z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := by
  rfl

@[simp, grind =]
theorem cesaroIntegral_zero_right (f : ℂ → ℂ) : cesaroIntegral f 0 = f 0 := by
  simp [cesaroIntegral_def]

/-- Power-series representation of the classical Cesàro operator
$$\mathcal{C}f(z) = \sum_{n=0}^\infty \frac{1}{n + 1} \left(\sum_{k=0}^n a_k\right) z^n$$
associated with a sequence of Maclaurin coefficients $a : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def cesaroSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)) * (∑ k ∈ Finset.range (n + 1), a k) * z ^ n

theorem cesaroSeries_def (a : ℕ → ℂ) (z : ℂ) :
    cesaroSeries a z =
      ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)) * (∑ k ∈ Finset.range (n + 1), a k) * z ^ n := by
  rfl

@[simp, grind =]
theorem cesaroSeries_zero_right (a : ℕ → ℂ) : cesaroSeries a 0 = a 0 := by
  rw [cesaroSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma summable_norm_mul_pow_unitDisk {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n ↦ ‖a n‖ * r ^ n) := by
  let R₁ : ℝ := (1 + r) / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  have hR₁_lt : R₁ < 1 := by dsimp only [R₁]; linarith
  have hmem : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
    exact hR₁_lt
  have hsum_R₁ : Summable (fun n ↦ ‖a n‖ * R₁ ^ n) := by
    refine (ha (R₁ : ℂ) hmem).summable.norm.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
  refine hsum_R₁.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hrR₁ : r ≤ R₁ := by dsimp only [R₁]; linarith
  gcongr

private lemma summable_sum_range_mul_pow_of_summable {b : ℕ → ℝ} {ρ : ℝ}
    (hb_nn : ∀ k, 0 ≤ b k) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hb : Summable (fun k ↦ b k * ρ ^ k)) :
    Summable (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n) := by
  have hf_norm : Summable (fun k : ℕ ↦ ‖b k * ρ ^ k‖) := by
    refine hb.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hb_nn k) (pow_nonneg hρ₀ k))]
  have hg_norm : Summable (fun k : ℕ ↦ ‖ρ ^ k‖) := by
    refine (summable_geometric_of_lt_one hρ₀ hρ₁).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hρ₀ k)]
  have hcauchy := summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm
  refine hcauchy.congr fun n ↦ ?_
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (b k * ρ ^ k) * ρ ^ (n - k) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hb_nn k) (pow_nonneg hρ₀ k)) (pow_nonneg hρ₀ (n - k))
  rw [Real.norm_of_nonneg hnonneg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]

private lemma intervalIntegral_ofReal_pow (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ n) = (1 : ℂ) / ((n : ℂ) + 1) := by
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ n) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by
    ext t; simp
  rw [hfun, intervalIntegral.integral_ofReal, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    ofReal_div, ofReal_one, ofReal_add, ofReal_natCast]

/-- Equivalence of the power-series and integral forms of the Cesàro operator on the open unit disk:
if $f(w) = \sum_{n=0}^\infty a_n w^n$ for all $w \in \mathbb{D}$, then for every $z \in \mathbb{D}$
the Cesàro power series $\sum_{n=0}^\infty \frac{1}{n + 1}(\sum_{k=0}^n a_k) z^n$ converges to
`cesaroIntegral f z`. -/
theorem hasSum_cesaroIntegral {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((1 : ℂ) / ((n : ℂ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), a k) * z ^ n) (cesaroIntegral f z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r : ℝ := ‖z‖
  have hr₀ : 0 ≤ r := norm_nonneg z
  have hB_sum : Summable (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n) :=
    summable_sum_range_mul_pow_of_summable (fun _ ↦ norm_nonneg _) hr₀ hz_lt
      (summable_norm_mul_pow_unitDisk ha hr₀ hz_lt)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (∑ k ∈ Finset.range (n + 1), a k) * ((t : ℂ) * z) ^ n
  have hF_meas : ∀ n, MeasureTheory.AEStronglyMeasurable (F n)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun n ↦
    (continuous_const.mul ((continuous_ofReal.mul continuous_const).pow n)).aestronglyMeasurable
  have h_bound : ∀ n, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖F n t‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n := by
    intro n
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht₀ : 0 ≤ t := ht.1.le
    have ht₁ : t ≤ 1 := ht.2
    have htr : ‖(t : ℂ) * z‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀]
      nlinarith
    calc
      ‖F n t‖ = ‖∑ k ∈ Finset.range (n + 1), a k‖ * ‖(t : ℂ) * z‖ ^ n := by
        rw [norm_mul, norm_pow]
      _ ≤ (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n :=
        mul_le_mul (norm_sum_le _ _) (pow_le_pow_left₀ (norm_nonneg _) htr n)
          (pow_nonneg (norm_nonneg _) n) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h_lim : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun n ↦ F n t) (f ((t : ℂ) * z) / (1 - (t : ℂ) * z)) := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    set w : ℂ := (t : ℂ) * z
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2]
    have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_lt
    have hf_w := ha w hw_mem
    have hg_w := hasSum_geometric_of_norm_lt_one hw_lt
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_w.summable.norm hg_w.summable.norm
    rw [hf_w.tsum_eq, hg_w.tsum_eq, ← div_eq_mul_inv] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    simp only [F, w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n)
    hF_meas h_bound (Filter.Eventually.of_forall fun _ _ ↦ hB_sum)
    intervalIntegrable_const h_lim
  rw [← cesaroIntegral_def] at hint
  refine hint.congr_fun fun n ↦ ?_
  have hpull : (∫ t in (0 : ℝ)..1, F n t) =
      ((∑ k ∈ Finset.range (n + 1), a k) * z ^ n) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n := by
    have hfun : F n = fun t : ℝ ↦ ((∑ k ∈ Finset.range (n + 1), a k) * z ^ n) * (t : ℂ) ^ n := by
      ext t; simp only [F, mul_pow]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull, intervalIntegral_ofReal_pow]
  ring

/-- Equality `cesaroSeries a z = cesaroIntegral f z` for any analytic function
$f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$ and $z \in \mathbb{D}$. -/
theorem cesaroSeries_eq_cesaroIntegral {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cesaroSeries a z = cesaroIntegral f z := by
  rw [cesaroSeries_def]
  exact (hasSum_cesaroIntegral ha hz).tsum_eq

/-- Specialization of `hasSum_cesaroIntegral` to functions in $\mathcal{B}(\mathbb{D})$ using
canonical origin Taylor coefficients. -/
theorem hasSum_cesaroIntegral_of_mem_boundedAnalyticOn {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((1 : ℂ) / ((n : ℂ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), taylorCoeff f 0 k) * z ^ n) (cesaroIntegral f z) :=
  hasSum_cesaroIntegral
    (fun w hw ↦ (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hf hw).congr_fun fun n ↦ by
      rw [sub_zero]) hz

/-- Logarithmic norm bound on the Cesàro integral operator: for $f \in \mathcal{B}(\mathbb{D})$ and
$z \in \mathbb{D}$ with $\|z\| = \rho > 0$,
$$\|\mathcal{C}f(z)\| \le \frac{1}{\rho}\log\frac{1}{1 - \rho}.$$ -/
theorem norm_cesaroIntegral_le {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1))
    {z : ℂ} {ρ : ℝ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = ρ) (hρ₀ : 0 < ρ) :
    ‖cesaroIntegral f z‖ ≤ (1 / ρ) * Real.log (1 / (1 - ρ)) := by
  have hρ₁ : ρ < 1 := hz ▸ mem_ball_zero_iff.mp hz_mem
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - t * ρ)⁻¹) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_
    intro t ht
    have : t * ρ < 1 := by nlinarith [ht.1, ht.2]
    linarith
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ ≤ (1 - t * ρ)⁻¹ := by
    intro t ht
    have ht_lt : ‖(t : ℂ) * z‖ = t * ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hz]
    have htz_mem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, ht_lt]; nlinarith [ht.2]
    have hf_le : ‖f ((t : ℂ) * z)‖ ≤ 1 := norm_le_one_of_mem_boundedAnalyticOn hf htz_mem
    have hden_pos : 0 < 1 - t * ρ := by nlinarith [ht.2]
    have hden_ge : 1 - t * ρ ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      rwa [norm_one, ht_lt] at htri
    rw [norm_div]
    calc
      ‖f ((t : ℂ) * z)‖ / ‖(1 : ℂ) - (t : ℂ) * z‖
        ≤ 1 / (1 - t * ρ) := div_le_div₀ zero_le_one hf_le hden_pos hden_ge
      _ = (1 - t * ρ)⁻¹ := one_div _
  have hint_le : ‖cesaroIntegral f z‖ ≤ ∫ t in (0 : ℝ)..1, (1 - t * ρ)⁻¹ := by
    rw [cesaroIntegral_def]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hbound) (hcont_inv.intervalIntegrable)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 / ρ) * Real.log (1 - s * ρ)) (1 - t * ρ)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * ρ := by nlinarith [ht.1, ht.2]
    have hd_in : HasDerivAt (fun s : ℝ ↦ 1 - s * ρ) (-ρ) t := by
      simpa using ((hasDerivAt_id' t).mul_const ρ).const_sub (1 : ℝ)
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s * ρ)) (-ρ / (1 - t * ρ)) t :=
      hd_in.log hpos.ne'
    have hd_mul := hd_log.const_mul (-(1 / ρ))
    refine hd_mul.congr_deriv ?_
    field_simp [hρ₀.ne', hpos.ne']
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable
  rw [hint_eq] at hint_le
  refine hint_le.trans_eq ?_
  rw [zero_mul, sub_zero, Real.log_one, mul_zero, sub_zero, one_mul, one_div (1 - ρ), Real.log_inv]
  ring

/-- Power-series form of the logarithmic norm bound on the Cesàro operator: for
$f \in \mathcal{B}(\mathbb{D})$ with $f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$ and
$z \in \mathbb{D}$ with $\|z\| = \rho > 0$,
$$\|\mathrm{cesaroSeries}\ a\ z\| \le \frac{1}{\rho}\log\frac{1}{1 - \rho}.$$ -/
theorem norm_cesaroSeries_le {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} {ρ : ℝ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = ρ) (hρ₀ : 0 < ρ) :
    ‖cesaroSeries a z‖ ≤ (1 / ρ) * Real.log (1 / (1 - ρ)) := by
  rw [cesaroSeries_eq_cesaroIntegral ha hz_mem]
  exact norm_cesaroIntegral_le hf hz_mem hz hρ₀

/-! ### Shifted and classical Cesàro Bohr radii -/

/-- Auxiliary real function
$$\Phi_\gamma(x) = (3 + \gamma)(1 - x)\log(1 - x) + 2x,$$
whose unique root in $(0, 1)$ for $\gamma \ge 0$ is the shifted Cesàro Bohr radius $R_\gamma$
(reducing at $\gamma = 0$ to the classical Cesàro Bohr radius $R = \rho_0$). -/
noncomputable def cesaroAuxFun (γ x : ℝ) : ℝ :=
  (3 + γ) * (1 - x) * Real.log (1 - x) + 2 * x

theorem cesaroAuxFun_def (γ x : ℝ) :
    cesaroAuxFun γ x = (3 + γ) * (1 - x) * Real.log (1 - x) + 2 * x := by
  rfl

@[simp, grind =]
theorem cesaroAuxFun_zero_right (γ : ℝ) : cesaroAuxFun γ 0 = 0 := by
  simp [cesaroAuxFun_def]

@[simp, grind =]
theorem cesaroAuxFun_one_right (γ : ℝ) : cesaroAuxFun γ 1 = 2 := by
  simp [cesaroAuxFun_def]

@[simp]
theorem cesaroAuxFun_zero_left (x : ℝ) :
    cesaroAuxFun 0 x = 3 * (1 - x) * Real.log (1 - x) + 2 * x := by
  simp [cesaroAuxFun_def]

/-- Equivalence between `cesaroAuxFun γ x = 0` and the reciprocal-logarithm equation
$(3 + \gamma)(1 - x)\log\frac{1}{1 - x} = 2x$. -/
theorem cesaroAuxFun_eq_zero_iff {γ x : ℝ} :
    cesaroAuxFun γ x = 0 ↔ (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x := by
  rw [cesaroAuxFun_def, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-- `cesaroAuxFun γ` is continuous on all of $\mathbb{R}$, including at $x = 1$. -/
theorem continuous_cesaroAuxFun (γ : ℝ) : Continuous (cesaroAuxFun γ) := by
  have hmul : Continuous (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  have heq : cesaroAuxFun γ =
      fun x : ℝ ↦ (3 + γ) * ((1 - x) * Real.log (1 - x)) + 2 * x := by
    ext x; rw [cesaroAuxFun_def]; ring
  rw [heq]
  exact (continuous_const.mul hmul).add (continuous_const.mul continuous_id')

/-- First derivative of `cesaroAuxFun γ` at any $x < 1$:
$$\Phi_\gamma'(x) = -(3 + \gamma)\log(1 - x) - (1 + \gamma).$$ -/
theorem hasDerivAt_cesaroAuxFun {γ x : ℝ} (hx : x < 1) :
    HasDerivAt (cesaroAuxFun γ) (-(3 + γ) * Real.log (1 - x) - (1 + γ)) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
  have hd_ml : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      (-(Real.log (1 - x) + 1)) x := by
    have hcomp := (Real.hasDerivAt_mul_log h1x).comp x hd_sub
    have hfn : ((fun u : ℝ ↦ u * Real.log u) ∘ fun y : ℝ ↦ 1 - y) =
        fun y : ℝ ↦ (1 - y) * Real.log (1 - y) := rfl
    rw [hfn] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have heq : cesaroAuxFun γ =
      fun y : ℝ ↦ (3 + γ) * ((1 - y) * Real.log (1 - y)) + 2 * y := by
    ext y; rw [cesaroAuxFun_def]; ring
  rw [heq]
  exact ((hd_ml.const_mul (3 + γ)).add hd_lin).congr_deriv (by ring)

/-- For $\gamma \ge 0$, `cesaroAuxFun γ` is strictly convex on $[0, 1]$. -/
theorem strictConvexOn_cesaroAuxFun {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictConvexOn ℝ (Set.Icc 0 1) (cesaroAuxFun γ) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h3γ : 0 < 3 + γ := by linarith
  have hu : 1 - x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_nonneg.mpr hx.2)
  have hv : 1 - y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_nonneg.mpr hy.2)
  have huv : 1 - x ≠ 1 - y := fun h ↦ hxy (by linarith)
  have hsc := Real.strictConvexOn_mul_log.2 hu hv huv ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
  rw [cesaroAuxFun_def, cesaroAuxFun_def, cesaroAuxFun_def, hcomb]
  nlinarith [mul_lt_mul_of_pos_left hsc h3γ]

private lemma cesaroAuxFun_neg_at_witness {γ : ℝ} (hγ : 0 ≤ γ) :
    let x₁ : ℝ := (1 + γ) / (2 * (3 + γ))
    x₁ ∈ Set.Ioo 0 1 ∧ cesaroAuxFun γ x₁ < 0 := by
  intro x₁
  have h3γ : 0 < 3 + γ := by linarith
  have hx₁_pos : 0 < x₁ := div_pos (by linarith) (by positivity)
  have hx₁_lt : x₁ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨⟨hx₁_pos, hx₁_lt⟩, ?_⟩
  have h1x_pos : 0 < 1 - x₁ := sub_pos.mpr hx₁_lt
  have hlog : Real.log (1 - x₁) ≤ -x₁ := by
    linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hmul : (3 + γ) * (1 - x₁) * Real.log (1 - x₁) ≤ (3 + γ) * (1 - x₁) * (-x₁) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hval : (3 + γ) * (1 - x₁) * (-x₁) + 2 * x₁ = -x₁ * ((1 + γ) / 2) := by
    simp only [x₁]; field_simp [h3γ.ne']; ring
  rw [cesaroAuxFun_def]
  linarith [mul_pos hx₁_pos (show (0 : ℝ) < (1 + γ) / 2 by linarith)]

private lemma cesaroAuxFun_lt_zero_of_root {γ r x : ℝ} (hγ : 0 ≤ γ)
    (hr : r ∈ Set.Ioo 0 1) (hr0 : cesaroAuxFun γ r = 0)
    (hx₀ : 0 < x) (hxr : x < r) :
    cesaroAuxFun γ x < 0 := by
  have hconv := strictConvexOn_cesaroAuxFun hγ
  set b : ℝ := x / r
  set a : ℝ := 1 - b
  have hb_pos : 0 < b := div_pos hx₀ hr.1
  have hb_lt : b < 1 := (div_lt_one hr.1).mpr hxr
  have ha_pos : 0 < a := sub_pos.mpr hb_lt
  have hab : a + b = 1 := sub_add_cancel 1 b
  have hcomb : a * 0 + b * r = x := by simp [b, div_mul_cancel₀ _ hr.1.ne']
  have hlt := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) ⟨hr.1.le, hr.2.le⟩
    hr.1.ne ha_pos hb_pos hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb,
    cesaroAuxFun_zero_right, hr0] at hlt
  linarith

private lemma cesaroAuxFun_pos_of_root {γ r x : ℝ} (hγ : 0 ≤ γ)
    (hr : r ∈ Set.Ioo 0 1) (hr0 : cesaroAuxFun γ r = 0)
    (hrx : r < x) (hx₁ : x ≤ 1) :
    0 < cesaroAuxFun γ x := by
  have hconv := strictConvexOn_cesaroAuxFun hγ
  have hx_pos : 0 < x := hr.1.trans hrx
  set b : ℝ := r / x
  set a : ℝ := 1 - b
  have hb_pos : 0 < b := div_pos hr.1 hx_pos
  have hb_lt : b < 1 := (div_lt_one hx_pos).mpr hrx
  have ha_pos : 0 < a := sub_pos.mpr hb_lt
  have hab : a + b = 1 := sub_add_cancel 1 b
  have hcomb : a * 0 + b * x = r := by simp [b, div_mul_cancel₀ _ hx_pos.ne']
  have hlt := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) ⟨hx_pos.le, hx₁⟩
    hx_pos.ne ha_pos hb_pos hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb, cesaroAuxFun_zero_right, hr0,
    mul_zero, zero_add] at hlt
  exact pos_of_mul_pos_right hlt hb_pos.le

/-- For every $\gamma \ge 0$, there exists a unique $x \in (0, 1)$ satisfying
$$(3 + \gamma)(1 - x)\log\frac{1}{1 - x} = 2x.$$ -/
theorem existsUnique_cesaroShiftedRoot {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x := by
  obtain ⟨hx₁_mem, hx₁_neg⟩ := cesaroAuxFun_neg_at_witness hγ
  set x₁ : ℝ := (1 + γ) / (2 * (3 + γ))
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (cesaroAuxFun γ x₁) (cesaroAuxFun γ 1) := by
    rw [cesaroAuxFun_one_right]; exact ⟨hx₁_neg, zero_lt_two⟩
  obtain ⟨r, hr_Ioo, hr_eq⟩ := intermediate_value_Ioo hx₁_mem.2.le
    (continuous_cesaroAuxFun γ).continuousOn h0_mem
  have hr_mem : r ∈ Set.Ioo 0 1 := ⟨hx₁_mem.1.trans hr_Ioo.1, hr_Ioo.2⟩
  refine ⟨r, ⟨hr_mem, cesaroAuxFun_eq_zero_iff.mp hr_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hy0 : cesaroAuxFun γ y = 0 := cesaroAuxFun_eq_zero_iff.mpr hy_eq
  rcases lt_trichotomy y r with hyr | rfl | hry
  · linarith [cesaroAuxFun_lt_zero_of_root hγ hr_mem hr_eq hy_mem.1 hyr]
  · rfl
  · linarith [cesaroAuxFun_pos_of_root hγ hr_mem hr_eq hry hy_mem.2.le]

/-- The shifted Cesàro Bohr radius $R_\gamma \in (0, 1)$ for $\gamma \ge 0$, defined as the unique
root in $(0, 1)$ of $(3 + \gamma)(1 - x)\log\frac{1}{1 - x} = 2x$ (and $0$ for $\gamma < 0$). -/
noncomputable def cesaroShiftedRoot (γ : ℝ) : ℝ :=
  if h : 0 ≤ γ then (existsUnique_cesaroShiftedRoot h).choose else 0

theorem cesaroShiftedRoot_def (γ : ℝ) :
    cesaroShiftedRoot γ = if h : 0 ≤ γ then (existsUnique_cesaroShiftedRoot h).choose else 0 := by
  rfl

/-- For $\gamma \ge 0$, `cesaroShiftedRoot γ` lies strictly between $0$ and $1$. -/
theorem cesaroShiftedRoot_mem_Ioo {γ : ℝ} (hγ : 0 ≤ γ) :
    cesaroShiftedRoot γ ∈ Set.Ioo 0 1 := by
  simp only [cesaroShiftedRoot_def, hγ, ↓reduceDIte]
  exact (existsUnique_cesaroShiftedRoot hγ).choose_spec.1.1

/-- Positivity $0 < R_\gamma$ for $\gamma \ge 0$. -/
theorem cesaroShiftedRoot_pos {γ : ℝ} (hγ : 0 ≤ γ) : 0 < cesaroShiftedRoot γ :=
  (cesaroShiftedRoot_mem_Ioo hγ).1

/-- Upper bound $R_\gamma < 1$ for $\gamma \ge 0$. -/
theorem cesaroShiftedRoot_lt_one {γ : ℝ} (hγ : 0 ≤ γ) : cesaroShiftedRoot γ < 1 :=
  (cesaroShiftedRoot_mem_Ioo hγ).2

/-- Defining equation $(3 + \gamma)(1 - R_\gamma)\log\frac{1}{1 - R_\gamma} = 2 R_\gamma$ for
$\gamma \ge 0$. -/
theorem cesaroShiftedRoot_spec {γ : ℝ} (hγ : 0 ≤ γ) :
    (3 + γ) * (1 - cesaroShiftedRoot γ) * Real.log (1 / (1 - cesaroShiftedRoot γ)) =
      2 * cesaroShiftedRoot γ := by
  simp only [cesaroShiftedRoot_def, hγ, ↓reduceDIte]
  exact (existsUnique_cesaroShiftedRoot hγ).choose_spec.1.2

/-- Vanishing `cesaroAuxFun γ (cesaroShiftedRoot γ) = 0` for $\gamma \ge 0$. -/
theorem cesaroAuxFun_cesaroShiftedRoot {γ : ℝ} (hγ : 0 ≤ γ) :
    cesaroAuxFun γ (cesaroShiftedRoot γ) = 0 :=
  cesaroAuxFun_eq_zero_iff.mpr (cesaroShiftedRoot_spec hγ)

/-- Uniqueness of `cesaroShiftedRoot γ` in $(0, 1)$ for $\gamma \ge 0$. -/
theorem cesaroShiftedRoot_unique {γ x : ℝ} (hγ : 0 ≤ γ) (hx : x ∈ Set.Ioo 0 1)
    (heq : (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x) :
    x = cesaroShiftedRoot γ := by
  simp only [cesaroShiftedRoot_def, hγ, ↓reduceDIte]
  exact (existsUnique_cesaroShiftedRoot hγ).choose_spec.2 x ⟨hx, heq⟩

/-- Characterization of `cesaroShiftedRoot γ` among points $x \in (0, 1)$ for $\gamma \ge 0$. -/
theorem cesaroShiftedRoot_eq_iff {γ x : ℝ} (hγ : 0 ≤ γ) (hx : x ∈ Set.Ioo 0 1) :
    x = cesaroShiftedRoot γ ↔ (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x :=
  ⟨fun h ↦ h ▸ cesaroShiftedRoot_spec hγ, cesaroShiftedRoot_unique hγ hx⟩

/-- Strict negativity `cesaroAuxFun γ x < 0` for $0 < x < R_\gamma$ ($\gamma \ge 0$). -/
theorem cesaroAuxFun_lt_zero_of_lt {γ x : ℝ} (hγ : 0 ≤ γ) (hx₀ : 0 < x)
    (hx : x < cesaroShiftedRoot γ) :
    cesaroAuxFun γ x < 0 :=
  cesaroAuxFun_lt_zero_of_root hγ (cesaroShiftedRoot_mem_Ioo hγ)
    (cesaroAuxFun_cesaroShiftedRoot hγ) hx₀ hx

/-- Nonpositivity `cesaroAuxFun γ x ≤ 0` for $0 \le x \le R_\gamma$ ($\gamma \ge 0$). -/
theorem cesaroAuxFun_le_zero_of_le {γ x : ℝ} (hγ : 0 ≤ γ) (hx₀ : 0 ≤ x)
    (hx : x ≤ cesaroShiftedRoot γ) :
    cesaroAuxFun γ x ≤ 0 := by
  rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hx with rfl | hx_lt
    · exact (cesaroAuxFun_cesaroShiftedRoot hγ).le
    · exact (cesaroAuxFun_lt_zero_of_lt hγ hx_pos hx_lt).le

/-- Strict positivity `0 < cesaroAuxFun γ x` for $R_\gamma < x \le 1$ ($\gamma \ge 0$). -/
theorem cesaroAuxFun_pos_of_gt {γ x : ℝ} (hγ : 0 ≤ γ)
    (hx₁ : cesaroShiftedRoot γ < x) (hx₂ : x ≤ 1) :
    0 < cesaroAuxFun γ x :=
  cesaroAuxFun_pos_of_root hγ (cesaroShiftedRoot_mem_Ioo hγ)
    (cesaroAuxFun_cesaroShiftedRoot hγ) hx₁ hx₂

/-- The classical and shifted-series Cesàro Bohr radius $\rho_0 = R = R_0 \in (0, 1)$, the unique
root in $(0, 1)$ of $3(1 - x)\log(1 - x) + 2x = 0$. -/
noncomputable def cesaroRoot : ℝ :=
  cesaroShiftedRoot 0

theorem cesaroRoot_def : cesaroRoot = cesaroShiftedRoot 0 := by
  rfl

@[simp]
theorem cesaroShiftedRoot_zero : cesaroShiftedRoot 0 = cesaroRoot := by
  rfl

/-- `cesaroRoot` lies strictly between $0$ and $1$. -/
theorem cesaroRoot_mem_Ioo : cesaroRoot ∈ Set.Ioo 0 1 :=
  cesaroShiftedRoot_mem_Ioo le_rfl

/-- Positivity $0 < \rho_0$. -/
theorem cesaroRoot_pos : 0 < cesaroRoot :=
  cesaroRoot_mem_Ioo.1

/-- Upper bound $\rho_0 < 1$. -/
theorem cesaroRoot_lt_one : cesaroRoot < 1 :=
  cesaroRoot_mem_Ioo.2

/-- Defining equation $3(1 - \rho_0)\log(1 - \rho_0) + 2\rho_0 = 0$ of `cesaroRoot`. -/
theorem cesaroRoot_spec :
    3 * (1 - cesaroRoot) * Real.log (1 - cesaroRoot) + 2 * cesaroRoot = 0 := by
  have h := cesaroAuxFun_cesaroShiftedRoot (γ := 0) le_rfl
  rwa [cesaroShiftedRoot_zero, cesaroAuxFun_zero_left] at h

/-- Reciprocal-logarithm form $2\rho_0 = 3(1 - \rho_0)\log\frac{1}{1 - \rho_0}$ of `cesaroRoot`. -/
theorem cesaroRoot_spec_inv :
    2 * cesaroRoot = 3 * (1 - cesaroRoot) * Real.log (1 / (1 - cesaroRoot)) := by
  have h := cesaroShiftedRoot_spec (γ := 0) le_rfl
  rw [cesaroShiftedRoot_zero, add_zero] at h
  exact h.symm

/-- Characterization of `cesaroRoot` as the unique root in $(0, 1)$ of
$2x = 3(1 - x)\log\frac{1}{1 - x}$. -/
theorem cesaroRoot_eq_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    x = cesaroRoot ↔ 2 * x = 3 * (1 - x) * Real.log (1 / (1 - x)) := by
  rw [cesaroRoot_def, cesaroShiftedRoot_eq_iff le_rfl hx, add_zero, eq_comm]

private lemma two_artanh_poly_le_log {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) ≤
      Real.log (1 + t) - Real.log (1 - t) := by
  let L : ℝ → ℝ := fun s ↦ Real.log (1 + s) - Real.log (1 - s) -
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9)
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt L (2 * s ^ 10 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1_pos : 0 < 1 + s := by linarith [hs.1]
    have hs2_pos : 0 < 1 - s := by linarith [hs.2]
    have hd_log1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + s)⁻¹ s := by
      simpa using ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1_pos.ne'
    have hd_log2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - s)⁻¹) s := by
      simpa [neg_div] using ((hasDerivAt_id' s).const_sub (1 : ℝ)).log hs2_pos.ne'
    have hd_poly : HasDerivAt
        (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8)) s := by
      have h1 := hasDerivAt_id' s
      have h3 := (hasDerivAt_pow 3 s).div_const 3
      have h5 := (hasDerivAt_pow 5 s).div_const 5
      have h7 := (hasDerivAt_pow 7 s).div_const 7
      have h9 := (hasDerivAt_pow 9 s).div_const 9
      exact ((((h1.add h3).add h5).add h7).add h9).const_mul 2 |>.congr_deriv (by ring)
    refine ((hd_log1.sub hd_log2).sub hd_poly).congr_deriv ?_
    have hden : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [hs1_pos.ne', hs2_pos.ne', hden]
    ring
  have hcont : ContinuousOn L (Set.Icc 0 t) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn L (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_Icc := interior_subset hs
      rw [(hderiv s hs_Icc).deriv]
      have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs_Icc.1, hs_Icc.2]
      positivity
  have h0t : L 0 ≤ L t := hmono (Set.left_mem_Icc.mpr ht₀) (Set.right_mem_Icc.mpr ht₀) ht₀
  have hL0 : L 0 = 0 := by simp [L]
  dsimp only [L] at h0t
  linarith

private lemma log_le_two_artanh_poly_rem {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Real.log (1 + t) - Real.log (1 - t) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 +
        t ^ 11 / (11 * (1 - t ^ 2))) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  let U : ℝ → ℝ := fun s ↦
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9 +
      s ^ 11 / (11 * (1 - t ^ 2))) - (Real.log (1 + s) - Real.log (1 - s))
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt U (2 * s ^ 10 * ((1 - t ^ 2)⁻¹ - (1 - s ^ 2)⁻¹)) s := by
    intro s hs
    have hs1_pos : 0 < 1 + s := by linarith [hs.1]
    have hs2_pos : 0 < 1 - s := by linarith [hs.2]
    have hd_log1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + s)⁻¹ s := by
      simpa using ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1_pos.ne'
    have hd_log2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - s)⁻¹) s := by
      simpa [neg_div] using ((hasDerivAt_id' s).const_sub (1 : ℝ)).log hs2_pos.ne'
    have hd_poly : HasDerivAt
        (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 +
          u ^ 11 / (11 * (1 - t ^ 2))))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8 + s ^ 10 / (1 - t ^ 2))) s := by
      have h1 := hasDerivAt_id' s
      have h3 := (hasDerivAt_pow 3 s).div_const 3
      have h5 := (hasDerivAt_pow 5 s).div_const 5
      have h7 := (hasDerivAt_pow 7 s).div_const 7
      have h9 := (hasDerivAt_pow 9 s).div_const 9
      have h11 := (hasDerivAt_pow 11 s).div_const (11 * (1 - t ^ 2))
      refine (((((h1.add h3).add h5).add h7).add h9).add h11).const_mul 2 |>.congr_deriv ?_
      field_simp [h1t2.ne']; ring
    refine (hd_poly.sub (hd_log1.sub hd_log2)).congr_deriv ?_
    have hden : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [hs1_pos.ne', hs2_pos.ne', hden, h1t2.ne']
    ring
  have hcont : ContinuousOn U (Set.Icc 0 t) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn U (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_Icc := interior_subset hs
      rw [(hderiv s hs_Icc).deriv]
      have hle : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs_Icc.1, hs_Icc.2]
      have hinv : (1 - s ^ 2)⁻¹ ≤ (1 - t ^ 2)⁻¹ := inv_anti₀ h1t2 hle
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
  have h0t : U 0 ≤ U t := hmono (Set.left_mem_Icc.mpr ht₀) (Set.right_mem_Icc.mpr ht₀) ht₀
  have hU0 : U 0 = 0 := by simp [U]
  rw [hU0] at h0t
  dsimp only [U] at h0t
  linarith

private lemma neg_log_one_sub_eq_artanh {x : ℝ} (hx₁ : x < 1) :
    -Real.log (1 - x) =
      Real.log (1 + x / (2 - x)) - Real.log (1 - x / (2 - x)) := by
  have h2x : 0 < 2 - x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hnum : 1 + x / (2 - x) = 2 / (2 - x) := by field_simp [h2x.ne']; ring
  have hden : 1 - x / (2 - x) = 2 * (1 - x) / (2 - x) := by field_simp [h2x.ne']; ring
  rw [hnum, hden, ← Real.log_div (by positivity) (by positivity)]
  have hquot : (2 / (2 - x)) / (2 * (1 - x) / (2 - x)) = (1 - x)⁻¹ := by
    field_simp [h2x.ne', h1x.ne']
  rw [hquot, Real.log_inv]

/-- Tight numerical enclosure $0.53358 < \rho_0 < 0.53360$ for `cesaroRoot`. -/
theorem cesaroRoot_bounds : 0.53358 < cesaroRoot ∧ cesaroRoot < 0.53360 := by
  constructor
  · by_contra! hle
    have hnonneg : 0 ≤ cesaroAuxFun 0 0.53358 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, cesaroRoot_def, cesaroAuxFun_cesaroShiftedRoot le_rfl]
      · exact (cesaroAuxFun_pos_of_gt (γ := 0) le_rfl
          (cesaroShiftedRoot_zero.symm ▸ hlt) (by norm_num)).le
    have hlog_eq := neg_log_one_sub_eq_artanh (x := 0.53358) (by norm_num)
    set t : ℝ := (0.53358 : ℝ) / (2 - 0.53358)
    have ht_lo := two_artanh_poly_le_log (t := t) (by positivity) (by simp only [t]; norm_num)
    have hpoly : (2 : ℝ) * 0.53358 / (3 * (1 - 0.53358)) <
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) := by
      simp only [t]; norm_num
    have hneg : cesaroAuxFun 0 0.53358 < 0 := by
      rw [cesaroAuxFun_zero_left]
      have hlog_gt : (2 : ℝ) * 0.53358 / (3 * (1 - 0.53358)) < -Real.log (1 - 0.53358) :=
        hpoly.trans_le (hlog_eq ▸ ht_lo)
      have h3 : (0 : ℝ) < 3 * (1 - 0.53358) := by norm_num
      rw [div_lt_iff₀ h3] at hlog_gt
      linarith
    linarith
  · by_contra! hge
    have hnonpos : cesaroAuxFun 0 0.53360 ≤ 0 :=
      cesaroAuxFun_le_zero_of_le le_rfl (by norm_num) (cesaroShiftedRoot_zero.symm ▸ hge)
    have hlog_eq := neg_log_one_sub_eq_artanh (x := 0.53360) (by norm_num)
    set t : ℝ := (0.53360 : ℝ) / (2 - 0.53360)
    have ht_hi := log_le_two_artanh_poly_rem (t := t) (by positivity) (by simp only [t]; norm_num)
    have hpoly : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 +
        t ^ 11 / (11 * (1 - t ^ 2))) < (2 : ℝ) * 0.53360 / (3 * (1 - 0.53360)) := by
      simp only [t]; norm_num
    have hpos : 0 < cesaroAuxFun 0 0.53360 := by
      rw [cesaroAuxFun_zero_left]
      have hlog_lt : -Real.log (1 - 0.53360) < (2 : ℝ) * 0.53360 / (3 * (1 - 0.53360)) :=
        (hlog_eq ▸ ht_hi).trans_lt hpoly
      have h3 : (0 : ℝ) < 3 * (1 - 0.53360) := by norm_num
      rw [lt_div_iff₀ h3] at hlog_lt
      linarith
    linarith

/-! ### Cesàro majorant series and sharp Bohr inequality on shifted disks -/

/-- Classical Cesàro majorant series
$$\mathcal{C}_f(\rho) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n \|a_k\|\right)\rho^n$$
associated with a complex sequence $a : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def cesaroMajorant (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n

theorem cesaroMajorant_def (a : ℕ → ℂ) (ρ : ℝ) :
    cesaroMajorant a ρ =
      ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem cesaroMajorant_zero_right (a : ℕ → ℂ) : cesaroMajorant a 0 = ‖a 0‖ := by
  rw [cesaroMajorant_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Shifted-disk Cesàro majorant series
$$\mathcal{C}_f(\rho) = \sum_{n=0}^\infty \frac{1}{n + 1}
  \left(\sum_{k=0}^n \frac{\|a_k\|}{(1 - \gamma)^k}\right)\rho^n$$
for shifted power series centered at $-\gamma / (1 - \gamma)$. -/
noncomputable def shiftedCesaroMajorant (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / ((n : ℝ) + 1)) *
    (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n

theorem shiftedCesaroMajorant_def (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedCesaroMajorant γ a ρ =
      ∑' n : ℕ, (1 / ((n : ℝ) + 1)) *
        (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem shiftedCesaroMajorant_zero_gamma (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedCesaroMajorant 0 a ρ = cesaroMajorant a ρ := by
  simp [shiftedCesaroMajorant_def, cesaroMajorant_def]

@[simp, grind =]
theorem shiftedCesaroMajorant_zero_right (γ : ℝ) (a : ℕ → ℂ) :
    shiftedCesaroMajorant γ a 0 = ‖a 0‖ := by
  rw [shiftedCesaroMajorant_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Summability of the shifted Cesàro majorant series on $[0, 1)$ for any analytic function on
`shiftedDisk γ` ($\gamma < 1$). -/
theorem summable_shiftedCesaroMajorant {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hg_sum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k ↦ (a k / (1 - (γ : ℂ)) ^ k) * u ^ k) (f (unitToShifted γ u)) := fun u hu ↦
    (ha (unitToShifted γ u) (mapsTo_unitToShifted hγ hu)).congr_fun fun k ↦ by
      rw [unitToShifted_add_div hγ.ne, div_pow]; ring
  have hb_sum : Summable (fun k : ℕ ↦ (‖a k‖ / (1 - γ) ^ k) * ρ ^ k) := by
    refine (summable_norm_mul_pow_unitDisk hg_sum hρ₀ hρ₁).congr fun k ↦ ?_
    rw [norm_div, norm_pow, show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1γ.le]
  have hmaj := summable_sum_range_mul_pow_of_summable
    (fun k ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le k)) hρ₀ hρ₁ hb_sum
  refine hmaj.of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
  · exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le k)))
      (pow_nonneg hρ₀ n)
  · have h1le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le k)
    calc
      (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n
        ≤ 1 * (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1le hsum_nn) (pow_nonneg hρ₀ n)
      _ = (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n := by ring

/-- Summability of the classical Cesàro majorant series on $[0, 1)$ for any analytic function on
the open unit disk $\mathbb{D}$. -/
theorem summable_cesaroMajorant {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n) := by
  have ha0 : ∀ w ∈ shiftedDisk 0,
      HasSum (fun n ↦ a n * (w + ((0 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ))) ^ n) (f w) := by
    intro w hw
    rw [shiftedDisk_zero] at hw
    simpa using ha w hw
  simpa using summable_shiftedCesaroMajorant zero_lt_one ha0 hρ₀ hρ₁

private lemma cesaroRealMajorant_le_tsum {δ : ℝ} (hδ : 0 ≤ δ) {b : ℕ → ℝ}
    (hb_nn : ∀ k, 0 ≤ b k) (hb0 : b 0 ≤ 1)
    (hbk : ∀ k, 1 ≤ k → b k ≤ (1 - b 0 ^ 2) / (1 + δ))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ cesaroShiftedRoot δ) :
    (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n) ≤
      ∑' n : ℕ, ρ ^ n / ((n : ℝ) + 1) := by
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ (cesaroShiftedRoot_lt_one hδ)
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]),
      tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simpa using hb0
  · have h1δ : 0 < 1 + δ := by linarith
    have hb_upper : ∀ k, b k ≤ 1 := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hb0
      · calc
          b k ≤ (1 - b 0 ^ 2) / (1 + δ) := hbk k (Nat.one_le_iff_ne_zero.mpr hk0)
          _ ≤ 1 / 1 := div_le_div₀ zero_le_one (by nlinarith) zero_lt_one (by linarith)
          _ = 1 := div_one 1
    have hterm_sum : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
        (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n) := by
      have hb_pow : Summable (fun k : ℕ ↦ b k * ρ ^ k) :=
        (summable_geometric_of_lt_one hρ₀ hρ₁).of_nonneg_of_le
          (fun k ↦ mul_nonneg (hb_nn k) (pow_nonneg hρ₀ k))
          fun k ↦ mul_le_of_le_one_left (pow_nonneg hρ₀ k) (hb_upper k)
      refine (summable_sum_range_mul_pow_of_summable hb_nn hρ₀ hρ₁ hb_pow).of_nonneg_of_le
        (fun n ↦ mul_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k _ ↦ hb_nn k)) (pow_nonneg hρ₀ n)) fun n ↦ ?_
      have h1le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc
        (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n
          ≤ 1 * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1le (Finset.sum_nonneg fun k _ ↦ hb_nn k))
              (pow_nonneg hρ₀ n)
        _ = (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n := by ring
    have hs1 := hasSum_pow_div_succ hρ_pos hρ₁
    have hs2 := hasSum_nat_div_succ_mul_pow hρ_pos hρ₁
    have hmaj_sum := (hs1.mul_left (b 0)).add (hs2.mul_left ((1 - b 0 ^ 2) / (1 + δ)))
    have hstep1 : (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n) ≤
        b 0 * (-Real.log (1 - ρ) / ρ) +
          ((1 - b 0 ^ 2) / (1 + δ)) * (1 / (1 - ρ) + Real.log (1 - ρ) / ρ) := by
      refine hasSum_le (fun n ↦ ?_) hterm_sum.hasSum hmaj_sum
      have hinner : ∑ k ∈ Finset.range (n + 1), b k ≤
          b 0 + (n : ℝ) * ((1 - b 0 ^ 2) / (1 + δ)) := by
        rw [Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range n, b (m + 1) ≤
            ∑ _m ∈ Finset.range n, (1 - b 0 ^ 2) / (1 + δ) :=
          Finset.sum_le_sum fun m _ ↦ hbk (m + 1) (Nat.succ_pos m)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
        linarith
      calc
        (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n
          ≤ (1 / ((n : ℝ) + 1)) * (b 0 + (n : ℝ) * ((1 - b 0 ^ 2) / (1 + δ))) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by positivity))
              (pow_nonneg hρ₀ n)
        _ = b 0 * (ρ ^ n / ((n : ℝ) + 1)) +
              ((1 - b 0 ^ 2) / (1 + δ)) * (((n : ℝ) / ((n : ℝ) + 1)) * ρ ^ n) := by ring
    set c₁ : ℝ := -Real.log (1 - ρ) / ρ
    set c₂ : ℝ := (1 / (1 - ρ) + Real.log (1 - ρ) / ρ) / (1 + δ)
    have hc₂_nn : 0 ≤ c₂ := div_nonneg (hs2.nonneg fun n ↦ by positivity) h1δ.le
    have h2c₂_le : 2 * c₂ ≤ c₁ := by
      have haux : cesaroAuxFun δ ρ ≤ 0 := cesaroAuxFun_le_zero_of_le hδ hρ₀ hρ
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
      have hden_pos : 0 < (1 + δ) * ρ * (1 - ρ) := by positivity
      suffices 2 * c₂ - c₁ ≤ 0 by linarith
      have hdiff : 2 * c₂ - c₁ = cesaroAuxFun δ ρ / ((1 + δ) * ρ * (1 - ρ)) := by
        simp only [c₁, c₂, cesaroAuxFun_def]
        field_simp [h1δ.ne', hρ_pos.ne', h1ρ.ne']
        ring
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg haux hden_pos.le
    have hquad := quadratic_majorant_le hb0 hc₂_nn h2c₂_le
    rw [hs1.tsum_eq]
    refine hstep1.trans ?_
    simpa only [c₁, c₂, div_mul_eq_mul_div, mul_comm (b 0), mul_comm (1 - b 0 ^ 2)] using hquad

/-- Series-form shifted-disk Cesàro Bohr inequality valid across $[0, \rho_0]$ (including
$\rho = 0$): for $\gamma < 1$ and $f \in \mathcal{B}(\Omega_\gamma)$ with shifted expansion
$f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ on $\Omega_\gamma$,
$$\mathrm{shiftedCesaroMajorant}\ \gamma\ a\ \rho \le \sum_{n=0}^\infty \frac{\rho^n}{n + 1}$$
whenever $0 \le \rho \le \rho_0$. -/
theorem shiftedCesaroMajorant_le_tsum {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ cesaroRoot) :
    shiftedCesaroMajorant γ a ρ ≤ ∑' n : ℕ, ρ ^ n / ((n : ℝ) + 1) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [shiftedCesaroMajorant_def]
  refine cesaroRealMajorant_le_tsum (δ := 0) le_rfl
    (fun k ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le k))
    (by simpa using norm_coeff_zero_shiftedDisk_le hγ hf ha)
    (fun k hk ↦ by simpa using norm_div_one_sub_pow_coeff_shiftedDisk_le hγ hf ha hk)
    hρ₀ (cesaroRoot_def ▸ hρ)

/-- Sharp Bohr-type inequality for the Cesàro operator on shifted disks $\Omega_\gamma$:
for $\gamma < 1$, $f \in \mathcal{B}(\Omega_\gamma)$ with shifted power series
$f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ on $\Omega_\gamma$, and
$0 < \rho \le \rho_0$,
$$\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n \frac{\|a_k\|}{(1 - \gamma)^k}\right)\rho^n
  \le \frac{1}{\rho}\log\frac{1}{1 - \rho}.$$ -/
theorem shiftedCesaroMajorant_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ ≤ cesaroRoot) :
    shiftedCesaroMajorant γ a ρ ≤ (1 / ρ) * Real.log (1 / (1 - ρ)) := by
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ cesaroRoot_lt_one
  rw [← (hasSum_pow_div_succ' hρ₀ hρ₁).tsum_eq]
  exact shiftedCesaroMajorant_le_tsum hγ hf ha hρ₀.le hρ

/-- Complex-point formulation of `shiftedCesaroMajorant_le` at any $z \in \mathbb{C}$ satisfying
$\gamma + (1 - \gamma) z \ne 0$ and $\|\gamma + (1 - \gamma) z\| \le \rho_0$. -/
theorem shiftedCesaroMajorant_norm_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {z : ℂ} (hz₀ : (γ : ℂ) + (1 - (γ : ℂ)) * z ≠ 0)
    (hz : ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤ cesaroRoot) :
    shiftedCesaroMajorant γ a ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤
      (1 / ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖) *
        Real.log (1 / (1 - ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖)) :=
  shiftedCesaroMajorant_le hγ hf ha (norm_pos_iff.mpr hz₀) hz

private lemma cesaroRealMajorant_geom_eq {a q ρ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {b : ℕ → ℝ} (hb0 : b 0 = a) (hbs : ∀ m : ℕ, b (m + 1) = (1 + a) * (1 - q) * q ^ m) :
    (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n) =
      -(1 + 2 * a) / ρ * Real.log (1 - ρ) + (1 + a) / (q * ρ) * Real.log (1 - q * ρ) := by
  have hqρ₀ : 0 < q * ρ := mul_pos hq₀ hρ₀
  have hqρ₁ : q * ρ < 1 := by nlinarith
  have hs1 := (hasSum_pow_div_succ hρ₀ hρ₁).mul_left (1 + 2 * a)
  have hs2 := (hasSum_pow_div_succ hqρ₀ hqρ₁).mul_left (1 + a)
  have hdiff : HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), b k) * ρ ^ n)
      ((1 + 2 * a) * (-Real.log (1 - ρ) / ρ) -
        (1 + a) * (-Real.log (1 - q * ρ) / (q * ρ))) := by
    refine (hs1.sub hs2).congr_fun fun n ↦ ?_
    have hinner : ∑ k ∈ Finset.range (n + 1), b k = (1 + 2 * a) - (1 + a) * q ^ n := by
      rw [Finset.sum_range_succ', hb0]
      have hgeom : ∑ m ∈ Finset.range n, b (m + 1) =
          (1 + a) * (1 - q) * ∑ m ∈ Finset.range n, q ^ m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ hbs m
      rw [hgeom, geom_sum_eq hq₁.ne]
      have h1q : q - 1 ≠ 0 := sub_ne_zero.mpr hq₁.ne
      field_simp [h1q]; ring
    rw [hinner, mul_pow]
    ring
  rw [hdiff.tsum_eq]
  ring

private lemma exists_extremal_gt_of_gt_cesaroShiftedRoot {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ₁ : cesaroShiftedRoot δ < ρ) (hρ₂ : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (1 / ρ) * Real.log (1 / (1 - ρ)) <
        -(1 + 2 * a) / ρ * Real.log (1 - ρ) +
          (1 + a) / (((δ + a) / (1 + δ)) * ρ) *
            Real.log (1 - ((δ + a) / (1 + δ)) * ρ) := by
  have hρ₀ : 0 < ρ := (cesaroShiftedRoot_pos hδ).trans hρ₁
  have h1δ : 0 < 1 + δ := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₂
  let q : ℝ → ℝ := fun a ↦ (δ + a) / (1 + δ)
  let Ψ : ℝ → ℝ := fun a ↦ -(1 + 2 * a) / ρ * Real.log (1 - ρ) +
    (1 + a) * (Real.log (1 - q a * ρ) / (q a * ρ))
  have hq1 : q 1 = 1 := by simp only [q]; field_simp [h1δ.ne']; ring
  have hΨ1 : Ψ 1 = (1 / ρ) * Real.log (1 / (1 - ρ)) := by
    simp only [Ψ, hq1, one_mul, one_div (1 - ρ), Real.log_inv]
    ring
  have hd_q : HasDerivAt q (1 / (1 + δ)) 1 := by
    simpa [q, one_div] using ((hasDerivAt_id' (1 : ℝ)).const_add δ).div_const (1 + δ)
  have hd_qρ : HasDerivAt (fun a ↦ q a * ρ) (ρ / (1 + δ)) 1 := by
    exact (hd_q.mul_const ρ).congr_deriv (by ring)
  have hd_sub : HasDerivAt (fun a ↦ 1 - q a * ρ) (-(ρ / (1 + δ))) 1 := by
    simpa using hd_qρ.const_sub (1 : ℝ)
  have hd_log : HasDerivAt (fun a ↦ Real.log (1 - q a * ρ))
      (-(ρ / (1 + δ)) / (1 - ρ)) 1 := by
    have hpos : 1 - q 1 * ρ ≠ 0 := by rw [hq1, one_mul]; exact h1ρ.ne'
    simpa [hq1] using hd_sub.log hpos
  have hd_quot : HasDerivAt (fun a ↦ Real.log (1 - q a * ρ) / (q a * ρ))
      ((-(ρ / (1 + δ)) / (1 - ρ) * ρ - Real.log (1 - ρ) * (ρ / (1 + δ))) / ρ ^ 2) 1 := by
    have hden_ne : q 1 * ρ ≠ 0 := by rw [hq1, one_mul]; exact hρ₀.ne'
    refine (hd_log.fun_div hd_qρ hden_ne).congr_deriv ?_
    rw [hq1, one_mul]
  have hd_term2 : HasDerivAt (fun a ↦ (1 + a) * (Real.log (1 - q a * ρ) / (q a * ρ)))
      (1 * (Real.log (1 - ρ) / ρ) +
        2 * ((-(ρ / (1 + δ)) / (1 - ρ) * ρ - Real.log (1 - ρ) * (ρ / (1 + δ))) / ρ ^ 2)) 1 := by
    have hd_1a : HasDerivAt (fun a : ℝ ↦ 1 + a) 1 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).const_add (1 : ℝ)
    refine (hd_1a.fun_mul hd_quot).congr_deriv ?_
    simp only [hq1, one_mul]; ring
  have hd_term1 : HasDerivAt (fun a : ℝ ↦ -(1 + 2 * a) / ρ * Real.log (1 - ρ))
      (-(2 / ρ) * Real.log (1 - ρ)) 1 := by
    have hd_lin : HasDerivAt (fun a : ℝ ↦ -(1 + 2 * a)) (-2) 1 := by
      have h1 := (((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_add (1 : ℝ)).neg
      exact h1.congr_deriv (by ring)
    exact ((hd_lin.div_const ρ).mul_const (Real.log (1 - ρ))).congr_deriv (by ring)
  have hd_Ψ : HasDerivAt Ψ (-cesaroAuxFun δ ρ / ((1 + δ) * ρ * (1 - ρ))) 1 := by
    refine (hd_term1.add hd_term2).congr_deriv ?_
    rw [cesaroAuxFun_def]
    field_simp [h1δ.ne', hρ₀.ne', h1ρ.ne']
    ring
  have hd_neg : -cesaroAuxFun δ ρ / ((1 + δ) * ρ * (1 - ρ)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (cesaroAuxFun_pos_of_gt hδ hρ₁ hρ₂.le)) (by positivity)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 0,
      t ∈ Set.Ioo (-1 : ℝ) 0 ∧ t⁻¹ * (Ψ (1 + t) - Ψ 1) < 0 := by
    have h1 := Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)
    have h2 := hd_Ψ.tendsto_slope_zero_left.eventually (gt_mem_nhds hd_neg)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1, by simpa only [smul_eq_mul] using ht2⟩
  obtain ⟨t, ⟨ht_gt, ht_lt⟩, hslope⟩ := hev.exists
  refine ⟨1 + t, ⟨by linarith, by linarith⟩, ?_⟩
  have ht_inv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_lt
  have hdiff_pos : 0 < Ψ (1 + t) - Ψ 1 := by
    by_contra! hle
    have : 0 ≤ t⁻¹ * (Ψ (1 + t) - Ψ 1) := mul_nonneg_of_nonpos_of_nonpos ht_inv_neg.le hle
    linarith
  rw [← hΨ1]
  have hΨ_eq : Ψ (1 + t) = -(1 + 2 * (1 + t)) / ρ * Real.log (1 - ρ) +
      (1 + (1 + t)) / (q (1 + t) * ρ) * Real.log (1 - q (1 + t) * ρ) := by
    simp only [Ψ]; ring
  linarith

/-- Closed-form evaluation of `shiftedCesaroMajorant` on the extremal Möbius family
`shiftedExtremalCoeff γ a` for $\gamma < 1$, $a \in (0, 1)$, and $\rho \in (0, 1)$:
$$\mathcal{C}_{f_1}(\rho) = -\frac{1 + 2a}{\rho}\log(1 - \rho) +
  \frac{1 + a}{a\rho}\log(1 - a\rho).$$ -/
theorem shiftedCesaroMajorant_shiftedExtremalCoeff {γ a ρ : ℝ} (hγ : γ < 1)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    shiftedCesaroMajorant γ (shiftedExtremalCoeff γ a) ρ =
      -(1 + 2 * a) / ρ * Real.log (1 - ρ) + (1 + a) / (a * ρ) * Real.log (1 - a * ρ) := by
  rw [shiftedCesaroMajorant_def]
  refine cesaroRealMajorant_geom_eq ha₀ ha₁ hρ₀ hρ₁ ?_ ?_
  · rw [pow_zero, div_one, norm_shiftedExtremalCoeff_zero γ ha₀.le]
  · intro m
    rw [norm_shiftedExtremalCoeff_succ_div hγ ha₀.le ha₁.le m]
    ring

/-- Sharpness of `cesaroRoot` in the shifted-disk Cesàro Bohr inequality: for every $\gamma < 1$
and every $\rho \in (\rho_0, 1)$, there exist $f \in \mathcal{B}(\Omega_\gamma)$, shifted
coefficients $a : \mathbb{N} \to \mathbb{C}$, and $z \in \Omega_\gamma$ with
$\|\gamma + (1 - \gamma) z\| = \rho$ such that
$$\frac{1}{\rho}\log\frac{1}{1 - \rho} < \mathrm{shiftedCesaroMajorant}\ \gamma\ a\ \rho.$$ -/
theorem exists_lt_shiftedCesaroMajorant {γ : ℝ} (hγ : γ < 1) {ρ : ℝ}
    (hρ₁ : cesaroRoot < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ shiftedDisk γ,
        HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w)) ∧
      z ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ ∧
      (1 / ρ) * Real.log (1 / (1 - ρ)) < shiftedCesaroMajorant γ a ρ := by
  have hρ₀ : 0 < ρ := cesaroRoot_pos.trans hρ₁
  obtain ⟨a, ⟨ha₀, ha₁⟩, hgt⟩ :=
    exists_extremal_gt_of_gt_cesaroShiftedRoot (δ := 0) le_rfl (cesaroRoot_def ▸ hρ₁) hρ₂
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha₁⟩
  obtain ⟨hz_mem, hz_norm⟩ := unitToShifted_ofReal_mem_and_norm hγ hρ₀.le hρ₂
  refine ⟨shiftedExtremal γ a, shiftedExtremalCoeff γ a, unitToShifted γ (ρ : ℂ),
    shiftedExtremal_mem_boundedAnalyticOn hγ ha_abs,
    fun w hw ↦ hasSum_shiftedExtremal hγ ha_abs.le hw,
    hz_mem, hz_norm, ?_⟩
  rw [shiftedCesaroMajorant_shiftedExtremalCoeff hγ ha₀ ha₁ hρ₀ hρ₂]
  simpa using hgt

/-! ### Classical unit-disk and origin-centered shifted-disk Cesàro Bohr inequalities -/

/-- Series-form classical Cesàro Bohr inequality on $\mathcal{B}(\mathbb{D})$ across $[0, R]$
(deduced directly from `shiftedCesaroMajorant_le_tsum` at $\gamma = 0$). -/
theorem cesaroMajorant_le_tsum_of_mem_unitDisk {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ cesaroRoot) :
    cesaroMajorant a ρ ≤ ∑' n : ℕ, ρ ^ n / ((n : ℝ) + 1) := by
  have hf0 : f ∈ boundedAnalyticOn (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  have ha0 : ∀ w ∈ shiftedDisk 0,
      HasSum (fun n ↦ a n * (w + ((0 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ))) ^ n) (f w) := by
    intro w hw
    rw [shiftedDisk_zero] at hw
    simpa using ha w hw
  simpa using shiftedCesaroMajorant_le_tsum zero_lt_one hf0 ha0 hρ₀ hρ

/-- Sharp classical Cesàro Bohr inequality on the open unit disk $\mathbb{D}$:
for $f \in \mathcal{B}(\mathbb{D})$ with $f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$ and
$0 < \rho \le R$,
$$\mathcal{C}_f(\rho) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n \|a_k\|\right)\rho^n
  \le \frac{1}{\rho}\log\frac{1}{1 - \rho},$$
obtained directly as the $\gamma = 0$ specialization of `shiftedCesaroMajorant_le`. -/
theorem cesaroMajorant_le_of_mem_unitDisk {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ ≤ cesaroRoot) :
    cesaroMajorant a ρ ≤ (1 / ρ) * Real.log (1 / (1 - ρ)) := by
  have hf0 : f ∈ boundedAnalyticOn (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  have ha0 : ∀ w ∈ shiftedDisk 0,
      HasSum (fun n ↦ a n * (w + ((0 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ))) ^ n) (f w) := by
    intro w hw
    rw [shiftedDisk_zero] at hw
    simpa using ha w hw
  simpa using shiftedCesaroMajorant_le zero_lt_one hf0 ha0 hρ₀ hρ

/-- Complex-point formulation of `cesaroMajorant_le_of_mem_unitDisk` at any nonzero
$z \in \mathbb{C}$ with $\|z\| \le R$. -/
theorem cesaroMajorant_norm_le_of_mem_unitDisk {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz₀ : z ≠ 0) (hz : ‖z‖ ≤ cesaroRoot) :
    cesaroMajorant a ‖z‖ ≤ (1 / ‖z‖) * Real.log (1 / (1 - ‖z‖)) :=
  cesaroMajorant_le_of_mem_unitDisk hf ha (norm_pos_iff.mpr hz₀) hz

/-- Sharpness of `cesaroRoot` on the open unit disk $\mathbb{D}$: for every $\rho \in (R, 1)$,
there exist $f \in \mathcal{B}(\mathbb{D})$, Maclaurin coefficients $a : \mathbb{N} \to \mathbb{C}$,
and $z \in \mathbb{D}$ with $\|z\| = \rho$ such that
$$\frac{1}{\rho}\log\frac{1}{1 - \rho} < \mathrm{cesaroMajorant}\ a\ \rho.$$ -/
theorem exists_lt_cesaroMajorant_unitDisk {ρ : ℝ}
    (hρ₁ : cesaroRoot < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      (1 / ρ) * Real.log (1 / (1 - ρ)) < cesaroMajorant a ρ := by
  obtain ⟨f, a, z, hf, ha, hz_mem, hz_norm, hgt⟩ :=
    exists_lt_shiftedCesaroMajorant (γ := 0) zero_lt_one hρ₁ hρ₂
  rw [shiftedDisk_zero] at hf hz_mem
  rw [shiftedCesaroMajorant_zero_gamma] at hgt
  refine ⟨f, a, z, hf, fun w hw ↦ ?_, hz_mem, by simpa using hz_norm, hgt⟩
  simpa using ha w (by rwa [shiftedDisk_zero])

/-- Counterexample witness showing that replacing $a_k$ by $\|a_k\|$ inside the Cesàro series
violates the upper bound $\frac{1}{\rho}\log\frac{1}{1 - \rho}$ on $\mathcal{B}(\mathbb{D})$ at
$z = \rho$ for every $\rho \in (R, 1)$. -/
theorem exists_norm_cesaroMajorant_series_gt {ρ : ℝ}
    (hρ₁ : cesaroRoot < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      (1 / ρ) * Real.log (1 / (1 - ρ)) <
        ‖∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)) *
          (∑ k ∈ Finset.range (n + 1), (‖a k‖ : ℂ)) * z ^ n‖ := by
  have hρ₀ : 0 < ρ := cesaroRoot_pos.trans hρ₁
  obtain ⟨f, a, _, hf, ha, _, _, hgt⟩ := exists_lt_cesaroMajorant_unitDisk hρ₁ hρ₂
  have hz_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ₀.le]; exact hρ₂
  have hz_norm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ₀.le]
  refine ⟨f, a, (ρ : ℂ), hf, ha, hz_mem, hz_norm, ?_⟩
  have hsum_real := (summable_cesaroMajorant ha hρ₀.le hρ₂).hasSum
  rw [← cesaroMajorant_def] at hsum_real
  have hsum_complex : HasSum (fun n : ℕ ↦ ((1 : ℂ) / ((n : ℂ) + 1)) *
      (∑ k ∈ Finset.range (n + 1), (‖a k‖ : ℂ)) * (ρ : ℂ) ^ n)
      ((cesaroMajorant a ρ : ℝ) : ℂ) := by
    refine (ofRealCLM.hasSum hsum_real).congr_fun fun n ↦ ?_
    simp [ofRealCLM_apply]
  have hmaj_nn : 0 ≤ cesaroMajorant a ρ := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - ρ)) :=
      Real.log_nonneg ((one_le_div (sub_pos.mpr hρ₂)).mpr (by linarith))
    exact le_trans (mul_nonneg (by positivity) hlog_nn) hgt.le
  rw [hsum_complex.tsum_eq, Complex.norm_real, Real.norm_of_nonneg hmaj_nn]
  exact hgt

/-- Series-form origin-centered Cesàro Bohr inequality for functions in
$\mathcal{B}(\Omega_\gamma)$ ($\gamma \in [0, 1)$) across $[0, R_\gamma]$. -/
theorem cesaroMajorant_le_tsum_of_mem_shiftedDisk_origin {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ cesaroShiftedRoot γ) :
    cesaroMajorant a ρ ≤ ∑' n : ℕ, ρ ^ n / ((n : ℝ) + 1) := by
  have hf_unit : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    boundedAnalyticOn_mono (unitDisk_subset_shiftedDisk hγ₀ hγ₁) hf
  obtain ⟨ha0, _⟩ := norm_coeff_ball_zero_le hf_unit ha
  rw [cesaroMajorant_def]
  exact cesaroRealMajorant_le_tsum hγ₀ (fun _ ↦ norm_nonneg _) ha0
    (fun k hk ↦ norm_coeff_origin_of_mem_shiftedDisk_le hγ₀ hγ₁ hf ha hk) hρ₀ hρ

/-- Sharp origin-centered Cesàro Bohr inequality for functions in $\mathcal{B}(\Omega_\gamma)$:
for $\gamma \in [0, 1)$, $f \in \mathcal{B}(\Omega_\gamma)$ with Maclaurin series
$f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$, and $0 < \rho \le R_\gamma$,
$$\mathcal{C}_f(\rho) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n \|a_k\|\right)\rho^n
  \le \frac{1}{\rho}\log\frac{1}{1 - \rho}.$$ -/
theorem cesaroMajorant_le_of_mem_shiftedDisk_origin {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ ≤ cesaroShiftedRoot γ) :
    cesaroMajorant a ρ ≤ (1 / ρ) * Real.log (1 / (1 - ρ)) := by
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ (cesaroShiftedRoot_lt_one hγ₀)
  rw [← (hasSum_pow_div_succ' hρ₀ hρ₁).tsum_eq]
  exact cesaroMajorant_le_tsum_of_mem_shiftedDisk_origin hγ₀ hγ₁ hf ha hρ₀.le hρ

/-- Complex-point formulation of `cesaroMajorant_le_of_mem_shiftedDisk_origin` at any nonzero
$z \in \mathbb{C}$ with $\|z\| \le R_\gamma$. -/
theorem cesaroMajorant_norm_le_of_mem_shiftedDisk_origin {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz₀ : z ≠ 0) (hz : ‖z‖ ≤ cesaroShiftedRoot γ) :
    cesaroMajorant a ‖z‖ ≤ (1 / ‖z‖) * Real.log (1 / (1 - ‖z‖)) :=
  cesaroMajorant_le_of_mem_shiftedDisk_origin hγ₀ hγ₁ hf ha (norm_pos_iff.mpr hz₀) hz

/-- Closed-form evaluation of `cesaroMajorant` on the origin-centered extremal family
`originShiftedExtremalCoeff γ a` for $\gamma \ge 0$, $a \in (0, 1)$, and $\rho \in (0, 1)$. -/
theorem cesaroMajorant_originShiftedExtremalCoeff {γ a ρ : ℝ} (hγ : 0 ≤ γ)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    cesaroMajorant (originShiftedExtremalCoeff γ a) ρ =
      -(1 + 2 * a) / ρ * Real.log (1 - ρ) +
        (1 + a) / (((γ + a) / (1 + γ)) * ρ) * Real.log (1 - ((γ + a) / (1 + γ)) * ρ) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hq₀ : 0 < (γ + a) / (1 + γ) := div_pos (by linarith) h1γ
  have hq₁ : (γ + a) / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
  rw [cesaroMajorant_def]
  refine cesaroRealMajorant_geom_eq hq₀ hq₁ hρ₀ hρ₁
    (norm_originShiftedExtremalCoeff_zero γ ha₀.le) ?_
  intro m
  rw [norm_originShiftedExtremalCoeff_succ hγ ha₀.le ha₁.le m]
  field_simp [h1γ.ne']
  ring

/-- Sharpness of `cesaroShiftedRoot γ` for the origin-centered Cesàro Bohr inequality on
$\mathcal{B}(\Omega_\gamma)$: for every $\gamma \in [0, 1)$ and $\rho \in (R_\gamma, 1)$, there
exist $f \in \mathcal{B}(\Omega_\gamma)$, Maclaurin coefficients $a : \mathbb{N} \to \mathbb{C}$ on
$\mathbb{D}$, and $z \in \mathbb{D}$ with $\|z\| = \rho$ such that
$$\frac{1}{\rho}\log\frac{1}{1 - \rho} < \mathrm{cesaroMajorant}\ a\ \rho.$$ -/
theorem exists_lt_cesaroMajorant_shiftedDisk_origin {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : ℝ} (hρ₁ : cesaroShiftedRoot γ < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      (1 / ρ) * Real.log (1 / (1 - ρ)) < cesaroMajorant a ρ := by
  have hρ₀ : 0 < ρ := (cesaroShiftedRoot_pos hγ₀).trans hρ₁
  obtain ⟨a, ⟨ha₀, ha₁⟩, hgt⟩ := exists_extremal_gt_of_gt_cesaroShiftedRoot hγ₀ hρ₁ hρ₂
  have hz_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ₀.le]; exact hρ₂
  have hz_norm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ₀.le]
  refine ⟨originShiftedExtremal γ a, originShiftedExtremalCoeff γ a, (ρ : ℂ),
    originShiftedExtremal_mem_boundedAnalyticOn hγ₀ hγ₁ ha₀.le ha₁,
    fun w hw ↦ hasSum_originShiftedExtremal hγ₀ hγ₁ ha₀.le ha₁.le hw,
    hz_mem, hz_norm, ?_⟩
  rw [cesaroMajorant_originShiftedExtremalCoeff hγ₀ ha₀ ha₁ hρ₀ hρ₂]
  exact hgt

end Papers.arxiv_2411_01674
