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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_01674.Preliminaries

/-!
# Sharp Bohr-Type Inequalities for the Discrete Fourier Transform on Unit and Shifted Disks

This module formalizes the $N$-point discrete Fourier transform
$$\mathcal{F}(x)(k) = \sum_{n=0}^{N-1} x_n e^{-2\pi i n k / N},$$
the coefficient discrete Fourier transform power series
$$\mathcal{F}[f](z) = \sum_{n=0}^\infty
  \left(\sum_{k=0}^n a_k e^{-2\pi i n k / (n + 1)}\right) z^n$$
on the open unit disk $\mathbb{D}$, its classical majorant series
$$\mathcal{F}_f(\rho) = \sum_{n=0}^\infty \left(\sum_{k=0}^n \|a_k\|\right) \rho^n,$$
and its shifted-disk majorant series
$$\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{\|a_k\|}{(1 - \gamma)^k}\right) \rho^n$$
for bounded analytic functions $f \in \mathcal{B}(\Omega_\gamma)$ expanded around
$-\gamma / (1 - \gamma)$ on the shifted disk $\Omega_\gamma$ ($\gamma < 1$).

It proves summability and norm domination $\|\mathcal{F}[f](z)\| \le \mathcal{F}_f(\|z\|)$ on
$\mathbb{D}$, the sharp shifted-disk Bohr-type inequality up to $\rho \le 1 / 3$ together with the
exact closed-form evaluation on the extremal Möbius family
`Papers.arxiv_2411_01674.shiftedExtremal` establishing optimality of $1 / 3$ for every $\gamma < 1$,
the classical unit-disk inequality of Ong and Ng as the $\gamma = 0$ specialization, and explicit
counterexamples documenting the $(1 - \gamma)^n$ vs. $(1 - \gamma)^k$ exponent discrepancy in the
printed statement of Theorem 2.3 (see `Papers/arxiv_2411_01674/README.md`).

## Main declarations

* `Papers.arxiv_2411_01674.discreteFourierTransform`: the $N$-point discrete Fourier transform
  $\sum_{n=0}^{N-1} x_n e^{-2\pi i n k / N}$, with triangle-inequality bound
  `Papers.arxiv_2411_01674.norm_discreteFourierTransform_le`.
* `Papers.arxiv_2411_01674.dftCoeffTransform`, `Papers.arxiv_2411_01674.dftMajorant`: the
  coefficient-transformed series $\mathcal{F}[f](z)$ and its majorant series $\mathcal{F}_f(\rho)$,
  related by `Papers.arxiv_2411_01674.dftCoeffTransform_eq_tsum_discreteFourierTransform`, with
  summability `Papers.arxiv_2411_01674.summable_dftCoeffTransform`,
  `Papers.arxiv_2411_01674.summable_dftMajorant` and domination
  `Papers.arxiv_2411_01674.norm_dftCoeffTransform_le_dftMajorant`.
* `Papers.arxiv_2411_01674.shiftedDftMajorant`,
  `Papers.arxiv_2411_01674.summable_shiftedDftMajorant`: the shifted-disk discrete Fourier
  transform majorant series and its summability on $[0, 1)$.
* `Papers.arxiv_2411_01674.shiftedDftMajorant_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.shiftedDftMajorant_norm_le_inv_one_sub`: sharp Bohr-type inequality
  $\le 1 / (1 - \rho)$ on $\mathcal{B}(\Omega_\gamma)$ for $0 \le \rho \le 1 / 3$.
* `Papers.arxiv_2411_01674.shiftedDftMajorant_shiftedExtremalCoeff`,
  `Papers.arxiv_2411_01674.exists_inv_one_sub_lt_shiftedDftMajorant`: exact rational closed form on
  `Papers.arxiv_2411_01674.shiftedExtremalCoeff` and optimality of the radius $1 / 3$ for every
  $\gamma < 1$.
* `Papers.arxiv_2411_01674.dftMajorant_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.dftMajorant_norm_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.norm_dftCoeffTransform_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.exists_inv_one_sub_lt_dftMajorant`: sharp classical discrete Fourier
  transform Bohr inequality on $\mathcal{B}(\mathbb{D})$ deduced at $\gamma = 0$, together with
  optimality of $1 / 3$.
* `Papers.arxiv_2411_01674.printedTheoremThree_counterexample`,
  `Papers.arxiv_2411_01674.hasSum_printedDftSeries_const_one_gt`: counterexamples showing that the
  literal $(1 - \gamma)^n$ denominator printed in Theorem 2.3 strictly exceeds $1 / (1 - \rho)$
  for $f = 1 \in \mathcal{B}(\Omega_\gamma)$ across every $\gamma \in (0, 1)$ and
  $\rho \in (0, \min(1 / 3, 1 - \gamma))$ (evaluating to $2 > 4 / 3$ at $\gamma = 1 / 2$ and
  $\rho = 1 / 4$).

## Source correspondence

Corresponds to Section 1 (`Allu-Biswas-Mandal.tex`, lines 162--173), Section 2 (`lines 208--213`),
and Section 3 (`lines 293--318`) of `arXiv:2411.01674v1`:
* Line 163 ($\mathcal{F}(x_n)$): `Papers.arxiv_2411_01674.discreteFourierTransform`,
  `Papers.arxiv_2411_01674.norm_discreteFourierTransform_le`.
* Line 165 ($\mathcal{F}[f](z)$): `Papers.arxiv_2411_01674.dftCoeffTransform`,
  `Papers.arxiv_2411_01674.dftCoeffTransform_eq_tsum_discreteFourierTransform`,
  `Papers.arxiv_2411_01674.summable_dftCoeffTransform`,
  `Papers.arxiv_2411_01674.norm_dftCoeffTransform_le_dftMajorant`.
* Line 167 ($\mathcal{F}_f(\rho)$): `Papers.arxiv_2411_01674.dftMajorant`,
  `Papers.arxiv_2411_01674.summable_dftMajorant`.
* Theorem F (lines 169--173) and Remark 2.2 (line 213):
  `Papers.arxiv_2411_01674.dftMajorant_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.dftMajorant_norm_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.norm_dftCoeffTransform_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.exists_inv_one_sub_lt_dftMajorant`.
* Theorem 2.3 (lines 209--212; proof, lines 293--318):
  `Papers.arxiv_2411_01674.shiftedDftMajorant`,
  `Papers.arxiv_2411_01674.summable_shiftedDftMajorant`,
  `Papers.arxiv_2411_01674.shiftedDftMajorant_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.shiftedDftMajorant_norm_le_inv_one_sub`,
  `Papers.arxiv_2411_01674.shiftedDftMajorant_shiftedExtremalCoeff`,
  `Papers.arxiv_2411_01674.exists_inv_one_sub_lt_shiftedDftMajorant`,
  `Papers.arxiv_2411_01674.printedTheoremThree_counterexample`,
  `Papers.arxiv_2411_01674.hasSum_printedDftSeries_const_one_gt`.
-/

public section

namespace Papers.arxiv_2411_01674

/-! ### Discrete Fourier transform and coefficient-transformed power series -/

/-- The $N$-point discrete Fourier transform
$$\mathcal{F}(x)(k) = \sum_{n=0}^{N-1} x_n e^{-2\pi i n k / N}$$
of a complex sequence $x : \mathbb{N} \to \mathbb{C}$ at frequency index $k \in \mathbb{N}$. -/
noncomputable def discreteFourierTransform (N : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N,
    x n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ))

theorem discreteFourierTransform_def (N : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    discreteFourierTransform N x k =
      ∑ n ∈ Finset.range N,
        x n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) := by
  rfl

@[simp, grind =]
theorem discreteFourierTransform_zero (x : ℕ → ℂ) (k : ℕ) :
    discreteFourierTransform 0 x k = 0 := by
  simp [discreteFourierTransform_def]

@[simp, grind =]
theorem discreteFourierTransform_zero_right (N : ℕ) (x : ℕ → ℂ) :
    discreteFourierTransform N x 0 = ∑ n ∈ Finset.range N, x n := by
  simp [discreteFourierTransform_def]

private lemma norm_exp_neg_two_pi_I_mul_div (a b c : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ))‖ = 1 := by
  have heq : -2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ) =
      ((-2 * Real.pi * (a : ℝ) * (b : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Triangle-inequality bound $\|\mathcal{F}(x)(k)\| \le \sum_{n=0}^{N-1} \|x_n\|$ for the
$N$-point discrete Fourier transform. -/
theorem norm_discreteFourierTransform_le (N : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    ‖discreteFourierTransform N x k‖ ≤ ∑ n ∈ Finset.range N, ‖x n‖ := by
  rw [discreteFourierTransform_def]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [norm_mul, norm_exp_neg_two_pi_I_mul_div, mul_one]

/-- The discrete Fourier transform coefficient power series
$$\mathcal{F}[f](z) = \sum_{n=0}^\infty
  \left(\sum_{k=0}^n a_k e^{-2\pi i n k / (n + 1)}\right) z^n$$
associated with a sequence of Maclaurin coefficients $a : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def dftCoeffTransform (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    (∑ k ∈ Finset.range (n + 1),
      a k * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n : ℂ) + 1))) * z ^ n

theorem dftCoeffTransform_def (a : ℕ → ℂ) (z : ℂ) :
    dftCoeffTransform a z =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          a k * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n : ℂ) + 1))) *
          z ^ n := by
  rfl

@[simp, grind =]
theorem dftCoeffTransform_zero (a : ℕ → ℂ) : dftCoeffTransform a 0 = a 0 := by
  rw [dftCoeffTransform_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Each $n$-th coefficient of `dftCoeffTransform a` is the $(n + 1)$-point discrete Fourier
transform `discreteFourierTransform (n + 1) a n`. -/
theorem dftCoeffTransform_eq_tsum_discreteFourierTransform (a : ℕ → ℂ) (z : ℂ) :
    dftCoeffTransform a z =
      ∑' n : ℕ, discreteFourierTransform (n + 1) a n * z ^ n := by
  rw [dftCoeffTransform_def]
  refine tsum_congr fun n ↦ ?_
  rw [discreteFourierTransform_def, Nat.cast_add_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ring

/-- The classical majorant series
$$\mathcal{F}_f(\rho) = \sum_{n=0}^\infty \left(\sum_{k=0}^n \|a_k\|\right) \rho^n$$
of the discrete Fourier transform coefficient series `dftCoeffTransform a`. -/
noncomputable def dftMajorant (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n

theorem dftMajorant_def (a : ℕ → ℂ) (ρ : ℝ) :
    dftMajorant a ρ = ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem dftMajorant_zero_right (a : ℕ → ℂ) : dftMajorant a 0 = ‖a 0‖ := by
  rw [dftMajorant_def, tsum_eq_single 0]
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
  have hq₀ : 0 ≤ r / R₁ := div_nonneg hr₀ hR₁_pos.le
  have hq₁ : r / R₁ < 1 := (div_lt_one hR₁_pos).mpr (by dsimp only [R₁]; linarith)
  have hmem : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
    exact hR₁_lt
  have htend : Filter.Tendsto (fun n ↦ ‖a n * (R₁ : ℂ) ^ n‖) Filter.atTop (nhds 0) := by
    simpa using (ha (R₁ : ℂ) hmem).summable.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀ _))
    (fun k ↦ ?_) ((summable_nat_add_iff M).mpr (summable_geometric_of_lt_one hq₀ hq₁))
  have hk : ‖a (k + M)‖ * R₁ ^ (k + M) ≤ 1 := by
    have hlt : ‖a (k + M) * (R₁ : ℂ) ^ (k + M)‖ < 1 := hM (k + M) (Nat.le_add_left M k)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le] at hlt
    exact hlt.le
  calc
    ‖a (k + M)‖ * r ^ (k + M)
      = (‖a (k + M)‖ * R₁ ^ (k + M)) * (r / R₁) ^ (k + M) := by
          rw [div_pow r R₁, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hR₁_pos.ne')]
    _ ≤ 1 * (r / R₁) ^ (k + M) := mul_le_mul_of_nonneg_right hk (pow_nonneg hq₀ _)
    _ = (r / R₁) ^ (k + M) := one_mul _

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

/-- Summability of the discrete Fourier transform majorant series $\mathcal{F}_f(\rho)$ on
$[0, 1)$ for any power series $\sum_{n=0}^\infty a_n w^n = f(w)$ converging on $\mathbb{D}$. -/
theorem summable_dftMajorant {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ρ ^ n) :=
  summable_sum_range_mul_pow_of_summable (fun _ ↦ norm_nonneg _) hρ₀ hρ₁
    (summable_norm_mul_pow_unitDisk ha hρ₀ hρ₁)

private lemma norm_dftCoeffTransform_term_le (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    ‖(∑ k ∈ Finset.range (n + 1),
        a k * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n : ℂ) + 1))) *
      z ^ n‖ ≤
      (∑ k ∈ Finset.range (n + 1), ‖a k‖) * ‖z‖ ^ n := by
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) (pow_nonneg (norm_nonneg z) n)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, ← Nat.cast_add_one, norm_exp_neg_two_pi_I_mul_div, mul_one]

/-- Summability of the discrete Fourier transform coefficient series $\mathcal{F}[f](z)$ at every
$z \in \mathbb{D}$ for any power series $\sum_{n=0}^\infty a_n w^n = f(w)$ converging on
$\mathbb{D}$. -/
theorem summable_dftCoeffTransform {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        a k * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n : ℂ) + 1))) *
        z ^ n) :=
  Summable.of_norm_bounded
    (summable_dftMajorant ha (norm_nonneg z) (mem_ball_zero_iff.mp hz))
    (norm_dftCoeffTransform_term_le a z)

/-- Pointwise domination $\|\mathcal{F}[f](z)\| \le \mathcal{F}_f(\|z\|)$ on the open unit disk
$\mathbb{D}$ for any power series $\sum_{n=0}^\infty a_n w^n = f(w)$ converging on $\mathbb{D}$. -/
theorem norm_dftCoeffTransform_le_dftMajorant {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖dftCoeffTransform a z‖ ≤ dftMajorant a ‖z‖ := by
  have hs_maj := summable_dftMajorant ha (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_dftCoeffTransform_term_le a z) hs_maj
  rw [dftCoeffTransform_def, dftMajorant_def]
  exact (norm_tsum_le_tsum_norm hs_norm).trans
    (Summable.tsum_le_tsum (norm_dftCoeffTransform_term_le a z) hs_norm hs_maj)

/-! ### Shifted-disk discrete Fourier transform majorant and sharp Bohr inequality -/

/-- Shifted-disk discrete Fourier transform majorant series
$$\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{\|a_k\|}{(1 - \gamma)^k}\right) \rho^n$$
for shifted power series $f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ centered at
$-\gamma / (1 - \gamma)$ on $\Omega_\gamma$. -/
noncomputable def shiftedDftMajorant (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n

theorem shiftedDftMajorant_def (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedDftMajorant γ a ρ =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem shiftedDftMajorant_zero_gamma (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedDftMajorant 0 a ρ = dftMajorant a ρ := by
  simp [shiftedDftMajorant_def, dftMajorant_def]

@[simp, grind =]
theorem shiftedDftMajorant_zero_right (γ : ℝ) (a : ℕ → ℂ) :
    shiftedDftMajorant γ a 0 = ‖a 0‖ := by
  rw [shiftedDftMajorant_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Summability of `shiftedDftMajorant γ a ρ` across $\rho \in [0, 1)$ for any analytic power
series $f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ converging on `shiftedDisk γ`
($\gamma < 1$). -/
theorem summable_shiftedDftMajorant {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦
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
  exact summable_sum_range_mul_pow_of_summable
    (fun k ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le k)) hρ₀ hρ₁ hb_sum

/-- Sharp Bohr-type inequality for the discrete Fourier transform majorant on shifted disks
$\Omega_\gamma$: for $\gamma < 1$, $f \in \mathcal{B}(\Omega_\gamma)$ with shifted power-series
expansion $f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ on $\Omega_\gamma$, and
$0 \le \rho \le 1 / 3$,
$$\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{\|a_k\|}{(1 - \gamma)^k}\right) \rho^n
  \le \frac{1}{1 - \rho}.$$ -/
theorem shiftedDftMajorant_le_inv_one_sub {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    shiftedDftMajorant γ a ρ ≤ 1 / (1 - ρ) := by
  have hρ₁ : ρ < 1 := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have ha0 : ‖a 0‖ ≤ 1 := norm_coeff_zero_shiftedDisk_le hγ hf ha
  have hs := summable_shiftedDftMajorant hγ ha hρ₀ hρ₁
  have hs_geom : HasSum (fun n : ℕ ↦ ρ ^ n) (1 / (1 - ρ)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hρ₀ hρ₁
  have hs_nat := hasSum_nat_mul_pow hρ₀ hρ₁
  have hs_maj := (hs_geom.mul_left ‖a 0‖).add (hs_nat.mul_left (1 - ‖a 0‖ ^ 2))
  rw [shiftedDftMajorant_def]
  have hstep1 :
      (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n) ≤
        (1 / (1 - ρ)) * ‖a 0‖ + (ρ / (1 - ρ) ^ 2) * (1 - ‖a 0‖ ^ 2) := by
    rw [mul_comm (1 / (1 - ρ)) ‖a 0‖, mul_comm (ρ / (1 - ρ) ^ 2) (1 - ‖a 0‖ ^ 2)]
    refine hasSum_le (fun n ↦ ?_) hs.hasSum hs_maj
    have hinner : ∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k ≤
        ‖a 0‖ + (n : ℝ) * (1 - ‖a 0‖ ^ 2) := by
      rw [Finset.sum_range_succ', pow_zero, div_one]
      have htail : ∑ m ∈ Finset.range n, ‖a (m + 1)‖ / (1 - γ) ^ (m + 1) ≤
          ∑ _m ∈ Finset.range n, (1 - ‖a 0‖ ^ 2) :=
        Finset.sum_le_sum fun m _ ↦
          norm_div_one_sub_pow_coeff_shiftedDisk_le hγ hf ha (Nat.succ_pos m)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
      linarith
    calc
      (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ k) * ρ ^ n
        ≤ (‖a 0‖ + (n : ℝ) * (1 - ‖a 0‖ ^ 2)) * ρ ^ n :=
          mul_le_mul_of_nonneg_right hinner (pow_nonneg hρ₀ n)
      _ = ‖a 0‖ * ρ ^ n + (1 - ‖a 0‖ ^ 2) * ((n : ℝ) * ρ ^ n) := by ring
  refine hstep1.trans (quadratic_majorant_le ha0 (by positivity) ?_)
  have hdiff : 1 / (1 - ρ) - 2 * (ρ / (1 - ρ) ^ 2) = (1 - 3 * ρ) / (1 - ρ) ^ 2 := by
    field_simp [h1ρ.ne']
    ring
  have hnonneg : 0 ≤ (1 - 3 * ρ) / (1 - ρ) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg (1 - ρ))
  linarith

/-- Complex-point formulation of `shiftedDftMajorant_le_inv_one_sub` at any $z \in \mathbb{C}$
satisfying $\|\gamma + (1 - \gamma) z\| \le 1 / 3$. -/
theorem shiftedDftMajorant_norm_le_inv_one_sub {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {z : ℂ} (hz : ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤ 1 / 3) :
    shiftedDftMajorant γ a ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤
      1 / (1 - ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖) :=
  shiftedDftMajorant_le_inv_one_sub hγ hf ha (norm_nonneg _) hz

/-- Exact closed-form evaluation of `shiftedDftMajorant` on the extremal Möbius family
`shiftedExtremalCoeff γ a` for $\gamma < 1$, $a \in [0, 1)$, and $\rho \in [0, 1)$:
$$\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{\|A_k\|}{(1 - \gamma)^k}\right) \rho^n
  = \frac{1}{1 - \rho} +
    \frac{2a - (1 + a)(1 - \rho) / (1 - a\rho)}{1 - \rho}.$$ -/
theorem shiftedDftMajorant_shiftedExtremalCoeff {γ a ρ : ℝ} (hγ : γ < 1)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    shiftedDftMajorant γ (shiftedExtremalCoeff γ a) ρ =
      1 / (1 - ρ) + (2 * a - (1 + a) * (1 - ρ) / (1 - a * ρ)) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have haρ₀ : 0 ≤ a * ρ := mul_nonneg ha₀ hρ₀
  have haρ₁ : a * ρ < 1 := by nlinarith
  have h1aρ : 0 < 1 - a * ρ := sub_pos.mpr haρ₁
  have hs1 : HasSum (fun n : ℕ ↦ (1 + 2 * a) * ρ ^ n) ((1 + 2 * a) / (1 - ρ)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 + 2 * a)
  have hs2 : HasSum (fun n : ℕ ↦ (1 + a) * (a * ρ) ^ n) ((1 + a) / (1 - a * ρ)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one haρ₀ haρ₁).mul_left (1 + a)
  have hdiff : HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), ‖shiftedExtremalCoeff γ a k‖ / (1 - γ) ^ k) * ρ ^ n)
      ((1 + 2 * a) / (1 - ρ) - (1 + a) / (1 - a * ρ)) := by
    refine (hs1.sub hs2).congr_fun fun n ↦ ?_
    have hinner : ∑ k ∈ Finset.range (n + 1), ‖shiftedExtremalCoeff γ a k‖ / (1 - γ) ^ k =
        (1 + 2 * a) - (1 + a) * a ^ n := by
      rw [Finset.sum_range_succ', pow_zero, div_one, norm_shiftedExtremalCoeff_zero γ ha₀]
      have hgeom : ∑ m ∈ Finset.range n,
          ‖shiftedExtremalCoeff γ a (m + 1)‖ / (1 - γ) ^ (m + 1) =
          (1 - a ^ 2) * ∑ m ∈ Finset.range n, a ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_shiftedExtremalCoeff_succ_div hγ ha₀ ha₁.le m, mul_comm]
      rw [hgeom, geom_sum_eq ha₁.ne]
      have ha_ne : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁.ne
      field_simp [ha_ne]
      ring
    rw [hinner, mul_pow]
    ring
  rw [shiftedDftMajorant_def, hdiff.tsum_eq]
  field_simp [h1ρ.ne', h1aρ.ne']
  ring

/-- Sharpness of the radius $1 / 3$ in the shifted-disk discrete Fourier transform Bohr inequality:
for every $\gamma < 1$ and every $\rho \in (1 / 3, 1)$, there exist
$f \in \mathcal{B}(\Omega_\gamma)$, shifted power-series coefficients $a : \mathbb{N} \to
\mathbb{C}$, and $z \in \Omega_\gamma$ with $\|\gamma + (1 - \gamma) z\| = \rho$ such that
$$\frac{1}{1 - \rho} < \mathrm{shiftedDftMajorant}\ \gamma\ a\ \rho.$$ -/
theorem exists_inv_one_sub_lt_shiftedDftMajorant {γ : ℝ} (hγ : γ < 1) {ρ : ℝ}
    (hρ₁ : 1 / 3 < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ shiftedDisk γ,
        HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w)) ∧
      z ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ ∧
      1 / (1 - ρ) < shiftedDftMajorant γ a ρ := by
  have hρ₀ : 0 < ρ := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₂
  set a : ℝ := (1 + ρ) / (4 * ρ)
  have ha₀ : 0 < a := by dsimp only [a]; positivity
  have ha₁ : a < 1 := by
    dsimp only [a]
    rw [div_lt_one (by positivity)]
    linarith
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha₁⟩
  obtain ⟨hz_mem, hz_norm⟩ := unitToShifted_ofReal_mem_and_norm hγ hρ₀.le hρ₂
  refine ⟨shiftedExtremal γ a, shiftedExtremalCoeff γ a, unitToShifted γ (ρ : ℂ),
    shiftedExtremal_mem_boundedAnalyticOn hγ ha_abs,
    fun w hw ↦ hasSum_shiftedExtremal hγ ha_abs.le hw,
    hz_mem, hz_norm, ?_⟩
  rw [shiftedDftMajorant_shiftedExtremalCoeff hγ ha₀.le ha₁ hρ₀.le hρ₂]
  have haρ₁ : a * ρ < 1 := by nlinarith
  have h1aρ : 0 < 1 - a * ρ := sub_pos.mpr haρ₁
  have hG3_eq : 2 * a - (1 + a) * (1 - ρ) / (1 - a * ρ) =
      (1 - a) * (2 * ρ * a - (1 - ρ)) / (1 - a * ρ) := by
    field_simp [h1aρ.ne']
    ring
  have hlin_pos : 0 < 2 * ρ * a - (1 - ρ) := by
    have heval : 2 * ρ * a - (1 - ρ) = (3 * ρ - 1) / 2 := by
      dsimp only [a]
      field_simp [hρ₀.ne']
      ring
    rw [heval]
    linarith
  have hpos : 0 < (2 * a - (1 + a) * (1 - ρ) / (1 - a * ρ)) / (1 - ρ) := by
    rw [hG3_eq]
    exact div_pos (div_pos (mul_pos (sub_pos.mpr ha₁) hlin_pos) h1aρ) h1ρ
  linarith

/-! ### Classical unit-disk discrete Fourier transform Bohr inequality -/

/-- Sharp classical discrete Fourier transform Bohr inequality on the open unit disk $\mathbb{D}$:
for $f \in \mathcal{B}(\mathbb{D})$ with $f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$ and
$0 \le \rho \le 1 / 3$,
$$\mathcal{F}_f(\rho) = \sum_{n=0}^\infty \left(\sum_{k=0}^n \|a_k\|\right) \rho^n
  \le \frac{1}{1 - \rho},$$
deduced directly as the $\gamma = 0$ specialization of `shiftedDftMajorant_le_inv_one_sub`. -/
theorem dftMajorant_le_inv_one_sub {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    dftMajorant a ρ ≤ 1 / (1 - ρ) := by
  have hf0 : f ∈ boundedAnalyticOn (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  have ha0 : ∀ w ∈ shiftedDisk 0,
      HasSum (fun n ↦ a n * (w + ((0 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ))) ^ n) (f w) := by
    intro w hw
    rw [shiftedDisk_zero] at hw
    simpa using ha w hw
  simpa using shiftedDftMajorant_le_inv_one_sub zero_lt_one hf0 ha0 hρ₀ hρ

/-- Complex-point formulation of `dftMajorant_le_inv_one_sub` at any $z \in \mathbb{C}$ satisfying
$\|z\| \le 1 / 3$. -/
theorem dftMajorant_norm_le_inv_one_sub {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    dftMajorant a ‖z‖ ≤ 1 / (1 - ‖z‖) :=
  dftMajorant_le_inv_one_sub hf ha (norm_nonneg z) hz

/-- Norm bound $\|\mathcal{F}[f](z)\| \le 1 / (1 - \|z\|)$ on the closed disk $\|z\| \le 1 / 3$
for any $f \in \mathcal{B}(\mathbb{D})$ with $f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$. -/
theorem norm_dftCoeffTransform_le_inv_one_sub {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖dftCoeffTransform a z‖ ≤ 1 / (1 - ‖z‖) := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  exact (norm_dftCoeffTransform_le_dftMajorant ha hz_mem).trans
    (dftMajorant_norm_le_inv_one_sub hf ha hz)

/-- Sharpness of the constant $1 / 3$ in the classical discrete Fourier transform Bohr inequality:
for every $\rho \in (1 / 3, 1)$, there exist $f \in \mathcal{B}(\mathbb{D})$ and Maclaurin
coefficients $a : \mathbb{N} \to \mathbb{C}$ with $f(w) = \sum_{n=0}^\infty a_n w^n$ on
$\mathbb{D}$ such that $1 / (1 - \rho) < \mathcal{F}_f(\rho)$. -/
theorem exists_inv_one_sub_lt_dftMajorant {ρ : ℝ} (hρ₁ : 1 / 3 < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ),
      f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      1 / (1 - ρ) < dftMajorant a ρ := by
  obtain ⟨f, a, _, hf0, ha0, _, _, hgt⟩ :=
    exists_inv_one_sub_lt_shiftedDftMajorant (γ := 0) zero_lt_one hρ₁ hρ₂
  rw [shiftedDisk_zero] at hf0
  rw [shiftedDftMajorant_zero_gamma] at hgt
  refine ⟨f, a, hf0, fun w hw ↦ ?_, hgt⟩
  have hw0 : w ∈ shiftedDisk 0 := by rwa [shiftedDisk_zero]
  simpa using ha0 w hw0

/-! ### Counterexamples for the literal $(1 - \gamma)^n$ denominator exponent -/

/-- For every positive shift $\gamma \in (0, 1)$ and every $\rho \in (0, \min(1 / 3, 1 - \gamma))$,
the constant function $f = 1 \in \mathcal{B}(\Omega_\gamma)$ (with shifted coefficient sequence
$a_0 = 1$ and $a_k = 0$ for $k \ge 1$, evaluated at $z = \Phi(\rho) \in \Omega_\gamma$ where
$\|\gamma + (1 - \gamma) z\| = \rho \le 1 / 3$) has $(1 - \gamma)^n$-weighted series converging to
$1 / (1 - \rho / (1 - \gamma))$, which strictly exceeds $1 / (1 - \rho)$. -/
theorem hasSum_printedDftSeries_const_one_gt {γ ρ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < min (1 / 3) (1 - γ)) :
    let f : ℂ → ℂ := fun _ ↦ 1
    let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let z : ℂ := unitToShifted γ (ρ : ℂ)
    f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ shiftedDisk γ,
        HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w)) ∧
      z ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ ∧
      ρ ≤ 1 / 3 ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ n) * ρ ^ n)
        (1 / (1 - ρ / (1 - γ))) ∧
      1 / (1 - ρ) < 1 / (1 - ρ / (1 - γ)) ∧
      1 / (1 - ρ) < ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ n) * ρ ^ n := by
  have hρ_le_third : ρ ≤ 1 / 3 := (lt_min_iff.mp hρ₁).1.le
  have hρ_lt_sub : ρ < 1 - γ := (lt_min_iff.mp hρ₁).2
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hρ_lt_one : ρ < 1 := by linarith
  have hf_mem : (fun _ : ℂ ↦ (1 : ℂ)) ∈ boundedAnalyticOn (shiftedDisk γ) :=
    const_mem_boundedAnalyticOn (by simp)
  have ha_sum : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) *
        (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) 1 := fun w _ ↦ by
    simpa using hasSum_single (0 : ℕ)
      (f := fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n)
      (fun n hn ↦ by simp [hn])
  obtain ⟨hz_mem, hz_norm⟩ := unitToShifted_ofReal_mem_and_norm hγ₁ hρ₀.le hρ_lt_one
  have hq₀ : 0 ≤ ρ / (1 - γ) := div_nonneg hρ₀.le h1γ.le
  have hq₁ : ρ / (1 - γ) < 1 := (div_lt_one h1γ).mpr hρ_lt_sub
  have hprinted_sum : HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), ‖if k = 0 then (1 : ℂ) else 0‖ / (1 - γ) ^ n) * ρ ^ n)
      (1 / (1 - ρ / (1 - γ))) := by
    have hgeom : HasSum (fun n : ℕ ↦ (ρ / (1 - γ)) ^ n) (1 / (1 - ρ / (1 - γ))) := by
      simpa [one_div] using hasSum_geometric_of_lt_one hq₀ hq₁
    refine hgeom.congr_fun fun n ↦ ?_
    have hinner : ∑ k ∈ Finset.range (n + 1),
        ‖if k = 0 then (1 : ℂ) else 0‖ / (1 - γ) ^ n = 1 / (1 - γ) ^ n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [hk0]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    rw [hinner, div_pow, one_div, inv_mul_eq_div]
  have hlt_val : 1 / (1 - ρ) < 1 / (1 - ρ / (1 - γ)) := by
    have hrho_lt_q : ρ < ρ / (1 - γ) := by
      rw [lt_div_iff₀ h1γ]
      nlinarith
    exact one_div_lt_one_div_of_lt (sub_pos.mpr hq₁) (by linarith)
  refine ⟨hf_mem, ha_sum, hz_mem, hz_norm, hρ_le_third, hprinted_sum, hlt_val, ?_⟩
  rwa [hprinted_sum.tsum_eq]

/-- Explicit counterexample at $\gamma = 1 / 2$, $f = 1$, $a_0 = 1$ ($a_k = 0$ for $k \ge 1$), and
$z = -1 / 2 \in \Omega_{1 / 2}$ ($\rho = 1 / 4 \le 1 / 3$): the $(1 - \gamma)^n$-weighted series
converges to $2$, strictly exceeding $1 / (1 - 1 / 4) = 4 / 3$. -/
theorem printedTheoremThree_counterexample :
    let γ : ℝ := 1 / 2
    let f : ℂ → ℂ := fun _ : ℂ ↦ (1 : ℂ)
    let a : ℕ → ℂ := fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0
    let z : ℂ := -(1 / 2 : ℂ)
    let ρ : ℝ := 1 / 4
    (0 ≤ γ ∧ γ < 1) ∧
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ shiftedDisk γ,
        HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w)) ∧
      z ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ ∧
      ρ ≤ 1 / 3 ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ n) * ρ ^ n) 2 ∧
      1 / (1 - ρ) < ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖a k‖ / (1 - γ) ^ n) * ρ ^ n := by
  obtain ⟨hf_mem, ha_sum, hz_mem, hz_norm, hρ_le, hsum, _, hlt_tsum⟩ :=
    hasSum_printedDftSeries_const_one_gt (γ := 1 / 2) (ρ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz_eq : unitToShifted (1 / 2) ((1 / 4 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by
    rw [unitToShifted_def]
    norm_num
  have hval_eq : (1 : ℝ) / (1 - (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ))) = 2 := by norm_num
  rw [hz_eq] at hz_mem hz_norm
  rw [hval_eq] at hsum
  exact ⟨⟨by norm_num, by norm_num⟩, hf_mem, ha_sum, hz_mem, hz_norm, hρ_le, hsum, hlt_tsum⟩

end Papers.arxiv_2411_01674
