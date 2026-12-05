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

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp Bohr-Type Inequalities for the Bernardi Integral Operator on Unit and Shifted Disks

This module formalizes the Bernardi integral operator
$$\mathcal{L}_\beta f(z) = \frac{1 + \beta}{z^\beta} \int_0^z f(\eta)\,\eta^{\beta - 1}\,d\eta
  = (1 + \beta) \sum_{n=m}^\infty \frac{a_n}{\beta + n} z^n$$
on the open unit disk $\mathbb{D}$ for functions of zero order at least $m \in \mathbb{N}$ with
$\beta > -m$, its radial integral representations and pointwise norm bounds on
$\mathcal{B}(\mathbb{D})$, the real tail series
$S_\alpha(x) = \sum_{k=0}^\infty \frac{x^{k + 1}}{(k + 1) + \alpha}$ and the unique positive roots
$R(\beta), R_{\gamma, \beta}, \rho_1 \in (0, 1)$ of the associated Bernardi Bohr-radius equations,
and the sharp Bohr-type inequalities for the Bernardi majorant series on $\mathbb{D}$ and on the
shifted disks $\Omega_\gamma$.

## Main declarations

* `Papers.arxiv_2411_01674.bernardiSeries`, `Papers.arxiv_2411_01674.bernardiRadialIntegral`,
  `Papers.arxiv_2411_01674.bernardiOrderIntegral`: power-series and radial-integral
  representations of $\mathcal{L}_\beta f(z)$, proved equal on $\mathbb{D}$ in
  `Papers.arxiv_2411_01674.bernardiSeries_eq_bernardiRadialIntegral` ($\beta > 0$) and
  `Papers.arxiv_2411_01674.bernardiSeries_eq_bernardiOrderIntegral` ($\beta > -m$), with unit-disk
  norm bounds `Papers.arxiv_2411_01674.norm_bernardiNormalizedSeries_le`,
  `Papers.arxiv_2411_01674.norm_bernardiSeries_le_abs`, and
  `Papers.arxiv_2411_01674.norm_bernardiSeries_le` (plus the sign witness
  `Papers.arxiv_2411_01674.exists_norm_bernardiSeries_gt_of_lt_neg_one`).
* `Papers.arxiv_2411_01674.bernardiTailSeries`, `Papers.arxiv_2411_01674.bernardiOrderRoot`,
  `Papers.arxiv_2411_01674.bernardiShiftedUnitRoot`, `Papers.arxiv_2411_01674.bernardiRoot`: the
  strictly increasing continuous tail series
  $S_\alpha(x) = \sum_{k=0}^\infty \frac{x^{k + 1}}{(k + 1) + \alpha}$ on $[0, 1)$ tending to
  $+\infty$ as $x \to 1^-$ (`Papers.arxiv_2411_01674.tendsto_bernardiTailSeries_nhdsLT_one`),
  yielding unique roots $R(\beta), R_{\gamma, \beta}, \rho_1 \in (0, 1)$.
* `Papers.arxiv_2411_01674.bernardiOrderMajorant`, `Papers.arxiv_2411_01674.bernardiUnitMajorant`,
  `Papers.arxiv_2411_01674.shiftedBernardiMajorant`: Bernardi majorant series on $\mathbb{D}$ and
  $\Omega_\gamma$, with summability `Papers.arxiv_2411_01674.summable_bernardiOrderMajorant`,
  `Papers.arxiv_2411_01674.summable_bernardiUnitMajorant`, and
  `Papers.arxiv_2411_01674.summable_shiftedBernardiMajorant`.
* `Papers.arxiv_2411_01674.bernardiOrderMajorant_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.bernardiOrderMajorant_norm_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.exists_lt_bernardiOrderMajorant_unitDisk`: sharp $m$-th order Bernardi
  Bohr inequality on $\mathcal{B}(\mathbb{D})$ up to $R(\beta)$ and optimality of $R(\beta)$.
* `Papers.arxiv_2411_01674.bernardiUnitMajorant_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.bernardiUnitMajorant_norm_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.exists_lt_bernardiUnitMajorant_shiftedDisk_origin`: sharp
  origin-centered Bernardi Bohr inequality on $\mathcal{B}(\Omega_\gamma)$ up to
  $R_{\gamma, \beta}$ and optimality via `Papers.arxiv_2411_01674.originShiftedExtremal`.
* `Papers.arxiv_2411_01674.shiftedBernardiMajorant_le`,
  `Papers.arxiv_2411_01674.shiftedBernardiMajorant_norm_le`,
  `Papers.arxiv_2411_01674.exists_lt_shiftedBernardiMajorant`: sharp shifted-disk Bernardi Bohr
  inequality on $\mathcal{B}(\Omega_\gamma)$ up to $\rho_1$ and optimality of $\rho_1$ via
  `Papers.arxiv_2411_01674.shiftedExtremal`.

## Source correspondence

Corresponds to Section 1 (`Allu-Biswas-Mandal.tex`, lines 134--145, 153--160), Section 2
(`lines 202--207`), and Section 3 (`lines 267--292`) of `arXiv:2411.01674v1`:
* Eq. (1.3) (lines 134--136): `Papers.arxiv_2411_01674.bernardiSeries`,
  `Papers.arxiv_2411_01674.bernardiRadialIntegral`,
  `Papers.arxiv_2411_01674.bernardiOrderIntegral`,
  `Papers.arxiv_2411_01674.hasSum_bernardiOrderIntegral`,
  `Papers.arxiv_2411_01674.bernardiSeries_eq_bernardiOrderIntegral`,
  `Papers.arxiv_2411_01674.hasSum_bernardiRadialIntegral`,
  `Papers.arxiv_2411_01674.bernardiSeries_eq_bernardiRadialIntegral`.
* Lines 137--139: `Papers.arxiv_2411_01674.norm_bernardiNormalizedSeries_le`,
  `Papers.arxiv_2411_01674.norm_bernardiSeries_le_abs`,
  `Papers.arxiv_2411_01674.norm_bernardiSeries_le`,
  `Papers.arxiv_2411_01674.exists_norm_bernardiSeries_gt_of_lt_neg_one`.
* Theorem C (lines 141--145): `Papers.arxiv_2411_01674.bernardiOrderRoot`,
  `Papers.arxiv_2411_01674.bernardiOrderRoot_spec`,
  `Papers.arxiv_2411_01674.bernardiOrderMajorant_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.bernardiOrderMajorant_norm_le_of_mem_unitDisk`,
  `Papers.arxiv_2411_01674.exists_lt_bernardiOrderMajorant_unitDisk`.
* Theorem E (lines 153--159): `Papers.arxiv_2411_01674.bernardiShiftedUnitRoot`,
  `Papers.arxiv_2411_01674.bernardiShiftedUnitRoot_spec`,
  `Papers.arxiv_2411_01674.bernardiUnitMajorant_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.bernardiUnitMajorant_norm_le_of_mem_shiftedDisk_origin`,
  `Papers.arxiv_2411_01674.exists_lt_bernardiUnitMajorant_shiftedDisk_origin`.
* Theorem 2.2 (lines 203--207; proof and Eq. (3.4), lines 267--292):
  `Papers.arxiv_2411_01674.bernardiRoot`, `Papers.arxiv_2411_01674.bernardiRoot_spec`,
  `Papers.arxiv_2411_01674.shiftedBernardiMajorant_le`,
  `Papers.arxiv_2411_01674.shiftedBernardiMajorant_norm_le`,
  `Papers.arxiv_2411_01674.shiftedBernardiMajorant_shiftedExtremalCoeff`,
  `Papers.arxiv_2411_01674.exists_lt_shiftedBernardiMajorant`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2411_01674

open Complex

/-! ### Bernardi integral operator on the open unit disk -/

/-- Power-series representation
$\mathcal{L}_\beta f(z) = (1 + \beta) \sum_{k=0}^\infty \frac{a_{m + k}}{\beta + (m + k)} z^{m + k}$
of the Bernardi integral operator for functions of zero order at least $m \in \mathbb{N}$. -/
noncomputable def bernardiSeries (β : ℝ) (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  (1 + (β : ℂ)) * ∑' k : ℕ, (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k)

theorem bernardiSeries_def (β : ℝ) (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    bernardiSeries β m a z =
      (1 + (β : ℂ)) * ∑' k : ℕ, (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k) := by
  rfl

@[simp, grind =]
theorem bernardiSeries_zero_order_zero_right (β : ℝ) (a : ℕ → ℂ) :
    bernardiSeries β 0 a 0 = (1 + (β : ℂ)) * (a 0 / (β : ℂ)) := by
  rw [bernardiSeries_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- Radial parameterization
$\mathcal{L}_\beta f(z) = (1 + \beta) \int_0^1 f(t z)\,t^{\beta - 1}\,dt$
of $\frac{1 + \beta}{z^\beta} \int_0^z f(\eta)\,\eta^{\beta - 1}\,d\eta$ along $\eta = t z$
($\beta > 0$). -/
noncomputable def bernardiRadialIntegral (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 + (β : ℂ)) * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ)

theorem bernardiRadialIntegral_def (β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bernardiRadialIntegral β f z =
      (1 + (β : ℂ)) * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ) := by
  rfl

/-- Zero-order factored radial integral representation
$\mathcal{L}_\beta f(z) = (1 + \beta) z^m \int_0^1 g(t z)\,t^{m + \beta - 1}\,dt$
for $f(z) = z^m g(z)$ across the full parameter range $\beta > -m$. -/
noncomputable def bernardiOrderIntegral (β : ℝ) (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 + (β : ℂ)) * z ^ m *
    ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ)

theorem bernardiOrderIntegral_def (β : ℝ) (m : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    bernardiOrderIntegral β m g z =
      (1 + (β : ℂ)) * z ^ m *
        ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem bernardiOrderIntegral_zero (β : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    bernardiOrderIntegral β 0 g z = bernardiRadialIntegral β g z := by
  simp [bernardiOrderIntegral_def, bernardiRadialIntegral_def]

private lemma ofReal_mem_unitDisk_and_norm {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ ‖(ρ : ℂ)‖ = ρ := by
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ₀]
  exact ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; exact hρ₁), hnorm⟩

private lemma bernardi_summable_norm_mul_pow {g : ℂ → ℂ} {b : ℕ → ℂ}
    (hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ b k * w ^ k) (g w))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun k ↦ ‖b k‖ * r ^ k) := by
  let R₁ : ℝ := (1 + r) / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  have hR₁_lt : R₁ < 1 := by dsimp only [R₁]; linarith
  obtain ⟨hmem, hnorm⟩ := ofReal_mem_unitDisk_and_norm hR₁_pos.le hR₁_lt
  have hsum_R₁ : Summable (fun k ↦ ‖b k‖ * R₁ ^ k) :=
    (hb (R₁ : ℂ) hmem).summable.norm.congr fun k ↦ by rw [norm_mul, norm_pow, hnorm]
  refine hsum_R₁.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hrR₁ : r ≤ R₁ := by dsimp only [R₁]; linarith
  gcongr

private lemma intervalIntegral_ofReal_pow_mul_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * ((t ^ (α - 1) : ℝ) : ℂ)) =
      (1 : ℂ) / ((α : ℂ) + (k : ℕ)) := by
  have hgt : -1 < (k : ℝ) + α - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : 0 < (k : ℝ) + α := by positivity
  have heq : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ k * ((t ^ (α - 1) : ℝ) : ℂ))
      (fun t : ℝ ↦ ((t ^ ((k : ℝ) + α - 1) : ℝ) : ℂ)) (Set.uIoc 0 1) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    dsimp only
    rw [← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast t k, ← Real.rpow_add ht.1]
    congr 2; ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq),
    intervalIntegral.integral_ofReal, integral_rpow (Or.inl hgt)]
  have hexp : (k : ℝ) + α - 1 + 1 = (k : ℝ) + α := by ring
  rw [hexp, Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
  simp [add_comm]

private lemma hasSum_div_add_integral_rpow {α : ℝ} (hα : 0 < α) {g : ℂ → ℂ} {b : ℕ → ℂ}
    (hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ b k * w ^ k) (g w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (b k / ((α : ℂ) + (k : ℕ))) * z ^ k)
      (∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ (α - 1) : ℝ) : ℂ)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r : ℝ := ‖z‖
  have hb_sum : Summable (fun k ↦ ‖b k‖ * r ^ k) :=
    bernardi_summable_norm_mul_pow hb (norm_nonneg z) hz_lt
  let F : ℕ → ℝ → ℂ := fun k t ↦ b k * ((t : ℂ) * z) ^ k * ((t ^ (α - 1) : ℝ) : ℂ)
  let B : ℕ → ℝ → ℝ := fun k t ↦ (‖b k‖ * r ^ k) * t ^ (α - 1)
  have hF_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (F k)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun k ↦
    (((measurable_const.mul ((Complex.measurable_ofReal.mul measurable_const).pow_const k)).mul
      (Complex.measurable_ofReal.comp (measurable_id.pow_const (α - 1))))).aestronglyMeasurable
  have h_bound : ∀ k, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖F k t‖ ≤ B k t := fun k ↦ Filter.Eventually.of_forall fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htr : ‖(t : ℂ) * z‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg z]
    have hrpow_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1.le _
    dsimp only [F, B]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htr k) (norm_nonneg _))
      hrpow_nn
  have h_summable : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      Summable (fun k ↦ B k t) :=
    Filter.Eventually.of_forall fun t _ ↦ hb_sum.mul_right (t ^ (α - 1))
  have h_integrable : IntervalIntegrable (fun t ↦ ∑' k, B k t) MeasureTheory.volume 0 1 := by
    have hfun : (fun t : ℝ ↦ ∑' k, B k t) = fun t : ℝ ↦ (∑' k, ‖b k‖ * r ^ k) * t ^ (α - 1) := by
      ext t; exact tsum_mul_right
    rw [hfun]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul _
  have h_lim : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun k ↦ F k t) (g ((t : ℂ) * z) * ((t ^ (α - 1) : ℝ) : ℂ)) :=
    Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hw_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.2, mem_ball_zero_iff.mp hz, norm_nonneg z]
      exact (hb _ (mem_ball_zero_iff.mpr hw_lt)).mul_right ((t ^ (α - 1) : ℝ) : ℂ)
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    B hF_meas h_bound h_summable h_integrable h_lim
  refine hint.congr_fun fun k ↦ ?_
  have hfun : F k = fun t : ℝ ↦ (b k * z ^ k) * ((t : ℂ) ^ k * ((t ^ (α - 1) : ℝ) : ℂ)) := by
    ext t; dsimp only [F]; rw [mul_pow]; ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_ofReal_pow_mul_rpow hα k]
  ring

/-- Series-integral equivalence for the zero-order factored Bernardi integral operator across all
$m \in \mathbb{N}$ and $\beta > -m$. -/
theorem hasSum_bernardiOrderIntegral {β : ℝ} {m : ℕ} (hβ : -(m : ℝ) < β)
    {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ k) (g w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (1 + (β : ℂ)) * (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k))
      (bernardiOrderIntegral β m g z) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  rw [bernardiOrderIntegral_def]
  refine ((hasSum_div_add_integral_rpow hα hg hz).mul_left ((1 + (β : ℂ)) * z ^ m)).congr_fun
    fun k ↦ ?_
  have hden : (((m : ℝ) + β : ℝ) : ℂ) + (k : ℕ) = (β : ℂ) + (m + k : ℕ) := by push_cast; ring
  rw [hden, pow_add]; ring

/-- Equality `bernardiSeries β m a z = bernardiOrderIntegral β m g z` on $\mathbb{D}$ for all
$m \in \mathbb{N}$ and $\beta > -m$. -/
theorem bernardiSeries_eq_bernardiOrderIntegral {β : ℝ} {m : ℕ} (hβ : -(m : ℝ) < β)
    {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ k) (g w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bernardiSeries β m a z = bernardiOrderIntegral β m g z := by
  have hα : 0 < (m : ℝ) + β := by linarith
  rw [bernardiSeries_def, bernardiOrderIntegral_def]
  have hcore : HasSum (fun k : ℕ ↦ (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k))
      (z ^ m * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ)) := by
    refine ((hasSum_div_add_integral_rpow hα hg hz).mul_left (z ^ m)).congr_fun fun k ↦ ?_
    have hden : (((m : ℝ) + β : ℝ) : ℂ) + (k : ℕ) = (β : ℂ) + (m + k : ℕ) := by push_cast; ring
    rw [hden, pow_add]; ring
  rw [hcore.tsum_eq, mul_assoc]

/-- Series-integral equivalence for `bernardiRadialIntegral` when $\beta > 0$ and
$f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$. -/
theorem hasSum_bernardiRadialIntegral {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (1 + (β : ℂ)) * (a n / ((β : ℂ) + (n : ℕ))) * z ^ n)
      (bernardiRadialIntegral β f z) := by
  simpa using hasSum_bernardiOrderIntegral (m := 0) (by simpa using hβ) (by simpa using ha) hz

/-- Equality `bernardiSeries β m a z = bernardiRadialIntegral β f z` on $\mathbb{D}$ for every
$m \in \mathbb{N}$ whenever $\beta > 0$ and $f(w) = \sum_{k=0}^\infty a_{m+k} w^{m+k}$ on
$\mathbb{D}$. -/
theorem bernardiSeries_eq_bernardiRadialIntegral {β : ℝ} (hβ : 0 < β) {m : ℕ}
    {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bernardiSeries β m a z = bernardiRadialIntegral β f z := by
  let b : ℕ → ℂ := fun n ↦ if n < m then 0 else a n
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ b n * w ^ n) (f w) := by
    intro w hw
    rw [← hasSum_nat_add_iff' m]
    have hinit : ∑ j ∈ Finset.range m, b j * w ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
    rw [hinit, sub_zero]
    refine (ha w hw).congr_fun fun k ↦ ?_
    have hnot : ¬ (m + k < m) := by omega
    rw [add_comm k m]; simp only [b, hnot, ↓reduceIte]
  have h0 := bernardiSeries_eq_bernardiOrderIntegral (m := 0) (by simpa using hβ)
    (a := b) (by simpa using hb) hz
  rw [bernardiOrderIntegral_zero] at h0
  rw [← h0, bernardiSeries_def, bernardiSeries_def]
  congr 1
  have hsum_b : Summable (fun n : ℕ ↦ (b n / ((β : ℂ) + (n : ℕ))) * z ^ n) :=
    (hasSum_div_add_integral_rpow hβ hb hz).summable
  have htail := (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ (b n / ((β : ℂ) + (n : ℕ))) * z ^ n) m).mpr hsum_b.hasSum
  have hinit0 : ∑ j ∈ Finset.range m, (b j / ((β : ℂ) + (j : ℕ))) * z ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
  rw [hinit0, sub_zero] at htail
  have htail' : HasSum (fun k : ℕ ↦ (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k))
      (∑' n : ℕ, (b n / ((β : ℂ) + (n : ℕ))) * z ^ n) := by
    refine htail.congr_fun fun k ↦ ?_
    have hnot : ¬ (m + k < m) := by omega
    rw [add_comm k m]; simp only [b, hnot, ↓reduceIte]
  simpa only [zero_add] using htail'.tsum_eq

/-- Sharp pointwise norm bound
$\left\|\sum_{k=0}^\infty \frac{a_{m + k}}{\beta + (m + k)} z^{m + k}\right\| \le
\frac{\rho^m}{m + \beta}$ for $f \in \mathcal{B}(\mathbb{D})$ of zero order at least $m$,
$\beta > -m$, and $z \in \mathbb{D}$ with $\|z\| = \rho$. -/
theorem norm_bernardiNormalizedSeries_le {β : ℝ} {m : ℕ} (hβ : -(m : ℝ) < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {z : ℂ} {ρ : ℝ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = ρ) :
    ‖∑' k : ℕ, (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k)‖ ≤
      ρ ^ m / ((m : ℝ) + β) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  obtain ⟨hg_mem, hg_sum, _, _⟩ := zero_order_factorization hf ha
  set g : ℂ → ℂ := fun w ↦ ∑' k, a (m + k) * w ^ k
  have hrep : HasSum (fun k : ℕ ↦ (a (m + k) / ((β : ℂ) + (m + k : ℕ))) * z ^ (m + k))
      (z ^ m * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ)) := by
    refine ((hasSum_div_add_integral_rpow hα hg_sum hz_mem).mul_left (z ^ m)).congr_fun fun k ↦ ?_
    have hden : (((m : ℝ) + β : ℝ) : ℂ) + (k : ℕ) = (β : ℂ) + (m + k : ℕ) := by push_cast; ring
    rw [hden, pow_add]; ring
  rw [hrep.tsum_eq, norm_mul, norm_pow, hz]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_mem
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ)‖ ≤ t ^ ((m : ℝ) + β - 1) := by
    intro t ht
    have htz_mem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg z]
    have hg_le : ‖g ((t : ℂ) * z)‖ ≤ 1 := norm_le_one_of_mem_boundedAnalyticOn hg_mem htz_mem
    have hrpow_nn : 0 ≤ t ^ ((m : ℝ) + β - 1) := Real.rpow_nonneg ht.1.le _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_of_le_one_left hrpow_nn hg_le
  have hint_le : ‖∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) * ((t ^ ((m : ℝ) + β - 1) : ℝ) : ℂ)‖ ≤
      ∫ t in (0 : ℝ)..1, t ^ ((m : ℝ) + β - 1) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hbound)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (m : ℝ) + β - 1))
  have hint_val : (∫ t in (0 : ℝ)..1, t ^ ((m : ℝ) + β - 1)) = 1 / ((m : ℝ) + β) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < (m : ℝ) + β - 1))]
    have hexp : (m : ℝ) + β - 1 + 1 = (m : ℝ) + β := by ring
    rw [hexp, Real.one_rpow, Real.zero_rpow hα.ne', sub_zero]
  rw [hint_val] at hint_le
  have hρ₀ : 0 ≤ ρ := hz ▸ norm_nonneg z
  exact (mul_le_mul_of_nonneg_left hint_le (pow_nonneg hρ₀ m)).trans_eq (mul_one_div _ _)

/-- Pointwise norm bound $\|\mathcal{L}_\beta f(z)\| \le |1 + \beta| \frac{\rho^m}{m + \beta}$ on
$\mathcal{B}(\mathbb{D})$ across all $\beta > -m$. -/
theorem norm_bernardiSeries_le_abs {β : ℝ} {m : ℕ} (hβ : -(m : ℝ) < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {z : ℂ} {ρ : ℝ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = ρ) :
    ‖bernardiSeries β m a z‖ ≤ |1 + β| * (ρ ^ m / ((m : ℝ) + β)) := by
  rw [bernardiSeries_def, norm_mul,
    show (1 : ℂ) + (β : ℂ) = ((1 + β : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_bernardiNormalizedSeries_le hβ hf ha hz_mem hz) (abs_nonneg _)

/-- Pointwise norm bound $\|\mathcal{L}_\beta f(z)\| \le (1 + \beta) \frac{\rho^m}{m + \beta}$ on
$\mathcal{B}(\mathbb{D})$ whenever $\beta \ge -1$ and $\beta > -m$. -/
theorem norm_bernardiSeries_le {β : ℝ} {m : ℕ} (hβ : -(m : ℝ) < β) (hβ₁ : -1 ≤ β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {z : ℂ} {ρ : ℝ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = ρ) :
    ‖bernardiSeries β m a z‖ ≤ (1 + β) * (ρ ^ m / ((m : ℝ) + β)) := by
  have habs : |1 + β| = 1 + β := abs_of_nonneg (by linarith)
  simpa only [habs] using norm_bernardiSeries_le_abs hβ hf ha hz_mem hz

/-- Witness showing that when $-m < \beta < -1$ and $\rho \in (0, 1)$, the un-absoluted quantity
$(1 + \beta) \frac{\rho^m}{m + \beta}$ is strictly negative whereas $\|\mathcal{L}_\beta f(z)\| \ge
0$ for $f(w) = w^m \in \mathcal{B}(\mathbb{D})$ at $z = \rho$. -/
theorem exists_norm_bernardiSeries_gt_of_lt_neg_one {m : ℕ} {β ρ : ℝ}
    (hβ : -(m : ℝ) < β) (hβ₁ : β < -1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      (1 + β) * (ρ ^ m / ((m : ℝ) + β)) < ‖bernardiSeries β m a z‖ := by
  let f : ℂ → ℂ := fun w ↦ w ^ m
  let a : ℕ → ℂ := fun n ↦ if n = m then 1 else 0
  have hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) := by
    rw [mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball]
    exact ⟨differentiableOn_id.pow m, fun w hw ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le⟩
  have ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w) := by
    intro w _
    have h0 := hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ a (m + k) * w ^ (m + k)) fun k hk ↦ by
      have hne : m + k ≠ m := by omega
      simp only [a, hne, ↓reduceIte, zero_mul]
    simpa only [a, f, Nat.add_zero, ↓reduceIte, one_mul] using h0
  obtain ⟨hz_mem, hz_norm⟩ := ofReal_mem_unitDisk_and_norm hρ₀.le hρ₁
  refine ⟨f, a, (ρ : ℂ), hf, ha, hz_mem, hz_norm, ?_⟩
  have hneg : (1 + β) * (ρ ^ m / ((m : ℝ) + β)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (div_pos (pow_pos hρ₀ m) (by linarith))
  exact hneg.trans_le (norm_nonneg _)

/-! ### Bernardi tail series and Bohr-radius root equations -/

/-- Auxiliary real power series $S_\alpha(x) = \sum_{k=0}^\infty \frac{x^{k + 1}}{(k + 1) + \alpha}$
governing the Bernardi Bohr radii on unit and shifted disks. -/
noncomputable def bernardiTailSeries (α x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ (k + 1) / ((k + 1 : ℕ) + α)

theorem bernardiTailSeries_def (α x : ℝ) :
    bernardiTailSeries α x = ∑' k : ℕ, x ^ (k + 1) / ((k + 1 : ℕ) + α) := by
  rfl

@[simp, grind =]
theorem bernardiTailSeries_zero_right (α : ℝ) : bernardiTailSeries α 0 = 0 := by
  simp [bernardiTailSeries_def]

/-- Summability of `bernardiTailSeries α x` whenever $\alpha > 0$ and $|x| < 1$. -/
theorem summable_bernardiTailSeries {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) + α)) := by
  have hgeom : Summable (fun k : ℕ ↦ |x| * |x| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |x|
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hden : 1 ≤ ((k + 1 : ℕ) : ℝ) + α := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) + α := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden_pos, pow_succ, mul_comm (|x| ^ k)]
  exact div_le_self (by positivity) hden

/-- Nonnegativity `0 ≤ bernardiTailSeries α x` for $\alpha > 0$ and $x \ge 0$. -/
theorem bernardiTailSeries_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ bernardiTailSeries α x := by
  rw [bernardiTailSeries_def]
  refine tsum_nonneg fun k ↦ div_nonneg (pow_nonneg hx _) ?_
  have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Strict monotonicity of `bernardiTailSeries α` on $[0, 1)$ for $\alpha > 0$. -/
theorem strictMonoOn_bernardiTailSeries {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (bernardiTailSeries α) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hsx := summable_bernardiTailSeries hα (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hsy := summable_bernardiTailSeries hα (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)
  have hnn : ∀ k : ℕ,
      0 ≤ y ^ (k + 1) / ((k + 1 : ℕ) + α) - x ^ (k + 1) / ((k + 1 : ℕ) + α) := fun k ↦
    sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le _) (by positivity))
  have hle0 := (hsy.sub hsx).le_tsum 0 fun k _ ↦ hnn k
  rw [hsy.tsum_sub hsx, ← bernardiTailSeries_def, ← bernardiTailSeries_def] at hle0
  have hd0 : 0 < y ^ 1 / (((0 + 1 : ℕ) : ℝ) + α) - x ^ 1 / (((0 + 1 : ℕ) : ℝ) + α) := by
    rw [pow_one, pow_one, ← sub_div]
    exact div_pos (sub_pos.mpr hxy) (by positivity)
  linarith

/-- Continuity of `bernardiTailSeries α` at every $x \in (-1, 1)$ for $\alpha > 0$. -/
theorem continuousAt_bernardiTailSeries {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    ContinuousAt (bernardiTailSeries α) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hr₁ : r < 1 := by dsimp only [r]; linarith
  have hx_lt_r : |x| < r := by dsimp only [r]; linarith
  have hcont_on : ContinuousOn (bernardiTailSeries α) (Metric.closedBall (0 : ℝ) r) := by
    have hfun : bernardiTailSeries α =
        fun y : ℝ ↦ ∑' k : ℕ, y ^ (k + 1) / ((k + 1 : ℕ) + α) := by ext y; rfl
    rw [hfun]
    refine continuousOn_tsum
      (fun k ↦ ((continuous_pow (k + 1)).div_const (((k + 1 : ℕ) : ℝ) + α)).continuousOn)
      ((summable_geometric_of_lt_one hr₀ hr₁).mul_left r) fun k y hy ↦ ?_
    have hy_le : |y| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
    have hden : 1 ≤ ((k + 1 : ℕ) : ℝ) + α := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) + α := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden_pos]
    calc
      |y| ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α) ≤ |y| ^ (k + 1) := div_le_self (by positivity) hden
      _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg y) hy_le (k + 1)
      _ = r * r ^ k := by rw [pow_succ, mul_comm]
  exact hcont_on.continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, Real.dist_eq] using hx_lt_r))

/-- Continuity of `bernardiTailSeries α` on $[0, 1)$ for $\alpha > 0$. -/
theorem continuousOn_bernardiTailSeries {α : ℝ} (hα : 0 < α) :
    ContinuousOn (bernardiTailSeries α) (Set.Ico 0 1) := fun x hx ↦
  (continuousAt_bernardiTailSeries hα (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).continuousWithinAt

/-- Divergence of `bernardiTailSeries α x` to $+\infty$ as $x \to 1^-$ for $\alpha > 0$. -/
theorem tendsto_bernardiTailSeries_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (bernardiTailSeries α) (𝓝[<] 1) Filter.atTop := by
  have hnot_sum : ¬ Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + α)) := by
    intro hsum
    have hsum' : Summable (fun k : ℕ ↦ 1 / |(k : ℝ) + (1 + α)| ^ (1 : ℝ)) :=
      hsum.congr fun k ↦ by
        rw [abs_of_pos (by positivity : 0 < (k : ℝ) + (1 + α)), Real.rpow_one]; push_cast; ring_nf
    linarith [(Real.summable_one_div_nat_add_rpow (1 + α) 1).mp hsum']
  have hpart := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ by positivity).mp hnot_sum
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hpart (B + 1)).exists
  let P : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α)
  have hP_cont : Continuous P := by fun_prop
  have hP1 : B < P 1 := by
    have h1 : P 1 = ∑ k ∈ Finset.range N, 1 / (((k + 1 : ℕ) : ℝ) + α) := by dsimp only [P]; simp
    linarith
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
    hP_cont.continuousWithinAt.eventually (lt_mem_nhds hP1)] with x hx_Ioo hBx
  have hsx := summable_bernardiTailSeries hα (abs_lt.mpr ⟨by linarith [hx_Ioo.1], hx_Ioo.2⟩)
  refine hBx.le.trans ?_
  rw [bernardiTailSeries_def]
  exact hsx.sum_le_tsum (Finset.range N) fun k _ ↦
    div_nonneg (pow_nonneg hx_Ioo.1.le _) (by positivity)

/-- For every $\alpha > 0$ and $c > 0$, there exists a unique $x \in (0, 1)$ satisfying
`bernardiTailSeries α x = c`. -/
theorem existsUnique_bernardiTailSeries_eq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ bernardiTailSeries α x = c := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 ∧ c < bernardiTailSeries α r := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
      (tendsto_bernardiTailSeries_nhdsLT_one hα).eventually (Filter.eventually_gt_atTop c)]
      with r hr1 hr2 using ⟨hr1, hr2⟩
  obtain ⟨r, hr_mem, hcr⟩ := hev.exists
  have hcont : ContinuousOn (bernardiTailSeries α) (Set.Icc 0 r) :=
    (continuousOn_bernardiTailSeries hα).mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt hr_mem.2⟩
  obtain ⟨x, hx_Ioo, hx_eq⟩ := intermediate_value_Ioo hr_mem.1.le hcont
    (by rw [bernardiTailSeries_zero_right]; exact ⟨hc, hcr⟩)
  have hx_mem : x ∈ Set.Ioo 0 1 := ⟨hx_Ioo.1, hx_Ioo.2.trans hr_mem.2⟩
  refine ⟨x, ⟨hx_mem, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_bernardiTailSeries hα).injOn
    ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hx_mem.1.le, hx_mem.2⟩ (hy_eq.trans hx_eq.symm)

private noncomputable def bernardiGenRoot (α c : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < c then (existsUnique_bernardiTailSeries_eq h.1 h.2).choose else 0

private lemma bernardiGenRoot_mem_Ioo {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    bernardiGenRoot α c ∈ Set.Ioo 0 1 := by
  have h : 0 < α ∧ 0 < c := ⟨hα, hc⟩
  simp only [bernardiGenRoot, h]
  exact (existsUnique_bernardiTailSeries_eq hα hc).choose_spec.1.1

private lemma bernardiTailSeries_bernardiGenRoot {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    bernardiTailSeries α (bernardiGenRoot α c) = c := by
  have h : 0 < α ∧ 0 < c := ⟨hα, hc⟩
  simp only [bernardiGenRoot, h]
  exact (existsUnique_bernardiTailSeries_eq hα hc).choose_spec.1.2

private lemma bernardiGenRoot_unique {α c x : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hx : x ∈ Set.Ioo 0 1) (heq : bernardiTailSeries α x = c) :
    x = bernardiGenRoot α c := by
  have h : 0 < α ∧ 0 < c := ⟨hα, hc⟩
  simp only [bernardiGenRoot, h]
  exact (existsUnique_bernardiTailSeries_eq hα hc).choose_spec.2 x ⟨hx, heq⟩

private lemma bernardiTailSeries_le_of_le_bernardiGenRoot {α c ρ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiGenRoot α c) :
    bernardiTailSeries α ρ ≤ c := by
  have hr := bernardiGenRoot_mem_Ioo hα hc
  rw [← bernardiTailSeries_bernardiGenRoot hα hc]
  exact (strictMonoOn_bernardiTailSeries hα).monotoneOn
    ⟨hρ₀, lt_of_le_of_lt hρ hr.2⟩ ⟨hr.1.le, hr.2⟩ hρ

private lemma lt_bernardiTailSeries_of_bernardiGenRoot_lt {α c ρ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hρ₁ : bernardiGenRoot α c < ρ) (hρ₂ : ρ < 1) :
    c < bernardiTailSeries α ρ := by
  have hr := bernardiGenRoot_mem_Ioo hα hc
  rw [← bernardiTailSeries_bernardiGenRoot hα hc]
  exact strictMonoOn_bernardiTailSeries hα ⟨hr.1.le, hr.2⟩ ⟨(hr.1.trans hρ₁).le, hρ₂⟩ hρ₁

/-- The $m$-th order unit-disk Bernardi Bohr radius $R(\beta) \in (0, 1)$ for $\beta > -m$, defined
as the unique root in $(0, 1)$ of
$\frac{x^m}{m + \beta} - 2 \sum_{k=0}^\infty \frac{x^{m + 1 + k}}{(m + 1 + k) + \beta} = 0$
(and $0$ when $\beta \le -m$). -/
noncomputable def bernardiOrderRoot (m : ℕ) (β : ℝ) : ℝ :=
  bernardiGenRoot ((m : ℝ) + β) (1 / (2 * ((m : ℝ) + β)))

theorem bernardiOrderRoot_def (m : ℕ) (β : ℝ) :
    bernardiOrderRoot m β =
      if h : 0 < (m : ℝ) + β ∧ 0 < 1 / (2 * ((m : ℝ) + β)) then
        (existsUnique_bernardiTailSeries_eq h.1 h.2).choose
      else 0 := by
  rfl

/-- The origin-centered shifted-disk Bernardi Bohr radius $R_{\gamma, \beta} \in (0, 1)$ for
$\gamma > -1$ and $\beta > 0$, defined as the unique root in $(0, 1)$ of
$\frac{1}{\beta} = \frac{2}{1 + \gamma} \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta}$
(and $0$ outside $\gamma > -1, \beta > 0$). -/
noncomputable def bernardiShiftedUnitRoot (γ β : ℝ) : ℝ :=
  if -1 < γ then bernardiGenRoot β ((1 + γ) / (2 * β)) else 0

theorem bernardiShiftedUnitRoot_def (γ β : ℝ) :
    bernardiShiftedUnitRoot γ β =
      if -1 < γ then
        if h : 0 < β ∧ 0 < (1 + γ) / (2 * β) then
          (existsUnique_bernardiTailSeries_eq h.1 h.2).choose
        else 0
      else 0 := by
  rfl

/-- The shifted-series Bernardi Bohr radius $\rho_1 \in (0, 1)$ for $\beta > 0$, defined as the
unique root in $(0, 1)$ of
$\frac{1}{\beta} - 2 \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta} = 0$
(and $0$ when $\beta \le 0$). -/
noncomputable def bernardiRoot (β : ℝ) : ℝ :=
  bernardiGenRoot β (1 / (2 * β))

theorem bernardiRoot_def (β : ℝ) :
    bernardiRoot β =
      if h : 0 < β ∧ 0 < 1 / (2 * β) then
        (existsUnique_bernardiTailSeries_eq h.1 h.2).choose
      else 0 := by
  rfl

@[simp, grind =]
theorem bernardiOrderRoot_zero (β : ℝ) : bernardiOrderRoot 0 β = bernardiRoot β := by
  simp [bernardiOrderRoot, bernardiRoot]

@[simp, grind =]
theorem bernardiShiftedUnitRoot_zero_left (β : ℝ) :
    bernardiShiftedUnitRoot 0 β = bernardiRoot β := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  simp [bernardiShiftedUnitRoot, bernardiRoot, hneg]

private lemma tsum_pow_order_shift_eq (m : ℕ) (β x : ℝ) :
    (∑' k : ℕ, x ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β)) =
      x ^ m * bernardiTailSeries ((m : ℝ) + β) x := by
  rw [bernardiTailSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpow : x ^ (m + 1 + k) = x ^ m * x ^ (k + 1) := by
    rw [show m + 1 + k = m + (k + 1) by omega, pow_add]
  have hden : ((m + 1 + k : ℕ) : ℝ) + β = ((k + 1 : ℕ) : ℝ) + ((m : ℝ) + β) := by push_cast; ring
  rw [hpow, hden, mul_div_assoc]

/-- For $\beta > -m$, `bernardiOrderRoot m β` lies strictly between $0$ and $1$. -/
theorem bernardiOrderRoot_mem_Ioo {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    bernardiOrderRoot m β ∈ Set.Ioo 0 1 := by
  have hα : 0 < (m : ℝ) + β := by linarith
  exact bernardiGenRoot_mem_Ioo hα (div_pos one_pos (by positivity))

/-- Positivity $0 < R(\beta)$ for $\beta > -m$. -/
theorem bernardiOrderRoot_pos {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    0 < bernardiOrderRoot m β := (bernardiOrderRoot_mem_Ioo hβ).1

/-- Upper bound $R(\beta) < 1$ for $\beta > -m$. -/
theorem bernardiOrderRoot_lt_one {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    bernardiOrderRoot m β < 1 := (bernardiOrderRoot_mem_Ioo hβ).2

/-- Tail-series evaluation at `bernardiOrderRoot m β` for $\beta > -m$. -/
theorem bernardiTailSeries_bernardiOrderRoot {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    bernardiTailSeries ((m : ℝ) + β) (bernardiOrderRoot m β) = 1 / (2 * ((m : ℝ) + β)) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  exact bernardiTailSeries_bernardiGenRoot hα (div_pos one_pos (by positivity))

/-- Defining equation
$\frac{R(\beta)^m}{m + \beta} - 2 \sum_{k=0}^\infty \frac{R(\beta)^{m + 1 + k}}{(m + 1 + k) + \beta}
= 0$ for $\beta > -m$. -/
theorem bernardiOrderRoot_spec {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    (bernardiOrderRoot m β) ^ m / ((m : ℝ) + β) -
      2 * ∑' k : ℕ, (bernardiOrderRoot m β) ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β) = 0 := by
  have hα : 0 < (m : ℝ) + β := by linarith
  rw [tsum_pow_order_shift_eq, bernardiTailSeries_bernardiOrderRoot hβ]
  field_simp [hα.ne']; ring

/-- Uniqueness of `bernardiOrderRoot m β` in $(0, 1)$ for $\beta > -m$. -/
theorem bernardiOrderRoot_unique {m : ℕ} {β x : ℝ} (hβ : -(m : ℝ) < β) (hx : x ∈ Set.Ioo 0 1)
    (heq : x ^ m / ((m : ℝ) + β) -
      2 * ∑' k : ℕ, x ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β) = 0) :
    x = bernardiOrderRoot m β := by
  have hα : 0 < (m : ℝ) + β := by linarith
  have hxm : 0 < x ^ m := pow_pos hx.1 m
  rw [tsum_pow_order_shift_eq] at heq
  have hfac : x ^ m * (1 / ((m : ℝ) + β) - 2 * bernardiTailSeries ((m : ℝ) + β) x) = 0 := by
    linarith [show x ^ m / ((m : ℝ) + β) = x ^ m * (1 / ((m : ℝ) + β)) by ring]
  have hinner := (mul_eq_zero.mp hfac).resolve_left hxm.ne'
  have htail : bernardiTailSeries ((m : ℝ) + β) x = 1 / (2 * ((m : ℝ) + β)) := by
    field_simp [hα.ne'] at hinner ⊢; linarith
  exact bernardiGenRoot_unique hα (div_pos one_pos (by positivity)) hx htail

/-- Existence and uniqueness of a root in $(0, 1)$ of
$\frac{x^m}{m + \beta} - 2 \sum_{k=0}^\infty \frac{x^{m + 1 + k}}{(m + 1 + k) + \beta} = 0$ for
$\beta > -m$. -/
theorem existsUnique_bernardiOrderRoot {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧
      x ^ m / ((m : ℝ) + β) -
        2 * ∑' k : ℕ, x ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β) = 0 :=
  ⟨bernardiOrderRoot m β, ⟨bernardiOrderRoot_mem_Ioo hβ, bernardiOrderRoot_spec hβ⟩,
    fun _ hx ↦ bernardiOrderRoot_unique hβ hx.1 hx.2⟩

/-- Sign inequality $2 \sum_{k=0}^\infty \frac{\rho^{m + 1 + k}}{(m + 1 + k) + \beta} \le
\frac{\rho^m}{m + \beta}$ on $[0, R(\beta)]$ for $\beta > -m$. -/
theorem two_mul_tsum_le_of_le_bernardiOrderRoot {m : ℕ} {β ρ : ℝ} (hβ : -(m : ℝ) < β)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiOrderRoot m β) :
    2 * (∑' k : ℕ, ρ ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β)) ≤ ρ ^ m / ((m : ℝ) + β) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  have hle := bernardiTailSeries_le_of_le_bernardiGenRoot hα
    (div_pos one_pos (by positivity)) hρ₀ hρ
  have h2le : 2 * bernardiTailSeries ((m : ℝ) + β) ρ ≤ 1 / ((m : ℝ) + β) := by
    have : 2 * (1 / (2 * ((m : ℝ) + β))) = 1 / ((m : ℝ) + β) := by field_simp [hα.ne']
    linarith
  rw [tsum_pow_order_shift_eq, show 2 * (ρ ^ m * bernardiTailSeries ((m : ℝ) + β) ρ) =
    ρ ^ m * (2 * bernardiTailSeries ((m : ℝ) + β) ρ) by ring]
  exact (mul_le_mul_of_nonneg_left h2le (pow_nonneg hρ₀ m)).trans_eq (mul_one_div _ _)

/-- Strict sign reversal $\frac{\rho^m}{m + \beta} < 2 \sum_{k=0}^\infty
\frac{\rho^{m + 1 + k}}{(m + 1 + k) + \beta}$ on $(R(\beta), 1)$ for $\beta > -m$. -/
theorem lt_two_mul_tsum_of_bernardiOrderRoot_lt {m : ℕ} {β ρ : ℝ} (hβ : -(m : ℝ) < β)
    (hρ₁ : bernardiOrderRoot m β < ρ) (hρ₂ : ρ < 1) :
    ρ ^ m / ((m : ℝ) + β) < 2 * ∑' k : ℕ, ρ ^ (m + 1 + k) / ((m + 1 + k : ℕ) + β) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  have hρ_pos : 0 < ρ := (bernardiOrderRoot_pos hβ).trans hρ₁
  have hlt := lt_bernardiTailSeries_of_bernardiGenRoot_lt hα
    (div_pos one_pos (by positivity)) hρ₁ hρ₂
  have h2lt : 1 / ((m : ℝ) + β) < 2 * bernardiTailSeries ((m : ℝ) + β) ρ := by
    have : 2 * (1 / (2 * ((m : ℝ) + β))) = 1 / ((m : ℝ) + β) := by field_simp [hα.ne']
    linarith
  rw [tsum_pow_order_shift_eq, show ρ ^ m / ((m : ℝ) + β) = ρ ^ m * (1 / ((m : ℝ) + β)) from
    (mul_one_div _ _).symm]
  exact (mul_lt_mul_of_pos_left h2lt (pow_pos hρ_pos m)).trans_eq (by ring)

/-- For $\gamma > -1$ and $\beta > 0$, `bernardiShiftedUnitRoot γ β` lies in $(0, 1)$. -/
theorem bernardiShiftedUnitRoot_mem_Ioo {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    bernardiShiftedUnitRoot γ β ∈ Set.Ioo 0 1 := by
  simp only [bernardiShiftedUnitRoot, hγ, ↓reduceIte]
  exact bernardiGenRoot_mem_Ioo hβ (div_pos (by linarith) (by positivity))

/-- Positivity $0 < R_{\gamma, \beta}$ for $\gamma > -1$ and $\beta > 0$. -/
theorem bernardiShiftedUnitRoot_pos {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    0 < bernardiShiftedUnitRoot γ β := (bernardiShiftedUnitRoot_mem_Ioo hγ hβ).1

/-- Upper bound $R_{\gamma, \beta} < 1$ for $\gamma > -1$ and $\beta > 0$. -/
theorem bernardiShiftedUnitRoot_lt_one {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    bernardiShiftedUnitRoot γ β < 1 := (bernardiShiftedUnitRoot_mem_Ioo hγ hβ).2

/-- Tail-series evaluation at `bernardiShiftedUnitRoot γ β` for $\gamma > -1$ and $\beta > 0$. -/
theorem bernardiTailSeries_bernardiShiftedUnitRoot {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    bernardiTailSeries β (bernardiShiftedUnitRoot γ β) = (1 + γ) / (2 * β) := by
  simp only [bernardiShiftedUnitRoot, hγ, ↓reduceIte]
  exact bernardiTailSeries_bernardiGenRoot hβ (div_pos (by linarith) (by positivity))

/-- Defining equation
$\frac{1}{\beta} = \frac{2}{1 + \gamma} \sum_{k=0}^\infty
\frac{R_{\gamma, \beta}^{k + 1}}{(k + 1) + \beta}$ for $\gamma > -1$ and $\beta > 0$. -/
theorem bernardiShiftedUnitRoot_spec {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    1 / β = (2 / (1 + γ)) *
      ∑' k : ℕ, (bernardiShiftedUnitRoot γ β) ^ (k + 1) / ((k + 1 : ℕ) + β) := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [← bernardiTailSeries_def, bernardiTailSeries_bernardiShiftedUnitRoot hγ hβ]
  field_simp [h1γ.ne', hβ.ne']

/-- Uniqueness of `bernardiShiftedUnitRoot γ β` in $(0, 1)$ for $\gamma > -1$ and $\beta > 0$. -/
theorem bernardiShiftedUnitRoot_unique {γ β ρ : ℝ} (hγ : -1 < γ) (hβ : 0 < β)
    (hρ : ρ ∈ Set.Ioo 0 1)
    (heq : 1 / β = (2 / (1 + γ)) * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β)) :
    ρ = bernardiShiftedUnitRoot γ β := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [← bernardiTailSeries_def] at heq
  have htail : bernardiTailSeries β ρ = (1 + γ) / (2 * β) := by
    field_simp [h1γ.ne', hβ.ne'] at heq ⊢; linarith
  simp only [bernardiShiftedUnitRoot, hγ, ↓reduceIte]
  exact bernardiGenRoot_unique hβ (div_pos h1γ (by positivity)) hρ htail

/-- Existence and uniqueness of a root in $(0, 1)$ of
$\frac{1}{\beta} = \frac{2}{1 + \gamma} \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta}$
for $\gamma > -1$ and $\beta > 0$. -/
theorem existsUnique_bernardiShiftedUnitRoot {γ β : ℝ} (hγ : -1 < γ) (hβ : 0 < β) :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧
      1 / β = (2 / (1 + γ)) * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β) :=
  ⟨bernardiShiftedUnitRoot γ β,
    ⟨bernardiShiftedUnitRoot_mem_Ioo hγ hβ, bernardiShiftedUnitRoot_spec hγ hβ⟩,
    fun _ hρ ↦ bernardiShiftedUnitRoot_unique hγ hβ hρ.1 hρ.2⟩

/-- Sign inequality on $[0, R_{\gamma, \beta}]$ for $\gamma > -1$ and $\beta > 0$. -/
theorem mul_tsum_le_of_le_bernardiShiftedUnitRoot {γ β ρ : ℝ} (hγ : -1 < γ) (hβ : 0 < β)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiShiftedUnitRoot γ β) :
    (2 / (1 + γ)) * (∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β)) ≤ 1 / β := by
  have h1γ : 0 < 1 + γ := by linarith
  simp only [bernardiShiftedUnitRoot, hγ, ↓reduceIte] at hρ
  have hle := bernardiTailSeries_le_of_le_bernardiGenRoot hβ (div_pos h1γ (by positivity)) hρ₀ hρ
  rw [← bernardiTailSeries_def]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [h1γ.ne', hβ.ne'])

/-- Strict sign reversal on $(R_{\gamma, \beta}, 1)$ for $\gamma > -1$ and $\beta > 0$. -/
theorem one_div_lt_mul_tsum_of_bernardiShiftedUnitRoot_lt {γ β ρ : ℝ} (hγ : -1 < γ) (hβ : 0 < β)
    (hρ₁ : bernardiShiftedUnitRoot γ β < ρ) (hρ₂ : ρ < 1) :
    1 / β < (2 / (1 + γ)) * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β) := by
  have h1γ : 0 < 1 + γ := by linarith
  simp only [bernardiShiftedUnitRoot, hγ, ↓reduceIte] at hρ₁
  have hlt := lt_bernardiTailSeries_of_bernardiGenRoot_lt hβ (div_pos h1γ (by positivity)) hρ₁ hρ₂
  rw [← bernardiTailSeries_def,
    show 1 / β = (2 / (1 + γ)) * ((1 + γ) / (2 * β)) by field_simp [h1γ.ne', hβ.ne']]
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- For $\beta > 0$, `bernardiRoot β` lies strictly between $0$ and $1$. -/
theorem bernardiRoot_mem_Ioo {β : ℝ} (hβ : 0 < β) : bernardiRoot β ∈ Set.Ioo 0 1 :=
  bernardiGenRoot_mem_Ioo hβ (div_pos one_pos (by positivity))

/-- Positivity $0 < \rho_1$ for $\beta > 0$. -/
theorem bernardiRoot_pos {β : ℝ} (hβ : 0 < β) : 0 < bernardiRoot β := (bernardiRoot_mem_Ioo hβ).1

/-- Upper bound $\rho_1 < 1$ for $\beta > 0$. -/
theorem bernardiRoot_lt_one {β : ℝ} (hβ : 0 < β) : bernardiRoot β < 1 := (bernardiRoot_mem_Ioo hβ).2

/-- Tail-series evaluation `bernardiTailSeries β (bernardiRoot β) = 1 / (2 * β)` for $\beta > 0$. -/
theorem bernardiTailSeries_bernardiRoot {β : ℝ} (hβ : 0 < β) :
    bernardiTailSeries β (bernardiRoot β) = 1 / (2 * β) :=
  bernardiTailSeries_bernardiGenRoot hβ (div_pos one_pos (by positivity))

/-- Defining equation
$\frac{1}{\beta} - 2 \sum_{k=0}^\infty \frac{\rho_1^{k + 1}}{(k + 1) + \beta} = 0$ for $\beta > 0$.
-/
theorem bernardiRoot_spec {β : ℝ} (hβ : 0 < β) :
    1 / β - 2 * ∑' k : ℕ, (bernardiRoot β) ^ (k + 1) / ((k + 1 : ℕ) + β) = 0 := by
  rw [← bernardiTailSeries_def, bernardiTailSeries_bernardiRoot hβ]
  field_simp [hβ.ne']; ring

/-- Uniqueness of `bernardiRoot β` in $(0, 1)$ for $\beta > 0$. -/
theorem bernardiRoot_unique {β ρ : ℝ} (hβ : 0 < β) (hρ : ρ ∈ Set.Ioo 0 1)
    (heq : 1 / β - 2 * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β) = 0) :
    ρ = bernardiRoot β := by
  rw [← bernardiTailSeries_def] at heq
  have htail : bernardiTailSeries β ρ = 1 / (2 * β) := by
    field_simp [hβ.ne'] at heq ⊢; linarith
  exact bernardiGenRoot_unique hβ (div_pos one_pos (by positivity)) hρ htail

/-- Existence and uniqueness of a root in $(0, 1)$ of
$\frac{1}{\beta} - 2 \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta} = 0$ for $\beta > 0$.
-/
theorem existsUnique_bernardiRoot {β : ℝ} (hβ : 0 < β) :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧
      1 / β - 2 * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β) = 0 :=
  ⟨bernardiRoot β, ⟨bernardiRoot_mem_Ioo hβ, bernardiRoot_spec hβ⟩,
    fun _ hρ ↦ bernardiRoot_unique hβ hρ.1 hρ.2⟩

/-- Nonnegativity $\frac{1}{\beta} - 2 \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta} \ge 0$
for $0 \le \rho \le \rho_1$ ($\beta > 0$). -/
theorem sub_two_mul_tsum_nonneg_of_le_bernardiRoot {β ρ : ℝ} (hβ : 0 < β)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiRoot β) :
    0 ≤ 1 / β - 2 * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β) := by
  have hle := bernardiTailSeries_le_of_le_bernardiGenRoot hβ (div_pos one_pos (by positivity))
    hρ₀ hρ
  rw [← bernardiTailSeries_def]
  have : 2 * (1 / (2 * β)) = 1 / β := by field_simp [hβ.ne']
  linarith

/-- Strict positivity $2 \sum_{k=0}^\infty \frac{\rho^{k + 1}}{(k + 1) + \beta} - \frac{1}{\beta} >
0$ for $\rho_1 < \rho < 1$ ($\beta > 0$). -/
theorem two_mul_tsum_sub_pos_of_bernardiRoot_lt {β ρ : ℝ} (hβ : 0 < β)
    (hρ₁ : bernardiRoot β < ρ) (hρ₂ : ρ < 1) :
    0 < 2 * (∑' k : ℕ, ρ ^ (k + 1) / ((k + 1 : ℕ) + β)) - 1 / β := by
  have hlt := lt_bernardiTailSeries_of_bernardiGenRoot_lt hβ (div_pos one_pos (by positivity))
    hρ₁ hρ₂
  rw [← bernardiTailSeries_def]
  have : 2 * (1 / (2 * β)) = 1 / β := by field_simp [hβ.ne']
  linarith

/-! ### Bernardi majorant series and sharp Bohr-type inequalities -/

/-- Classical unit-disk Bernardi majorant series
$\sum_{n=0}^\infty \frac{\|a_n\|}{n + \beta} \rho^n$. -/
noncomputable def bernardiUnitMajorant (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (‖a n‖ / ((n : ℝ) + β)) * ρ ^ n

theorem bernardiUnitMajorant_def (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    bernardiUnitMajorant β a ρ = ∑' n : ℕ, (‖a n‖ / ((n : ℝ) + β)) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem bernardiUnitMajorant_zero_right (β : ℝ) (a : ℕ → ℂ) :
    bernardiUnitMajorant β a 0 = ‖a 0‖ / β := by
  rw [bernardiUnitMajorant_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- $m$-th order unit-disk Bernardi majorant series
$\sum_{k=0}^\infty \frac{\|a_{m + k}\|}{\beta + (m + k)} \rho^{m + k}$. -/
noncomputable def bernardiOrderMajorant (m : ℕ) (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' k : ℕ, (‖a (m + k)‖ / (β + (m + k : ℕ))) * ρ ^ (m + k)

theorem bernardiOrderMajorant_def (m : ℕ) (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    bernardiOrderMajorant m β a ρ =
      ∑' k : ℕ, (‖a (m + k)‖ / (β + (m + k : ℕ))) * ρ ^ (m + k) := by
  rfl

@[simp, grind =]
theorem bernardiOrderMajorant_zero_left (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    bernardiOrderMajorant 0 β a ρ = bernardiUnitMajorant β a ρ := by
  simp [bernardiOrderMajorant_def, bernardiUnitMajorant_def, add_comm]

/-- Factorization `bernardiOrderMajorant m β a ρ = ρ ^ m * bernardiUnitMajorant (m + β) ... ρ`. -/
theorem bernardiOrderMajorant_eq_pow_mul (m : ℕ) (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    bernardiOrderMajorant m β a ρ =
      ρ ^ m * bernardiUnitMajorant ((m : ℝ) + β) (fun k ↦ a (m + k)) ρ := by
  rw [bernardiOrderMajorant_def, bernardiUnitMajorant_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hden : β + ((m + k : ℕ) : ℝ) = (k : ℝ) + ((m : ℝ) + β) := by push_cast; ring
  rw [hden, pow_add]; ring

/-- Shifted-disk Bernardi majorant series
$\sum_{n=0}^\infty \frac{\|a_n\|}{(n + \beta)(1 - \gamma)^n} \rho^n$
for shifted power series centered at $-\gamma / (1 - \gamma)$. -/
noncomputable def shiftedBernardiMajorant (γ β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (‖a n‖ / (((n : ℝ) + β) * (1 - γ) ^ n)) * ρ ^ n

theorem shiftedBernardiMajorant_def (γ β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedBernardiMajorant γ β a ρ =
      ∑' n : ℕ, (‖a n‖ / (((n : ℝ) + β) * (1 - γ) ^ n)) * ρ ^ n := by
  rfl

@[simp, grind =]
theorem shiftedBernardiMajorant_zero_gamma (β : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedBernardiMajorant 0 β a ρ = bernardiUnitMajorant β a ρ := by
  simp [shiftedBernardiMajorant_def, bernardiUnitMajorant_def]

@[simp, grind =]
theorem shiftedBernardiMajorant_zero_right (γ β : ℝ) (a : ℕ → ℂ) :
    shiftedBernardiMajorant γ β a 0 = ‖a 0‖ / β := by
  rw [shiftedBernardiMajorant_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Summability of the shifted Bernardi majorant series on $[0, 1)$ for any analytic function on
`shiftedDisk γ` ($\gamma < 1$, $\beta > 0$). -/
theorem summable_shiftedBernardiMajorant {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β)
    {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ (‖a n‖ / (((n : ℝ) + β) * (1 - γ) ^ n)) * ρ ^ n) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hg_sum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n ↦ (a n / (1 - (γ : ℂ)) ^ n) * u ^ n) (f (unitToShifted γ u)) := fun u hu ↦
    (ha (unitToShifted γ u) (mapsTo_unitToShifted hγ hu)).congr_fun fun n ↦ by
      rw [unitToShifted_add_div hγ.ne, div_pow]; ring
  have hb_sum : Summable (fun n : ℕ ↦ (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) :=
    (bernardi_summable_norm_mul_pow hg_sum hρ₀ hρ₁).congr fun n ↦ by
      rw [norm_div, norm_pow, show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1γ.le]
  refine (hb_sum.mul_left β⁻¹).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
  · exact mul_nonneg
      (div_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg h1γ.le n)))
      (pow_nonneg hρ₀ n)
  · have hinv : ((n : ℝ) + β)⁻¹ ≤ β⁻¹ := inv_anti₀ hβ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [div_eq_mul_inv, mul_inv,
      show ‖a n‖ * (((n : ℝ) + β)⁻¹ * ((1 - γ) ^ n)⁻¹) * ρ ^ n =
        ((n : ℝ) + β)⁻¹ * ((‖a n‖ / (1 - γ) ^ n) * ρ ^ n) by rw [div_eq_mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right hinv
      (mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le n)) (pow_nonneg hρ₀ n))

/-- Summability of the unit-disk Bernardi majorant series on $[0, 1)$ for any analytic function on
$\mathbb{D}$ ($\beta > 0$). -/
theorem summable_bernardiUnitMajorant {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ (‖a n‖ / ((n : ℝ) + β)) * ρ ^ n) := by
  have ha0 : ∀ w ∈ shiftedDisk 0,
      HasSum (fun n ↦ a n * (w + ((0 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ))) ^ n) (f w) := by
    intro w hw; rw [shiftedDisk_zero] at hw; simpa using ha w hw
  simpa using summable_shiftedBernardiMajorant zero_lt_one hβ ha0 hρ₀ hρ₁

/-- Summability of the $m$-th order Bernardi majorant series on $[0, 1)$ for any analytic function
$f(w) = \sum_{k=0}^\infty a_{m+k} w^{m+k}$ on $\mathbb{D}$ ($\beta > -m$). -/
theorem summable_bernardiOrderMajorant {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ (‖a (m + k)‖ / (β + (m + k : ℕ))) * ρ ^ (m + k)) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  let R₁ : ℝ := (1 + ρ) / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  have hR₁_lt : R₁ < 1 := by dsimp only [R₁]; linarith
  obtain ⟨hmem, hnorm⟩ := ofReal_mem_unitDisk_and_norm hR₁_pos.le hR₁_lt
  have hsum_R₁ : Summable (fun k ↦ ‖a (m + k)‖ * R₁ ^ (m + k)) :=
    (ha (R₁ : ℂ) hmem).summable.norm.congr fun k ↦ by rw [norm_mul, norm_pow, hnorm]
  refine (hsum_R₁.mul_left ((m : ℝ) + β)⁻¹).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
  · have hden : 0 < β + ((m + k : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    exact mul_nonneg (div_nonneg (norm_nonneg _) hden.le) (pow_nonneg hρ₀ _)
  · have hden_ge : (m : ℝ) + β ≤ β + ((m + k : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have hinv : (β + ((m + k : ℕ) : ℝ))⁻¹ ≤ ((m : ℝ) + β)⁻¹ := inv_anti₀ hα hden_ge
    have hρR₁ : ρ ≤ R₁ := by dsimp only [R₁]; linarith
    rw [show (‖a (m + k)‖ / (β + ((m + k : ℕ) : ℝ))) * ρ ^ (m + k) =
      (β + ((m + k : ℕ) : ℝ))⁻¹ * (‖a (m + k)‖ * ρ ^ (m + k)) by rw [div_eq_mul_inv]; ring]
    exact mul_le_mul hinv
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀ hρR₁ _) (norm_nonneg _))
      (by positivity) (by positivity)

private lemma bernardiRealMajorant_le {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α) {b : ℕ → ℝ}
    (hb_nn : ∀ n, 0 ≤ b n) (hb0 : b 0 ≤ 1)
    (hbk : ∀ n, 1 ≤ n → b n ≤ (1 - b 0 ^ 2) / (1 + δ))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hroot : (2 / (1 + δ)) * bernardiTailSeries α ρ ≤ 1 / α) :
    (∑' n : ℕ, (b n / ((n : ℝ) + α)) * ρ ^ n) ≤ 1 / α := by
  have h1δ : 0 < 1 + δ := by linarith
  have hb_le_one : ∀ n, b n ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hb0
    · exact (hbk n (Nat.one_le_iff_ne_zero.mpr hn0)).trans
        ((div_le_div₀ zero_le_one (by nlinarith) zero_lt_one (by linarith)).trans_eq (div_one 1))
  have hsum_lhs : Summable (fun n : ℕ ↦ (b n / ((n : ℝ) + α)) * ρ ^ n) := by
    refine ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left α⁻¹).of_nonneg_of_le
      (fun n ↦ mul_nonneg (div_nonneg (hb_nn n) (by positivity)) (pow_nonneg hρ₀ n)) fun n ↦ ?_
    have hinv : ((n : ℝ) + α)⁻¹ ≤ α⁻¹ := inv_anti₀ hα (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show (b n / ((n : ℝ) + α)) * ρ ^ n = ((n : ℝ) + α)⁻¹ * b n * ρ ^ n by
      rw [div_eq_mul_inv]; ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hinv (hb_le_one n) (hb_nn n) (by positivity)) (pow_nonneg hρ₀ n)).trans_eq
      (by ring)
  have htail_sum := (summable_bernardiTailSeries hα (abs_lt.mpr ⟨by linarith, hρ₁⟩)).hasSum
  rw [← bernardiTailSeries_def] at htail_sum
  have hshift_lhs : HasSum (fun k : ℕ ↦ (b (k + 1) / (((k + 1 : ℕ) : ℝ) + α)) * ρ ^ (k + 1))
      ((∑' n : ℕ, (b n / ((n : ℝ) + α)) * ρ ^ n) - b 0 / α) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (b n / ((n : ℝ) + α)) * ρ ^ n) 1).mpr
      hsum_lhs.hasSum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at h
    exact h.congr_fun fun k ↦ by rw [add_comm k 1]
  have hstep1 : (∑' n : ℕ, (b n / ((n : ℝ) + α)) * ρ ^ n) - b 0 / α ≤
      ((1 - b 0 ^ 2) / (1 + δ)) * bernardiTailSeries α ρ := by
    refine hasSum_le (fun k ↦ ?_) hshift_lhs (htail_sum.mul_left ((1 - b 0 ^ 2) / (1 + δ)))
    have hden : 0 < ((k + 1 : ℕ) : ℝ) + α := by positivity
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hbk (k + 1) (Nat.succ_pos k)) hden.le)
      (pow_nonneg hρ₀ _)).trans_eq (by ring)
  set c₁ : ℝ := 1 / α
  set c₂ : ℝ := bernardiTailSeries α ρ / (1 + δ)
  have hc₂_nn : 0 ≤ c₂ := div_nonneg (bernardiTailSeries_nonneg hα hρ₀) h1δ.le
  have h2c₂_le : 2 * c₂ ≤ c₁ := by
    have : 2 * c₂ = (2 / (1 + δ)) * bernardiTailSeries α ρ := by dsimp only [c₂]; ring
    linarith
  have hquad := quadratic_majorant_le hb0 hc₂_nn h2c₂_le
  have hstep2 : (∑' n : ℕ, (b n / ((n : ℝ) + α)) * ρ ^ n) ≤ c₁ * b 0 + c₂ * (1 - b 0 ^ 2) := by
    have : b 0 / α + ((1 - b 0 ^ 2) / (1 + δ)) * bernardiTailSeries α ρ =
        c₁ * b 0 + c₂ * (1 - b 0 ^ 2) := by dsimp only [c₁, c₂]; ring
    linarith
  exact hstep2.trans hquad

private lemma bernardiRealMajorant_geom_eq {δ α a ρ : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {b : ℕ → ℝ} (hb0 : b 0 = a)
    (hbs : ∀ k : ℕ, b (k + 1) = ((1 - a ^ 2) / (1 + δ)) * ((δ + a) / (1 + δ)) ^ k) :
    (∑' n : ℕ, (b n / ((n : ℝ) + α)) * ρ ^ n) =
      a / α + ((1 - a ^ 2) / (1 + δ)) *
        ∑' k : ℕ, ((δ + a) / (1 + δ)) ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α) := by
  have h1δ : 0 < 1 + δ := by linarith
  set q : ℝ := (δ + a) / (1 + δ)
  have hq₀ : 0 < q := div_pos (by linarith) h1δ
  have hq₁ : q < 1 := (div_lt_one h1δ).mpr (by linarith)
  have hqρ : |q * ρ| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have htail : HasSum (fun k : ℕ ↦ q ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α))
      (q⁻¹ * bernardiTailSeries α (q * ρ)) := by
    have hs := (summable_bernardiTailSeries hα hqρ).hasSum.mul_left q⁻¹
    rw [← bernardiTailSeries_def] at hs
    exact hs.congr_fun fun k ↦ by rw [mul_pow, pow_succ' q k]; field_simp [hq₀.ne']
  have hshift : HasSum (fun k : ℕ ↦ (b (k + 1) / (((k + 1 : ℕ) : ℝ) + α)) * ρ ^ (k + 1))
      (((1 - a ^ 2) / (1 + δ)) *
        ∑' k : ℕ, q ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α)) := by
    rw [htail.tsum_eq]
    exact (htail.mul_left ((1 - a ^ 2) / (1 + δ))).congr_fun fun k ↦ by
      rw [hbs k]; dsimp only [q]; ring
  have hfull : HasSum (fun n : ℕ ↦ (b n / ((n : ℝ) + α)) * ρ ^ n)
      (a / α + ((1 - a ^ 2) / (1 + δ)) *
        ∑' k : ℕ, q ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, hb0, Nat.cast_zero, zero_add, pow_zero, mul_one,
      add_sub_cancel_left]
    exact hshift.congr_fun fun k ↦ by rw [add_comm k 1]
  exact hfull.tsum_eq

private lemma exists_extremal_gt_bernardi {δ α ρ : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hρ₀ : 0 < ρ) (hρ₂ : ρ < 1)
    (hgt : 1 / α < (2 / (1 + δ)) * bernardiTailSeries α ρ) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 / α < a / α + ((1 - a ^ 2) / (1 + δ)) *
        ∑' k : ℕ, ((δ + a) / (1 + δ)) ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α) := by
  have h1δ : 0 < 1 + δ := by linarith
  let q : ℝ → ℝ := fun a ↦ (δ + a) / (1 + δ)
  let Θ : ℝ → ℝ := fun a ↦
    ((1 + a) / ((1 + δ) * q a)) * bernardiTailSeries α (q a * ρ) - 1 / α
  have hq1 : q 1 = 1 := by dsimp only [q]; field_simp [h1δ.ne']; ring
  have hΘ1_pos : 0 < Θ 1 := by
    have hΘ1 : Θ 1 = (2 / (1 + δ)) * bernardiTailSeries α ρ - 1 / α := by
      dsimp only [Θ]; rw [hq1, mul_one, one_mul]; ring
    linarith
  have hq_cont : Continuous q := (continuous_const.add continuous_id').div_const (1 + δ)
  have hden_ne : (1 + δ) * q 1 ≠ 0 := by rw [hq1, mul_one]; exact h1δ.ne'
  have h1_abs : |q 1 * ρ| < 1 := by rw [hq1, one_mul, abs_of_pos hρ₀]; exact hρ₂
  have hΘ_cont : ContinuousAt Θ 1 := by
    have hc_num : ContinuousAt (fun a : ℝ ↦ 1 + a) 1 :=
      (continuous_const.add continuous_id').continuousAt
    have hc_den : ContinuousAt (fun a : ℝ ↦ (1 + δ) * q a) 1 :=
      (continuous_const.mul hq_cont).continuousAt
    have hc_inner : ContinuousAt (fun a : ℝ ↦ q a * ρ) 1 :=
      hq_cont.continuousAt.mul continuousAt_const
    have hc_tail : ContinuousAt (fun a : ℝ ↦ bernardiTailSeries α (q a * ρ)) 1 :=
      ContinuousAt.comp (g := bernardiTailSeries α) (f := fun a : ℝ ↦ q a * ρ)
        (continuousAt_bernardiTailSeries hα h1_abs) hc_inner
    exact ((hc_num.div hc_den hden_ne).mul hc_tail).sub continuousAt_const
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < Θ a := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
      hΘ_cont.continuousWithinAt.eventually (lt_mem_nhds hΘ1_pos)] with a ha1 ha2
      using ⟨ha1, ha2⟩
  obtain ⟨a, ⟨ha₀, ha₁⟩, hΘa⟩ := hev.exists
  refine ⟨a, ⟨ha₀, ha₁⟩, ?_⟩
  have hqa_pos : 0 < q a := div_pos (by linarith) h1δ
  have hqa_lt : q a < 1 := (div_lt_one h1δ).mpr (by linarith)
  have hqaρ_abs : |q a * ρ| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have htail_eq : (∑' k : ℕ, q a ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + α)) =
      bernardiTailSeries α (q a * ρ) / q a := by
    have hs := (summable_bernardiTailSeries hα hqaρ_abs).hasSum.div_const (q a)
    rw [← bernardiTailSeries_def] at hs
    exact (hs.congr_fun fun k ↦ by
      rw [mul_pow, pow_succ' (q a) k]; field_simp [hqa_pos.ne']).tsum_eq
  rw [show (δ + a) / (1 + δ) = q a from rfl, htail_eq]
  have hident : a / α + ((1 - a ^ 2) / (1 + δ)) * (bernardiTailSeries α (q a * ρ) / q a) =
      1 / α + (1 - a) * Θ a := by
    dsimp only [Θ]; field_simp [hα.ne', h1δ.ne', hqa_pos.ne']; ring
  rw [hident]
  linarith [mul_pos (sub_pos.mpr ha₁) hΘa]

/-- Sharp $m$-th order Bernardi Bohr inequality on $\mathcal{B}(\mathbb{D})$: for $\beta > -m$,
$f \in \mathcal{B}(\mathbb{D})$ with $f(w) = \sum_{k=0}^\infty a_{m+k} w^{m+k}$ on $\mathbb{D}$,
and $0 \le \rho \le R(\beta)$,
$\sum_{k=0}^\infty \frac{\|a_{m + k}\|}{\beta + (m + k)} \rho^{m + k} \le \frac{\rho^m}{m + \beta}$.
-/
theorem bernardiOrderMajorant_le_of_mem_unitDisk {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiOrderRoot m β) :
    bernardiOrderMajorant m β a ρ ≤ ρ ^ m / ((m : ℝ) + β) := by
  have hα : 0 < (m : ℝ) + β := by linarith
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ (bernardiOrderRoot_lt_one hβ)
  obtain ⟨_, _, ham, hamk⟩ := zero_order_factorization hf ha
  have hroot : (2 / (1 + (0 : ℝ))) * bernardiTailSeries ((m : ℝ) + β) ρ ≤
      1 / ((m : ℝ) + β) := by
    have hle := bernardiTailSeries_le_of_le_bernardiGenRoot hα
      (div_pos one_pos (by positivity)) hρ₀ hρ
    rw [add_zero]
    have : (2 / (1 : ℝ)) * (1 / (2 * ((m : ℝ) + β))) = 1 / ((m : ℝ) + β) := by
      field_simp [hα.ne']
    linarith
  have hunit := bernardiRealMajorant_le (δ := 0) le_rfl hα (b := fun k ↦ ‖a (m + k)‖)
    (fun _ ↦ norm_nonneg _) (by simpa using ham) (fun k hk ↦ by simpa using hamk k hk)
    hρ₀ hρ₁ hroot
  rw [bernardiOrderMajorant_eq_pow_mul, bernardiUnitMajorant_def]
  exact (mul_le_mul_of_nonneg_left hunit (pow_nonneg hρ₀ m)).trans_eq (mul_one_div _ _)

/-- Complex-point formulation of `bernardiOrderMajorant_le_of_mem_unitDisk` for any
$z \in \mathbb{C}$ satisfying $\|z\| \le R(\beta)$. -/
theorem bernardiOrderMajorant_norm_le_of_mem_unitDisk {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w))
    {z : ℂ} (hz : ‖z‖ ≤ bernardiOrderRoot m β) :
    bernardiOrderMajorant m β a ‖z‖ ≤ ‖z‖ ^ m / ((m : ℝ) + β) :=
  bernardiOrderMajorant_le_of_mem_unitDisk hβ hf ha (norm_nonneg z) hz

/-- Sharpness of `bernardiOrderRoot m β` on $\mathcal{B}(\mathbb{D})$: for every $\beta > -m$ and
$\rho \in (R(\beta), 1)$, there exist $f \in \mathcal{B}(\mathbb{D})$, coefficients
$a : \mathbb{N} \to \mathbb{C}$, and $z \in \mathbb{D}$ with $\|z\| = \rho$ such that
$\frac{\rho^m}{m + \beta} < \mathrm{bernardiOrderMajorant}\ m\ \beta\ a\ \rho$. -/
theorem exists_lt_bernardiOrderMajorant_unitDisk {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {ρ : ℝ} (hρ₁ : bernardiOrderRoot m β < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      ρ ^ m / ((m : ℝ) + β) < bernardiOrderMajorant m β a ρ := by
  have hα : 0 < (m : ℝ) + β := by linarith
  have hρ₀ : 0 < ρ := (bernardiOrderRoot_pos hβ).trans hρ₁
  have hgt_tail : 1 / ((m : ℝ) + β) <
      (2 / (1 + (0 : ℝ))) * bernardiTailSeries ((m : ℝ) + β) ρ := by
    have hlt := lt_bernardiTailSeries_of_bernardiGenRoot_lt hα
      (div_pos one_pos (by positivity)) hρ₁ hρ₂
    rw [add_zero]
    have : 1 / ((m : ℝ) + β) = (2 / (1 : ℝ)) * (1 / (2 * ((m : ℝ) + β))) := by
      field_simp [hα.ne']
    linarith
  obtain ⟨t, ⟨ht₀, ht₁⟩, hgt⟩ := exists_extremal_gt_bernardi le_rfl hα hρ₀ hρ₂ hgt_tail
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht₁⟩
  let f : ℂ → ℂ := fun w ↦ w ^ m * diskAutomorphismReal t w
  let a : ℕ → ℂ := fun n ↦ if n < m then 0 else diskAutomorphismCoeff t (n - m)
  have hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) := by
    obtain ⟨hd_diff, hd_le⟩ :=
      (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mp
        (diskAutomorphismReal_mem_boundedAnalyticOn ht_abs)
    rw [mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball]
    refine ⟨(differentiableOn_id.pow m).mul hd_diff, fun w hw ↦ ?_⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le)
      (hd_le w hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ha_coeff : ∀ k : ℕ, a (m + k) = diskAutomorphismCoeff t k := fun k ↦ by
    have hnot : ¬ (m + k < m) := by omega
    simp [a, hnot]
  have ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * w ^ (m + k)) (f w) := by
    intro w hw
    refine ((hasSum_diskAutomorphismReal ht_abs.le hw).mul_left (w ^ m)).congr_fun fun k ↦ ?_
    rw [ha_coeff k, pow_add]; ring
  obtain ⟨hz_mem, hz_norm⟩ := ofReal_mem_unitDisk_and_norm hρ₀.le hρ₂
  refine ⟨f, a, (ρ : ℂ), hf, ha, hz_mem, hz_norm, ?_⟩
  have hval := bernardiRealMajorant_geom_eq (δ := 0) le_rfl hα ht₀ ht₁ hρ₀.le hρ₂
    (b := fun k ↦ ‖a (m + k)‖)
    (by rw [ha_coeff 0, norm_diskAutomorphismCoeff_zero ht₀.le])
    (fun k ↦ by rw [ha_coeff (k + 1), norm_diskAutomorphismCoeff_succ ht₀.le ht₁.le k]; ring)
  rw [bernardiOrderMajorant_eq_pow_mul, bernardiUnitMajorant_def, hval,
    show ρ ^ m / ((m : ℝ) + β) = ρ ^ m * (1 / ((m : ℝ) + β)) from (mul_one_div _ _).symm]
  exact mul_lt_mul_of_pos_left hgt (pow_pos hρ₀ m)

/-- Sharp origin-centered Bernardi Bohr inequality for functions in $\mathcal{B}(\Omega_\gamma)$:
for $\gamma \in [0, 1)$, $\beta > 0$, $f \in \mathcal{B}(\Omega_\gamma)$ with Maclaurin series
$f(w) = \sum_{n=0}^\infty a_n w^n$ on $\mathbb{D}$, and $0 \le \rho \le R_{\gamma, \beta}$,
$\sum_{n=0}^\infty \frac{\|a_n\|}{n + \beta} \rho^n \le \frac{1}{\beta}$. -/
theorem bernardiUnitMajorant_le_of_mem_shiftedDisk_origin {γ β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiShiftedUnitRoot γ β) :
    bernardiUnitMajorant β a ρ ≤ 1 / β := by
  have hγ_gt : -1 < γ := by linarith
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ (bernardiShiftedUnitRoot_lt_one hγ_gt hβ)
  have hf_unit : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    boundedAnalyticOn_mono (unitDisk_subset_shiftedDisk hγ₀ hγ₁) hf
  obtain ⟨ha0, _⟩ := norm_coeff_ball_zero_le hf_unit ha
  have hroot := mul_tsum_le_of_le_bernardiShiftedUnitRoot hγ_gt hβ hρ₀ hρ
  rw [← bernardiTailSeries_def] at hroot
  rw [bernardiUnitMajorant_def]
  exact bernardiRealMajorant_le hγ₀ hβ (fun _ ↦ norm_nonneg _) ha0
    (fun n hn ↦ norm_coeff_origin_of_mem_shiftedDisk_le hγ₀ hγ₁ hf ha hn) hρ₀ hρ₁ hroot

/-- Complex-point formulation of `bernardiUnitMajorant_le_of_mem_shiftedDisk_origin` at any
$z \in \mathbb{C}$ satisfying $\|z\| \le R_{\gamma, \beta}$. -/
theorem bernardiUnitMajorant_norm_le_of_mem_shiftedDisk_origin {γ β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w))
    {z : ℂ} (hz : ‖z‖ ≤ bernardiShiftedUnitRoot γ β) :
    bernardiUnitMajorant β a ‖z‖ ≤ 1 / β :=
  bernardiUnitMajorant_le_of_mem_shiftedDisk_origin hγ₀ hγ₁ hβ hf ha (norm_nonneg z) hz

/-- Series evaluation of `bernardiUnitMajorant` on `originShiftedExtremalCoeff γ a` for
$\gamma \ge 0$, $\beta > 0$, $a \in (0, 1)$, and $\rho \in [0, 1)$. -/
theorem bernardiUnitMajorant_originShiftedExtremalCoeff {γ β a ρ : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 < β) (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    bernardiUnitMajorant β (originShiftedExtremalCoeff γ a) ρ =
      a / β + ((1 - a ^ 2) / (1 + γ)) *
        ∑' k : ℕ, ((γ + a) / (1 + γ)) ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + β) := by
  rw [bernardiUnitMajorant_def]
  exact bernardiRealMajorant_geom_eq hγ hβ ha₀ ha₁ hρ₀ hρ₁
    (norm_originShiftedExtremalCoeff_zero γ ha₀.le)
    (fun k ↦ norm_originShiftedExtremalCoeff_succ hγ ha₀.le ha₁.le k)

/-- Sharpness of `bernardiShiftedUnitRoot γ β` for the origin-centered Bernardi Bohr inequality on
$\mathcal{B}(\Omega_\gamma)$: for every $\gamma \in [0, 1)$, $\beta > 0$, and
$\rho \in (R_{\gamma, \beta}, 1)$, there exist $f \in \mathcal{B}(\Omega_\gamma)$, Maclaurin
coefficients $a : \mathbb{N} \to \mathbb{C}$ on $\mathbb{D}$, and $z \in \mathbb{D}$ with
$\|z\| = \rho$ such that $1 / \beta < \mathrm{bernardiUnitMajorant}\ \beta\ a\ \rho$. -/
theorem exists_lt_bernardiUnitMajorant_shiftedDisk_origin {γ β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hβ : 0 < β)
    {ρ : ℝ} (hρ₁ : bernardiShiftedUnitRoot γ β < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ = ρ ∧
      1 / β < bernardiUnitMajorant β a ρ := by
  have hγ_gt : -1 < γ := by linarith
  have hρ₀ : 0 < ρ := (bernardiShiftedUnitRoot_pos hγ_gt hβ).trans hρ₁
  have hgt_tail := one_div_lt_mul_tsum_of_bernardiShiftedUnitRoot_lt hγ_gt hβ hρ₁ hρ₂
  rw [← bernardiTailSeries_def] at hgt_tail
  obtain ⟨a, ⟨ha₀, ha₁⟩, hgt⟩ := exists_extremal_gt_bernardi hγ₀ hβ hρ₀ hρ₂ hgt_tail
  obtain ⟨hz_mem, hz_norm⟩ := ofReal_mem_unitDisk_and_norm hρ₀.le hρ₂
  refine ⟨originShiftedExtremal γ a, originShiftedExtremalCoeff γ a, (ρ : ℂ),
    originShiftedExtremal_mem_boundedAnalyticOn hγ₀ hγ₁ ha₀.le ha₁,
    fun w hw ↦ hasSum_originShiftedExtremal hγ₀ hγ₁ ha₀.le ha₁.le hw,
    hz_mem, hz_norm, ?_⟩
  rw [bernardiUnitMajorant_originShiftedExtremalCoeff hγ₀ hβ ha₀ ha₁ hρ₀.le hρ₂]
  exact hgt

/-- Sharp Bohr-type inequality for the Bernardi integral operator on shifted disks
$\Omega_\gamma$: for $\gamma < 1$, $\beta > 0$, $f \in \mathcal{B}(\Omega_\gamma)$ with shifted
power series $f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ on $\Omega_\gamma$, and
$0 \le \rho \le \rho_1$,
$\sum_{n=0}^\infty \frac{\|a_n\|}{(n + \beta)(1 - \gamma)^n} \rho^n \le \frac{1}{\beta}$. -/
theorem shiftedBernardiMajorant_le {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ bernardiRoot β) :
    shiftedBernardiMajorant γ β a ρ ≤ 1 / β := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ (bernardiRoot_lt_one hβ)
  have hnonneg := sub_two_mul_tsum_nonneg_of_le_bernardiRoot hβ hρ₀ hρ
  rw [← bernardiTailSeries_def] at hnonneg
  have hroot : (2 / (1 + (0 : ℝ))) * bernardiTailSeries β ρ ≤ 1 / β := by linarith
  have heq : shiftedBernardiMajorant γ β a ρ =
      ∑' n : ℕ, ((‖a n‖ / (1 - γ) ^ n) / ((n : ℝ) + β)) * ρ ^ n := by
    rw [shiftedBernardiMajorant_def]
    exact tsum_congr fun n ↦ by rw [div_div, mul_comm ((1 - γ) ^ n)]
  rw [heq]
  exact bernardiRealMajorant_le (δ := 0) le_rfl hβ
    (fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg h1γ.le n))
    (by simpa using norm_coeff_zero_shiftedDisk_le hγ hf ha)
    (fun n hn ↦ by simpa using norm_div_one_sub_pow_coeff_shiftedDisk_le hγ hf ha hn)
    hρ₀ hρ₁ hroot

/-- Complex-point formulation of `shiftedBernardiMajorant_le` at any $z \in \mathbb{C}$ satisfying
$\|\gamma + (1 - \gamma) z\| \le \rho_1$. -/
theorem shiftedBernardiMajorant_norm_le {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {z : ℂ} (hz : ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤ bernardiRoot β) :
    shiftedBernardiMajorant γ β a ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ ≤ 1 / β :=
  shiftedBernardiMajorant_le hγ hβ hf ha (norm_nonneg _) hz

/-- Evaluation of `shiftedBernardiMajorant` on `shiftedExtremalCoeff γ a` for $\gamma < 1$,
$\beta > 0$, $a \in (0, 1)$, and $\rho \in [0, 1)$:
$\sum_{n=0}^\infty \frac{\|A_n\|}{(n + \beta)(1 - \gamma)^n} \rho^n = \frac{a}{\beta} +
(1 - a^2) \sum_{k=0}^\infty \frac{a^k \rho^{k + 1}}{(k + 1) + \beta}$. -/
theorem shiftedBernardiMajorant_shiftedExtremalCoeff {γ β a ρ : ℝ}
    (hγ : γ < 1) (hβ : 0 < β) (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    shiftedBernardiMajorant γ β (shiftedExtremalCoeff γ a) ρ =
      a / β + (1 - a ^ 2) * ∑' k : ℕ, a ^ k * ρ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + β) := by
  have heq : shiftedBernardiMajorant γ β (shiftedExtremalCoeff γ a) ρ =
      ∑' n : ℕ, ((‖shiftedExtremalCoeff γ a n‖ / (1 - γ) ^ n) / ((n : ℝ) + β)) * ρ ^ n := by
    rw [shiftedBernardiMajorant_def]
    exact tsum_congr fun n ↦ by rw [div_div, mul_comm ((1 - γ) ^ n)]
  rw [heq]
  have hval := bernardiRealMajorant_geom_eq (δ := 0) le_rfl hβ ha₀ ha₁ hρ₀ hρ₁
    (b := fun n ↦ ‖shiftedExtremalCoeff γ a n‖ / (1 - γ) ^ n)
    (by rw [pow_zero, div_one, norm_shiftedExtremalCoeff_zero γ ha₀.le])
    (fun k ↦ by rw [norm_shiftedExtremalCoeff_succ_div hγ ha₀.le ha₁.le k]; ring)
  simpa using hval

/-- Sharpness of `bernardiRoot β` in the shifted-disk Bernardi Bohr inequality: for every
$\gamma < 1$, $\beta > 0$, and $\rho \in (\rho_1, 1)$, there exist
$f \in \mathcal{B}(\Omega_\gamma)$, shifted coefficients $a : \mathbb{N} \to \mathbb{C}$, and
$z \in \Omega_\gamma$ with $\|\gamma + (1 - \gamma) z\| = \rho$ such that
$1 / \beta < \mathrm{shiftedBernardiMajorant}\ \gamma\ \beta\ a\ \rho$. -/
theorem exists_lt_shiftedBernardiMajorant {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β)
    {ρ : ℝ} (hρ₁ : bernardiRoot β < ρ) (hρ₂ : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ),
      f ∈ boundedAnalyticOn (shiftedDisk γ) ∧
      (∀ w ∈ shiftedDisk γ,
        HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w)) ∧
      z ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ ∧
      1 / β < shiftedBernardiMajorant γ β a ρ := by
  have hρ₀ : 0 < ρ := (bernardiRoot_pos hβ).trans hρ₁
  have hpos := two_mul_tsum_sub_pos_of_bernardiRoot_lt hβ hρ₁ hρ₂
  rw [← bernardiTailSeries_def] at hpos
  have hgt_tail : 1 / β < (2 / (1 + (0 : ℝ))) * bernardiTailSeries β ρ := by linarith
  obtain ⟨a, ⟨ha₀, ha₁⟩, hgt⟩ := exists_extremal_gt_bernardi le_rfl hβ hρ₀ hρ₂ hgt_tail
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha₁⟩
  obtain ⟨hz_mem, hz_norm⟩ := unitToShifted_ofReal_mem_and_norm hγ hρ₀.le hρ₂
  refine ⟨shiftedExtremal γ a, shiftedExtremalCoeff γ a, unitToShifted γ (ρ : ℂ),
    shiftedExtremal_mem_boundedAnalyticOn hγ ha_abs,
    fun w hw ↦ hasSum_shiftedExtremal hγ ha_abs.le hw,
    hz_mem, hz_norm, ?_⟩
  rw [shiftedBernardiMajorant_shiftedExtremalCoeff hγ hβ ha₀ ha₁ hρ₀.le hρ₂]
  simpa using hgt

end Papers.arxiv_2411_01674
