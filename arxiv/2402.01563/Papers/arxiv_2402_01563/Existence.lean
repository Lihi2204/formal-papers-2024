module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2402_01563.Denominator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2402_01563.AppendixProbability
import Papers.arxiv_2402_01563.SpectralMeasure
import Papers.arxiv_2402_01563.Stability

/-!
# Necessary and Sufficient Conditions for Existence of a Stationary Planar AR(1) Solution

Formalization of the existence theory for wide-sense stationary solutions of the first-order
planar autoregressive equation
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on $\mathbb{Z}^2$ under standard Lean axioms:

1. Unconditional Lebesgue nullity of the zero locus of the spectral denominator $g(\nu_1, \nu_2)$
   on $(-1/2, 1/2]^2$, and divergence $\iint_{(-1/2, 1/2]^2} g(\nu_1, \nu_2)^{-1} \, d\nu_1 \,
   d\nu_2 = \infty$ whenever $D \le 0$.
2. Necessity and sufficiency of $D > 0$ for the existence of a probability space carrying planar
   white noise $\epsilon$ with variance $\sigma^2 > 0$ and a wide-sense stationary solution $X$,
   together with the jointly Gaussian and jointly stationary realization of $(X, \epsilon)$.
3. Zero-mean centering and existence of the spectral density $\sigma^2 / g(\nu_1, \nu_2)$ for any
   wide-sense stationary solution $X$.
4. Explicit two-sided moving-average representation
   $X_{i,j} = \sum_{k,l \in \mathbb{Z}} \psi_{k,l} \epsilon_{i-k, j-l}$ on any given probability
   space carrying planar white noise $\epsilon$, establishing existence of a stationary solution
   on the given probability space if and only if $D > 0$.

## Main declarations

- `volume_planarFreqBox_inter_planarDenom_eq_zero`,
  `lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos`: Lebesgue nullity of
  $\{ \nu \in (-1/2, 1/2]^2 : g(\nu) = 0 \}$ and divergence of $\int g^{-1}$ for $D \le 0$.
- `planarDiscriminant_pos_of_isPlanarARSol`,
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_iff`,
  `exists_jointly_gaussian_stationary_planarARSol`: necessity and sufficiency of $D > 0$ and
  jointly Gaussian stationary construction.
- `integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos`,
  `integral_eq_zero_and_hasPlanarSpectralDensity_of_isPlanarARSol`: zero expectation and spectral
  density formula $\sigma^2 / g$ for any wide-sense stationary solution.
- `planarMovingAverageSol`, `ae_summable_planarMovingAverageSol`,
  `hasSum_toLp_planarMovingAverageSol`, `isPlanarStationary_planarMovingAverageSol`,
  `isPlanarARSol_planarMovingAverageSol`, `exists_isPlanarStationary_sol_of_whiteNoise_iff`:
  moving-average series solution on an arbitrary probability space carrying planar white noise.

## Source correspondence

- `\label{prop:existance-eX-newps}`: `volume_planarFreqBox_inter_planarDenom_eq_zero`,
  `lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos`,
  `lintegral_inv_planarDenom_Icc_prod_eq_top_of_planarDiscriminant_nonpos`,
  `planarDiscriminant_pos_of_isPlanarARSol`,
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_iff`.
- Section 2.2, Remark 1: `exists_jointly_gaussian_stationary_planarARSol`.
- `\label{cor:hassectrdensity}`:
  `integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos`,
  `integral_eq_zero_and_hasPlanarSpectralDensity_of_isPlanarARSol`.
- `\label{prop:existance-eX-alt}`, `\label{eq:def-X-4ser}`:
  `planarMovingAverageSol`, `ae_summable_planarMovingAverageSol`,
  `ae_tsum_prod_planarMovingAverageSol`, `memLp_planarMovingAverageSol`,
  `hasSum_toLp_planarMovingAverageSol`, `isPlanarStationary_planarMovingAverageSol`,
  `isPlanarARSol_planarMovingAverageSol`, `exists_isPlanarStationary_sol_of_whiteNoise_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Zero-locus Lebesgue nullity and reciprocal-denominator divergence for $D \le 0$ -/

private lemma exp_two_pi_mul_I_injOn_Ioc :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t))
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
  intro x hx y hy hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hxy : x = y + n := by
    have hxy_c : (x : ℂ) = (y : ℂ) + (n : ℂ) := mul_left_cancel₀ hc <| by
      calc (2 * Real.pi * Complex.I : ℂ) * x
          = (2 * Real.pi * Complex.I : ℂ) * y + n * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I : ℂ) * (y + n) := by ring
    simpa using congrArg Complex.re hxy_c
  have hn0 : n = 0 := by
    have h1 : -1 < n := by exact_mod_cast (by linarith [hx.1, hy.2] : (-1 : ℝ) < n)
    have h2 : n < 1 := by exact_mod_cast (by linarith [hx.2, hy.1] : (n : ℝ) < 1)
    omega
  subst hn0; simpa using hxy

private lemma volume_eq_zero_of_subsingleton {s : Set ℝ} (hs : s.Subsingleton) :
    volume s = 0 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact measure_empty
  · exact measure_singleton x

private lemma planarCharPoly_eq_zero_iff_slice {a b c ν₁ ν₂ : ℝ} :
    planarCharPoly a b c (ν₁, ν₂) = 0 ↔
      1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) =
        Complex.exp (2 * Real.pi * Complex.I * ν₂) *
          ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) := by
  rw [planarCharPoly_apply]; dsimp only
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((ν₁ : ℂ) + (ν₂ : ℂ)) =
      2 * Real.pi * Complex.I * ν₁ + 2 * Real.pi * Complex.I * ν₂ by ring, Complex.exp_add]
  constructor <;> intro h <;> linear_combination h

/-- The zero locus $\{ \nu \in (-1/2, 1/2]^2 : g(\nu) = 0 \}$ of the spectral denominator has
two-dimensional Lebesgue measure zero for all real parameters $a, b, c$. -/
theorem volume_planarFreqBox_inter_planarDenom_eq_zero (a b c : ℝ) :
    volume {ν ∈ planarFreqBox | planarDenom a b c ν = 0} = 0 := by
  set S : Set (ℝ × ℝ) := {ν ∈ planarFreqBox | planarDenom a b c ν = 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_planarFreqBox.inter
      (isClosed_eq (continuous_planarDenom a b c) continuous_const).measurableSet
  set E₁ : Set ℝ :=
    {ν₁ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) |
      1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) = 0}
  have hE₁_sub : E₁.Subsingleton := by
    rintro x ⟨hxIoc, hx0⟩ y ⟨hyIoc, hy0⟩
    have hax : (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x) = 1 := by
      linear_combination -hx0
    have hay : (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * y) = 1 := by
      linear_combination -hy0
    have ha_ne : (a : ℂ) ≠ 0 := fun ha0 ↦ by simp [ha0] at hax
    exact exp_two_pi_mul_I_injOn_Ioc hxIoc hyIoc (mul_left_cancel₀ ha_ne (hax.trans hay.symm))
  have hE₁_ae : ∀ᵐ ν₁ ∂volume, ν₁ ∉ E₁ :=
    ae_iff.mpr (by
      simp only [not_not, Set.ofPred_mem_eq]
      exact volume_eq_zero_of_subsingleton hE₁_sub)
  rw [Measure.volume_eq_prod ℝ ℝ]
  refine Measure.measure_prod_null_of_ae_null hS_meas ?_
  filter_upwards [hE₁_ae] with ν₁ hν₁
  refine volume_eq_zero_of_subsingleton fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rcases hy₁ with ⟨⟨hν₁_Ioc, hy₁_Ioc⟩, hz₁⟩
  rcases hy₂ with ⟨⟨_, hy₂_Ioc⟩, hz₂⟩
  have hu_ne : 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) ≠ 0 :=
    fun hu0 ↦ hν₁ ⟨hν₁_Ioc, hu0⟩
  have heq₁ := planarCharPoly_eq_zero_iff_slice.mp (planarDenom_eq_zero_iff.mp hz₁)
  have heq₂ := planarCharPoly_eq_zero_iff_slice.mp (planarDenom_eq_zero_iff.mp hz₂)
  have hv_ne : (b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) ≠ 0 :=
    fun hv0 ↦ hu_ne (by rw [heq₁, hv0, mul_zero])
  exact exp_two_pi_mul_I_injOn_Ioc hy₁_Ioc hy₂_Ioc
    (mul_right_cancel₀ hv_ne (heq₁.symm.trans heq₂))

private lemma norm_exp_two_pi_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * x) -
      Complex.exp (2 * Real.pi * Complex.I * y)‖ ≤ 2 * Real.pi * |x - y| := by
  have hfactor :
      Complex.exp (2 * Real.pi * Complex.I * x) -
        Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1‖
      ≤ ‖2 * Real.pi * (x - y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |x - y| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma planarDenom_le_mul_sq_dist_of_zero {a b c : ℝ} {ν₀ : ℝ × ℝ}
    (hz : planarCharPoly a b c ν₀ = 0) (ν : ℝ × ℝ) :
    planarDenom a b c ν ≤
      2 * (2 * Real.pi * (1 + |a| + |b| + |c|)) ^ 2 *
        ((ν.1 - ν₀.1) ^ 2 + (ν.2 - ν₀.2) ^ 2) := by
  set K : ℝ := 2 * Real.pi * (1 + |a| + |b| + |c|)
  have hdiff :
      planarCharPoly a b c ν =
        -(a : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.1) -
            Complex.exp (2 * Real.pi * Complex.I * ν₀.1)) -
          (b : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.2) -
            Complex.exp (2 * Real.pi * Complex.I * ν₀.2)) -
          (c : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((ν.1 + ν.2 : ℝ) : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * ((ν₀.1 + ν₀.2 : ℝ) : ℂ))) := by
    calc planarCharPoly a b c ν
        = planarCharPoly a b c ν - planarCharPoly a b c ν₀ := by rw [hz, sub_zero]
      _ = _ := by simp only [planarCharPoly_apply, Complex.ofReal_add]; ring
  have hnorm_le : ‖planarCharPoly a b c ν‖ ≤ K * (|ν.1 - ν₀.1| + |ν.2 - ν₀.2|) := by
    rw [hdiff]
    have h1 := norm_sub_le
      (-(a : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.1) -
          Complex.exp (2 * Real.pi * Complex.I * ν₀.1)) -
        (b : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.2) -
          Complex.exp (2 * Real.pi * Complex.I * ν₀.2)))
      ((c : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((ν.1 + ν.2 : ℝ) : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * ((ν₀.1 + ν₀.2 : ℝ) : ℂ))))
    have h2 := norm_sub_le
      (-(a : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        Complex.exp (2 * Real.pi * Complex.I * ν₀.1)))
      ((b : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ν.2) -
        Complex.exp (2 * Real.pi * Complex.I * ν₀.2)))
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    have ha1 := mul_le_mul_of_nonneg_left (norm_exp_two_pi_mul_I_sub_le ν.1 ν₀.1) (abs_nonneg a)
    have hb1 := mul_le_mul_of_nonneg_left (norm_exp_two_pi_mul_I_sub_le ν.2 ν₀.2) (abs_nonneg b)
    have habs3 : |(ν.1 + ν.2) - (ν₀.1 + ν₀.2)| ≤ |ν.1 - ν₀.1| + |ν.2 - ν₀.2| := by
      rw [show (ν.1 + ν.2) - (ν₀.1 + ν₀.2) = (ν.1 - ν₀.1) + (ν.2 - ν₀.2) by ring]
      exact abs_add_le _ _
    have hc1 := mul_le_mul_of_nonneg_left
      ((norm_exp_two_pi_mul_I_sub_le (ν.1 + ν.2) (ν₀.1 + ν₀.2)).trans
        (mul_le_mul_of_nonneg_left habs3 (by positivity))) (abs_nonneg c)
    have hlin :
        2 * Real.pi * (|a| * |ν.1 - ν₀.1| + |b| * |ν.2 - ν₀.2| +
            |c| * (|ν.1 - ν₀.1| + |ν.2 - ν₀.2|)) ≤
          2 * Real.pi * ((1 + |a| + |b| + |c|) * (|ν.1 - ν₀.1| + |ν.2 - ν₀.2|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c,
        abs_nonneg (ν.1 - ν₀.1), abs_nonneg (ν.2 - ν₀.2)]
    dsimp only [K]
    linarith
  rw [planarDenom_apply]
  have hsq1 : ‖planarCharPoly a b c ν‖ ^ 2 ≤ K ^ 2 * (|ν.1 - ν₀.1| + |ν.2 - ν₀.2|) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (|ν.1 - ν₀.1| + |ν.2 - ν₀.2|) ^ 2 ≤ 2 * ((ν.1 - ν₀.1) ^ 2 + (ν.2 - ν₀.2) ^ 2) := by
    nlinarith [sq_nonneg (|ν.1 - ν₀.1| - |ν.2 - ν₀.2|), sq_abs (ν.1 - ν₀.1), sq_abs (ν.2 - ν₀.2)]
  have hsq3 := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg K)
  linarith

/-- When $D \le 0$, the Lebesgue integral of $g(\nu_1, \nu_2)^{-1}$ over the half-open fundamental
frequency box $(-1/2, 1/2]^2$ diverges to $+\infty$. -/
theorem lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos {a b c : ℝ}
    (hD : planarDiscriminant a b c ≤ 0) :
    ∫⁻ ν in planarFreqBox, ENNReal.ofReal (planarDenom a b c ν)⁻¹ = ⊤ := by
  obtain ⟨ν₀, hν₀_box, hν₀_zero⟩ := exists_mem_planarFreqBox_planarDenom_eq_zero_iff.mpr hD
  have hν₀_char : planarCharPoly a b c ν₀ = 0 := planarDenom_eq_zero_iff.mp hν₀_zero
  set C : ℝ := 2 * (2 * Real.pi * (1 + |a| + |b| + |c|)) ^ 2
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min (ν₀.1 - (-1 / 2)) (ν₀.2 - (-1 / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith [hν₀_box.1.1]) (by linarith [hν₀_box.2.1])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
  have hN₀_pos : 0 < (N₀ : ℝ) := lt_trans (inv_pos.mpr hδ_pos) hN₀
  have hpow_N₀ : (1 / 2 : ℝ) ^ N₀ < δ := by
    have hlt2 : (N₀ : ℝ) ≤ (2 : ℝ) ^ N₀ := by exact_mod_cast N₀.lt_two_pow_self.le
    have hinv_le : (1 / 2 : ℝ) ^ N₀ ≤ (N₀ : ℝ)⁻¹ := by
      rw [one_div, inv_pow]; exact inv_anti₀ hN₀_pos hlt2
    exact lt_of_le_of_lt hinv_le ((inv_lt_comm₀ hδ_pos hN₀_pos).mp hN₀)
  set Z : Set (ℝ × ℝ) := {ν ∈ planarFreqBox | planarDenom a b c ν = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_planarFreqBox.inter
      (isClosed_eq (continuous_planarDenom a b c) continuous_const).measurableSet
  let Q : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Ioc (ν₀.1 - (1 / 2 : ℝ) ^ (N₀ + k)) (ν₀.1 - (1 / 2 : ℝ) ^ (N₀ + k + 1)) ×ˢ
      Set.Ioc (ν₀.2 - (1 / 2 : ℝ) ^ (N₀ + k)) (ν₀.2 - (1 / 2 : ℝ) ^ (N₀ + k + 1))
  let Q' : ℕ → Set (ℝ × ℝ) := fun k ↦ Q k \ Z
  have hQ_sub (k : ℕ) : Q k ⊆ planarFreqBox := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    have hpow_le : (1 / 2 : ℝ) ^ (N₀ + k) ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right N₀ k)
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (N₀ + k + 1) := by positivity
    have hδ1 : δ ≤ ν₀.1 - (-1 / 2) := min_le_left _ _
    have hδ2 : δ ≤ ν₀.2 - (-1 / 2) := min_le_right _ _
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2, hν₀_box.1.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2, hν₀_box.2.2]⟩⟩
  have hQ'_sub (k : ℕ) : Q' k ⊆ planarFreqBox := Set.sdiff_subset.trans (hQ_sub k)
  have hQ'_meas (k : ℕ) : MeasurableSet (Q' k) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).diff hZ_meas
  have hQ'_disj : Pairwise fun i j ↦ Disjoint (Q' i) (Q' j) := by
    have hlt_disj {i j : ℕ} (hij : i < j) : Disjoint (Q' i) (Q' j) :=
      Set.disjoint_left.mpr fun ν h₁ h₂ ↦ by
        have hle : (1 / 2 : ℝ) ^ (N₀ + j) ≤ (1 / 2 : ℝ) ^ (N₀ + i + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [h₁.1.1.2, h₂.1.1.1]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
  have hQ'_vol (k : ℕ) : volume (Q' k) = ENNReal.ofReal ((1 / 4 : ℝ) ^ (N₀ + k + 1)) := by
    rw [measure_sdiff_null (volume_planarFreqBox_inter_planarDenom_eq_zero a b c)]
    have hlen (u : ℝ) :
        u - (1 / 2 : ℝ) ^ (N₀ + k + 1) - (u - (1 / 2 : ℝ) ^ (N₀ + k)) =
          (1 / 2 : ℝ) ^ (N₀ + k + 1) := by rw [pow_succ]; ring
    dsimp only [Q]
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      hlen ν₀.1, hlen ν₀.2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← mul_pow]; norm_num
  have hQ'_lint (k : ℕ) :
      ENNReal.ofReal ((8 * C)⁻¹) ≤
        ∫⁻ ν in Q' k, ENNReal.ofReal (planarDenom a b c ν)⁻¹ := by
    let B : ℝ := (8 * C)⁻¹ * (4 : ℝ) ^ (N₀ + k + 1)
    have hpt : ∀ ν ∈ Q' k, ENNReal.ofReal B ≤ ENNReal.ofReal (planarDenom a b c ν)⁻¹ := by
      intro ν ⟨hνQ, hνZ⟩
      have hg_pos : 0 < planarDenom a b c ν :=
        lt_of_le_of_ne (planarDenom_nonneg a b c ν) fun h0 ↦ hνZ ⟨hQ_sub k hνQ, h0.symm⟩
      have hpos1 : 0 < (1 / 2 : ℝ) ^ (N₀ + k + 1) := by positivity
      have hdx_sq : (ν.1 - ν₀.1) ^ 2 ≤ ((1 / 2 : ℝ) ^ (N₀ + k)) ^ 2 := by
        rw [sq_le_sq, abs_of_neg (by linarith [hνQ.1.2] : ν.1 - ν₀.1 < 0),
          abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (N₀ + k))]
        linarith [hνQ.1.1]
      have hdy_sq : (ν.2 - ν₀.2) ^ 2 ≤ ((1 / 2 : ℝ) ^ (N₀ + k)) ^ 2 := by
        rw [sq_le_sq, abs_of_neg (by linarith [hνQ.2.2] : ν.2 - ν₀.2 < 0),
          abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (N₀ + k))]
        linarith [hνQ.2.1]
      have hg_le : planarDenom a b c ν ≤ (8 * C) * (1 / 4 : ℝ) ^ (N₀ + k + 1) := by
        have hquad : planarDenom a b c ν ≤ C * ((ν.1 - ν₀.1) ^ 2 + (ν.2 - ν₀.2) ^ 2) :=
          planarDenom_le_mul_sq_dist_of_zero hν₀_char ν
        have hpow_eq : 2 * ((1 / 2 : ℝ) ^ (N₀ + k)) ^ 2 = 8 * (1 / 4 : ℝ) ^ (N₀ + k + 1) := by
          rw [← pow_mul, show (1 / 2 : ℝ) ^ ((N₀ + k) * 2) = ((1 / 2 : ℝ) ^ 2) ^ (N₀ + k) by
            rw [← pow_mul, mul_comm], show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, pow_succ]
          ring
        nlinarith
      have hB_inv : ((8 * C) * (1 / 4 : ℝ) ^ (N₀ + k + 1))⁻¹ = B := by
        dsimp only [B]; rw [mul_inv, one_div, inv_pow, inv_inv]
      exact ENNReal.ofReal_le_ofReal (hB_inv ▸ inv_anti₀ hg_pos hg_le)
    calc ENNReal.ofReal ((8 * C)⁻¹)
        = ENNReal.ofReal (B * (1 / 4 : ℝ) ^ (N₀ + k + 1)) := by
            congr 1; dsimp only [B]; rw [mul_assoc, ← mul_pow]; norm_num
      _ = ENNReal.ofReal B * volume (Q' k) := by
            rw [hQ'_vol k, ENNReal.ofReal_mul (by positivity : 0 ≤ B)]
      _ = ∫⁻ _ in Q' k, ENNReal.ofReal B := (setLIntegral_const (Q' k) (ENNReal.ofReal B)).symm
      _ ≤ ∫⁻ ν in Q' k, ENNReal.ofReal (planarDenom a b c ν)⁻¹ :=
            setLIntegral_mono' (hQ'_meas k) hpt
  by_contra hne_top
  set I := ∫⁻ ν in planarFreqBox, ENNReal.ofReal (planarDenom a b c ν)⁻¹
  obtain ⟨M, hM⟩ := exists_nat_gt (I.toReal * (8 * C))
  have hsum_le : ENNReal.ofReal ((M : ℝ) * (8 * C)⁻¹) ≤ I := by
    calc ENNReal.ofReal ((M : ℝ) * (8 * C)⁻¹)
        = ∑ _k ∈ Finset.range M, ENNReal.ofReal ((8 * C)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
      _ ≤ ∑ k ∈ Finset.range M, ∫⁻ ν in Q' k, ENNReal.ofReal (planarDenom a b c ν)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ hQ'_lint k
      _ = ∫⁻ ν in ⋃ k ∈ Finset.range M, Q' k, ENNReal.ofReal (planarDenom a b c ν)⁻¹ :=
            (lintegral_biUnion_finset (fun i _ j _ hij ↦ hQ'_disj hij)
              (fun k _ ↦ hQ'_meas k) _).symm
      _ ≤ I := lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ hQ'_sub k)
  have hle_real : (M : ℝ) * (8 * C)⁻¹ ≤ I.toReal := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ (M : ℝ) * (8 * C)⁻¹)]
    exact ENNReal.toReal_mono hne_top hsum_le
  have h8C_pos : 0 < 8 * C := by positivity
  have hM_le : (M : ℝ) ≤ I.toReal * (8 * C) := by
    have := mul_le_mul_of_nonneg_right hle_real h8C_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ h8C_pos.ne', mul_one] at this
  linarith

/-- Closed-box version of `lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos` over
$[-1/2, 1/2]^2$. -/
theorem lintegral_inv_planarDenom_Icc_prod_eq_top_of_planarDiscriminant_nonpos {a b c : ℝ}
    (hD : planarDiscriminant a b c ≤ 0) :
    ∫⁻ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ENNReal.ofReal (planarDenom a b c ν)⁻¹ = ⊤ := by
  rw [volume_restrict_Icc_prod_eq_planarFreqBox]
  exact lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos hD

/-! ### Necessity, sufficiency, and jointly Gaussian realization -/

/-- **Necessity of $D > 0$ on any probability space.** If a probability space $(\Omega, P)$
carries planar white noise $\epsilon$ with positive variance $\sigma^2 > 0$ and a wide-sense
stationary field $X$ satisfying `IsPlanarARSol a b c ε X P`, then
`0 < planarDiscriminant a b c`. -/
theorem planarDiscriminant_pos_of_isPlanarARSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ}
    {ε X : ℤ × ℤ → Ω → ℝ} (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    0 < planarDiscriminant a b c := by
  by_contra hnot
  have hD : planarDiscriminant a b c ≤ 0 := not_lt.mp hnot
  set A₁ : Set (ℝ × ℝ) := {ν ∈ planarFreqBox | 0 < planarDenom a b c ν}
  have hA₁_meas : MeasurableSet A₁ :=
    measurableSet_planarFreqBox.inter
      (isOpen_lt continuous_const (continuous_planarDenom a b c)).measurableSet
  have hA₁_sub : A₁ ⊆ planarFreqBox := fun _ h ↦ h.1
  have hA₁_lint_top : ∫⁻ ν in A₁, ENNReal.ofReal (planarDenom a b c ν)⁻¹ = ⊤ := by
    rw [← lintegral_indicator hA₁_meas]
    have hind_eq :
        A₁.indicator (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) =
          planarFreqBox.indicator (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) := by
      ext ν
      by_cases hbox : ν ∈ planarFreqBox
      · by_cases hpos : 0 < planarDenom a b c ν
        · have hmem : ν ∈ A₁ := ⟨hbox, hpos⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hbox]
        · have hmem : ν ∉ A₁ := fun h ↦ hpos h.2
          have hzero : planarDenom a b c ν = 0 :=
            le_antisymm (not_lt.mp hpos) (planarDenom_nonneg a b c ν)
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hbox, hzero, inv_zero,
            ENNReal.ofReal_zero]
      · have hmem : ν ∉ A₁ := fun h ↦ hbox h.1
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hbox]
    rw [hind_eq, lintegral_indicator measurableSet_planarFreqBox]
    exact lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos hD
  have hway1 :
      ∫⁻ ν in A₁, ENNReal.ofReal (planarDenom a b c ν)⁻¹
          ∂hε.isPlanarStationary.spectralMeasure = ⊤ := by
    rw [hε.spectralMeasure_eq.2, Measure.restrict_smul,
      Measure.restrict_restrict hA₁_meas, Set.inter_eq_left.mpr hA₁_sub,
      lintegral_smul_measure, smul_eq_mul, hA₁_lint_top]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ).ne'
  have hway2 :
      ∫⁻ ν in A₁, ENNReal.ofReal (planarDenom a b c ν)⁻¹
          ∂hε.isPlanarStationary.spectralMeasure < ⊤ := by
    have hg_meas : Measurable (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)) :=
      (continuous_planarDenom a b c).measurable.ennreal_ofReal
    have hginv_meas : Measurable (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) :=
      (continuous_planarDenom a b c).measurable.inv.ennreal_ofReal
    rw [planarSpectralMeasure_ar_eq_withDensity hX hε.isPlanarStationary hsol,
      setLIntegral_withDensity_eq_setLIntegral_mul hX.spectralMeasure hg_meas hginv_meas hA₁_meas]
    have hprod_one :
        ∫⁻ x in A₁,
          ((fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)) *
            fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) x ∂hX.spectralMeasure =
          ∫⁻ _ in A₁, 1 ∂hX.spectralMeasure := by
      refine setLIntegral_congr_fun hA₁_meas fun ν hν ↦ ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (planarDenom_nonneg a b c ν), mul_inv_cancel₀ hν.2.ne',
        ENNReal.ofReal_one]
    rw [hprod_one, setLIntegral_one]
    exact (measure_mono (Set.subset_univ A₁)).trans_lt (measure_lt_top hX.spectralMeasure _)
  rw [hway1] at hway2
  exact lt_irrefl ⊤ hway2

private lemma continuous_planarSpectralDensity_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (σSq : ℝ) :
    Continuous (planarSpectralDensity a b c σSq) := by
  rw [planarSpectralDensity_def]
  exact continuous_const.div (continuous_planarDenom a b c) fun ν ↦
    (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne'

/-- **Jointly Gaussian and jointly stationary realization.** When $\sigma^2 > 0$ and $D > 0$,
there exist a probability space $(\Omega, P)$, planar white noise $\epsilon$ with variance
$\sigma^2$, and a wide-sense stationary field $X$ solving the planar AR(1) equation such that $X$
has spectral density `planarSpectralDensity a b c σSq`, $(X, \epsilon)$ are jointly wide-sense
stationary, and the combined field `Sum.elim X ε` is a centered Gaussian process. -/
theorem exists_jointly_gaussian_stationary_planarARSol {a b c σSq : ℝ}
    (hσ : 0 < σSq) (hD : 0 < planarDiscriminant a b c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsPlanarWhiteNoise ε σSq P ∧ IsPlanarStationary X P ∧ IsPlanarARSol a b c ε X P ∧
        HasPlanarSpectralDensity X (planarSpectralDensity a b c σSq) P ∧
        IsJointlyPlanarStationary X ε P ∧
        IsGaussianProcess (Sum.elim X ε) P ∧
        ∀ q : (ℤ × ℤ) ⊕ (ℤ × ℤ), ∫ ω, Sum.elim X ε q ω ∂P = 0 := by
  classical
  have hf_cont := continuous_planarSpectralDensity_of_planarDiscriminant_pos hD σSq
  have hf_int :
      IntegrableOn (planarSpectralDensity a b c σSq)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf_nn : ∀ ν : ℝ × ℝ, 0 ≤ planarSpectralDensity a b c σSq ν := fun ν ↦ by
    rw [planarSpectralDensity_apply]; exact div_nonneg hσ.le (planarDenom_nonneg a b c ν)
  obtain ⟨Ω, mΩ, P, hP, X, _, hXgp, hXmean, hXstat, hXsd⟩ :=
    exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_of_even_nonneg
      (planarSpectralDensity_neg a b c σSq) hf_nn hf_int
  let ε : ℤ × ℤ → Ω → ℝ := fun p ω ↦
    X p ω - a * X (p.1 - 1, p.2) ω - b * X (p.1, p.2 - 1) ω - c * X (p.1 - 1, p.2 - 1) ω
  have hsol : IsPlanarARSol a b c ε X P := fun i j ↦
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [ε]; ring
  have hε_stat : IsPlanarStationary ε P := IsPlanarARSol.isPlanarStationary_noise hXstat hsol
  have hX_int (q : ℤ × ℤ) : Integrable (X q) P := (hXstat.memLp q).integrable one_le_two
  have hε_mean (p : ℤ × ℤ) : ∫ ω, ε p ω ∂P = 0 := by
    dsimp only [ε]
    have h1 : Integrable (fun ω ↦ a * X (p.1 - 1, p.2) ω) P := (hX_int _).const_mul a
    have h2 : Integrable (fun ω ↦ b * X (p.1, p.2 - 1) ω) P := (hX_int _).const_mul b
    have h3 : Integrable (fun ω ↦ c * X (p.1 - 1, p.2 - 1) ω) P := (hX_int _).const_mul c
    have h01 : Integrable (fun ω ↦ X p ω - a * X (p.1 - 1, p.2) ω) P := (hX_int p).sub h1
    have h012 : Integrable (fun ω ↦ X p ω - a * X (p.1 - 1, p.2) ω - b * X (p.1, p.2 - 1) ω) P :=
      h01.sub h2
    rw [integral_sub h012 h3, integral_sub h01 h2, integral_sub (hX_int p) h1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hXmean, hXmean, hXmean, hXmean]
    ring
  have hε_sd : HasPlanarSpectralDensity ε (fun _ ↦ σSq) P := by
    have hrel := (hasPlanarSpectralDensity_ar_relation hXstat hsol hXsd).1
    have hfun : (fun ν ↦ planarDenom a b c ν * planarSpectralDensity a b c σSq ν) =
        fun _ ↦ σSq := by
      ext ν; rw [planarSpectralDensity_apply,
        mul_div_cancel₀ _ (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne']
    rwa [hfun] at hrel
  have hε_wn : IsPlanarWhiteNoise ε σSq P :=
    isPlanarWhiteNoise_of_integral_eq_zero_of_hasPlanarSpectralDensity_const hε_stat hε_mean hε_sd
  have hjoint : IsJointlyPlanarStationary X ε P := by
    refine ⟨hXstat, hε_stat, fun p h ↦ ?_⟩
    have hcov_formula (u : ℤ × ℤ) :
        cov[X (u + h), ε u; P] =
          planarAutocov X P h -
            a * planarAutocov X P (h.1 + 1, h.2) -
            b * planarAutocov X P (h.1, h.2 + 1) -
            c * planarAutocov X P (h.1 + 1, h.2 + 1) := by
      have hm0 := hXstat.memLp (u + h)
      have hm1 := hXstat.memLp u
      have hm2 := (hXstat.memLp (u.1 - 1, u.2)).const_mul a
      have hm3 := (hXstat.memLp (u.1, u.2 - 1)).const_mul b
      have hm4 := (hXstat.memLp (u.1 - 1, u.2 - 1)).const_mul c
      dsimp only [ε]
      rw [show (fun ω ↦ X u ω - a * X (u.1 - 1, u.2) ω -
            b * X (u.1, u.2 - 1) ω - c * X (u.1 - 1, u.2 - 1) ω) =
          (((X u - fun ω ↦ a * X (u.1 - 1, u.2) ω) -
            fun ω ↦ b * X (u.1, u.2 - 1) ω) -
            fun ω ↦ c * X (u.1 - 1, u.2 - 1) ω) by rfl]
      rw [covariance_sub_right hm0 ((hm1.sub hm2).sub hm3) hm4,
        covariance_sub_right hm0 (hm1.sub hm2) hm3, covariance_sub_right hm0 hm1 hm2,
        covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right,
        hXstat.cov_eq_planarAutocov, hXstat.cov_eq_planarAutocov,
        hXstat.cov_eq_planarAutocov, hXstat.cov_eq_planarAutocov]
      have hl0 : (u + h) - u = h := add_sub_cancel_left u h
      have hl1 : (u + h) - (u.1 - 1, u.2) = (h.1 + 1, h.2) := by ext <;> dsimp <;> ring
      have hl2 : (u + h) - (u.1, u.2 - 1) = (h.1, h.2 + 1) := by ext <;> dsimp <;> ring
      have hl3 : (u + h) - (u.1 - 1, u.2 - 1) = (h.1 + 1, h.2 + 1) := by ext <;> dsimp <;> ring
      rw [hl0, hl1, hl2, hl3]
    have hzero : ((0, 0) : ℤ × ℤ) + h = h := by ext <;> simp
    rw [hcov_formula p, ← hcov_formula (0, 0), hzero]
  have hgp_sum : IsGaussianProcess (Sum.elim X ε) P := by
    refine hXgp.of_isGaussianProcess ?_
    rintro (p | p)
    · exact ⟨{p}, ContinuousLinearMap.proj (R := ℝ) ⟨p, Finset.mem_singleton_self p⟩, fun _ ↦ rfl⟩
    · let p₁ : ℤ × ℤ := (p.1 - 1, p.2)
      let p₂ : ℤ × ℤ := (p.1, p.2 - 1)
      let p₃ : ℤ × ℤ := (p.1 - 1, p.2 - 1)
      let I : Finset (ℤ × ℤ) := {p, p₁, p₂, p₃}
      let L : (I → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨p, by simp [I]⟩ -
          a • ContinuousLinearMap.proj (R := ℝ) ⟨p₁, by simp [I]⟩ -
          b • ContinuousLinearMap.proj (R := ℝ) ⟨p₂, by simp [I]⟩ -
          c • ContinuousLinearMap.proj (R := ℝ) ⟨p₃, by simp [I]⟩
      exact ⟨I, L, fun ω ↦ by simp [L, ε, p₁, p₂, p₃]⟩
  refine ⟨Ω, mΩ, P, hP, ε, X, hε_wn, hXstat, hsol, hXsd, hjoint, hgp_sum, ?_⟩
  rintro (p | p)
  · exact hXmean p
  · exact hε_mean p

/-- **Necessary and sufficient condition for existence of a stationary solution.** For
$\sigma^2 > 0$ and real coefficients $a, b, c$, there exist a probability space $(\Omega, P)$,
planar white noise $\epsilon$ with variance $\sigma^2$, and a wide-sense stationary field $X$
solving the planar AR(1) equation if and only if $D > 0$. -/
theorem exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_iff {a b c σSq : ℝ}
    (hσ : 0 < σSq) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsPlanarWhiteNoise ε σSq P ∧ IsPlanarStationary X P ∧ IsPlanarARSol a b c ε X P) ↔
      0 < planarDiscriminant a b c := by
  constructor
  · rintro ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol⟩
    exact planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  · intro hD
    obtain ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol, -⟩ :=
      exists_jointly_gaussian_stationary_planarARSol hσ hD
    exact ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol⟩

/-! ### Centering and spectral density of stationary solutions -/

/-- When $D > 0$, any wide-sense stationary solution $X$ driven by planar white noise $\epsilon$
with variance $\sigma^2$ has zero expectation at every site and admits spectral density
`planarSpectralDensity a b c σSq`. -/
theorem integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = 0) ∧
      HasPlanarSpectralDensity X (planarSpectralDensity a b c σSq) P := by
  have hf1_ne : 1 - a - b - c ≠ 0 := fun h0 ↦ by
    have hD0 : planarDiscriminant a b c = 0 := by rw [planarDiscriminant_apply, h0]; ring
    linarith
  have hmean : ∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = 0 := by
    set m : ℝ := ∫ ω, X (0, 0) ω ∂P
    have hX_int (q : ℤ × ℤ) : Integrable (X q) P := (hX.memLp q).integrable one_le_two
    have hε_int : Integrable (ε (0, 0)) P := (hε.memLp (0, 0)).integrable one_le_two
    have hint_eq := integral_congr_ae (hsol 0 0)
    have h1 : Integrable (fun ω ↦ a * X ((0 : ℤ) - 1, 0) ω) P := (hX_int _).const_mul a
    have h2 : Integrable (fun ω ↦ b * X (0, (0 : ℤ) - 1) ω) P := (hX_int _).const_mul b
    have h3 : Integrable (fun ω ↦ c * X ((0 : ℤ) - 1, (0 : ℤ) - 1) ω) P := (hX_int _).const_mul c
    have h12 : Integrable (fun ω ↦ a * X ((0 : ℤ) - 1, 0) ω + b * X (0, (0 : ℤ) - 1) ω) P :=
      h1.add h2
    have h123 : Integrable (fun ω ↦ a * X ((0 : ℤ) - 1, 0) ω + b * X (0, (0 : ℤ) - 1) ω +
        c * X ((0 : ℤ) - 1, (0 : ℤ) - 1) ω) P := h12.add h3
    rw [integral_add h123 hε_int, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hX.integral_eq ((0 : ℤ) - 1, 0), hX.integral_eq (0, (0 : ℤ) - 1),
      hX.integral_eq ((0 : ℤ) - 1, (0 : ℤ) - 1), hε.integral_eq_zero (0, 0)] at hint_eq
    have hm_rel : (1 - a - b - c) * m = 0 := by dsimp only [m] at hint_eq ⊢; linarith
    have hm_zero : m = 0 := (mul_eq_zero.mp hm_rel).resolve_left hf1_ne
    exact fun p ↦ (hX.integral_eq p).trans hm_zero
  have hsd : HasPlanarSpectralDensity X (planarSpectralDensity a b c σSq) P := by
    have hf_cont := continuous_planarSpectralDensity_of_planarDiscriminant_pos hD σSq
    have hnn : ∀ᵐ ν ∂(volume.restrict planarFreqBox), 0 ≤ planarSpectralDensity a b c σSq ν :=
      Filter.Eventually.of_forall fun ν ↦ by
        rw [planarSpectralDensity_apply]; exact div_nonneg hε.nonneg (planarDenom_nonneg a b c ν)
    refine hX.hasPlanarSpectralDensity_of_spectralMeasure_eq_withDensity
      hf_cont.aestronglyMeasurable hnn ?_
    have hg_meas : Measurable (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)) :=
      (continuous_planarDenom a b c).measurable.ennreal_ofReal
    have hginv_meas : Measurable (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) :=
      (continuous_planarDenom a b c).measurable.inv.ennreal_ofReal
    have hmul_eq :
        (hX.spectralMeasure.withDensity
            (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν))).withDensity
            (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) =
          ((volume.restrict planarFreqBox).withDensity
            (fun _ ↦ ENNReal.ofReal σSq)).withDensity
            (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) := by
      rw [← planarSpectralMeasure_ar_eq_withDensity hX hε.isPlanarStationary hsol,
        hε.spectralMeasure_eq.1]
    rw [← withDensity_mul hX.spectralMeasure hg_meas hginv_meas,
      ← withDensity_mul (volume.restrict planarFreqBox) measurable_const hginv_meas] at hmul_eq
    have hlhs_one :
        ((fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)) *
          fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) = 1 := by
      ext ν; simp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (planarDenom_nonneg a b c ν),
        mul_inv_cancel₀ (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne', ENNReal.ofReal_one]
    have hrhs_sd :
        ((fun _ : ℝ × ℝ ↦ ENNReal.ofReal σSq) *
          fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)⁻¹) =
        fun ν ↦ ENNReal.ofReal (planarSpectralDensity a b c σSq ν) := by
      ext ν; simp only [Pi.mul_apply, planarSpectralDensity_apply, div_eq_mul_inv]
      rw [← ENNReal.ofReal_mul hε.nonneg]
    rwa [hlhs_one, withDensity_one, hrhs_sd] at hmul_eq
  exact ⟨hmean, hsd⟩

/-- **Centering and spectral density of a wide-sense stationary planar AR(1) solution.** When
$\sigma^2 > 0$, any wide-sense stationary field $X$ solving the planar AR(1) equation driven by
planar white noise $\epsilon$ with variance $\sigma^2$ is centered and has spectral density
`planarSpectralDensity a b c σSq`. -/
theorem integral_eq_zero_and_hasPlanarSpectralDensity_of_isPlanarARSol
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = 0) ∧
      HasPlanarSpectralDensity X (planarSpectralDensity a b c σSq) P :=
  integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol

/-! ### Explicit moving-average series solution on an arbitrary probability space -/

/-- Two-sided planar moving-average field
$$X_{i,j}(\omega) = \sum_{(k, l) \in \mathbb{Z}^2} \psi_{k,l} \epsilon_{i-k, j-l}(\omega)$$
associated with Fourier transfer coefficients `planarTransferCoeff a b c`. -/
noncomputable def planarMovingAverageSol (a b c : ℝ) {Ω : Type*}
    (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  ∑' q : ℤ × ℤ, planarTransferCoeff a b c q.1 q.2 * ε (p.1 - q.1, p.2 - q.2) ω

lemma planarMovingAverageSol_def (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) :
    planarMovingAverageSol a b c ε =
      fun p ω ↦ ∑' q : ℤ × ℤ, planarTransferCoeff a b c q.1 q.2 * ε (p.1 - q.1, p.2 - q.2) ω := by
  rfl

@[simp, grind =]
lemma planarMovingAverageSol_apply (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ)
    (p : ℤ × ℤ) (ω : Ω) :
    planarMovingAverageSol a b c ε p ω =
      ∑' q : ℤ × ℤ, planarTransferCoeff a b c q.1 q.2 * ε (p.1 - q.1, p.2 - q.2) ω := by
  rfl

/-- Almost-sure absolute summability of the moving-average double series defining
`planarMovingAverageSol` at each lattice site $p \in \mathbb{Z}^2$ when $D > 0$. -/
theorem ae_summable_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    ∀ᵐ ω ∂P,
      Summable (fun q : ℤ × ℤ ↦ |planarTransferCoeff a b c q.1 q.2 *
        ε (p.1 - q.1, p.2 - q.2) ω|) :=
  ae_summable_abs_mul_of_summable_abs
    (fun q ↦ hε.memLp (p.1 - q.1, p.2 - q.2))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq (p.1 - q.1, p.2 - q.2)).le⟩
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)

/-- Almost-sure equality between the iterated double series
$\sum_{k \in \mathbb{Z}} \sum_{l \in \mathbb{Z}} \psi_{k,l} \epsilon_{p_1 - k, p_2 - l}$ and
`planarMovingAverageSol a b c ε p` when $D > 0$. -/
theorem ae_tsum_prod_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    ∀ᵐ ω ∂P,
      (∑' k : ℤ, ∑' l : ℤ, planarTransferCoeff a b c k l * ε (p.1 - k, p.2 - l) ω) =
        planarMovingAverageSol a b c ε p ω := by
  filter_upwards [ae_summable_planarMovingAverageSol hD hε p] with ω hω
  rw [planarMovingAverageSol_apply]
  exact tsum_prod_mul_of_summable_abs_mul (a := fun q : ℤ × ℤ ↦ planarTransferCoeff a b c q.1 q.2)
    (ξ := fun q ↦ ε (p.1 - q.1, p.2 - q.2)) hω

/-- Square-integrability (`MemLp _ 2 P`) of `planarMovingAverageSol a b c ε p` when $D > 0$. -/
theorem memLp_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    MemLp (planarMovingAverageSol a b c ε p) 2 P := by
  rw [planarMovingAverageSol_def]
  exact memLp_two_tsum_of_summable_abs
    (fun q ↦ hε.memLp (p.1 - q.1, p.2 - q.2))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq (p.1 - q.1, p.2 - q.2)).le⟩
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)

/-- Unconditional $L^2(P)$ (`Lp ℝ 2 P`) convergence of the moving-average series to
`(memLp_planarMovingAverageSol hD hε p).toLp (planarMovingAverageSol a b c ε p)` when $D > 0$. -/
theorem hasSum_toLp_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    HasSum
      (fun q : ℤ × ℤ ↦
        planarTransferCoeff a b c q.1 q.2 •
          (hε.memLp (p.1 - q.1, p.2 - q.2)).toLp (ε (p.1 - q.1, p.2 - q.2)))
      ((memLp_planarMovingAverageSol hD hε p).toLp (planarMovingAverageSol a b c ε p)) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq
    (fun q ↦ hε.memLp (p.1 - q.1, p.2 - q.2))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq (p.1 - q.1, p.2 - q.2)).le⟩
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)
  have hhas := hasSum_lp_two_of_summable_abs
    (fun q ↦ hε.memLp (p.1 - q.1, p.2 - q.2))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq (p.1 - q.1, p.2 - q.2)).le⟩
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)
  have hcongr :
      (memLp_planarMovingAverageSol hD hε p).toLp (planarMovingAverageSol a b c ε p) =
        hS.toLp (fun ω ↦ ∑' q : ℤ × ℤ,
          planarTransferCoeff a b c q.1 q.2 * ε (p.1 - q.1, p.2 - q.2) ω) :=
    Lp.ext ((memLp_planarMovingAverageSol hD hε p).coeFn_toLp.trans hS.coeFn_toLp.symm)
  rwa [hcongr, htoLp]

/-- Equality in `Lp ℝ 2 P` between `(memLp_planarMovingAverageSol hD hε p).toLp _` and the
$L^2(P)$ `tsum` of weighted white-noise terms. -/
theorem toLp_planarMovingAverageSol_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    (memLp_planarMovingAverageSol hD hε p).toLp (planarMovingAverageSol a b c ε p) =
      ∑' q : ℤ × ℤ,
        planarTransferCoeff a b c q.1 q.2 •
          (hε.memLp (p.1 - q.1, p.2 - q.2)).toLp (ε (p.1 - q.1, p.2 - q.2)) :=
  (hasSum_toLp_planarMovingAverageSol hD hε p).tsum_eq.symm

/-- Wide-sense stationarity of `planarMovingAverageSol a b c ε` when $D > 0$. -/
theorem isPlanarStationary_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) :
    IsPlanarStationary (planarMovingAverageSol a b c ε) P := by
  have heq : planarMovingAverageSol a b c ε =
      fun p ω ↦ ∑' q : ℤ × ℤ, planarTransferCoeff a b c q.1 q.2 * ε (p - q) ω := by
    ext p ω; rw [planarMovingAverageSol_apply]; rfl
  rw [heq]
  exact hε.isPlanarStationary.linearFilter
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)

/-- Joint wide-sense stationarity of `planarMovingAverageSol a b c ε` and $\epsilon$ when
$D > 0$. -/
theorem isJointlyPlanarStationary_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) :
    IsJointlyPlanarStationary (planarMovingAverageSol a b c ε) ε P := by
  have heq : planarMovingAverageSol a b c ε =
      fun p ω ↦ ∑' q : ℤ × ℤ, planarTransferCoeff a b c q.1 q.2 * ε (p - q) ω := by
    ext p ω; rw [planarMovingAverageSol_apply]; rfl
  rw [heq]
  exact hε.isPlanarStationary.isJointlyPlanarStationary_linearFilter
    (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD)

/-- When $D > 0$, `planarMovingAverageSol a b c ε` solves the planar AR(1) equation almost
everywhere at every lattice site. -/
theorem isPlanarARSol_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) :
    IsPlanarARSol a b c ε (planarMovingAverageSol a b c ε) P := by
  intro i j
  filter_upwards [ae_summable_planarMovingAverageSol hD hε (i, j),
    ae_summable_planarMovingAverageSol hD hε (i - 1, j),
    ae_summable_planarMovingAverageSol hD hε (i, j - 1),
    ae_summable_planarMovingAverageSol hD hε (i - 1, j - 1)] with ω h00 h10 h01 h11
  have hs00 := Summable.of_abs h00
  have hshift (d : ℤ × ℤ)
      (hd : Summable fun q : ℤ × ℤ ↦
        |planarTransferCoeff a b c q.1 q.2 * ε ((i - d.1) - q.1, (j - d.2) - q.2) ω|) :
      Summable (fun q : ℤ × ℤ ↦
          planarTransferCoeff a b c (q.1 - d.1) (q.2 - d.2) * ε (i - q.1, j - q.2) ω) ∧
        planarMovingAverageSol a b c ε (i - d.1, j - d.2) ω =
          ∑' q : ℤ × ℤ,
            planarTransferCoeff a b c (q.1 - d.1) (q.2 - d.2) * ε (i - q.1, j - q.2) ω := by
    let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.subRight d
    have hfun :
        (fun q : ℤ × ℤ ↦ planarTransferCoeff a b c (e q).1 (e q).2 *
            ε ((i - d.1) - (e q).1, (j - d.2) - (e q).2) ω) =
          fun q : ℤ × ℤ ↦
            planarTransferCoeff a b c (q.1 - d.1) (q.2 - d.2) * ε (i - q.1, j - q.2) ω := by
      ext q; simp only [e, Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub]
      rw [show (i - d.1) - (q.1 - d.1) = i - q.1 by ring,
        show (j - d.2) - (q.2 - d.2) = j - q.2 by ring]
    refine ⟨hfun ▸ e.summable_iff.mpr (Summable.of_abs hd), ?_⟩
    rw [planarMovingAverageSol_apply, ← e.tsum_eq]
    exact congrArg tsum hfun
  obtain ⟨hs10, ht10⟩ := hshift (1, 0) (by simpa only [sub_zero] using h10)
  obtain ⟨hs01, ht01⟩ := hshift (0, 1) (by simpa only [sub_zero] using h01)
  obtain ⟨hs11, ht11⟩ := hshift (1, 1) h11
  simp only [sub_zero] at hs10 ht10 hs01 ht01
  have hcomb :
      planarMovingAverageSol a b c ε (i, j) ω -
        a * planarMovingAverageSol a b c ε (i - 1, j) ω -
        b * planarMovingAverageSol a b c ε (i, j - 1) ω -
        c * planarMovingAverageSol a b c ε (i - 1, j - 1) ω = ε (i, j) ω := by
    rw [planarMovingAverageSol_apply (a := a) (b := b) (c := c) (ε := ε) (p := (i, j)),
      ht10, ht01, ht11, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hs00.tsum_sub (hs10.mul_left a),
      ← (hs00.sub (hs10.mul_left a)).tsum_sub (hs01.mul_left b),
      ← ((hs00.sub (hs10.mul_left a)).sub (hs01.mul_left b)).tsum_sub (hs11.mul_left c)]
    have hcongr :
        (∑' q : ℤ × ℤ,
          (planarTransferCoeff a b c q.1 q.2 * ε (i - q.1, j - q.2) ω -
            a * (planarTransferCoeff a b c (q.1 - 1) q.2 * ε (i - q.1, j - q.2) ω) -
            b * (planarTransferCoeff a b c q.1 (q.2 - 1) * ε (i - q.1, j - q.2) ω) -
            c * (planarTransferCoeff a b c (q.1 - 1) (q.2 - 1) * ε (i - q.1, j - q.2) ω))) =
        ∑' q : ℤ × ℤ,
          (if q.1 = 0 ∧ q.2 = 0 then (1 : ℝ) else 0) * ε (i - q.1, j - q.2) ω := by
      refine tsum_congr fun q ↦ ?_
      rw [← planarTransferCoeff_recurrence_of_planarDiscriminant_pos hD q.1 q.2]
      ring
    rw [hcongr, tsum_eq_single (0, 0)]
    · simp
    · intro q hq
      have hnot : ¬ (q.1 = 0 ∧ q.2 = 0) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [hnot]
  linarith

/-- **Restatement of the existence theorem on a fixed probability space.** Given a probability
space $(\Omega, P)$ carrying planar white noise $\epsilon$ with positive variance $\sigma^2 > 0$,
there exists a wide-sense stationary random field $X : \mathbb{Z} \times \mathbb{Z} \to \Omega \to
\mathbb{R}$ on $(\Omega, P)$ solving `IsPlanarARSol a b c ε X P` if and only if
`0 < planarDiscriminant a b c`. -/
theorem exists_isPlanarStationary_sol_of_whiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) :
    (∃ X : ℤ × ℤ → Ω → ℝ, IsPlanarStationary X P ∧ IsPlanarARSol a b c ε X P) ↔
      0 < planarDiscriminant a b c := by
  constructor
  · rintro ⟨X, hX, hsol⟩
    exact planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  · intro hD
    exact ⟨planarMovingAverageSol a b c ε,
      isPlanarStationary_planarMovingAverageSol hD hε,
      isPlanarARSol_planarMovingAverageSol hD hε⟩

end Papers.arxiv_2402_01563
