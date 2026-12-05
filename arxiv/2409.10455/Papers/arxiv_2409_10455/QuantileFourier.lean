module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10455.Cyclostationary
public import Papers.arxiv_2409_10455.QuantileRegression
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantile Fourier Regression, Fourier Basis Theory, and Two-Frequency Modulated Expansions

This module formalizes Section 2 (`\label{s:QFR}`, `\eqref{eq:QR}`, `\eqref{eq:Fourier_basis}`),
the sinusoidal probability-range characterization used in Section 3
(`\eqref{eq:example_ineq_constraints}`), and the Appendix two-frequency modulated Fourier bases
(`\eqref{eq:FR1}` and `\eqref{eq:FR2}`, together with Section 6's quadratic parameter growth and
$r = 1$ to $r = 2$ harmonic improvement) of Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri,
*"Quantile Fourier regressions for decision making under uncertainty"*, `arXiv:2409.10455v1`,
under standard Lean axioms:

1. **Real Fourier Basis (`\eqref{eq:Fourier_basis}`) and Sinusoidal Range Bounds**:
   angular frequency `fourierOmega T = 2 * π / T`, the $(2r + 1)$-element real trigonometric basis
   `fourierBasis T r` ($b_0(t) = 1$, $b_{2k - 1}(t) = \cos(k \omega t)$,
   $b_{2k}(t) = \sin(k \omega t)$ for $k = 1, \dots, r$), smoothness (`ContDiff`), continuity,
   $T$-periodicity, trigonometric expansions `fourierExpansion T r β`, exact $L^2([0, T])$
   orthogonality (`integral_fourierBasis_mul_fourierBasis`), linear independence
   `linearIndependent_fourierBasis`, unique coefficient recovery, exact span dimension
   `finrank_span_fourierBasis` ($2r + 1$), and exact sinusoidal range characterizations
   `sinusoid_mem_Icc_iff` and `sinusoid_mem_Icc_zero_one_iff`.
2. **Cyclostationary Quantile Models (`\eqref{eq:QR}`) and Quantile Fourier Regression**:
   direct bridge from `ProbabilityTheory.IsCyclostationary` to periodic CDF quantiles
   (`IsCyclostationary.measureReal_le_add_period`), the quantile Fourier model predicate
   `IsQuantileFourierModel`, empirical quantile Fourier loss `quantileFourierLoss` built on
   `Statistics.empiricalQuantileLoss`, convexity, exact linear programming reduction via
   `Statistics.IsQuantileLPFeasible` and `Statistics.quantileLPObj`, and harmonic-order infimum
   monotonicity (`sInf_range_quantileFourierLoss_le_of_le`).
3. **Commensurate Multi-Periodicity and Appendix Two-Frequency Modulated Bases
   (`\eqref{eq:FR1}`, `\eqref{eq:FR2}`)**:
   closure of commensurate periods (`periodic_of_dvd`, linear combinations, and products), the
   product-modulated basis `twoFreqFourierBasis Tday Tyear r` with quadratic cardinality
   $(2r + 1)^2$ ($9$ at $r = 1$, $25$ at $r = 2$), exact printed formulas `twoFreqQuantileR1`
   (`\eqref{eq:FR1}`) and `twoFreqQuantileR2` (`\eqref{eq:FR2}`) with bidirectional range
   equivalences, exact linear independence `linearIndependent_twoFreqFourierBasis` under harmonic
   separation $2r < M$ (instantiated concretely on hourly diurnal/annual periods `Tday = 24`,
   `Tyear = 8760` for $r = 1$ and $r = 2$), universal empirical loss improvement from $r = 1$ to
   $r = 2$, and a concrete double-peaked diurnal sample witness where $r = 2$ achieves strictly
   lower quantile loss (`0 < loss_r1`) than $r = 1$.

## Main declarations

- `fourierOmega`, `fourierBasis`, `fourierExpansion`, `continuous_fourierBasis`,
  `contDiff_fourierBasis`, `periodic_fourierBasis`, `integral_fourierBasis_mul_fourierBasis`,
  `linearIndependent_fourierBasis`, `fourierExpansion_eq_iff`, `finrank_span_fourierBasis`.
- `sinusoid_mem_Icc_iff`, `sinusoid_mem_Icc_zero_one_iff`.
- `measureReal_le_add_period_of_isCyclostationary`, `IsQuantileFourierModel`,
  `quantileFourierLoss`, `convexOn_quantileFourierLoss`, `isMinOn_quantileFourierLP_iff`,
  `sInf_quantileFourierLP_eq`, `sInf_range_quantileFourierLoss_le_of_le`.
- `periodic_of_dvd`, `twoFreqFourierBasis`, `card_twoFreqFourierBasis_index`,
  `periodic_twoFreqFourierBasis_of_dvd`, `twoFreqQuantileR1`, `twoFreqQuantileR2`,
  `range_twoFreqQuantileR1_eq`, `range_twoFreqQuantileR2_eq`,
  `linearIndependent_twoFreqFourierBasis`, `linearIndependent_twoFreqFourierBasis_hourly`,
  `sInf_range_twoFreqQuantileLoss_r2_le_r1`, `exists_diurnal_doublePeak_strict_r2_improvement`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10455v1`):

- Section 2, lines 117–122 (cyclostationary processes and integer-offset marginal invariance):
  `measureReal_le_add_period_of_isCyclostationary`,
  `isCyclostationary_quantile_periodicity`.
- Section 2, lines 140–166 (`\eqref{eq:QR}` and `\eqref{eq:Fourier_basis}`): `fourierOmega`,
  `fourierBasis`, `fourierExpansion`, `contDiff_fourierBasis`, `periodic_fourierBasis`,
  `integral_fourierBasis_mul_fourierBasis`, `linearIndependent_fourierBasis`,
  `finrank_span_fourierBasis`, `IsQuantileFourierModel`.
- Section 2, lines 169–180 (quantile Fourier regression and LP reduction): `quantileFourierLoss`,
  `convexOn_quantileFourierLoss`, `isMinOn_quantileFourierLP_iff`, `sInf_quantileFourierLP_eq`,
  `sInf_range_quantileFourierLoss_le_of_le`.
- Section 2, lines 201–206 (commensurate multiple periods): `periodic_of_dvd`,
  `periodic_sum_of_dvd`, `periodic_mul_of_dvd`.
- Section 3, lines 290–300 (`\eqref{eq:example_ineq_constraints}`): `sinusoid_mem_Icc_iff`,
  `sinusoid_mem_Icc_zero_one_iff`.
- Section 6, lines 625–631 & 709–713 and Appendix, lines 964–993 (`\eqref{eq:FR1}`,
  `\eqref{eq:FR2}`): `twoFreqFourierBasis`, `card_twoFreqFourierBasis_index`,
  `periodic_twoFreqFourierBasis_of_dvd`, `twoFreqQuantileR1`, `twoFreqQuantileR2`,
  `range_twoFreqQuantileR1_eq`, `range_twoFreqQuantileR2_eq`,
  `linearIndependent_twoFreqFourierBasis`, `linearIndependent_twoFreqFourierBasis_hourly`,
  `sInf_range_twoFreqQuantileLoss_r2_le_r1`,
  `exists_diurnal_doublePeak_strict_r2_improvement`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Statistics

namespace Papers.arxiv_2409_10455

/-! ### 1. Real Fourier Basis (`\eqref{eq:Fourier_basis}`), Orthogonality, and Dimension -/

section FourierBasis

/-- Fundamental angular frequency $\omega = 2\pi / T$ associated with period $T$. -/
noncomputable def fourierOmega (T : ℝ) : ℝ := 2 * Real.pi / T
lemma fourierOmega_def (T : ℝ) : fourierOmega T = 2 * Real.pi / T := rfl
/-- Angular frequency $\omega = 2\pi / T$ is strictly positive when $T > 0$. -/
theorem fourierOmega_pos {T : ℝ} (hT : 0 < T) : 0 < fourierOmega T :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) hT
/-- Angular frequency $\omega = 2\pi / T$ is nonzero when $T \ne 0$. -/
theorem fourierOmega_ne_zero {T : ℝ} (hT : T ≠ 0) : fourierOmega T ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT

/-- Real Fourier basis of order $r$ and period $T$ indexed by `Fin (2 * r + 1)`:
$b_0(t) = 1$, $b_{2k - 1}(t) = \cos(k \omega t)$, and $b_{2k}(t) = \sin(k \omega t)$ for
$k = 1, \dots, r$, where $\omega = 2\pi / T$. -/
noncomputable def fourierBasis (T : ℝ) (r : ℕ) (j : Fin (2 * r + 1)) (t : ℝ) : ℝ :=
  if j.1 = 0 then 1
  else if j.1 % 2 = 1 then Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * fourierOmega T * t)
  else Real.sin (((j.1 / 2 : ℕ) : ℝ) * fourierOmega T * t)
lemma fourierBasis_def (T : ℝ) (r : ℕ) (j : Fin (2 * r + 1)) (t : ℝ) :
    fourierBasis T r j t =
      if j.1 = 0 then 1
      else if j.1 % 2 = 1 then Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * fourierOmega T * t)
      else Real.sin (((j.1 / 2 : ℕ) : ℝ) * fourierOmega T * t) := rfl

/-- Constant basis element $b_0(t) = 1$. -/
@[simp, grind =] theorem fourierBasis_zero (T : ℝ) (r : ℕ) (t : ℝ) :
    fourierBasis T r 0 t = 1 := by simp [fourierBasis_def]

/-- Odd-index cosine basis element $b_{2k + 1}(t) = \cos((k + 1) \omega t)$. -/
@[simp, grind =]
theorem fourierBasis_odd (T : ℝ) {r k : ℕ} (hk : 2 * k + 1 < 2 * r + 1) (t : ℝ) :
    fourierBasis T r ⟨2 * k + 1, hk⟩ t =
      Real.cos (((k + 1 : ℕ) : ℝ) * fourierOmega T * t) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp [fourierBasis_def, h1, hdiv]

/-- Positive even-index sine basis element $b_{2(k + 1)}(t) = \sin((k + 1) \omega t)$. -/
@[simp, grind =]
theorem fourierBasis_even_succ (T : ℝ) {r k : ℕ} (hk : 2 * (k + 1) < 2 * r + 1) (t : ℝ) :
    fourierBasis T r ⟨2 * (k + 1), hk⟩ t =
      Real.sin (((k + 1 : ℕ) : ℝ) * fourierOmega T * t) := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
  simp [fourierBasis_def, h0, hdiv]

/-- Every Fourier basis function $b_j$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_fourierBasis (T : ℝ) (r : ℕ) (j : Fin (2 * r + 1)) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fourierBasis T r j) := by
  by_cases h0 : j.1 = 0
  · have hfun : fourierBasis T r j = fun _ ↦ 1 := funext fun t ↦ by simp [fourierBasis_def, h0]
    rw [hfun]; exact contDiff_const
  · by_cases h1 : j.1 % 2 = 1
    · have hfun : fourierBasis T r j =
          fun t ↦ Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * fourierOmega T * t) :=
        funext fun t ↦ by simp [fourierBasis_def, h0, h1]
      rw [hfun]; exact (contDiff_const.mul contDiff_id).cos
    · have hfun : fourierBasis T r j =
          fun t ↦ Real.sin (((j.1 / 2 : ℕ) : ℝ) * fourierOmega T * t) :=
        funext fun t ↦ by simp [fourierBasis_def, h0, h1]
      rw [hfun]; exact (contDiff_const.mul contDiff_id).sin

/-- Every Fourier basis function $b_j$ is continuous on $\mathbb{R}$. -/
theorem continuous_fourierBasis (T : ℝ) (r : ℕ) (j : Fin (2 * r + 1)) :
    Continuous (fourierBasis T r j) := (contDiff_fourierBasis T r j 0).continuous

/-- Every Fourier basis function $b_j$ is $T$-periodic whenever $T > 0$. -/
theorem periodic_fourierBasis {T : ℝ} (hT : 0 < T) (r : ℕ) (j : Fin (2 * r + 1)) :
    Function.Periodic (fourierBasis T r j) T := by
  intro t; have hTne : T ≠ 0 := hT.ne'; rw [fourierBasis_def, fourierBasis_def]
  split_ifs with h0 h1
  · rfl
  · rw [show ((((j.1 + 1) / 2 : ℕ) : ℝ) * fourierOmega T * (t + T)) =
        (((j.1 + 1) / 2 : ℕ) : ℝ) * fourierOmega T * t +
          (((j.1 + 1) / 2 : ℕ) : ℝ) * (2 * Real.pi) by rw [fourierOmega_def]; field_simp [hTne],
      Real.cos_add_nat_mul_two_pi]
  · rw [show (((j.1 / 2 : ℕ) : ℝ) * fourierOmega T * (t + T)) =
        ((j.1 / 2 : ℕ) : ℝ) * fourierOmega T * t +
          ((j.1 / 2 : ℕ) : ℝ) * (2 * Real.pi) by rw [fourierOmega_def]; field_simp [hTne],
      Real.sin_add_nat_mul_two_pi]

/-- Integer-period specialization of `periodic_fourierBasis` for `T : ℕ` with `0 < T`. -/
theorem periodic_fourierBasis_nat {T : ℕ} (hT : 0 < T) (r : ℕ) (j : Fin (2 * r + 1)) :
    Function.Periodic (fourierBasis (T : ℝ) r j) (T : ℝ) :=
  periodic_fourierBasis (Nat.cast_pos.mpr hT) r j

/-- Real trigonometric polynomial expansion $\sum_{j = 0}^{2r} \beta_j b_j(t)$ using
`Statistics.basisLinearComb`. -/
noncomputable def fourierExpansion (T : ℝ) (r : ℕ) (β : Fin (2 * r + 1) → ℝ) : ℝ → ℝ :=
  Statistics.basisLinearComb (fourierBasis T r) β
lemma fourierExpansion_def (T : ℝ) (r : ℕ) (β : Fin (2 * r + 1) → ℝ) :
    fourierExpansion T r β = Statistics.basisLinearComb (fourierBasis T r) β := rfl
@[simp, grind =] theorem fourierExpansion_apply (T : ℝ) (r : ℕ) (β : Fin (2 * r + 1) → ℝ) (t : ℝ) :
    fourierExpansion T r β t = ∑ j : Fin (2 * r + 1), β j * fourierBasis T r j t :=
  Statistics.basisLinearComb_def (fourierBasis T r) β t

private lemma continuous_finset_sum_real {X γ : Type*} [TopologicalSpace X] (s : Finset γ)
    {f : γ → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_add_continuous {a b : ℝ} (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in a..b, (f t + g t) = (∫ t in a..b, f t) + ∫ t in a..b, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma intervalIntegral_sum_real {γ : Type*} (s : Finset γ) {a b : ℝ} (f : γ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : ∀ t : ℝ, ∑ i ∈ insert x s, f i t = f x t + ∑ i ∈ s, f i t :=
      fun t ↦ Finset.sum_insert hx
    simp_rw [hfun]
    rw [intervalIntegral_add_continuous (f x) (fun t ↦ ∑ i ∈ s, f i t)
        (hf x (Finset.mem_insert_self x s))
        (continuous_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Every Fourier expansion `fourierExpansion T r β` is continuous on $\mathbb{R}$. -/
theorem continuous_fourierExpansion (T : ℝ) (r : ℕ) (β : Fin (2 * r + 1) → ℝ) :
    Continuous (fourierExpansion T r β) := by
  have hfun : fourierExpansion T r β =
      fun t ↦ ∑ j : Fin (2 * r + 1), β j * fourierBasis T r j t :=
    funext (fourierExpansion_apply T r β)
  rw [hfun]
  exact continuous_finset_sum_real Finset.univ fun j _ ↦
    continuous_const.mul (continuous_fourierBasis T r j)

/-- Every Fourier expansion `fourierExpansion T r β` is $T$-periodic whenever $T > 0$. -/
theorem periodic_fourierExpansion {T : ℝ} (hT : 0 < T) (r : ℕ) (β : Fin (2 * r + 1) → ℝ) :
    Function.Periodic (fourierExpansion T r β) T := fun t ↦ by
  simp only [fourierExpansion_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [periodic_fourierBasis hT r j t]

private lemma integral_cos_int_omega {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ∫ t in (0 : ℝ)..T, Real.cos ((n : ℝ) * fourierOmega T * t) = if n = 0 then T else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn]
    have hc : (n : ℝ) * fourierOmega T ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) (fourierOmega_ne_zero hT.ne')
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hc]
    have hmul : (n : ℝ) * fourierOmega T * T = (2 * n : ℤ) * Real.pi := by
      rw [fourierOmega_def]; have hTne : T ≠ 0 := hT.ne'; push_cast; field_simp [hTne]
    rw [mul_zero, hmul, integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]

private lemma integral_sin_int_omega {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ∫ t in (0 : ℝ)..T, Real.sin ((n : ℝ) * fourierOmega T * t) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hc : (n : ℝ) * fourierOmega T ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) (fourierOmega_ne_zero hT.ne')
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x) hc]
    have hmul : (n : ℝ) * fourierOmega T * T = (n : ℝ) * (2 * Real.pi) := by
      rw [fourierOmega_def]
      have hTne : T ≠ 0 := hT.ne'
      field_simp [hTne]
    rw [mul_zero, hmul, integral_sin, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self, smul_zero]

private lemma continuous_cos_mul (c : ℝ) : Continuous (fun t : ℝ ↦ Real.cos (c * t)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma continuous_sin_mul (c : ℝ) : Continuous (fun t : ℝ ↦ Real.sin (c * t)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma omega_sub_add_cast (T : ℝ) (m n : ℤ) (t : ℝ) :
    ((m : ℝ) * fourierOmega T * t - (n : ℝ) * fourierOmega T * t =
      (((m - n : ℤ) : ℝ) * fourierOmega T * t)) ∧
    ((m : ℝ) * fourierOmega T * t + (n : ℝ) * fourierOmega T * t =
      (((m + n : ℤ) : ℝ) * fourierOmega T * t)) := by
  push_cast; constructor <;> ring

private lemma integral_cos_mul_cos_int {T : ℝ} (hT : 0 < T) (m n : ℤ) :
    ∫ t in (0 : ℝ)..T,
      Real.cos ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) =
      (if m = n then T / 2 else 0) + (if m = -n then T / 2 else 0) := by
  have hprod : ∀ t : ℝ,
      Real.cos ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) =
        Real.cos (((m - n : ℤ) : ℝ) * fourierOmega T * t) / 2 +
          Real.cos (((m + n : ℤ) : ℝ) * fourierOmega T * t) / 2 := fun t ↦ by
    have h2 := Real.two_mul_cos_mul_cos ((m : ℝ) * fourierOmega T * t)
      ((n : ℝ) * fourierOmega T * t)
    rw [(omega_sub_add_cast T m n t).1, (omega_sub_add_cast T m n t).2] at h2; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_add
      ((continuous_cos_mul _).div_const 2 |>.intervalIntegrable _ _)
      ((continuous_cos_mul _).div_const 2 |>.intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_omega hT, integral_cos_int_omega hT]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma integral_sin_mul_sin_int {T : ℝ} (hT : 0 < T) (m n : ℤ) :
    ∫ t in (0 : ℝ)..T,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.sin ((n : ℝ) * fourierOmega T * t) =
      (if m = n then T / 2 else 0) - (if m = -n then T / 2 else 0) := by
  have hprod : ∀ t : ℝ,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.sin ((n : ℝ) * fourierOmega T * t) =
        Real.cos (((m - n : ℤ) : ℝ) * fourierOmega T * t) / 2 -
          Real.cos (((m + n : ℤ) : ℝ) * fourierOmega T * t) / 2 := fun t ↦ by
    have h2 := Real.two_mul_sin_mul_sin ((m : ℝ) * fourierOmega T * t)
      ((n : ℝ) * fourierOmega T * t)
    rw [(omega_sub_add_cast T m n t).1, (omega_sub_add_cast T m n t).2] at h2; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
      ((continuous_cos_mul _).div_const 2 |>.intervalIntegrable _ _)
      ((continuous_cos_mul _).div_const 2 |>.intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_omega hT, integral_cos_int_omega hT]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma integral_sin_mul_cos_int {T : ℝ} (hT : 0 < T) (m n : ℤ) :
    ∫ t in (0 : ℝ)..T,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) = 0 := by
  have hprod : ∀ t : ℝ,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) =
        Real.sin (((m - n : ℤ) : ℝ) * fourierOmega T * t) / 2 +
          Real.sin (((m + n : ℤ) : ℝ) * fourierOmega T * t) / 2 := fun t ↦ by
    have h2 := Real.two_mul_sin_mul_cos ((m : ℝ) * fourierOmega T * t)
      ((n : ℝ) * fourierOmega T * t)
    rw [(omega_sub_add_cast T m n t).1, (omega_sub_add_cast T m n t).2] at h2; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_add
      ((continuous_sin_mul _).div_const 2 |>.intervalIntegrable _ _)
      ((continuous_sin_mul _).div_const 2 |>.intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_sin_int_omega hT, integral_sin_int_omega hT]
  norm_num

private lemma integral_cos_mul_cos_omega {T : ℝ} (hT : 0 < T) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..T,
      Real.cos ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) =
      if m = n then T / 2 else 0 := by
  have h := integral_cos_mul_cos_int hT (m : ℤ) (n : ℤ); push_cast at h
  rw [h, ite_eq_right (by omega : ¬((m : ℤ) = -(n : ℤ))), add_zero]
  exact if_congr (by omega) rfl rfl

private lemma integral_sin_mul_sin_omega {T : ℝ} (hT : 0 < T) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..T,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.sin ((n : ℝ) * fourierOmega T * t) =
      if m = n then T / 2 else 0 := by
  have h := integral_sin_mul_sin_int hT (m : ℤ) (n : ℤ); push_cast at h
  rw [h, ite_eq_right (by omega : ¬((m : ℤ) = -(n : ℤ))), sub_zero]
  exact if_congr (by omega) rfl rfl

private lemma integral_sin_mul_cos_omega {T : ℝ} (hT : 0 < T) (m n : ℕ) :
    ∫ t in (0 : ℝ)..T,
      Real.sin ((m : ℝ) * fourierOmega T * t) * Real.cos ((n : ℝ) * fourierOmega T * t) = 0 := by
  simpa only [Int.cast_natCast] using integral_sin_mul_cos_int hT (m : ℤ) (n : ℤ)

/-- Exact $L^2([0, T])$ orthogonality of the real Fourier basis (`\eqref{eq:Fourier_basis}`):
for $T > 0$, $\int_0^T b_i(t) b_j(t)\,dt$ equals $T$ if $i = j = 0$, $T / 2$ if $i = j > 0$, and
$0$ if $i \ne j$. -/
theorem integral_fourierBasis_mul_fourierBasis {T : ℝ} (hT : 0 < T) (r : ℕ)
    (i j : Fin (2 * r + 1)) :
    ∫ t in (0 : ℝ)..T, fourierBasis T r i t * fourierBasis T r j t =
      if i = j then (if i.1 = 0 then T else T / 2) else 0 := by
  simp_rw [fourierBasis_def]
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · simp [hj0, Fin.ext (hi0.trans hj0.symm)]
    · rw [ite_eq_right (fun h ↦ hj0 (by rw [← h]; exact hi0))]
      by_cases hj1 : j.1 % 2 = 1
      · simp only [hi0, ↓reduceIte, hj0, hj1, one_mul]
        simpa only [Int.cast_natCast,
          ite_eq_right (show ((((j.1 + 1) / 2 : ℕ) : ℤ)) ≠ 0 by omega)] using
          integral_cos_int_omega hT (((j.1 + 1) / 2 : ℕ) : ℤ)
      · simp only [hi0, ↓reduceIte, hj0, hj1, one_mul]
        simpa only [Int.cast_natCast] using integral_sin_int_omega hT ((j.1 / 2 : ℕ) : ℤ)
  · by_cases hj0 : j.1 = 0
    · rw [ite_eq_right (fun h ↦ hi0 (by rw [h]; exact hj0))]
      by_cases hi1 : i.1 % 2 = 1
      · simp only [hi0, ↓reduceIte, hi1, hj0, mul_one]
        simpa only [Int.cast_natCast,
          ite_eq_right (show ((((i.1 + 1) / 2 : ℕ) : ℤ)) ≠ 0 by omega)] using
          integral_cos_int_omega hT (((i.1 + 1) / 2 : ℕ) : ℤ)
      · simp only [hi0, ↓reduceIte, hi1, hj0, mul_one]
        simpa only [Int.cast_natCast] using integral_sin_int_omega hT ((i.1 / 2 : ℕ) : ℤ)
    · by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
      · simp only [hi0, ↓reduceIte, hi1, hj0, hj1]
        rw [integral_cos_mul_cos_omega hT ((i.1 + 1) / 2) ((j.1 + 1) / 2) (by omega) (by omega)]
        have hiff : (i.1 + 1) / 2 = (j.1 + 1) / 2 ↔ i = j :=
          ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
        by_cases hij : i = j
        · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij]
        · rw [ite_eq_right (mt hiff.mp hij), ite_eq_right hij]
      · have hij : i ≠ j := fun h ↦ hj1 (by rw [← h]; exact hi1)
        simp only [hi0, ↓reduceIte, hi1, hj0, hj1, ite_eq_right hij]
        simp_rw [mul_comm (Real.cos _)]
        exact integral_sin_mul_cos_omega hT (j.1 / 2) ((i.1 + 1) / 2)
      · have hij : i ≠ j := fun h ↦ hi1 (by rw [h]; exact hj1)
        simp only [hi0, ↓reduceIte, hi1, hj0, hj1, ite_eq_right hij]
        exact integral_sin_mul_cos_omega hT (i.1 / 2) ((j.1 + 1) / 2)
      · simp only [hi0, ↓reduceIte, hi1, hj0, hj1]
        rw [integral_sin_mul_sin_omega hT (i.1 / 2) (j.1 / 2) (by omega) (by omega)]
        have hiff : i.1 / 2 = j.1 / 2 ↔ i = j := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
        by_cases hij : i = j
        · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij]
        · rw [ite_eq_right (mt hiff.mp hij), ite_eq_right hij]

/-- Linear independence over $\mathbb{R}$ of the real Fourier basis (`\eqref{eq:Fourier_basis}`)
for any $T > 0$ and harmonic order $r \in \mathbb{N}$. -/
theorem linearIndependent_fourierBasis {T : ℝ} (hT : 0 < T) (r : ℕ) :
    LinearIndependent ℝ (fourierBasis T r) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hzero : ∫ t in (0 : ℝ)..T,
      (∑ j : Fin (2 * r + 1), c j * fourierBasis T r j t) * fourierBasis T r i t = 0 := by
    have hfun : ∀ t : ℝ, (∑ j : Fin (2 * r + 1), c j * fourierBasis T r j t) = 0 := fun t ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc t
    simp_rw [hfun, zero_mul]; exact intervalIntegral.integral_zero
  simp_rw [Finset.sum_mul, mul_assoc] at hzero
  rw [intervalIntegral_sum_real Finset.univ
      (fun j t ↦ c j * (fourierBasis T r j t * fourierBasis T r i t)) fun j _ ↦
      continuous_const.mul ((continuous_fourierBasis T r j).mul (continuous_fourierBasis T r i))]
    at hzero
  have hterm : ∀ j : Fin (2 * r + 1),
      ∫ t in (0 : ℝ)..T, c j * (fourierBasis T r j t * fourierBasis T r i t) =
        if j = i then c i * (if i.1 = 0 then T else T / 2) else 0 := fun j ↦ by
    rw [intervalIntegral.integral_const_mul, integral_fourierBasis_mul_fourierBasis hT r j i]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm] at hzero; rw [Finset.sum_ite_eq' Finset.univ i] at hzero
  simp only [Finset.mem_univ, ↓reduceIte] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by split_ifs <;> positivity)

/-- Unique coefficient recovery for real Fourier expansions when $T > 0$: two parameter vectors
define the same function on $\mathbb{R}$ if and only if they are equal. -/
theorem fourierExpansion_eq_iff {T : ℝ} (hT : 0 < T) {r : ℕ} {β₁ β₂ : Fin (2 * r + 1) → ℝ} :
    fourierExpansion T r β₁ = fourierExpansion T r β₂ ↔ β₁ = β₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hdiff : ∑ j : Fin (2 * r + 1), (β₁ j - β₂ j) • fourierBasis T r j = 0 := by
    funext t; have ht := congrFun h t; simp only [fourierExpansion_apply] at ht
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero] using ht
  exact funext fun j ↦ sub_eq_zero.mp
    ((Fintype.linearIndependent_iff.mp (linearIndependent_fourierBasis hT r)) _ hdiff j)

/-- Exact finite dimension: the real span of the order-$r$ Fourier basis has dimension $2r + 1$. -/
theorem finrank_span_fourierBasis {T : ℝ} (hT : 0 < T) (r : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fourierBasis T r))) = 2 * r + 1 := by
  rw [finrank_span_eq_card (linearIndependent_fourierBasis hT r), Fintype.card_fin]

end FourierBasis

/-! ### 2. Sinusoidal Range Characterization (`\eqref{eq:example_ineq_constraints}`) -/

section SinusoidRange

/-- Exact global range bound for a single-frequency sinusoid: for $\omega \ne 0$,
$c_0 + c_1 \cos(\omega t) + c_2 \sin(\omega t) \in [a, b]$ holds for all $t \in \mathbb{R}$ if and
only if $\sqrt{c_1^2 + c_2^2} \le \min(c_0 - a, b - c_0)$. -/
theorem sinusoid_mem_Icc_iff {ω : ℝ} (hω : ω ≠ 0) (c₀ c₁ c₂ a b : ℝ) :
    (∀ t : ℝ, c₀ + c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t) ∈ Set.Icc a b) ↔
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ min (c₀ - a) (b - c₀) := by
  set R : ℝ := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro hall
    by_cases hR0 : R = 0
    · have h0 := hall 0
      have hc12 : c₁ ^ 2 + c₂ ^ 2 = 0 := by nlinarith [hR_sq, hR0]
      have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂, hc12]
      have hc2 : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂, hc12]
      simp only [hc1, hc2, zero_mul, add_zero, Set.mem_Icc] at h0
      rw [hR0, le_min_iff]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hc1_le : |c₁| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c₂])
      have hdiv_le : c₁ / R ≤ 1 := (div_le_one hRpos).mpr ((le_abs_self c₁).trans hc1_le)
      have hdiv_ge : -1 ≤ c₁ / R := by rw [le_div_iff₀ hRpos]; linarith [neg_le_abs c₁, hc1_le]
      let φ : ℝ := if 0 ≤ c₂ then Real.arccos (c₁ / R) else -Real.arccos (c₁ / R)
      have hcosφ : Real.cos φ = c₁ / R := by
        dsimp only [φ]; split_ifs
        · exact Real.cos_arccos hdiv_ge hdiv_le
        · rw [Real.cos_neg, Real.cos_arccos hdiv_ge hdiv_le]
      have hsinφ : Real.sin φ = c₂ / R := by
        have h1 : 1 - (c₁ / R) ^ 2 = (c₂ / R) ^ 2 := by field_simp [hRpos.ne']; linarith [hR_sq]
        dsimp only [φ]; split_ifs with hc2
        · rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hc2 hR_nonneg)]
        · rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs,
            abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hc2) hRpos), neg_neg]
      have hhi := hall (φ / ω); have hlo := hall ((φ + Real.pi) / ω)
      have heval_hi : c₀ + c₁ * Real.cos (ω * (φ / ω)) + c₂ * Real.sin (ω * (φ / ω)) = c₀ + R := by
        rw [mul_div_cancel₀ φ hω, hcosφ, hsinφ]; field_simp [hRpos.ne']; linarith [hR_sq]
      have heval_lo : c₀ + c₁ * Real.cos (ω * ((φ + Real.pi) / ω)) +
          c₂ * Real.sin (ω * ((φ + Real.pi) / ω)) = c₀ - R := by
        rw [mul_div_cancel₀ (φ + Real.pi) hω, Real.cos_add_pi, Real.sin_add_pi, hcosφ, hsinφ]
        field_simp [hRpos.ne']; linarith [hR_sq]
      rw [heval_hi, Set.mem_Icc] at hhi; rw [heval_lo, Set.mem_Icc] at hlo
      rw [le_min_iff]; exact ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
  · intro hle t; rw [le_min_iff] at hle
    have hcs : |c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)| ≤ R := by
      have hsq : (c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)) ^ 2 ≤ R ^ 2 := by
        have hid : (c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)) ^ 2 +
            (c₁ * Real.sin (ω * t) - c₂ * Real.cos (ω * t)) ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (ω * t)]
        nlinarith [hR_sq, sq_nonneg (c₁ * Real.sin (ω * t) - c₂ * Real.cos (ω * t))]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR_nonneg)
    rw [abs_le] at hcs; exact ⟨by linarith [hcs.1, hle.1], by linarith [hcs.2, hle.2]⟩

/-- Probability-range specialization (`\eqref{eq:example_ineq_constraints}`): for $\omega \ne 0$,
$c_0 + c_1 \cos(\omega t) + c_2 \sin(\omega t) \in [0, 1]$ for all $t \in \mathbb{R}$ if and only if
$\sqrt{c_1^2 + c_2^2} \le \min(c_0, 1 - c_0)$. -/
theorem sinusoid_mem_Icc_zero_one_iff {ω : ℝ} (hω : ω ≠ 0) (c₀ c₁ c₂ : ℝ) :
    (∀ t : ℝ, c₀ + c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t) ∈ Set.Icc (0 : ℝ) 1) ↔
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ min c₀ (1 - c₀) := by
  simpa only [sub_zero] using sinusoid_mem_Icc_iff hω c₀ c₁ c₂ 0 1

end SinusoidRange

/-! ### 3. Cyclostationary Quantile Models (`\eqref{eq:QR}`) and Quantile Fourier Regression -/

section QuantileFourierModel

/-- Marginal CDF periodicity for a strictly $T$-cyclostationary real-valued process: for every time
$t \in \mathbb{N}$ and threshold $q \in \mathbb{R}$,
$P(X_{t + T} \le q) = P(X_t \le q)$. -/
theorem measureReal_le_add_period_of_isCyclostationary {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T) (t : ℕ) (q : ℝ) :
    P.real {ω | X (t + T) ω ≤ q} = P.real {ω | X t ω ≤ q} := by
  have hpre : P (X (t + T) ⁻¹' Set.Iic q) = P (X t ⁻¹' Set.Iic q) :=
    hX.measure_preimage_eq t measurableSet_Iic
  exact congrArg ENNReal.toReal hpre

/-- If $X$ is strictly $T$-cyclostationary and $q : \mathbb{N} \to \mathbb{R}$ satisfies the
$p$-quantile equation $P(X_t \le q_t) = p$ for all $t$, then $q_t$ is also a $p$-quantile of
$X_{t + T}$ (and of $X_{t + m T}$ for every $m \in \mathbb{N}$), motivating $T$-periodic quantile
functions $q_p(t)$. -/
theorem isCyclostationary_quantile_periodicity {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T)
    {p : ℝ} {q : ℕ → ℝ} (hq : ∀ t : ℕ, P.real {ω | X t ω ≤ q t} = p) (t m : ℕ) :
    P.real {ω | X (t + T * m) ω ≤ q t} = p := by
  rw [measureReal_le_add_period_of_isCyclostationary (hX.mul_right m) t (q t), hq t]

/-- Quantile Fourier model (`\eqref{eq:QR}`): for a quantile level $p \in (0, 1)$, positive integer
period $T > 0$, harmonic order $r$, and Fourier coefficient vector $\beta \in \mathbb{R}^{2r + 1}$,
the smooth $T$-periodic trigonometric polynomial $q_p(t) = \sum_{j = 0}^{2r} \beta_j b_j(t)$
satisfies $P(X_t \le q_p(t)) = p$ for all $t \in \mathbb{N}$. -/
def IsQuantileFourierModel {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (T : ℕ) (r : ℕ) (p : ℝ) (β : Fin (2 * r + 1) → ℝ) : Prop :=
  p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < T ∧
    ∀ t : ℕ, P.real {ω | X t ω ≤ fourierExpansion (T : ℝ) r β (t : ℝ)} = p
lemma isQuantileFourierModel_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (T : ℕ) (r : ℕ) (p : ℝ) (β : Fin (2 * r + 1) → ℝ) :
    IsQuantileFourierModel X P T r p β =
      (p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < T ∧
        ∀ t : ℕ, P.real {ω | X t ω ≤ fourierExpansion (T : ℝ) r β (t : ℝ)} = p) := rfl
@[simp, grind =] theorem isQuantileFourierModel_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {T r : ℕ} {p : ℝ} {β : Fin (2 * r + 1) → ℝ} :
    IsQuantileFourierModel X P T r p β ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < T ∧
        ∀ t : ℕ, P.real {ω | X t ω ≤ fourierExpansion (T : ℝ) r β (t : ℝ)} = p := Iff.rfl

/-- For a strictly $T$-cyclostationary process satisfying a quantile Fourier model on the first
period $t < T$, the quantile Fourier equation holds at every $t \in \mathbb{N}$. -/
theorem isQuantileFourierModel_of_lt_period {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {T r : ℕ} {p : ℝ} {β : Fin (2 * r + 1) → ℝ}
    (hX : IsCyclostationary X P T) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 0 < T)
    (hinit : ∀ t < T, P.real {ω | X t ω ≤ fourierExpansion (T : ℝ) r β (t : ℝ)} = p) :
    IsQuantileFourierModel X P T r p β := by
  refine ⟨hp, hT, fun t ↦ ?_⟩
  have hper : fourierExpansion (T : ℝ) r β (t : ℝ) =
      fourierExpansion (T : ℝ) r β ((t % T : ℕ) : ℝ) := by
    have hdiv : (t : ℝ) = ((t % T : ℕ) : ℝ) + (t / T : ℕ) * (T : ℝ) := by
      have hcast : ((t % T + T * (t / T) : ℕ) : ℝ) = (t : ℝ) := by
        exact_mod_cast Nat.mod_add_div t T
      push_cast at hcast; linarith
    rw [hdiv]
    exact (periodic_fourierExpansion (Nat.cast_pos.mpr hT) r β).nat_mul (t / T) ((t % T : ℕ) : ℝ)
  rw [hper]
  have hreal : P.real {ω | X t ω ≤ fourierExpansion (T : ℝ) r β ((t % T : ℕ) : ℝ)} =
      P.real {ω | X (t % T) ω ≤ fourierExpansion (T : ℝ) r β ((t % T : ℕ) : ℝ)} :=
    congrArg ENNReal.toReal ((hX.identDistrib_mod t).measure_mem_eq measurableSet_Iic)
  rw [hreal, hinit (t % T) (Nat.mod_lt t hT)]

/-- Empirical quantile Fourier regression objective (Section 2, lines 174–178):
$\sum_{k \in \kappa} f_p\bigl(x_k - \sum_{j = 0}^{2r} \beta_j b_j(t_k)\bigr)$. -/
noncomputable def quantileFourierLoss {κ : Type*} [Fintype κ] (p T : ℝ) (r : ℕ)
    (t x : κ → ℝ) (β : Fin (2 * r + 1) → ℝ) : ℝ :=
  Statistics.empiricalQuantileLoss p (fourierBasis T r) t x β
lemma quantileFourierLoss_def {κ : Type*} [Fintype κ] (p T : ℝ) (r : ℕ)
    (t x : κ → ℝ) (β : Fin (2 * r + 1) → ℝ) :
    quantileFourierLoss p T r t x β =
      Statistics.empiricalQuantileLoss p (fourierBasis T r) t x β := rfl
/-- Convexity of the empirical quantile Fourier regression objective in $\beta$. -/
theorem convexOn_quantileFourierLoss {κ : Type*} [Fintype κ] (p T : ℝ) (r : ℕ) (t x : κ → ℝ) :
    ConvexOn ℝ Set.univ (quantileFourierLoss p T r t x) :=
  Statistics.convexOn_empiricalQuantileLoss p (fourierBasis T r) t x
/-- Continuity of the empirical quantile Fourier regression objective in $\beta$. -/
theorem continuous_quantileFourierLoss {κ : Type*} [Fintype κ] (p T : ℝ) (r : ℕ) (t x : κ → ℝ) :
    Continuous (quantileFourierLoss p T r t x) :=
  Statistics.continuous_empiricalQuantileLoss p (fourierBasis T r) t x

/-- Exact linear programming equivalence for quantile Fourier regression (Section 2, line 179):
global minimizers of `quantileLPObj` over the LP feasible polyhedron correspond precisely to global
minimizers of `quantileFourierLoss` paired with their canonical slacks. -/
theorem isMinOn_quantileFourierLP_iff {κ : Type*} [Fintype κ] (p T : ℝ) (r : ℕ) (t x : κ → ℝ)
    (β : Fin (2 * r + 1) → ℝ) (uPos uNeg : κ → ℝ) :
    (Statistics.IsQuantileLPFeasible (fourierBasis T r) t x β uPos uNeg ∧
      IsMinOn (fun q : (Fin (2 * r + 1) → ℝ) × (κ → ℝ) × (κ → ℝ) ↦
          Statistics.quantileLPObj p q.2.1 q.2.2)
        {q | Statistics.IsQuantileLPFeasible (fourierBasis T r) t x q.1 q.2.1 q.2.2}
        (β, uPos, uNeg)) ↔
      IsMinOn (quantileFourierLoss p T r t x) Set.univ β ∧
        uPos = Statistics.quantilePosSlack (fourierBasis T r) t x β ∧
        uNeg = Statistics.quantileNegSlack (fourierBasis T r) t x β :=
  Statistics.isMinOn_quantileLPObj_and_feasible_iff p (fourierBasis T r) t x β uPos uNeg

/-- Equality of infima between the Koenker--Bassett linear program and unconstrained quantile
Fourier regression for $p \in [0, 1]$. -/
theorem sInf_quantileFourierLP_eq {κ : Type*} [Fintype κ] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (T : ℝ) (r : ℕ) (t x : κ → ℝ) :
    sInf ((fun q : (Fin (2 * r + 1) → ℝ) × (κ → ℝ) × (κ → ℝ) ↦
        Statistics.quantileLPObj p q.2.1 q.2.2) ''
      {q | Statistics.IsQuantileLPFeasible (fourierBasis T r) t x q.1 q.2.1 q.2.2}) =
      sInf (Set.range (quantileFourierLoss p T r t x)) :=
  Statistics.sInf_image_quantileLPObj_feasible_eq hp (fourierBasis T r) t x

/-- Order-monotonicity of quantile Fourier regression: increasing the harmonic order from $r_1$ to
$r_2 \ge r_1$ can only decrease the infimum empirical check loss for $p \in [0, 1]$. -/
theorem sInf_range_quantileFourierLoss_le_of_le {κ : Type*} [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (T : ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (t x : κ → ℝ) :
    sInf (Set.range (quantileFourierLoss p T r₂ t x)) ≤
      sInf (Set.range (quantileFourierLoss p T r₁ t x)) := by
  classical
  refine Statistics.sInf_range_empiricalQuantileLoss_le_of_span hp x fun j₁ ↦ ?_
  let j₂ : Fin (2 * r₂ + 1) := ⟨j₁.1, by omega⟩
  refine ⟨fun j ↦ if j = j₂ then 1 else 0, fun k ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [fourierBasis_def, j₂]

end QuantileFourierModel

/-! ### 4. Commensurate Multi-Periodicity and Appendix Two-Frequency Modulated Bases -/

section MultiPeriodicity

/-- Commensurate periods (Section 2, lines 201–206): if $T_1 \mid T$ as natural numbers, then
every $(T_1 : \mathbb{R})$-periodic function is also $(T : \mathbb{R})$-periodic. -/
theorem periodic_of_dvd {f : ℝ → ℝ} {T₁ T : ℕ} (hdvd : T₁ ∣ T)
    (hf : Function.Periodic f (T₁ : ℝ)) : Function.Periodic f (T : ℝ) := by
  rcases hdvd with ⟨m, rfl⟩; intro t
  rw [show ((T₁ * m : ℕ) : ℝ) = (m : ℕ) * (T₁ : ℝ) by push_cast; ring]; exact hf.nat_mul m t
/-- Any finite linear combination of functions with periods dividing $T$ is $T$-periodic. -/
theorem periodic_sum_of_dvd {ι : Type*} [Fintype ι] {T : ℕ} {P : ι → ℕ}
    (hdvd : ∀ i, P i ∣ T) {f : ι → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) (P i : ℝ))
    (c : ι → ℝ) :
    Function.Periodic (fun t ↦ ∑ i : ι, c i * f i t) (T : ℝ) := fun t ↦
  Finset.sum_congr rfl fun i _ ↦ by rw [periodic_of_dvd (hdvd i) (hf i) t]
/-- The pointwise product of two functions whose periods both divide $T$ is $T$-periodic. -/
theorem periodic_mul_of_dvd {f g : ℝ → ℝ} {T₁ T₂ T : ℕ} (h₁ : T₁ ∣ T) (h₂ : T₂ ∣ T)
    (hf : Function.Periodic f (T₁ : ℝ)) (hg : Function.Periodic g (T₂ : ℝ)) :
    Function.Periodic (fun t ↦ f t * g t) (T : ℝ) := fun t ↦ by
  dsimp only; rw [periodic_of_dvd h₁ hf t, periodic_of_dvd h₂ hg t]

/-- Two-frequency modulated Fourier basis (Section 6, lines 625–631, and Appendix `\eqref{eq:FR1}`,
`\eqref{eq:FR2}`): tensor product of the diurnal Fourier basis (period `Tday`, order `r`) and the
annual Fourier basis (period `Tyear`, order `r`). -/
noncomputable def twoFreqFourierBasis (Tday Tyear : ℝ) (r : ℕ)
    (idx : Fin (2 * r + 1) × Fin (2 * r + 1)) (t : ℝ) : ℝ :=
  fourierBasis Tday r idx.1 t * fourierBasis Tyear r idx.2 t
lemma twoFreqFourierBasis_def (Tday Tyear : ℝ) (r : ℕ)
    (idx : Fin (2 * r + 1) × Fin (2 * r + 1)) (t : ℝ) :
    twoFreqFourierBasis Tday Tyear r idx t =
      fourierBasis Tday r idx.1 t * fourierBasis Tyear r idx.2 t := rfl
/-- Quadratic basis-size growth (Section 6, line 711): the two-frequency modulated basis of order
$r$ has $(2r + 1)^2 = 4r^2 + 4r + 1$ terms ($9$ at $r = 1$, $25$ at $r = 2$). -/
theorem card_twoFreqFourierBasis_index (r : ℕ) :
    Fintype.card (Fin (2 * r + 1) × Fin (2 * r + 1)) = (2 * r + 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]
/-- Every element of `twoFreqFourierBasis` is continuous on $\mathbb{R}$. -/
theorem continuous_twoFreqFourierBasis (Tday Tyear : ℝ) (r : ℕ)
    (idx : Fin (2 * r + 1) × Fin (2 * r + 1)) :
    Continuous (twoFreqFourierBasis Tday Tyear r idx) :=
  (continuous_fourierBasis Tday r idx.1).mul (continuous_fourierBasis Tyear r idx.2)
/-- Periodicity of `twoFreqFourierBasis` when `Tday ∣ Tyear` (with `0 < Tday`, `0 < Tyear`). -/
theorem periodic_twoFreqFourierBasis_of_dvd {Tday Tyear : ℕ} (hday : 0 < Tday) (hyear : 0 < Tyear)
    (hdvd : Tday ∣ Tyear) (r : ℕ) (idx : Fin (2 * r + 1) × Fin (2 * r + 1)) :
    Function.Periodic (twoFreqFourierBasis (Tday : ℝ) (Tyear : ℝ) r idx) (Tyear : ℝ) :=
  periodic_mul_of_dvd hdvd dvd_rfl
    (periodic_fourierBasis_nat hday r idx.1) (periodic_fourierBasis_nat hyear r idx.2)
/-- Concrete hourly annual periodicity ($T_{\mathrm{day}} = 24$, $T_{\mathrm{year}} = 8760 =
365 \times 24$, Section 1 line 84 & Section 6). -/
theorem periodic_twoFreqFourierBasis_hourly (r : ℕ) (idx : Fin (2 * r + 1) × Fin (2 * r + 1)) :
    Function.Periodic (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) r idx) (8760 : ℝ) := by
  simpa only [Nat.cast_ofNat] using
    periodic_twoFreqFourierBasis_of_dvd (by norm_num : 0 < 24) (by norm_num : 0 < 8760)
      ⟨365, by norm_num⟩ r idx

/-- Exact printed Appendix formula `\eqref{eq:FR1}` ($r = 1$, 9 parameters
$\mu, A_1, B_1, A'_1, B'_1, C_1, D_1, E_1, F_1$, lines 970–979). -/
noncomputable def twoFreqQuantileR1 (ωday ωyear : ℝ)
    (μ A₁ B₁ A'₁ B'₁ C₁ D₁ E₁ F₁ : ℝ) (t : ℝ) : ℝ :=
  μ + A₁ * Real.cos (ωday * t) + B₁ * Real.sin (ωday * t) +
    A'₁ * Real.cos (ωyear * t) + B'₁ * Real.sin (ωyear * t) +
    C₁ * Real.cos (ωyear * t) * Real.cos (ωday * t) +
    D₁ * Real.cos (ωyear * t) * Real.sin (ωday * t) +
    E₁ * Real.sin (ωyear * t) * Real.cos (ωday * t) +
    F₁ * Real.sin (ωyear * t) * Real.sin (ωday * t)
lemma twoFreqQuantileR1_def (ωday ωyear μ A₁ B₁ A'₁ B'₁ C₁ D₁ E₁ F₁ t : ℝ) :
    twoFreqQuantileR1 ωday ωyear μ A₁ B₁ A'₁ B'₁ C₁ D₁ E₁ F₁ t =
      μ + A₁ * Real.cos (ωday * t) + B₁ * Real.sin (ωday * t) +
        A'₁ * Real.cos (ωyear * t) + B'₁ * Real.sin (ωyear * t) +
        C₁ * Real.cos (ωyear * t) * Real.cos (ωday * t) +
        D₁ * Real.cos (ωyear * t) * Real.sin (ωday * t) +
        E₁ * Real.sin (ωyear * t) * Real.cos (ωday * t) +
        F₁ * Real.sin (ωyear * t) * Real.sin (ωday * t) := rfl

/-- Exact printed Appendix formula `\eqref{eq:FR2}` ($r = 2$, 25 parameters
$\mu, A_i, B_i, A'_j, B'_j, C_{ij}, D_{ij}, E_{ij}, F_{ij}$ for $i, j \in \{1, 2\}$,
lines 985–991). -/
noncomputable def twoFreqQuantileR2 (ωday ωyear μ : ℝ)
    (A B A' B' : Fin 2 → ℝ) (C D E F : Fin 2 → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  μ +
    (∑ i : Fin 2, (A i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) +
      B i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t))) +
    (∑ j : Fin 2, (A' j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
      B' j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t))) +
    (∑ i : Fin 2, ∑ j : Fin 2,
      (C i j * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
        D i j * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t))) +
    (∑ i : Fin 2, ∑ j : Fin 2,
      (E i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
        F i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t)))
lemma twoFreqQuantileR2_def (ωday ωyear μ : ℝ) (A B A' B' : Fin 2 → ℝ)
    (C D E F : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    twoFreqQuantileR2 ωday ωyear μ A B A' B' C D E F t =
      μ +
        (∑ i : Fin 2, (A i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) +
          B i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t))) +
        (∑ j : Fin 2, (A' j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
          B' j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t))) +
        (∑ i : Fin 2, ∑ j : Fin 2,
          (C i j * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
              Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
            D i j * Real.cos (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
              Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t))) +
        (∑ i : Fin 2, ∑ j : Fin 2,
          (E i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
              Real.cos (((j.1 + 1 : ℕ) : ℝ) * ωyear * t) +
            F i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * ωday * t) *
              Real.sin (((j.1 + 1 : ℕ) : ℝ) * ωyear * t))) := rfl

private lemma basisLinearComb_twoFreq_r1_eq (Tday Tyear : ℝ)
    (β : Fin 3 × Fin 3 → ℝ) (t : ℝ) :
    Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 1) β t =
      twoFreqQuantileR1 (fourierOmega Tday) (fourierOmega Tyear)
        (β (0, 0)) (β (1, 0)) (β (2, 0)) (β (0, 1)) (β (0, 2))
        (β (1, 1)) (β (2, 1)) (β (1, 2)) (β (2, 2)) t := by
  rw [Statistics.basisLinearComb_def, Fintype.sum_prod_type]
  change ∑ i : Fin 3, ∑ j : Fin 3, β (i, j) * twoFreqFourierBasis Tday Tyear 1 (i, j) t = _
  simp only [Fin.sum_univ_three, twoFreqFourierBasis_def, twoFreqQuantileR1_def]
  have h0 : ∀ T : ℝ, fourierBasis T 1 (0 : Fin 3) t = 1 := fun T ↦ fourierBasis_zero T 1 t
  have h1 : ∀ T : ℝ, fourierBasis T 1 (1 : Fin 3) t = Real.cos (fourierOmega T * t) := fun T ↦ by
    change fourierBasis T 1 ⟨2 * 0 + 1, by omega⟩ t = Real.cos (fourierOmega T * t)
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      fourierBasis_odd T (r := 1) (k := 0) (by omega) t
  have h2 : ∀ T : ℝ, fourierBasis T 1 (2 : Fin 3) t = Real.sin (fourierOmega T * t) := fun T ↦ by
    change fourierBasis T 1 ⟨2 * (0 + 1), by omega⟩ t = Real.sin (fourierOmega T * t)
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      fourierBasis_even_succ T (r := 1) (k := 0) (by omega) t
  rw [h0, h1, h2, h0, h1, h2]
  ring

/-- Bidirectional realization equivalence for `\eqref{eq:FR1}`: the family of functions defined by
the 9-parameter Appendix formula `twoFreqQuantileR1` coincides identically with
`Set.range (Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 1))`. -/
theorem range_twoFreqQuantileR1_eq (Tday Tyear : ℝ) :
    {q : ℝ → ℝ | ∃ μ A₁ B₁ A'₁ B'₁ C₁ D₁ E₁ F₁ : ℝ,
      q = twoFreqQuantileR1 (fourierOmega Tday) (fourierOmega Tyear)
        μ A₁ B₁ A'₁ B'₁ C₁ D₁ E₁ F₁} =
      Set.range (Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 1)) := by
  ext q; constructor
  · rintro ⟨μ, A₁, B₁, A'₁, B'₁, C₁, D₁, E₁, F₁, rfl⟩
    let β : Fin 3 × Fin 3 → ℝ := fun
      | (⟨0, _⟩, ⟨0, _⟩) => μ | (⟨1, _⟩, ⟨0, _⟩) => A₁ | (⟨2, _⟩, ⟨0, _⟩) => B₁
      | (⟨0, _⟩, ⟨1, _⟩) => A'₁ | (⟨0, _⟩, ⟨2, _⟩) => B'₁ | (⟨1, _⟩, ⟨1, _⟩) => C₁
      | (⟨2, _⟩, ⟨1, _⟩) => D₁ | (⟨1, _⟩, ⟨2, _⟩) => E₁ | (⟨2, _⟩, ⟨2, _⟩) => F₁
    exact ⟨β, funext (basisLinearComb_twoFreq_r1_eq Tday Tyear β)⟩
  · rintro ⟨β, rfl⟩
    exact ⟨β (0, 0), β (1, 0), β (2, 0), β (0, 1), β (0, 2), β (1, 1), β (2, 1), β (1, 2), β (2, 2),
      funext (basisLinearComb_twoFreq_r1_eq Tday Tyear β)⟩

private lemma basisLinearComb_twoFreq_r2_eq (Tday Tyear : ℝ) (β : Fin 5 × Fin 5 → ℝ) (t : ℝ) :
    Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 2) β t =
      twoFreqQuantileR2 (fourierOmega Tday) (fourierOmega Tyear) (β (0, 0))
        (fun i ↦ β (⟨2 * i.1 + 1, by omega⟩, 0)) (fun i ↦ β (⟨2 * (i.1 + 1), by omega⟩, 0))
        (fun j ↦ β (0, ⟨2 * j.1 + 1, by omega⟩)) (fun j ↦ β (0, ⟨2 * (j.1 + 1), by omega⟩))
        (fun i j ↦ β (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩))
        (fun i j ↦ β (⟨2 * i.1 + 1, by omega⟩, ⟨2 * (j.1 + 1), by omega⟩))
        (fun i j ↦ β (⟨2 * (i.1 + 1), by omega⟩, ⟨2 * j.1 + 1, by omega⟩))
        (fun i j ↦ β (⟨2 * (i.1 + 1), by omega⟩, ⟨2 * (j.1 + 1), by omega⟩)) t := by
  rw [Statistics.basisLinearComb_def, Fintype.sum_prod_type]
  change ∑ i : Fin 5, ∑ j : Fin 5, β (i, j) * twoFreqFourierBasis Tday Tyear 2 (i, j) t = _
  simp only [Fin.sum_univ_five, Fin.sum_univ_two, twoFreqFourierBasis_def, twoFreqQuantileR2_def,
    Fin.val_zero, Fin.val_one]
  have h0 : ∀ T : ℝ, fourierBasis T 2 0 t = 1 := fun T ↦ fourierBasis_zero T 2 t
  have h1 : ∀ T : ℝ, fourierBasis T 2 1 t = Real.cos (((0 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
    fun T ↦ fourierBasis_odd T (r := 2) (k := 0) (by omega) t
  have h2 : ∀ T : ℝ, fourierBasis T 2 2 t = Real.sin (((0 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
    fun T ↦ fourierBasis_even_succ T (r := 2) (k := 0) (by omega) t
  have h3 : ∀ T : ℝ, fourierBasis T 2 3 t = Real.cos (((1 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
    fun T ↦ fourierBasis_odd T (r := 2) (k := 1) (by omega) t
  have h4 : ∀ T : ℝ, fourierBasis T 2 4 t = Real.sin (((1 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
    fun T ↦ fourierBasis_even_succ T (r := 2) (k := 1) (by omega) t
  have hf1 : (⟨2 * 0 + 1, by omega⟩ : Fin 5) = 1 := rfl
  have hf2 : (⟨2 * (0 + 1), by omega⟩ : Fin 5) = 2 := rfl
  have hf3 : (⟨2 * 1 + 1, by omega⟩ : Fin 5) = 3 := rfl
  have hf4 : (⟨2 * (1 + 1), by omega⟩ : Fin 5) = 4 := rfl
  simp only [h0, h1, h2, h3, h4, hf1, hf2, hf3, hf4]; ring

/-- Bidirectional realization equivalence for `\eqref{eq:FR2}`: the family of functions defined by
the 25-parameter Appendix formula `twoFreqQuantileR2` coincides identically with
`Set.range (Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 2))`. -/
theorem range_twoFreqQuantileR2_eq (Tday Tyear : ℝ) :
    {q : ℝ → ℝ | ∃ (μ : ℝ) (A B A' B' : Fin 2 → ℝ) (C D E F : Fin 2 → Fin 2 → ℝ),
      q = twoFreqQuantileR2 (fourierOmega Tday) (fourierOmega Tyear) μ A B A' B' C D E F} =
      Set.range (Statistics.basisLinearComb (twoFreqFourierBasis Tday Tyear 2)) := by
  ext q; constructor
  · rintro ⟨μ, A, B, A', B', C, D, E, F, rfl⟩
    let β : Fin 5 × Fin 5 → ℝ := fun ⟨i, j⟩ ↦
      if h1 : i.1 = 0 then
        if h2 : j.1 = 0 then μ
        else if j.1 % 2 = 1 then A' ⟨(j.1 - 1) / 2, by omega⟩ else B' ⟨j.1 / 2 - 1, by omega⟩
      else if h2 : j.1 = 0 then
        if i.1 % 2 = 1 then A ⟨(i.1 - 1) / 2, by omega⟩ else B ⟨i.1 / 2 - 1, by omega⟩
      else if i.1 % 2 = 1 then
        if j.1 % 2 = 1 then C ⟨(i.1 - 1) / 2, by omega⟩ ⟨(j.1 - 1) / 2, by omega⟩
        else D ⟨(i.1 - 1) / 2, by omega⟩ ⟨j.1 / 2 - 1, by omega⟩
      else
        if j.1 % 2 = 1 then E ⟨i.1 / 2 - 1, by omega⟩ ⟨(j.1 - 1) / 2, by omega⟩
        else F ⟨i.1 / 2 - 1, by omega⟩ ⟨j.1 / 2 - 1, by omega⟩
    refine ⟨β, funext fun t ↦ ?_⟩; rw [basisLinearComb_twoFreq_r2_eq]; congr 1
    all_goals first
      | (funext i; fin_cases i <;> rfl)
      | (funext i j; fin_cases i <;> fin_cases j <;> rfl)
  · rintro ⟨β, rfl⟩
    exact ⟨β (0, 0),
      fun i ↦ β (⟨2 * i.1 + 1, by omega⟩, 0), fun i ↦ β (⟨2 * (i.1 + 1), by omega⟩, 0),
      fun j ↦ β (0, ⟨2 * j.1 + 1, by omega⟩), fun j ↦ β (0, ⟨2 * (j.1 + 1), by omega⟩),
      fun i j ↦ β (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩),
      fun i j ↦ β (⟨2 * i.1 + 1, by omega⟩, ⟨2 * (j.1 + 1), by omega⟩),
      fun i j ↦ β (⟨2 * (i.1 + 1), by omega⟩, ⟨2 * j.1 + 1, by omega⟩),
      fun i j ↦ β (⟨2 * (i.1 + 1), by omega⟩, ⟨2 * (j.1 + 1), by omega⟩),
      funext (basisLinearComb_twoFreq_r2_eq Tday Tyear β)⟩

private lemma fourierOmega_day_eq {Tday M : ℕ} (hday : 0 < Tday) (hM : 0 < M) :
    fourierOmega (Tday : ℝ) = (M : ℝ) * fourierOmega ((M * Tday : ℕ) : ℝ) := by
  have hd : (Tday : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hday.ne'
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [fourierOmega_def, fourierOmega_def]
  push_cast
  field_simp [hd, hm]

private lemma sum_indicator_fin {n : ℕ} (a : ℕ) (f : ℕ → ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ n) :
    (∑ m : Fin n, (if m.1 + 1 = a then (1 : ℝ) else 0) * f (m.1 + 1)) = f a := by
  classical
  let target : Fin n := ⟨a - 1, by omega⟩
  have hite : ∀ m : Fin n,
      (if m.1 + 1 = a then (1 : ℝ) else 0) * f (m.1 + 1) =
        if m = target then f (m.1 + 1) else 0 := fun m ↦ by
    by_cases hm : m = target
    · subst hm; simp [target, show a - 1 + 1 = a by omega]
    · have hne : m.1 + 1 ≠ a := fun h ↦ hm (Fin.ext (by dsimp only [target]; omega))
      simp [hm, hne]
  simp_rw [hite]
  rw [Finset.sum_ite_eq' Finset.univ target, ite_eq_left (Finset.mem_univ target)]
  congr 1; dsimp only [target]; omega

private lemma cos_sub_eq_natAbs (T : ℝ) (k₁ k₂ : ℕ) (t : ℝ) :
    Real.cos ((k₁ : ℝ) * fourierOmega T * t - (k₂ : ℝ) * fourierOmega T * t) =
      Real.cos (((Int.natAbs ((k₁ : ℤ) - k₂) : ℕ) : ℝ) * fourierOmega T * t) := by
  rcases le_or_gt k₂ k₁ with hle | hgt
  · congr 1
    have h1 : ((Int.natAbs ((k₁ : ℤ) - k₂) : ℤ) : ℝ) = ((k₁ : ℤ) - (k₂ : ℤ) : ℝ) := by
      exact_mod_cast Int.natAbs_of_nonneg (show 0 ≤ (k₁ : ℤ) - k₂ by omega)
    rw [Int.cast_natCast] at h1; push_cast at h1; rw [h1]; ring
  · rw [← Real.cos_neg]; congr 1
    have h1 : ((Int.natAbs ((k₁ : ℤ) - k₂) : ℤ) : ℝ) = ((k₂ : ℤ) - (k₁ : ℤ) : ℝ) := by
      have h' := Int.ofNat_natAbs_of_nonpos (show (k₁ : ℤ) - k₂ ≤ 0 by omega)
      exact_mod_cast (show (Int.natAbs ((k₁ : ℤ) - k₂) : ℤ) = (k₂ : ℤ) - k₁ by omega)
    rw [Int.cast_natCast] at h1; push_cast at h1; rw [h1]; ring

private lemma fourierBasis_mul_fourierBasis_expand (T : ℝ) (r : ℕ) (i j : Fin (2 * r + 1)) :
    ∃ (c₀ : ℝ) (cs sn : Fin (2 * r) → ℝ),
      (c₀ = if i = j then (if i.1 = 0 then 1 else 1 / 2) else 0) ∧
      ∀ t : ℝ, fourierBasis T r i t * fourierBasis T r j t =
        c₀ + ∑ m : Fin (2 * r),
          (cs m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) +
            sn m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) := by
  classical
  let δ : ℕ → Fin (2 * r) → ℝ := fun a m ↦ if m.1 + 1 = a then 1 else 0
  have hsum_cos : ∀ (a : ℕ) (t : ℝ), 1 ≤ a → a ≤ 2 * r →
      (∑ m : Fin (2 * r), δ a m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) =
        Real.cos ((a : ℝ) * fourierOmega T * t) := fun a t ha1 ha2 ↦
    sum_indicator_fin a (fun n ↦ Real.cos ((n : ℝ) * fourierOmega T * t)) ha1 ha2
  have hsum_sin : ∀ (a : ℕ) (t : ℝ), 1 ≤ a → a ≤ 2 * r →
      (∑ m : Fin (2 * r), δ a m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) =
        Real.sin ((a : ℝ) * fourierOmega T * t) := fun a t ha1 ha2 ↦
    sum_indicator_fin a (fun n ↦ Real.sin ((n : ℝ) * fourierOmega T * t)) ha1 ha2
  have hsin_cos : ∀ (k₁ k₂ : ℕ), 1 ≤ k₁ → k₁ ≤ r → 1 ≤ k₂ → k₂ ≤ r →
      ∃ sn : Fin (2 * r) → ℝ, ∀ t : ℝ,
        Real.sin ((k₁ : ℝ) * fourierOmega T * t) * Real.cos ((k₂ : ℝ) * fourierOmega T * t) =
          ∑ m : Fin (2 * r), sn m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) := by
    intro k₁ k₂ hk1p hk1r hk2p hk2r
    refine ⟨fun m ↦ (1 / 2 : ℝ) * δ (k₁ + k₂) m +
        (if k₁ = k₂ then 0 else if k₁ < k₂ then -(1 / 2 : ℝ) * δ (k₂ - k₁) m
          else (1 / 2 : ℝ) * δ (k₁ - k₂) m), fun t ↦ ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    have hmul_sum : ∀ (c : ℝ) (a : ℕ), (∑ m : Fin (2 * r),
        c * δ a m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) =
        c * ∑ m : Fin (2 * r), δ a m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
      fun c a ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_sum (1 / 2) (k₁ + k₂), hsum_sin (k₁ + k₂) t (by omega) (by omega)]
    have h2 := Real.two_mul_sin_mul_cos ((k₁ : ℝ) * fourierOmega T * t)
      ((k₂ : ℝ) * fourierOmega T * t)
    have hadd : (k₁ : ℝ) * fourierOmega T * t + (k₂ : ℝ) * fourierOmega T * t =
        ((k₁ + k₂ : ℕ) : ℝ) * fourierOmega T * t := by push_cast; ring
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [sub_self, Real.sin_zero, hadd] at h2; linarith
    · simp only [hk, ↓reduceIte]
      by_cases hlt : k₁ < k₂
      · simp only [hlt, ↓reduceIte]
        rw [hmul_sum (-(1 / 2)) (k₂ - k₁), hsum_sin (k₂ - k₁) t (by omega) (by omega)]
        rw [show (k₁ : ℝ) * fourierOmega T * t - (k₂ : ℝ) * fourierOmega T * t =
          -(((k₂ - k₁ : ℕ) : ℝ) * fourierOmega T * t) by rw [Nat.cast_sub (by omega)]; ring,
          Real.sin_neg, hadd] at h2; linarith
      · simp only [hlt, ↓reduceIte]
        rw [hmul_sum (1 / 2) (k₁ - k₂), hsum_sin (k₁ - k₂) t (by omega) (by omega)]
        rw [show (k₁ : ℝ) * fourierOmega T * t - (k₂ : ℝ) * fourierOmega T * t =
          ((k₁ - k₂ : ℕ) : ℝ) * fourierOmega T * t by rw [Nat.cast_sub (by omega)]; ring,
          hadd] at h2; linarith
  simp_rw [fourierBasis_def]
  by_cases h10 : i.1 = 0 <;> by_cases h20 : j.1 = 0
  · have heq : i = j := Fin.ext (h10.trans h20.symm)
    refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, by rw [ite_eq_left heq, ite_eq_left h10],
      fun t ↦ by simp [h10, h20]⟩
  · have hne : i ≠ j := fun h ↦ h20 (by rw [← h]; exact h10)
    by_cases h21 : j.1 % 2 = 1
    · refine ⟨0, δ ((j.1 + 1) / 2), fun _ ↦ 0, by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h20, h21, one_mul, zero_mul, add_zero, zero_add]
      exact (hsum_cos ((j.1 + 1) / 2) t (by omega) (by omega)).symm
    · refine ⟨0, fun _ ↦ 0, δ (j.1 / 2), by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h20, h21, one_mul, zero_mul, zero_add]
      exact (hsum_sin (j.1 / 2) t (by omega) (by omega)).symm
  · have hne : i ≠ j := fun h ↦ h10 (by rw [h]; exact h20)
    by_cases h11 : i.1 % 2 = 1
    · refine ⟨0, δ ((i.1 + 1) / 2), fun _ ↦ 0, by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h11, h20, mul_one, zero_mul, add_zero, zero_add]
      exact (hsum_cos ((i.1 + 1) / 2) t (by omega) (by omega)).symm
    · refine ⟨0, fun _ ↦ 0, δ (i.1 / 2), by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h11, h20, mul_one, zero_mul, zero_add]
      exact (hsum_sin (i.1 / 2) t (by omega) (by omega)).symm
  · have hmul_cos : ∀ (c : ℝ) (a : ℕ) (t : ℝ), (∑ m : Fin (2 * r),
        c * δ a m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) =
        c * ∑ m : Fin (2 * r), δ a m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) :=
      fun c a t ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    by_cases h11 : i.1 % 2 = 1 <;> by_cases h21 : j.1 % 2 = 1
    · set k₁ := (i.1 + 1) / 2; set k₂ := (j.1 + 1) / 2
      have hiff : k₁ = k₂ ↔ i = j :=
        ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by simp only [k₁, k₂, h]⟩
      refine ⟨if k₁ = k₂ then 1 / 2 else 0,
        fun m ↦ (1 / 2 : ℝ) * δ (k₁ + k₂) m +
          (if k₁ = k₂ then 0 else (1 / 2 : ℝ) * δ (Int.natAbs ((k₁ : ℤ) - k₂)) m),
        fun _ ↦ 0, ?_, fun t ↦ ?_⟩
      · by_cases hk : k₁ = k₂
        · rw [ite_eq_left hk, ite_eq_left (hiff.mp hk), ite_eq_right h10]
        · rw [ite_eq_right hk, ite_eq_right (mt hiff.mpr hk)]
      · simp only [h10, ↓reduceIte, h11, h20, h21, zero_mul, add_zero, add_mul,
          Finset.sum_add_distrib]
        rw [hmul_cos (1 / 2) (k₁ + k₂) t, hsum_cos (k₁ + k₂) t (by omega) (by omega)]
        have h2 := Real.two_mul_cos_mul_cos ((k₁ : ℝ) * fourierOmega T * t)
          ((k₂ : ℝ) * fourierOmega T * t)
        have hadd : (k₁ : ℝ) * fourierOmega T * t + (k₂ : ℝ) * fourierOmega T * t =
            ((k₁ + k₂ : ℕ) : ℝ) * fourierOmega T * t := by push_cast; ring
        by_cases hk : k₁ = k₂
        · simp only [hk, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
          rw [hk, sub_self, Real.cos_zero] at h2; rw [hk] at hadd; rw [hadd] at h2; linarith
        · simp only [hk, ↓reduceIte]
          rw [hmul_cos (1 / 2) (Int.natAbs ((k₁ : ℤ) - k₂)) t,
            hsum_cos (Int.natAbs ((k₁ : ℤ) - k₂)) t (by omega) (by omega)]
          rw [hadd, cos_sub_eq_natAbs T k₁ k₂ t] at h2; linarith
    · have hne : i ≠ j := fun h ↦ h21 (by rw [← h]; exact h11)
      obtain ⟨sn, hsn⟩ := hsin_cos (j.1 / 2) ((i.1 + 1) / 2)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨0, fun _ ↦ 0, sn, by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h11, h20, h21, zero_mul, zero_add]; rw [mul_comm, hsn t]
    · have hne : i ≠ j := fun h ↦ h11 (by rw [h]; exact h21)
      obtain ⟨sn, hsn⟩ := hsin_cos (i.1 / 2) ((j.1 + 1) / 2)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨0, fun _ ↦ 0, sn, by simp [hne], fun t ↦ ?_⟩
      simp only [h10, ↓reduceIte, h11, h20, h21, zero_mul, zero_add]; exact hsn t
    · set k₁ := i.1 / 2; set k₂ := j.1 / 2
      have hiff : k₁ = k₂ ↔ i = j :=
        ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by simp only [k₁, k₂, h]⟩
      refine ⟨if k₁ = k₂ then 1 / 2 else 0,
        fun m ↦ -(1 / 2 : ℝ) * δ (k₁ + k₂) m +
          (if k₁ = k₂ then 0 else (1 / 2 : ℝ) * δ (Int.natAbs ((k₁ : ℤ) - k₂)) m),
        fun _ ↦ 0, ?_, fun t ↦ ?_⟩
      · by_cases hk : k₁ = k₂
        · rw [ite_eq_left hk, ite_eq_left (hiff.mp hk), ite_eq_right h10]
        · rw [ite_eq_right hk, ite_eq_right (mt hiff.mpr hk)]
      · simp only [h10, ↓reduceIte, h11, h20, h21, zero_mul, add_zero, add_mul,
          Finset.sum_add_distrib]
        rw [hmul_cos (-(1 / 2)) (k₁ + k₂) t, hsum_cos (k₁ + k₂) t (by omega) (by omega)]
        have h2 := Real.two_mul_sin_mul_sin ((k₁ : ℝ) * fourierOmega T * t)
          ((k₂ : ℝ) * fourierOmega T * t)
        have hadd : (k₁ : ℝ) * fourierOmega T * t + (k₂ : ℝ) * fourierOmega T * t =
            ((k₁ + k₂ : ℕ) : ℝ) * fourierOmega T * t := by push_cast; ring
        by_cases hk : k₁ = k₂
        · simp only [hk, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
          rw [hk, sub_self, Real.cos_zero] at h2; rw [hk] at hadd; rw [hadd] at h2; linarith
        · simp only [hk, ↓reduceIte]
          rw [hmul_cos (1 / 2) (Int.natAbs ((k₁ : ℤ) - k₂)) t,
            hsum_cos (Int.natAbs ((k₁ : ℤ) - k₂)) t (by omega) (by omega)]
          rw [hadd, cos_sub_eq_natAbs T k₁ k₂ t] at h2; linarith

private lemma integral_mul_trig_poly_eq_zero {T : ℝ} {r : ℕ} {g : ℝ → ℝ} (hcg : Continuous g)
    (d₀ : ℝ) (cs sn : Fin (2 * r) → ℝ) (hg0 : ∫ t in (0 : ℝ)..T, g t = 0)
    (hgm : ∀ m : Fin (2 * r),
      (∫ t in (0 : ℝ)..T, g t * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) = 0) ∧
      (∫ t in (0 : ℝ)..T, g t * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) = 0)) :
    ∫ t in (0 : ℝ)..T, g t * (d₀ + ∑ m : Fin (2 * r),
      (cs m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) +
        sn m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t))) = 0 := by
  let term : Fin (2 * r) → ℝ → ℝ := fun m t ↦
    cs m * (g t * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)) +
      sn m * (g t * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t))
  have hrew : ∀ t : ℝ, g t * (d₀ + ∑ m : Fin (2 * r),
      (cs m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t) +
        sn m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t))) =
      (d₀ * g t) + ∑ m : Fin (2 * r), term m t := fun t ↦ by
    rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
  simp_rw [hrew]
  have hct : ∀ m : Fin (2 * r), Continuous (term m) := fun m ↦
    (continuous_const.mul (hcg.mul (continuous_cos_mul _))).add
      (continuous_const.mul (hcg.mul (continuous_sin_mul _)))
  rw [intervalIntegral_add_continuous (fun t ↦ d₀ * g t) (fun t ↦ ∑ m : Fin (2 * r), term m t)
      (continuous_const.mul hcg) (continuous_finset_sum_real Finset.univ fun m _ ↦ hct m),
    intervalIntegral.integral_const_mul, hg0, mul_zero, zero_add,
    intervalIntegral_sum_real Finset.univ term fun m _ ↦ hct m]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only [term]
  rw [intervalIntegral_add_continuous
      (fun t ↦ cs m * (g t * Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)))
      (fun t ↦ sn m * (g t * Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega T * t)))
      (continuous_const.mul (hcg.mul (continuous_cos_mul _)))
      (continuous_const.mul (hcg.mul (continuous_sin_mul _))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    (hgm m).1, (hgm m).2]
  norm_num

private lemma twoFreq_factor_orth {Tday M r : ℕ} (hday : 0 < Tday) (hM : 0 < M)
    (hsep : 2 * r < M) (i₁ i₂ j₁ j₂ : Fin (2 * r + 1)) :
    let Tyear : ℝ := ((M * Tday : ℕ) : ℝ)
    ∫ t in (0 : ℝ)..Tyear,
      twoFreqFourierBasis (Tday : ℝ) Tyear r (i₁, i₂) t *
        twoFreqFourierBasis (Tday : ℝ) Tyear r (j₁, j₂) t =
      if (i₁, i₂) = (j₁, j₂) then
        (if i₁.1 = 0 then (1 : ℝ) else 1 / 2) * (if i₂.1 = 0 then Tyear else Tyear / 2)
      else 0 := by
  intro Tyear
  have hTyear : 0 < Tyear := Nat.cast_pos.mpr (Nat.mul_pos hM hday)
  have hω : fourierOmega (Tday : ℝ) = (M : ℝ) * fourierOmega Tyear :=
    fourierOmega_day_eq hday hM
  obtain ⟨c₀, cs₁, sn₁, hc₀, hday_exp⟩ :=
    fourierBasis_mul_fourierBasis_expand (Tday : ℝ) r i₁ j₁
  obtain ⟨d₀, cs₂, sn₂, -, hann_exp⟩ :=
    fourierBasis_mul_fourierBasis_expand Tyear r i₂ j₂
  have horth_high : ∀ (a : ℕ), 1 ≤ a →
      (∫ t in (0 : ℝ)..Tyear,
        Real.cos (((a : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) *
          (fourierBasis Tyear r i₂ t * fourierBasis Tyear r j₂ t) = 0) ∧
      (∫ t in (0 : ℝ)..Tyear,
        Real.sin (((a : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) *
          (fourierBasis Tyear r i₂ t * fourierBasis Tyear r j₂ t) = 0) := by
    intro a ha
    have haM : 2 * r < a * M := by have := Nat.le_mul_of_pos_left M ha; omega
    have harg : ∀ t : ℝ,
        (a : ℝ) * fourierOmega (Tday : ℝ) * t = ((a * M : ℕ) : ℝ) * fourierOmega Tyear * t :=
      fun t ↦ by rw [hω]; push_cast; ring
    simp_rw [harg, hann_exp]
    refine ⟨integral_mul_trig_poly_eq_zero (continuous_cos_mul _) d₀ cs₂ sn₂ ?_ fun m ↦ ⟨?_, ?_⟩,
      integral_mul_trig_poly_eq_zero (continuous_sin_mul _) d₀ cs₂ sn₂ ?_ fun m ↦ ⟨?_, ?_⟩⟩
    · simpa only [Int.cast_natCast, ite_eq_right (by omega : ((a * M : ℕ) : ℤ) ≠ 0)] using
        integral_cos_int_omega hTyear ((a * M : ℕ) : ℤ)
    · have h := integral_cos_mul_cos_int hTyear ((a * M : ℕ) : ℤ) ((m.1 + 1 : ℕ) : ℤ)
      rw [Int.cast_natCast, Int.cast_natCast] at h
      rw [h, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · have hcomm : ∀ t : ℝ, Real.cos (((a * M : ℕ) : ℝ) * fourierOmega Tyear * t) *
          Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega Tyear * t) =
          Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega Tyear * t) *
            Real.cos (((a * M : ℕ) : ℝ) * fourierOmega Tyear * t) := fun _ ↦ mul_comm _ _
      simp_rw [hcomm]; exact integral_sin_mul_cos_omega hTyear (m.1 + 1) (a * M)
    · simpa only [Int.cast_natCast] using integral_sin_int_omega hTyear ((a * M : ℕ) : ℤ)
    · exact integral_sin_mul_cos_omega hTyear (a * M) (m.1 + 1)
    · have h := integral_sin_mul_sin_int hTyear ((a * M : ℕ) : ℤ) ((m.1 + 1 : ℕ) : ℤ)
      rw [Int.cast_natCast, Int.cast_natCast] at h
      rw [h, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  let ann : ℝ → ℝ := fun t ↦ fourierBasis Tyear r i₂ t * fourierBasis Tyear r j₂ t
  let term : Fin (2 * r) → ℝ → ℝ := fun m t ↦
    cs₁ m * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) * ann t) +
      sn₁ m * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) * ann t)
  have hint_rew : ∀ t : ℝ,
      twoFreqFourierBasis (Tday : ℝ) Tyear r (i₁, i₂) t *
        twoFreqFourierBasis (Tday : ℝ) Tyear r (j₁, j₂) t =
      c₀ * ann t + ∑ m : Fin (2 * r), term m t := fun t ↦ by
    rw [twoFreqFourierBasis_def, twoFreqFourierBasis_def]
    have hrearr :
        (fourierBasis (Tday : ℝ) r i₁ t * fourierBasis Tyear r i₂ t) *
          (fourierBasis (Tday : ℝ) r j₁ t * fourierBasis Tyear r j₂ t) =
        (fourierBasis (Tday : ℝ) r i₁ t * fourierBasis (Tday : ℝ) r j₁ t) * ann t := by
      dsimp only [ann]; ring
    rw [hrearr, hday_exp t, add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
  simp_rw [hint_rew]
  have hcont_ann : Continuous ann :=
    (continuous_fourierBasis Tyear r i₂).mul (continuous_fourierBasis Tyear r j₂)
  have hcont_term : ∀ m : Fin (2 * r), Continuous (term m) := fun m ↦
    (continuous_const.mul ((continuous_cos_mul _).mul hcont_ann)).add
      (continuous_const.mul ((continuous_sin_mul _).mul hcont_ann))
  rw [intervalIntegral_add_continuous (fun t ↦ c₀ * ann t) (fun t ↦ ∑ m : Fin (2 * r), term m t)
      (continuous_const.mul hcont_ann)
      (continuous_finset_sum_real Finset.univ fun m _ ↦ hcont_term m),
    intervalIntegral_sum_real Finset.univ term fun m _ ↦ hcont_term m,
    Finset.sum_eq_zero (fun m _ ↦ by
      dsimp only [term]
      rw [intervalIntegral_add_continuous
          (fun t ↦ cs₁ m * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) * ann t))
          (fun t ↦ sn₁ m * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * fourierOmega (Tday : ℝ) * t) * ann t))
          (continuous_const.mul ((continuous_cos_mul _).mul hcont_ann))
          (continuous_const.mul ((continuous_sin_mul _).mul hcont_ann)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        (horth_high (m.1 + 1) (Nat.succ_pos _)).1, (horth_high (m.1 + 1) (Nat.succ_pos _)).2]
      norm_num),
    add_zero, intervalIntegral.integral_const_mul,
    integral_fourierBasis_mul_fourierBasis hTyear r i₂ j₂, hc₀]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- Linear independence of the two-frequency modulated Fourier basis: when $T_{\mathrm{year}} =
M T_{\mathrm{day}}$ with $T_{\mathrm{day}} > 0$ and harmonic separation $2r < M$, all $(2r + 1)^2$
modulated basis functions are mutually $L^2([0, T_{\mathrm{year}}])$-orthogonal and hence linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_twoFreqFourierBasis {Tday M r : ℕ} (hday : 0 < Tday) (hsep : 2 * r < M) :
    LinearIndependent ℝ (twoFreqFourierBasis (Tday : ℝ) ((M * Tday : ℕ) : ℝ) r) := by
  have hM : 0 < M := by omega
  let Tyear : ℝ := ((M * Tday : ℕ) : ℝ)
  have hTyear : 0 < Tyear := Nat.cast_pos.mpr (Nat.mul_pos hM hday)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : ∫ t in (0 : ℝ)..Tyear,
      (∑ j : Fin (2 * r + 1) × Fin (2 * r + 1),
        c j * twoFreqFourierBasis (Tday : ℝ) Tyear r j t) *
        twoFreqFourierBasis (Tday : ℝ) Tyear r i t = 0 := by
    have hfun : ∀ t : ℝ,
        (∑ j : Fin (2 * r + 1) × Fin (2 * r + 1),
          c j * twoFreqFourierBasis (Tday : ℝ) Tyear r j t) = 0 := fun t ↦ by
      have ht := congrFun hc t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ht
    simp_rw [hfun, zero_mul]
    exact intervalIntegral.integral_zero
  simp_rw [Finset.sum_mul, mul_assoc] at hzero
  rw [intervalIntegral_sum_real Finset.univ
      (fun j t ↦ c j * (twoFreqFourierBasis (Tday : ℝ) Tyear r j t *
        twoFreqFourierBasis (Tday : ℝ) Tyear r i t)) fun j _ ↦
      continuous_const.mul ((continuous_twoFreqFourierBasis (Tday : ℝ) Tyear r j).mul
        (continuous_twoFreqFourierBasis (Tday : ℝ) Tyear r i))] at hzero
  have hterm : ∀ j : Fin (2 * r + 1) × Fin (2 * r + 1),
      ∫ t in (0 : ℝ)..Tyear,
        c j * (twoFreqFourierBasis (Tday : ℝ) Tyear r j t *
          twoFreqFourierBasis (Tday : ℝ) Tyear r i t) =
        if j = i then
          c i * ((if i.1.1 = 0 then (1 : ℝ) else 1 / 2) *
            (if i.2.1 = 0 then Tyear else Tyear / 2))
        else 0 := fun j ↦ by
    rw [intervalIntegral.integral_const_mul, twoFreq_factor_orth hday hM hsep j.1 j.2 i.1 i.2]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hji, ite_eq_right hji, mul_zero]
  simp_rw [hterm] at hzero
  rw [Finset.sum_ite_eq' Finset.univ i] at hzero
  simp only [Finset.mem_univ, ↓reduceIte] at hzero
  have hnorm : ((if i.1.1 = 0 then (1 : ℝ) else 1 / 2) *
      (if i.2.1 = 0 then Tyear else Tyear / 2)) ≠ 0 := by
    split_ifs <;> positivity
  exact (mul_eq_zero.mp hzero).resolve_right hnorm

/-- Concrete linear independence and exact span dimensions ($9$ at $r = 1$ `\eqref{eq:FR1}` and
$25$ at $r = 2$ `\eqref{eq:FR2}`) for the paper's hourly diurnal/annual setting
($T_{\mathrm{day}} = 24$, $T_{\mathrm{year}} = 8760 = 365 \times 24$). -/
theorem linearIndependent_twoFreqFourierBasis_hourly :
    LinearIndependent ℝ (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 1) ∧
      LinearIndependent ℝ (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 2) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 1))) =
        9 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 2))) =
        25 := by
  have hcast : ((365 * 24 : ℕ) : ℝ) = (8760 : ℝ) := by norm_num
  have h24 : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
  have hli1 : LinearIndependent ℝ (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 1) := by
    simpa only [hcast, h24] using
      linearIndependent_twoFreqFourierBasis (Tday := 24) (M := 365) (r := 1) (by norm_num)
        (by norm_num)
  have hli2 : LinearIndependent ℝ (twoFreqFourierBasis (24 : ℝ) (8760 : ℝ) 2) := by
    simpa only [hcast, h24] using
      linearIndependent_twoFreqFourierBasis (Tday := 24) (M := 365) (r := 2) (by norm_num)
        (by norm_num)
  refine ⟨hli1, hli2, ?_, ?_⟩
  · rw [finrank_span_eq_card hli1, card_twoFreqFourierBasis_index 1]; norm_num
  · rw [finrank_span_eq_card hli2, card_twoFreqFourierBasis_index 2]; norm_num

/-- Universal empirical quantile loss improvement from $r = 1$ (`\eqref{eq:FR1}`) to $r = 2$
(`\eqref{eq:FR2}`, Section 6 lines 709–711): for every finite sample $(t, x)$ and $p \in [0, 1]$,
enlarging the two-frequency basis from $r = 1$ to $r = 2$ can only decrease the optimal empirical
check loss. -/
theorem sInf_range_twoFreqQuantileLoss_r2_le_r1 {κ : Type*} [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (Tday Tyear : ℝ) (t x : κ → ℝ) :
    sInf (Set.range
        (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis Tday Tyear 2) t x)) ≤
      sInf (Set.range
        (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis Tday Tyear 1) t x)) := by
  classical
  refine Statistics.sInf_range_empiricalQuantileLoss_le_of_span hp x fun idx₁ ↦ ?_
  let idx₂ : Fin 5 × Fin 5 := (⟨idx₁.1.1, by omega⟩, ⟨idx₁.2.1, by omega⟩)
  refine ⟨fun idx ↦ if idx = idx₂ then 1 else 0, fun k ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [twoFreqFourierBasis_def, fourierBasis_def, idx₂]

private lemma sum_fin5_cos_sub (φ : ℝ) :
    ∑ m : Fin 5, Real.cos (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) = 0 := by
  have hne : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hmul : 2 * Real.sin (Real.pi / 5) *
      (∑ m : Fin 5, Real.cos (φ + (m.1 : ℝ) * (2 * Real.pi / 5))) = 0 := by
    rw [Finset.mul_sum]
    have htel : ∀ m : Fin 5,
        2 * Real.sin (Real.pi / 5) * Real.cos (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) =
          Real.sin (φ + ((m.1 : ℝ) * 2 + 1) * (Real.pi / 5)) -
            Real.sin (φ + ((m.1 : ℝ) * 2 - 1) * (Real.pi / 5)) := fun m ↦ by
      have h2 := Real.two_mul_sin_mul_cos (Real.pi / 5) (φ + (m.1 : ℝ) * (2 * Real.pi / 5))
      have ha : Real.pi / 5 - (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) =
          -(φ + ((m.1 : ℝ) * 2 - 1) * (Real.pi / 5)) := by ring
      have hb : Real.pi / 5 + (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) =
          φ + ((m.1 : ℝ) * 2 + 1) * (Real.pi / 5) := by ring
      rw [ha, hb, Real.sin_neg] at h2; linarith
    simp_rw [htel]
    rw [Fin.sum_univ_five]
    have hv3 : ((3 : Fin 5).1 : ℝ) = 3 := by norm_num
    have hv4 : ((4 : Fin 5).1 : ℝ) = 4 := by norm_num
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    have hwrap : φ + (4 * 2 + 1) * (Real.pi / 5) =
        (φ + (0 * 2 - 1) * (Real.pi / 5)) + 2 * Real.pi := by ring
    have heq1 : φ + (0 * 2 + 1) * (Real.pi / 5) = φ + (1 * 2 - 1) * (Real.pi / 5) := by ring
    have heq2 : φ + (1 * 2 + 1) * (Real.pi / 5) = φ + (2 * 2 - 1) * (Real.pi / 5) := by ring
    have heq3 : φ + (2 * 2 + 1) * (Real.pi / 5) = φ + (3 * 2 - 1) * (Real.pi / 5) := by ring
    have heq4 : φ + (3 * 2 + 1) * (Real.pi / 5) = φ + (4 * 2 - 1) * (Real.pi / 5) := by ring
    rw [hwrap, Real.sin_add_two_pi, heq1, heq2, heq3, heq4]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hne)

private lemma sum_fin5_sin_sub (φ : ℝ) :
    ∑ m : Fin 5, Real.sin (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) = 0 := by
  have h := sum_fin5_cos_sub (φ - Real.pi / 2)
  have hcongr : ∀ m : Fin 5,
      Real.cos (φ - Real.pi / 2 + (m.1 : ℝ) * (2 * Real.pi / 5)) =
        Real.sin (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) := fun m ↦ by
    have harg : φ - Real.pi / 2 + (m.1 : ℝ) * (2 * Real.pi / 5) =
        (φ + (m.1 : ℝ) * (2 * Real.pi / 5)) - Real.pi / 2 := by ring
    rw [harg, Real.cos_sub_pi_div_two]
  simpa only [hcongr] using h

private lemma diurnal_doublePeak_orth_r1 (idx : Fin 3 × Fin 3) :
    let t : Fin 5 × Fin 4 → ℝ := fun q ↦ (q.1.1 : ℝ) * 1752 + (q.2.1 : ℝ) * 6
    let x : Fin 5 × Fin 4 → ℝ := fun q ↦ if q.2.1 % 2 = 0 then 1 else -1
    ∑ q : Fin 5 × Fin 4, x q * twoFreqFourierBasis 24 8760 1 idx (t q) = 0 := by
  intro t x
  rcases idx with ⟨j₁, j₂⟩
  have hfb_0 : ∀ (T s : ℝ), fourierBasis T 1 (0 : Fin 3) s = 1 :=
    fun T s ↦ fourierBasis_zero T 1 s
  have hfb_1 : ∀ (T s : ℝ), fourierBasis T 1 (1 : Fin 3) s = Real.cos (fourierOmega T * s) :=
    fun T s ↦ by
      change fourierBasis T 1 ⟨2 * 0 + 1, by omega⟩ s = Real.cos (fourierOmega T * s)
      simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
        fourierBasis_odd T (r := 1) (k := 0) (by omega) s
  have hfb_2 : ∀ (T s : ℝ), fourierBasis T 1 (2 : Fin 3) s = Real.sin (fourierOmega T * s) :=
    fun T s ↦ by
      change fourierBasis T 1 ⟨2 * (0 + 1), by omega⟩ s = Real.sin (fourierOmega T * s)
      simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
        fourierBasis_even_succ T (r := 1) (k := 0) (by omega) s
  rw [Fintype.sum_prod_type]
  have hday_per : ∀ (m : Fin 5) (h : Fin 4),
      fourierBasis 24 1 j₁ (t (m, h)) = fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) := fun m h ↦ by
    rw [show t (m, h) = (h.1 : ℝ) * 6 + ((m.1 * 73 : ℕ) : ℝ) * (24 : ℝ) by
      dsimp only [t]; push_cast; ring]
    exact (periodic_fourierBasis (by norm_num : (0 : ℝ) < 24) 1 j₁).nat_mul (m.1 * 73) _
  simp_rw [twoFreqFourierBasis_def, hday_per]
  fin_cases j₂
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    change ∑ h : Fin 4, x (m, h) *
        (fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) * fourierBasis 8760 1 (0 : Fin 3) (t (m, h))) = 0
    simp_rw [hfb_0, mul_one]
    have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := by norm_num
    have h3mod : (3 : Fin 4).1 % 2 = 1 := by decide
    have h0 : fourierOmega 24 * (0 * 6) = 0 := by ring
    have h1 : fourierOmega 24 * (1 * 6) = Real.pi / 2 := by rw [fourierOmega_def]; ring
    have h2 : fourierOmega 24 * (2 * 6) = Real.pi := by rw [fourierOmega_def]; ring
    have h3 : fourierOmega 24 * (3 * 6) = Real.pi / 2 + Real.pi := by rw [fourierOmega_def]; ring
    fin_cases j₁
    · change ∑ h : Fin 4, x (m, h) * fourierBasis 24 1 (0 : Fin 3) ((h.1 : ℝ) * 6) = 0
      simp_rw [hfb_0, mul_one]; rw [Fin.sum_univ_four]
      simp only [x, Fin.val_zero, Fin.val_one, Fin.val_two, h3mod]; norm_num
    · change ∑ h : Fin 4, x (m, h) * fourierBasis 24 1 (1 : Fin 3) ((h.1 : ℝ) * 6) = 0
      simp_rw [hfb_1]; rw [Fin.sum_univ_four]
      simp only [x, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, h3mod, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2, h3, Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, Real.cos_add_pi,
        Real.cos_pi_div_two]; norm_num
    · change ∑ h : Fin 4, x (m, h) * fourierBasis 24 1 (2 : Fin 3) ((h.1 : ℝ) * 6) = 0
      simp_rw [hfb_2]; rw [Fin.sum_univ_four]
      simp only [x, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, h3mod, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2, h3, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, Real.sin_add_pi,
        Real.sin_pi_div_two]; norm_num
  · rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    change ∑ m : Fin 5, x (m, h) * (fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) *
        fourierBasis 8760 1 (1 : Fin 3) (t (m, h))) = 0
    have hconst : ∀ m : Fin 5, x (m, h) * (fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) *
          fourierBasis 8760 1 (1 : Fin 3) (t (m, h))) =
        (x (0, h) * fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6)) *
          Real.cos (fourierOmega 8760 * ((h.1 : ℝ) * 6) + (m.1 : ℝ) * (2 * Real.pi / 5)) :=
      fun m ↦ by
        rw [hfb_1, show x (m, h) = x (0, h) from rfl, show fourierOmega 8760 * t (m, h) =
          fourierOmega 8760 * ((h.1 : ℝ) * 6) + (m.1 : ℝ) * (2 * Real.pi / 5) by
            dsimp only [t]; rw [fourierOmega_def]; ring, mul_assoc]
    simp_rw [hconst, ← Finset.mul_sum, sum_fin5_cos_sub, mul_zero]
  · rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    change ∑ m : Fin 5, x (m, h) * (fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) *
        fourierBasis 8760 1 (2 : Fin 3) (t (m, h))) = 0
    have hconst : ∀ m : Fin 5, x (m, h) * (fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6) *
          fourierBasis 8760 1 (2 : Fin 3) (t (m, h))) =
        (x (0, h) * fourierBasis 24 1 j₁ ((h.1 : ℝ) * 6)) *
          Real.sin (fourierOmega 8760 * ((h.1 : ℝ) * 6) + (m.1 : ℝ) * (2 * Real.pi / 5)) :=
      fun m ↦ by
        rw [hfb_2, show x (m, h) = x (0, h) from rfl, show fourierOmega 8760 * t (m, h) =
          fourierOmega 8760 * ((h.1 : ℝ) * 6) + (m.1 : ℝ) * (2 * Real.pi / 5) by
            dsimp only [t]; rw [fourierOmega_def]; ring, mul_assoc]
    simp_rw [hconst, ← Finset.mul_sum, sum_fin5_sin_sub, mul_zero]

/-- Concrete double-peaked diurnal witness on the paper's exact hourly diurnal/annual periods
(`Tday = 24`, `Tyear = 8760 = 365 * 24 = 5 * 73 * 24`, Section 6 lines 622–629 & 709–711): on the
20-point grid `(m, h) ↦ m * 1752 + h * 6` (`m ∈ Fin 5`, `h ∈ Fin 4`, five 73-day seasonal epochs
and four 6-hour diurnal times per day) with double-peaked daily response `x (m, h) = (-1) ^ h`
(exact second diurnal harmonic $\cos(2 \omega_{\mathrm{day}} t)$) and any interior quantile level
$p \in (0, 1)$, the $r = 2$ two-frequency model (`\eqref{eq:FR2}`) achieves exact zero loss while
every $r = 1$ two-frequency model (`\eqref{eq:FR1}`) incurs empirical quantile loss at least
$20 \min(p, 1 - p) > 0$, proving strict infimum improvement from $r = 1$ to $r = 2$. -/
theorem exists_diurnal_doublePeak_strict_r2_improvement {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let t : Fin 5 × Fin 4 → ℝ := fun q ↦ (q.1.1 : ℝ) * 1752 + (q.2.1 : ℝ) * 6
    let x : Fin 5 × Fin 4 → ℝ := fun q ↦ if q.2.1 % 2 = 0 then 1 else -1
    (∃ β₂ : Fin 5 × Fin 5 → ℝ,
      Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 2) t x β₂ = 0) ∧
    (∀ β₁ : Fin 3 × Fin 3 → ℝ,
      20 * min p (1 - p) ≤
        Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 1) t x β₁) ∧
    sInf (Set.range (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 2) t x)) <
      sInf (Set.range
        (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 1) t x)) := by
  classical
  intro t x
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hmin_pos : 0 < min p (1 - p) := lt_min hp.1 (sub_pos.mpr hp.2)
  have hr2_zero : ∃ β₂ : Fin 5 × Fin 5 → ℝ,
      Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 2) t x β₂ = 0 := by
    let β₂ : Fin 5 × Fin 5 → ℝ := fun idx ↦ if idx = (3, 0) then 1 else 0
    refine ⟨β₂, (Statistics.empiricalQuantileLoss_eq_zero_iff hp).mpr fun ⟨m, h⟩ ↦ ?_⟩
    rw [Statistics.basisLinearComb_def]
    have hsum : ∑ j : Fin 5 × Fin 5, β₂ j * twoFreqFourierBasis 24 8760 2 j (t (m, h)) =
        twoFreqFourierBasis 24 8760 2 (3, 0) (t (m, h)) := by simp [β₂]
    rw [hsum, twoFreqFourierBasis_def, fourierBasis_zero, mul_one]
    have h3 : (3 : Fin 5) = ⟨2 * 1 + 1, by omega⟩ := rfl
    rw [h3, fourierBasis_odd, show ((1 + 1 : ℕ) : ℝ) * fourierOmega 24 * t (m, h) =
        (h.1 : ℝ) * Real.pi + ((m.1 * 146 : ℕ) : ℝ) * (2 * Real.pi) by
        dsimp only [t]; rw [fourierOmega_def]; push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_nat_mul_pi]
    fin_cases h <;> norm_num [x]
  have hr1_lb : ∀ β₁ : Fin 3 × Fin 3 → ℝ,
      20 * min p (1 - p) ≤
        Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 1) t x β₁ := by
    intro β₁
    let f : Fin 5 × Fin 4 → ℝ := fun q ↦
      Statistics.basisLinearComb (twoFreqFourierBasis 24 8760 1) β₁ (t q)
    have hpred_orth : ∑ q : Fin 5 × Fin 4, x q * f q = 0 := by
      simp_rw [f, Statistics.basisLinearComb_def, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hfac : ∀ q : Fin 5 × Fin 4, x q * (β₁ idx * twoFreqFourierBasis 24 8760 1 idx (t q)) =
          β₁ idx * (x q * twoFreqFourierBasis 24 8760 1 idx (t q)) := fun _ ↦ by ring
      have horth := diurnal_doublePeak_orth_r1 idx
      simp_rw [hfac, ← Finset.mul_sum]; rw [horth, mul_zero]
    have hpt : ∀ q : Fin 5 × Fin 4,
        min p (1 - p) * (x q * (x q - f q)) ≤ Statistics.checkLoss p (x q - f q) := fun q ↦ by
      set u : ℝ := x q - f q
      have hmin_le : min p (1 - p) * |u| ≤ Statistics.checkLoss p u := by
        rcases le_total 0 u with hu | hu
        · rw [Statistics.checkLoss_of_nonneg hu, abs_of_nonneg hu]
          exact mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) hu
        · rw [Statistics.checkLoss_of_nonpos hu, abs_of_nonpos hu,
            show (p - 1) * u = (1 - p) * (-u) by ring]
          exact mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (neg_nonneg.mpr hu)
      have hx_le : x q * u ≤ |u| := by
        dsimp only [x]; split_ifs
        · simpa only [one_mul] using le_abs_self u
        · simpa only [neg_one_mul] using neg_le_abs u
      exact (mul_le_mul_of_nonneg_left hx_le hmin_pos.le).trans hmin_le
    have hsum_le : ∑ q : Fin 5 × Fin 4, min p (1 - p) * (x q * (x q - f q)) ≤
        Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 1) t x β₁ := by
      rw [Statistics.empiricalQuantileLoss_def]; exact Finset.sum_le_sum fun q _ ↦ hpt q
    have hlhs : ∑ q : Fin 5 × Fin 4, min p (1 - p) * (x q * (x q - f q)) = 20 * min p (1 - p) := by
      rw [← Finset.mul_sum]
      have hsq : ∀ q : Fin 5 × Fin 4, x q * x q = 1 := fun q ↦ by
        dsimp only [x]; split_ifs <;> norm_num
      have hinner : ∑ q : Fin 5 × Fin 4, x q * (x q - f q) = 20 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsq, hpred_orth, sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
      rw [hinner]; ring
    linarith
  refine ⟨hr2_zero, hr1_lb, ?_⟩
  obtain ⟨β₂, hβ₂⟩ := hr2_zero
  have hs2 : sInf (Set.range (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 2)
      t x)) = 0 :=
    le_antisymm (hβ₂ ▸ Statistics.sInf_range_empiricalQuantileLoss_le hpIcc _ _ _ β₂)
      (Statistics.sInf_range_empiricalQuantileLoss_nonneg hpIcc _ _ _)
  have hs1 : 20 * min p (1 - p) ≤
      sInf (Set.range (Statistics.empiricalQuantileLoss p (twoFreqFourierBasis 24 8760 1) t x)) :=
    le_csInf (Statistics.range_empiricalQuantileLoss_nonempty _ _ _ _) fun _ ⟨β₁, hβ₁⟩ ↦
      hβ₁ ▸ hr1_lb β₁
  rw [hs2]; linarith

end MultiPeriodicity

end Papers.arxiv_2409_10455
