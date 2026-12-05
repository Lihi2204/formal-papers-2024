module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Scaling of the bulk
   polarization in extended and localized phases of a quasiperiodic model", arXiv:2408.16876
   (v1), https://arxiv.org/abs/2408.16876v1, DOI: https://doi.org/10.1103/PhysRevB.110.125124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16876.Cumulants

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Difference Stencils, Geometric Binder Cumulant, and Delocalized Distributions

Formalization of Sections II.D and II.E, Fig. 1, and Section V (delocalized polarization
distributions) of Balázs Hetényi, *Scaling of the bulk polarization in extended and localized
phases of a quasiperiodic model* (`arXiv:2408.16876v1`).

## Main declarations

- `fdSecondOrder2`, `fdSecondOrder4`, `fdFourthOrder2`, `fdFourthOrder4`: centered
  finite-difference approximations of $f''(0)$ and $f^{(4)}(0)$ at orders $\mathcal{O}(h^2)$ and
  $\mathcal{O}(h^4)$ (Eqs. 15, 16, 18, 20), with Lagrange Taylor remainder bounds.
- `rsVarianceOrder2`, `rsVarianceOrder4`, `rsKurtosisOrder2`, `rsKurtosisOrder4`: Resta–Sorella
  logarithmic cumulant formulas (Eqs. 14, 17, 19, 20) and their derivation from the symmetric
  finite-difference stencils applied to $k \mapsto \log \|f(k)\|$.
- `log_linearization_bound`, `gbcSecondCumulant`, `gbcFourthCumulant`, `geometricBinderCumulant`:
  logarithm expansion $\log r = (r - 1) + \mathcal{O}((1 - r)^2)$ (Eq. 21), geometric Binder
  cumulant $U_4 = -\frac{1}{3} C_4 / C_2^2$ (Eqs. 22–23), system-size cancellation, and extended
  values $U_4 = 1/2$ (nondegenerate) and $U_4 = 2/3$ (two-fold degenerate).
- `flatDistributionDensity`, `raisedCosineDensity`: normalization, moments $M_1, M_2, M_4$, exact
  excess kurtosis $K_E$, exact Binder cumulant $U_4$ (including $0.1979 < U_4^{\mathrm{RCD}} <
  0.1980$), discrete characteristic functions $Z_q$, and GBC values ($1/2$ and $2/3$).

## Source correspondence

- `artcl1_rxv.tex` Section II.D (`Finite difference derivatives`, Eqs. 15–20):
  `fdSecondOrder2`, `fdSecondOrder4`, `fdFourthOrder2`, `fdFourthOrder4`, their Taylor bounds,
  and `rsVarianceOrder2`–`rsKurtosisOrder4`.
- `artcl1_rxv.tex` Section II.E (`Approximating the logarithm`, Eqs. 21–23):
  `log_linearization_bound`, `gbcSecondCumulant`,
  `gbcFourthCumulant`, `geometricBinderCumulant`, `geometricBinderCumulant_eq`.
- `artcl1_rxv.tex` Fig. 1 (line 57) and Section V (line 280): `flatDistributionDensity`,
  `raisedCosineDensity`, and their moment/cumulant/GBC theorems.

## Formalization Notes

- In `artcl1_rxv.tex` Section II.E (line 197) and Section V (lines 264, 299), the geometric Binder
  cumulant for a two-fold degenerate extended ground state ($|Z_1| = 1/2$, $Z_2 = 0$) is printed as
  $U_4 = \frac{1}{3}$. Direct substitution into Eqs.– gives
  $U_4 = \frac{|Z_2| - 4|Z_1| + 3}{6(1 - |Z_1|)^2} = \frac{1}{6(1/2)^2} = \frac{2}{3}$, proved in
  `geometricBinderCumulant_degenerate` and `raisedCosine_geometricBinderCumulant`.
-/

public section

namespace Papers.arxiv_2408_16876

open Complex MeasureTheory Set
open scoped Real Interval Topology

/-! ### Centered Finite-Difference Stencils and Taylor Remainder Bounds (Section II.D) -/

/-- $\mathcal{O}(h^2)$ centered finite-difference approximation of $f''(0)$
(Eq. 15 of `arXiv:2408.16876v1`). -/
noncomputable def fdSecondOrder2 (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (f h + f (-h) - 2 * f 0) / h ^ 2

lemma fdSecondOrder2_def (f : ℝ → ℝ) (h : ℝ) :
    fdSecondOrder2 f h = (f h + f (-h) - 2 * f 0) / h ^ 2 := by
  unfold fdSecondOrder2; rfl

/-- $\mathcal{O}(h^4)$ centered finite-difference approximation of $f''(0)$
(Eq. 16 of `arXiv:2408.16876v1`). -/
noncomputable def fdSecondOrder4 (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (-f (2 * h) + 16 * f h - 30 * f 0 + 16 * f (-h) - f (-2 * h)) / (12 * h ^ 2)

lemma fdSecondOrder4_def (f : ℝ → ℝ) (h : ℝ) :
    fdSecondOrder4 f h =
      (-f (2 * h) + 16 * f h - 30 * f 0 + 16 * f (-h) - f (-2 * h)) / (12 * h ^ 2) := by
  unfold fdSecondOrder4; rfl

/-- $\mathcal{O}(h^2)$ centered finite-difference approximation of $f^{(4)}(0)$
(Eq. 18 of `arXiv:2408.16876v1`). -/
noncomputable def fdFourthOrder2 (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (f (2 * h) - 4 * f h + 6 * f 0 - 4 * f (-h) + f (-2 * h)) / h ^ 4

lemma fdFourthOrder2_def (f : ℝ → ℝ) (h : ℝ) :
    fdFourthOrder2 f h =
      (f (2 * h) - 4 * f h + 6 * f 0 - 4 * f (-h) + f (-2 * h)) / h ^ 4 := by
  unfold fdFourthOrder2; rfl

/-- $\mathcal{O}(h^4)$ centered finite-difference approximation of $f^{(4)}(0)$ yielding Eq. 20
of `arXiv:2408.16876v1`. -/
noncomputable def fdFourthOrder4 (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (-f (3 * h) + 12 * f (2 * h) - 39 * f h + 56 * f 0 -
    39 * f (-h) + 12 * f (-2 * h) - f (-3 * h)) / (6 * h ^ 4)

lemma fdFourthOrder4_def (f : ℝ → ℝ) (h : ℝ) :
    fdFourthOrder4 f h =
      (-f (3 * h) + 12 * f (2 * h) - 39 * f h + 56 * f 0 -
        39 * f (-h) + 12 * f (-2 * h) - f (-3 * h)) / (6 * h ^ 4) := by
  unfold fdFourthOrder4; rfl

private lemma abs_le_of_mem_uIoo {x ξ : ℝ} (hξ : ξ ∈ uIoo 0 x) : |ξ| ≤ |x| := by
  rw [uIoo] at hξ
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, max_eq_right hx] at hξ
    rw [abs_of_pos hξ.1, abs_of_nonneg hx]
    exact le_of_lt hξ.2
  · rw [min_eq_right hx, max_eq_left hx] at hξ
    rw [abs_of_neg hξ.2, abs_of_nonpos hx]
    linarith [hξ.1]

private lemma exists_taylor_expansion {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    {x : ℝ} (hx : x ≠ 0) :
    ∃ ξ : ℝ, |ξ| ≤ |x| ∧
      f x = (∑ k ∈ Finset.range (m + 1),
          (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0 * x ^ k) +
        iteratedDeriv (m + 1) f ξ * x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x) (x₀ := 0) (n := m)
      hx.symm hf.contDiffOn
  refine ⟨ξ, abs_le_of_mem_uIoo hξ, ?_⟩
  have hpoly : taylorWithinEval f m (uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (m + 1), (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0 * x ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hcd : ContDiffAt ℝ k f 0 := (hf.of_le (mod_cast hkm)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm) hcd left_mem_uIcc]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [sub_zero] at hrem
  linarith [hrem, hpoly]

/-- $\mathcal{O}(h^2)$ Taylor remainder bound for `fdSecondOrder2`. -/
theorem fdSecondOrder2_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {h M₄ : ℝ} (hh : h ≠ 0)
    (hM : ∀ y, |y| ≤ |h| → |iteratedDeriv 4 f y| ≤ M₄) :
    |fdSecondOrder2 f h - iteratedDeriv 2 f 0| ≤ M₄ * h ^ 2 / 12 := by
  obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_taylor_expansion (m := 3) hf hh
  obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_taylor_expansion (m := 3) hf (neg_ne_zero.mpr hh)
  rw [abs_neg] at hξ₂
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_succ, Nat.factorial_zero] at he₁ he₂
  norm_num at he₁ he₂
  have hdiff : fdSecondOrder2 f h - iteratedDeriv 2 f 0 =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    rw [fdSecondOrder2_def, he₁, he₂]
    field_simp [hh]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_nonneg (sq_nonneg h)]
  have hb₁ := hM ξ₁ hξ₁
  have hb₂ := hM ξ₂ hξ₂
  have habs : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ 2 * M₄ := by
    linarith [abs_add_le (iteratedDeriv 4 f ξ₁) (iteratedDeriv 4 f ξ₂)]
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith

/-- $\mathcal{O}(h^4)$ Taylor remainder bound for `fdSecondOrder4`. -/
theorem fdSecondOrder4_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {h M₆ : ℝ} (hh : h ≠ 0)
    (hM : ∀ y, |y| ≤ 2 * |h| → |iteratedDeriv 6 f y| ≤ M₆) :
    |fdSecondOrder4 f h - iteratedDeriv 2 f 0| ≤ M₆ * h ^ 4 / 54 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_taylor_expansion (m := 5) hf hh
  obtain ⟨ξm₁, hξm₁, hem₁⟩ := exists_taylor_expansion (m := 5) hf (neg_ne_zero.mpr hh)
  obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_taylor_expansion (m := 5) hf h2h
  obtain ⟨ξm₂, hξm₂, hem₂⟩ := exists_taylor_expansion (m := 5) hf (neg_ne_zero.mpr h2h)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [abs_neg] at hξm₁ hξm₂
  rw [abs_mul, h2abs] at hξ₂ hξm₂
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_succ, Nat.factorial_zero] at he₁ hem₁ he₂ hem₂
  norm_num at he₁ hem₁ he₂ hem₂
  rw [← neg_mul] at hem₂
  have hdiff : fdSecondOrder4 f h - iteratedDeriv 2 f 0 =
      (-64 * iteratedDeriv 6 f ξ₂ + 16 * iteratedDeriv 6 f ξ₁ +
        16 * iteratedDeriv 6 f ξm₁ - 64 * iteratedDeriv 6 f ξm₂) * h ^ 4 / 8640 := by
    rw [fdSecondOrder4_def, he₁, hem₁, he₂, hem₂]
    field_simp [hh]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8640),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
  have hb₁ := hM ξ₁ (by linarith [abs_nonneg h])
  have hbm₁ := hM ξm₁ (by linarith [abs_nonneg h])
  have hb₂ := hM ξ₂ hξ₂
  have hbm₂ := hM ξm₂ hξm₂
  have habs : |-64 * iteratedDeriv 6 f ξ₂ + 16 * iteratedDeriv 6 f ξ₁ +
      16 * iteratedDeriv 6 f ξm₁ - 64 * iteratedDeriv 6 f ξm₂| ≤ 160 * M₆ := by
    have h1 := abs_sub (-64 * iteratedDeriv 6 f ξ₂ + 16 * iteratedDeriv 6 f ξ₁ +
      16 * iteratedDeriv 6 f ξm₁) (64 * iteratedDeriv 6 f ξm₂)
    have h2 := abs_add_le (-64 * iteratedDeriv 6 f ξ₂ + 16 * iteratedDeriv 6 f ξ₁)
      (16 * iteratedDeriv 6 f ξm₁)
    have h3 := abs_add_le (-64 * iteratedDeriv 6 f ξ₂) (16 * iteratedDeriv 6 f ξ₁)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h1 h2 h3
    linarith
  have hp4 : 0 ≤ h ^ 4 := by positivity
  nlinarith

/-- $\mathcal{O}(h^2)$ Taylor remainder bound for `fdFourthOrder2`. -/
theorem fdFourthOrder2_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {h M₆ : ℝ} (hh : h ≠ 0)
    (hM : ∀ y, |y| ≤ 2 * |h| → |iteratedDeriv 6 f y| ≤ M₆) :
    |fdFourthOrder2 f h - iteratedDeriv 4 f 0| ≤ 17 * M₆ * h ^ 2 / 90 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_taylor_expansion (m := 5) hf hh
  obtain ⟨ξm₁, hξm₁, hem₁⟩ := exists_taylor_expansion (m := 5) hf (neg_ne_zero.mpr hh)
  obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_taylor_expansion (m := 5) hf h2h
  obtain ⟨ξm₂, hξm₂, hem₂⟩ := exists_taylor_expansion (m := 5) hf (neg_ne_zero.mpr h2h)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [abs_neg] at hξm₁ hξm₂
  rw [abs_mul, h2abs] at hξ₂ hξm₂
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_succ, Nat.factorial_zero] at he₁ hem₁ he₂ hem₂
  norm_num at he₁ hem₁ he₂ hem₂
  rw [← neg_mul] at hem₂
  have hdiff : fdFourthOrder2 f h - iteratedDeriv 4 f 0 =
      (64 * iteratedDeriv 6 f ξ₂ - 4 * iteratedDeriv 6 f ξ₁ -
        4 * iteratedDeriv 6 f ξm₁ + 64 * iteratedDeriv 6 f ξm₂) * h ^ 2 / 720 := by
    rw [fdFourthOrder2_def, he₁, hem₁, he₂, hem₂]
    field_simp [hh]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 720),
    abs_of_nonneg (sq_nonneg h)]
  have hb₁ := hM ξ₁ (by linarith [abs_nonneg h])
  have hbm₁ := hM ξm₁ (by linarith [abs_nonneg h])
  have hb₂ := hM ξ₂ hξ₂
  have hbm₂ := hM ξm₂ hξm₂
  have habs : |64 * iteratedDeriv 6 f ξ₂ - 4 * iteratedDeriv 6 f ξ₁ -
      4 * iteratedDeriv 6 f ξm₁ + 64 * iteratedDeriv 6 f ξm₂| ≤ 136 * M₆ := by
    have h1 := abs_add_le (64 * iteratedDeriv 6 f ξ₂ - 4 * iteratedDeriv 6 f ξ₁ -
      4 * iteratedDeriv 6 f ξm₁) (64 * iteratedDeriv 6 f ξm₂)
    have h2 := abs_sub (64 * iteratedDeriv 6 f ξ₂ - 4 * iteratedDeriv 6 f ξ₁)
      (4 * iteratedDeriv 6 f ξm₁)
    have h3 := abs_sub (64 * iteratedDeriv 6 f ξ₂) (4 * iteratedDeriv 6 f ξ₁)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1 h2 h3
    linarith
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith

/-- $\mathcal{O}(h^4)$ Taylor remainder bound for `fdFourthOrder4`. -/
theorem fdFourthOrder4_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 8 f) {h M₈ : ℝ} (hh : h ≠ 0)
    (hM : ∀ y, |y| ≤ 3 * |h| → |iteratedDeriv 8 f y| ≤ M₈) :
    |fdFourthOrder4 f h - iteratedDeriv 4 f 0| ≤ 403 * M₈ * h ^ 4 / 5040 := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have h3h : 3 * h ≠ 0 := mul_ne_zero (by norm_num) hh
  obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_taylor_expansion (m := 7) hf hh
  obtain ⟨ξm₁, hξm₁, hem₁⟩ := exists_taylor_expansion (m := 7) hf (neg_ne_zero.mpr hh)
  obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_taylor_expansion (m := 7) hf h2h
  obtain ⟨ξm₂, hξm₂, hem₂⟩ := exists_taylor_expansion (m := 7) hf (neg_ne_zero.mpr h2h)
  obtain ⟨ξ₃, hξ₃, he₃⟩ := exists_taylor_expansion (m := 7) hf h3h
  obtain ⟨ξm₃, hξm₃, hem₃⟩ := exists_taylor_expansion (m := 7) hf (neg_ne_zero.mpr h3h)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  have h3abs : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  rw [abs_neg] at hξm₁ hξm₂ hξm₃
  rw [abs_mul, h2abs] at hξ₂ hξm₂
  rw [abs_mul, h3abs] at hξ₃ hξm₃
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_succ, Nat.factorial_zero] at he₁ hem₁ he₂ hem₂ he₃ hem₃
  norm_num at he₁ hem₁ he₂ hem₂ he₃ hem₃
  rw [← neg_mul] at hem₂ hem₃
  have hdiff : fdFourthOrder4 f h - iteratedDeriv 4 f 0 =
      (-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂ -
        39 * iteratedDeriv 8 f ξ₁ - 39 * iteratedDeriv 8 f ξm₁ +
        3072 * iteratedDeriv 8 f ξm₂ - 6561 * iteratedDeriv 8 f ξm₃) * h ^ 4 / 241920 := by
    rw [fdFourthOrder4_def, he₁, hem₁, he₂, hem₂, he₃, hem₃]
    field_simp [hh]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 241920),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
  have hb₁ := hM ξ₁ (by linarith [abs_nonneg h])
  have hbm₁ := hM ξm₁ (by linarith [abs_nonneg h])
  have hb₂ := hM ξ₂ (by linarith [abs_nonneg h])
  have hbm₂ := hM ξm₂ (by linarith [abs_nonneg h])
  have hb₃ := hM ξ₃ hξ₃
  have hbm₃ := hM ξm₃ hξm₃
  have habs : |-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂ -
      39 * iteratedDeriv 8 f ξ₁ - 39 * iteratedDeriv 8 f ξm₁ +
      3072 * iteratedDeriv 8 f ξm₂ - 6561 * iteratedDeriv 8 f ξm₃| ≤ 19344 * M₈ := by
    have h1 := abs_sub (-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂ -
      39 * iteratedDeriv 8 f ξ₁ - 39 * iteratedDeriv 8 f ξm₁ +
      3072 * iteratedDeriv 8 f ξm₂) (6561 * iteratedDeriv 8 f ξm₃)
    have h2 := abs_add_le (-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂ -
      39 * iteratedDeriv 8 f ξ₁ - 39 * iteratedDeriv 8 f ξm₁) (3072 * iteratedDeriv 8 f ξm₂)
    have h3 := abs_sub (-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂ -
      39 * iteratedDeriv 8 f ξ₁) (39 * iteratedDeriv 8 f ξm₁)
    have h4 := abs_sub (-6561 * iteratedDeriv 8 f ξ₃ + 3072 * iteratedDeriv 8 f ξ₂)
      (39 * iteratedDeriv 8 f ξ₁)
    have h5 := abs_add_le (-6561 * iteratedDeriv 8 f ξ₃) (3072 * iteratedDeriv 8 f ξ₂)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6561),
      abs_of_pos (by norm_num : (0 : ℝ) < 3072),
      abs_of_pos (by norm_num : (0 : ℝ) < 39)] at h1 h2 h3 h4 h5
    linarith
  have hp4 : 0 ≤ h ^ 4 := by positivity
  nlinarith

/-! ### Resta–Sorella Logarithmic Cumulant Formulas (Section II.D, Eqs. 14, 17, 19–20) -/

/-- Resta–Sorella $\mathcal{O}(L^{-2})$ variance $C_2 = -\frac{L^2}{2\pi^2} \ln |Z_1|$
(Eq. 14 of `arXiv:2408.16876v1`). -/
noncomputable def rsVarianceOrder2 (L : ℝ) (Z₁ : ℂ) : ℝ :=
  -(L ^ 2 / (2 * Real.pi ^ 2)) * Real.log ‖Z₁‖

lemma rsVarianceOrder2_def (L : ℝ) (Z₁ : ℂ) :
    rsVarianceOrder2 L Z₁ = -(L ^ 2 / (2 * Real.pi ^ 2)) * Real.log ‖Z₁‖ := by
  unfold rsVarianceOrder2; rfl

/-- Resta–Sorella $\mathcal{O}(L^{-4})$ variance
$C_2 = \frac{L^2}{24\pi^2}(\ln |Z_2| - 16 \ln |Z_1|)$ (Eq. 17 of `arXiv:2408.16876v1`). -/
noncomputable def rsVarianceOrder4 (L : ℝ) (Z₁ Z₂ : ℂ) : ℝ :=
  L ^ 2 / (24 * Real.pi ^ 2) * (Real.log ‖Z₂‖ - 16 * Real.log ‖Z₁‖)

lemma rsVarianceOrder4_def (L : ℝ) (Z₁ Z₂ : ℂ) :
    rsVarianceOrder4 L Z₁ Z₂ =
      L ^ 2 / (24 * Real.pi ^ 2) * (Real.log ‖Z₂‖ - 16 * Real.log ‖Z₁‖) := by
  unfold rsVarianceOrder4; rfl

/-- Resta–Sorella $\mathcal{O}(L^{-2})$ kurtosis
$C_4 = \frac{L^4}{8\pi^4}(\ln |Z_2| - 4 \ln |Z_1|)$ (Eq. 19 of `arXiv:2408.16876v1`). -/
noncomputable def rsKurtosisOrder2 (L : ℝ) (Z₁ Z₂ : ℂ) : ℝ :=
  L ^ 4 / (8 * Real.pi ^ 4) * (Real.log ‖Z₂‖ - 4 * Real.log ‖Z₁‖)

lemma rsKurtosisOrder2_def (L : ℝ) (Z₁ Z₂ : ℂ) :
    rsKurtosisOrder2 L Z₁ Z₂ =
      L ^ 4 / (8 * Real.pi ^ 4) * (Real.log ‖Z₂‖ - 4 * Real.log ‖Z₁‖) := by
  unfold rsKurtosisOrder2; rfl

/-- Resta–Sorella $\mathcal{O}(L^{-4})$ kurtosis
$C_4 = \frac{L^4}{48\pi^4}(-\ln |Z_3| + 12 \ln |Z_2| - 39 \ln |Z_1|)$
(Eq. 20 of `arXiv:2408.16876v1`). -/
noncomputable def rsKurtosisOrder4 (L : ℝ) (Z₁ Z₂ Z₃ : ℂ) : ℝ :=
  L ^ 4 / (48 * Real.pi ^ 4) * (-Real.log ‖Z₃‖ + 12 * Real.log ‖Z₂‖ - 39 * Real.log ‖Z₁‖)

lemma rsKurtosisOrder4_def (L : ℝ) (Z₁ Z₂ Z₃ : ℂ) :
    rsKurtosisOrder4 L Z₁ Z₂ Z₃ =
      L ^ 4 / (48 * Real.pi ^ 4) *
        (-Real.log ‖Z₃‖ + 12 * Real.log ‖Z₂‖ - 39 * Real.log ‖Z₁‖) := by
  unfold rsKurtosisOrder4; rfl

private lemma log_norm_charFun_grid (P₀ : ℝ → ℝ) (L : ℝ) (q : ℤ) :
    Real.log ‖charFunOfDensity P₀ ((q : ℝ) * discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L q‖ := by
  rw [discreteCharFun_def]
  congr 3
  simp only [discreteWavevector_def, Int.cast_one, mul_one]
  ring

private lemma log_norm_charFun_neg_grid (P₀ : ℝ → ℝ) (L : ℝ) (q : ℤ) :
    Real.log ‖charFunOfDensity P₀ (-((q : ℝ) * discreteWavevector L 1))‖ =
      Real.log ‖discreteCharFun P₀ L q‖ := by
  have h1 : -((q : ℝ) * discreteWavevector L 1) = ((-q : ℤ) : ℝ) * discreteWavevector L 1 := by
    push_cast; ring
  rw [h1, log_norm_charFun_grid, discreteCharFun_neg, norm_conj]

private lemma log_norm_charFun_zero {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ 0‖ = 0 := by
  calc Real.log ‖charFunOfDensity P₀ 0‖
      = Real.log ‖charFunOfDensity P₀ (((0 : ℤ) : ℝ) * discreteWavevector L 1)‖ := by simp
    _ = Real.log ‖discreteCharFun P₀ L 0‖ := log_norm_charFun_grid P₀ L 0
    _ = 0 := by rw [discreteCharFun_zero hnorm L, norm_one, Real.log_one]

private lemma log_norm_charFun_one (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 1‖ := by
  simpa using log_norm_charFun_grid P₀ L 1

private lemma log_norm_charFun_neg_one (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (-discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 1‖ := by
  simpa using log_norm_charFun_neg_grid P₀ L 1

private lemma log_norm_charFun_two (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (2 * discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 2‖ := by
  simpa using log_norm_charFun_grid P₀ L 2

private lemma log_norm_charFun_neg_two (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (-2 * discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 2‖ := by
  have heq : -2 * discreteWavevector L 1 = -(((2 : ℤ) : ℝ) * discreteWavevector L 1) := by
    push_cast; ring
  rw [heq, log_norm_charFun_neg_grid]

private lemma log_norm_charFun_three (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (3 * discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 3‖ := by
  simpa using log_norm_charFun_grid P₀ L 3

private lemma log_norm_charFun_neg_three (P₀ : ℝ → ℝ) (L : ℝ) :
    Real.log ‖charFunOfDensity P₀ (-3 * discreteWavevector L 1)‖ =
      Real.log ‖discreteCharFun P₀ L 3‖ := by
  have heq : -3 * discreteWavevector L 1 = -(((3 : ℤ) : ℝ) * discreteWavevector L 1) := by
    push_cast; ring
  rw [heq, log_norm_charFun_neg_grid]

/-- Derivation of `rsVarianceOrder2` from `fdSecondOrder2` applied to $k \mapsto \log \|f(k)\|$ at
grid spacing $h = 2\pi / L$. -/
theorem rsVarianceOrder2_from_stencil {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1)
    {L : ℝ} (hL : L ≠ 0) :
    -fdSecondOrder2 (fun k ↦ Real.log ‖charFunOfDensity P₀ k‖) (discreteWavevector L 1) =
      rsVarianceOrder2 L (discreteCharFun P₀ L 1) := by
  rw [fdSecondOrder2_def, rsVarianceOrder2_def, log_norm_charFun_zero hnorm L,
    log_norm_charFun_one, log_norm_charFun_neg_one, discreteWavevector_def]
  simp only [Int.cast_one, mul_one]
  field_simp [hL, Real.pi_ne_zero]
  ring

/-- Derivation of `rsVarianceOrder4` from `fdSecondOrder4` applied to $k \mapsto \log \|f(k)\|$ at
grid spacing $h = 2\pi / L$. -/
theorem rsVarianceOrder4_from_stencil {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1)
    {L : ℝ} (hL : L ≠ 0) :
    -fdSecondOrder4 (fun k ↦ Real.log ‖charFunOfDensity P₀ k‖) (discreteWavevector L 1) =
      rsVarianceOrder4 L (discreteCharFun P₀ L 1) (discreteCharFun P₀ L 2) := by
  rw [fdSecondOrder4_def, rsVarianceOrder4_def, log_norm_charFun_zero hnorm L,
    log_norm_charFun_one, log_norm_charFun_neg_one, log_norm_charFun_two,
    log_norm_charFun_neg_two, discreteWavevector_def]
  simp only [Int.cast_one, mul_one]
  field_simp [hL, Real.pi_ne_zero]
  ring

/-- Derivation of `rsKurtosisOrder2` from `fdFourthOrder2` applied to $k \mapsto \log \|f(k)\|$ at
grid spacing $h = 2\pi / L$. -/
theorem rsKurtosisOrder2_from_stencil {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1)
    {L : ℝ} (hL : L ≠ 0) :
    fdFourthOrder2 (fun k ↦ Real.log ‖charFunOfDensity P₀ k‖) (discreteWavevector L 1) =
      rsKurtosisOrder2 L (discreteCharFun P₀ L 1) (discreteCharFun P₀ L 2) := by
  rw [fdFourthOrder2_def, rsKurtosisOrder2_def, log_norm_charFun_zero hnorm L,
    log_norm_charFun_one, log_norm_charFun_neg_one, log_norm_charFun_two,
    log_norm_charFun_neg_two, discreteWavevector_def]
  simp only [Int.cast_one, mul_one]
  field_simp [hL, Real.pi_ne_zero]
  ring

/-- Derivation of `rsKurtosisOrder4` from `fdFourthOrder4` applied to $k \mapsto \log \|f(k)\|$ at
grid spacing $h = 2\pi / L$. -/
theorem rsKurtosisOrder4_from_stencil {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1)
    {L : ℝ} (hL : L ≠ 0) :
    fdFourthOrder4 (fun k ↦ Real.log ‖charFunOfDensity P₀ k‖) (discreteWavevector L 1) =
      rsKurtosisOrder4 L (discreteCharFun P₀ L 1) (discreteCharFun P₀ L 2)
        (discreteCharFun P₀ L 3) := by
  rw [fdFourthOrder4_def, rsKurtosisOrder4_def, log_norm_charFun_zero hnorm L,
    log_norm_charFun_one, log_norm_charFun_neg_one, log_norm_charFun_two,
    log_norm_charFun_neg_two, log_norm_charFun_three, log_norm_charFun_neg_three,
    discreteWavevector_def]
  simp only [Int.cast_one, mul_one]
  field_simp [hL, Real.pi_ne_zero]
  ring

/-! ### Logarithm Linearization and Geometric Binder Cumulant (Section II.E, Eqs. 21–23) -/

/-- Quadratic remainder bound $|\log r - (r - 1)| \le \frac{(1 - r)^2}{2 r}$ for $0 < r \le 1$,
justifying the linear expansion $\ln[1 + (|Z_q| - 1)] \approx |Z_q| - 1$
(Eq. of `arXiv:2408.16876v1`). -/
theorem log_linearization_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r - (r - 1)| ≤ (1 - r) ^ 2 / (2 * r) := by
  have hle : Real.log r - (r - 1) ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hr0]
  rw [abs_of_nonpos hle]
  let g : ℝ → ℝ := fun t ↦ (t - 1) - Real.log t - (1 - t) ^ 2 / (2 * r)
  have hcont : ContinuousOn g (Icc r 1) := by
    refine ((continuousOn_id.sub continuousOn_const).sub ?_).sub ?_
    · exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hr0 ht.1)
    · fun_prop
  have hderiv : ∀ t ∈ interior (Icc r 1),
      HasDerivAt g (1 - t⁻¹ + (1 - t) / r) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hr0 ht.1)
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / (2 * r)) (-(1 - t) / r) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) * (-1)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).fun_pow 2
      convert hp.div_const (2 * r) using 1
      field_simp [hr0.ne']
    convert (h1.sub h2).sub h3 using 1
    ring
  have hmono : MonotoneOn g (Icc r 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r 1) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t ht).deriv]
    rw [interior_Icc] at ht
    have htpos : 0 < t := lt_trans hr0 ht.1
    have hrewrite : 1 - t⁻¹ + (1 - t) / r = (1 - t) * (t - r) / (r * t) := by
      field_simp [hr0.ne', htpos.ne']
      ring
    rw [hrewrite]
    exact div_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])) (mul_pos hr0 htpos).le
  have hgr : g r ≤ g 1 := hmono ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
  dsimp only [g] at hgr
  simp only [sub_self, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at hgr
  linarith

/-- Linearized geometric second cumulant $C_2^{\mathrm{GBC}} = \frac{L^2}{2\pi^2}(1 - |Z_1|)$
(Eq. of `arXiv:2408.16876v1`). -/
noncomputable def gbcSecondCumulant (L : ℝ) (Z₁ : ℂ) : ℝ :=
  L ^ 2 / (2 * Real.pi ^ 2) * (1 - ‖Z₁‖)

lemma gbcSecondCumulant_def (L : ℝ) (Z₁ : ℂ) :
    gbcSecondCumulant L Z₁ = L ^ 2 / (2 * Real.pi ^ 2) * (1 - ‖Z₁‖) := by
  unfold gbcSecondCumulant; rfl

/-- Linearized geometric fourth cumulant
$C_4^{\mathrm{GBC}} = \frac{L^4}{8\pi^4}(-|Z_2| + 4|Z_1| - 3)$
(Eq. of `arXiv:2408.16876v1`). -/
noncomputable def gbcFourthCumulant (L : ℝ) (Z₁ Z₂ : ℂ) : ℝ :=
  L ^ 4 / (8 * Real.pi ^ 4) * (-‖Z₂‖ + 4 * ‖Z₁‖ - 3)

lemma gbcFourthCumulant_def (L : ℝ) (Z₁ Z₂ : ℂ) :
    gbcFourthCumulant L Z₁ Z₂ = L ^ 4 / (8 * Real.pi ^ 4) * (-‖Z₂‖ + 4 * ‖Z₁‖ - 3) := by
  unfold gbcFourthCumulant; rfl

/-- Geometric Binder cumulant $U_4 = -\frac{1}{3} \frac{C_4^{\mathrm{GBC}}}{(C_2^{\mathrm{GBC}})^2}$
(Eq. of `arXiv:2408.16876v1`). -/
noncomputable def geometricBinderCumulant (L : ℝ) (Z₁ Z₂ : ℂ) : ℝ :=
  -(1 / 3) * (gbcFourthCumulant L Z₁ Z₂ / (gbcSecondCumulant L Z₁) ^ 2)

lemma geometricBinderCumulant_def (L : ℝ) (Z₁ Z₂ : ℂ) :
    geometricBinderCumulant L Z₁ Z₂ =
      -(1 / 3) * (gbcFourthCumulant L Z₁ Z₂ / (gbcSecondCumulant L Z₁) ^ 2) := by
  unfold geometricBinderCumulant; rfl

/-- Exact system-size cancellation for the geometric Binder cumulant when $L \neq 0$ and
$\|Z_1\| \neq 1$: $U_4 = \frac{\|Z_2\| - 4\|Z_1\| + 3}{6(1 - \|Z_1\|)^2}$. -/
theorem geometricBinderCumulant_eq {L : ℝ} (hL : L ≠ 0) {Z₁ : ℂ} (hZ₁ : ‖Z₁‖ ≠ 1) (Z₂ : ℂ) :
    geometricBinderCumulant L Z₁ Z₂ = (‖Z₂‖ - 4 * ‖Z₁‖ + 3) / (6 * (1 - ‖Z₁‖) ^ 2) := by
  have h1 : 1 - ‖Z₁‖ ≠ 0 := sub_ne_zero.mpr hZ₁.symm
  rw [geometricBinderCumulant_def, gbcFourthCumulant_def, gbcSecondCumulant_def]
  field_simp [hL, Real.pi_ne_zero, h1]
  ring

/-- Nondegenerate extended-phase value $U_4 = 1/2$ when $Z_1 = Z_2 = 0$
(Section II.E, line 197 of `arXiv:2408.16876v1`). -/
theorem geometricBinderCumulant_nondegenerate {L : ℝ} (hL : L ≠ 0) :
    geometricBinderCumulant L 0 0 = 1 / 2 := by
  rw [geometricBinderCumulant_eq hL (by simp)]
  norm_num

/-- Two-fold degenerate extended-phase value $U_4 = 2/3$ when $\|Z_1\| = 1/2$ and $Z_2 = 0$
(repairing the printed $1/3$ in Section II.E line 197 and Section V lines 264, 299 of
`arXiv:2408.16876v1`). -/
theorem geometricBinderCumulant_degenerate {L : ℝ} (hL : L ≠ 0) {Z₁ : ℂ} (hZ₁ : ‖Z₁‖ = 1 / 2) :
    geometricBinderCumulant L Z₁ 0 = 2 / 3 := by
  rw [geometricBinderCumulant_eq hL (by linarith), hZ₁]
  norm_num

/-! ### Canonical Delocalized Polarization Distributions (Fig. 1 and Section V) -/

/-- Flat probability density $P_{\mathrm{flat}}(x) = \frac{1}{L} \mathbf{1}_{[-L/2, L/2]}(x)$
describing the polarization distribution of a nondegenerate extended ground state
(Section V, line 280 of `arXiv:2408.16876v1`). -/
noncomputable def flatDistributionDensity (L x : ℝ) : ℝ :=
  if x ∈ Icc (-L / 2) (L / 2) then 1 / L else 0

lemma flatDistributionDensity_def (L x : ℝ) :
    flatDistributionDensity L x = if x ∈ Icc (-L / 2) (L / 2) then 1 / L else 0 := by
  unfold flatDistributionDensity; rfl

/-- Nonnegativity of `flatDistributionDensity L` for $L > 0$. -/
theorem flatDistributionDensity_nonneg {L : ℝ} (hL : 0 < L) (x : ℝ) :
    0 ≤ flatDistributionDensity L x := by
  rw [flatDistributionDensity_def]
  split_ifs
  · positivity
  · exact le_rfl

private lemma integral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x : ℝ, if x ∈ Icc a b then f x else 0) = ∫ x in a..b, f x := by
  have hind : (fun x : ℝ ↦ if x ∈ Icc a b then f x else 0) = indicator (Icc a b) f := by
    ext x; simp [indicator]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Normalization $\int_{-\infty}^{\infty} P_{\mathrm{flat}}(x)\,dx = 1$ for $L > 0$. -/
theorem flatDistributionDensity_integral {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, flatDistributionDensity L x = 1 := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have heq : (fun x ↦ flatDistributionDensity L x) =
      fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then (1 / L : ℝ) else 0 := by
    ext x; exact flatDistributionDensity_def L x
  rw [heq, integral_Icc_eq_intervalIntegral hab, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']
  ring

/-- Raw moments $M_1 = 0$, $M_2 = L^2 / 12$, and $M_4 = L^4 / 80$ of the flat distribution
on $[-L/2, L/2]$ ($L > 0$). -/
theorem flatDistributionDensity_moments {L : ℝ} (hL : 0 < L) :
    (∫ x : ℝ, x ^ 1 * flatDistributionDensity L x) = 0 ∧
      (∫ x : ℝ, x ^ 2 * flatDistributionDensity L x) = L ^ 2 / 12 ∧
      (∫ x : ℝ, x ^ 4 * flatDistributionDensity L x) = L ^ 4 / 80 := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have hmom : ∀ n : ℕ, (∫ x : ℝ, x ^ n * flatDistributionDensity L x) =
      ((L / 2) ^ (n + 1) - (-L / 2) ^ (n + 1)) / ((n : ℝ) + 1) * (1 / L) := by
    intro n
    have heq : (fun x ↦ x ^ n * flatDistributionDensity L x) =
        fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then x ^ n * (1 / L) else 0 := by
      ext x; rw [flatDistributionDensity_def]; split_ifs <;> ring
    rw [heq, integral_Icc_eq_intervalIntegral hab, intervalIntegral.integral_mul_const,
      integral_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmom 1]; ring
  · rw [hmom 2]; norm_num; field_simp [hL.ne']; ring
  · rw [hmom 4]; norm_num; field_simp [hL.ne']; ring

/-- Exact excess kurtosis $K_E = -6/5$ and Binder cumulant $U_4 = 2/5$ of the flat distribution
(Section V, line 280 of `arXiv:2408.16876v1`). -/
theorem flatDistribution_excessKurtosis_and_binderCumulant {L : ℝ} (hL : 0 < L) :
    excessKurtosis (cumulantTwo 0 (L ^ 2 / 12))
        (cumulantFour 0 (L ^ 2 / 12) 0 (L ^ 4 / 80)) = -6 / 5 ∧
      binderCumulant (L ^ 2 / 12) (L ^ 4 / 80) = 2 / 5 := by
  simp only [excessKurtosis_def, binderCumulant_def, cumulantTwo_def, cumulantFour_def]
  refine ⟨?_, ?_⟩
  · field_simp [hL.ne']; ring
  · field_simp [hL.ne']; ring

private lemma integral_exp_wavevector_interval {L : ℝ} (hL : 0 < L) (m : ℤ) :
    (∫ x in (-L / 2)..(L / 2),
      Complex.exp (Complex.I * ((2 * Real.pi / L * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
      if m = 0 then (L : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, ↓reduceIte]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    set c : ℂ := Complex.I * ((2 * Real.pi / L * (m : ℝ) : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
      exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL.ne')
        (Int.cast_ne_zero.mpr hm)
    have hfn : (fun x : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi / L * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := rfl
    rw [hfn, integral_exp_mul_complex hc]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hcb : c * ((-L / 2 : ℝ) : ℂ) = (-m : ℤ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; field_simp [hL0]
    have hca : c * ((L / 2 : ℝ) : ℂ) = (m : ℤ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; field_simp [hL0]
    rw [hca, hcb, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg]
    have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      norm_num
    have hinv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m :=
      inv_eq_of_mul_eq_one_right (by linear_combination hsq)
    rw [hinv, sub_self, zero_div]

/-- Discrete characteristic function of `flatDistributionDensity L`: $Z_0 = 1$ and $Z_q = 0$ for
all $q \neq 0$, yielding $U_4^{\mathrm{GBC}} = 1/2$. -/
theorem flatDistribution_discreteCharFun {L : ℝ} (hL : 0 < L) (q : ℤ) :
    discreteCharFun (flatDistributionDensity L) L q = if q = 0 then 1 else 0 := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have heq : (fun x : ℝ ↦
      Complex.exp (Complex.I * ((discreteWavevector L q : ℝ) : ℂ) * (x : ℂ)) *
        (flatDistributionDensity L x : ℂ)) =
      indicator (Icc (-L / 2) (L / 2)) (fun x : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
          ((1 / L : ℝ) : ℂ)) := by
    ext x
    rw [flatDistributionDensity_def, discreteWavevector_def]
    by_cases hx : x ∈ Icc (-L / 2) (L / 2) <;> simp [hx]
  rw [discreteCharFun_def, charFunOfDensity_def, heq,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const,
    integral_exp_wavevector_interval hL q]
  split_ifs
  · push_cast; field_simp [hL0]
  · simp

/-- Geometric Binder cumulant $U_4^{\mathrm{GBC}} = 1/2$ for the flat distribution ($L > 0$). -/
theorem flatDistribution_geometricBinderCumulant {L : ℝ} (hL : 0 < L) :
    geometricBinderCumulant L
      (discreteCharFun (flatDistributionDensity L) L 1)
      (discreteCharFun (flatDistributionDensity L) L 2) = 1 / 2 := by
  rw [flatDistribution_discreteCharFun hL 1, flatDistribution_discreteCharFun hL 2]
  simp only [one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  exact geometricBinderCumulant_nondegenerate hL.ne'

/-- Raised cosine probability density
$P_{\mathrm{RCD}}(x) = \frac{1}{L}\bigl(1 + \cos(2\pi x / L)\bigr) \mathbf{1}_{[-L/2, L/2]}(x)$
describing the polarization distribution of a two-fold degenerate extended ground state
(Fig. 1 and Section V, line 280 of `arXiv:2408.16876v1`). -/
noncomputable def raisedCosineDensity (L x : ℝ) : ℝ :=
  if x ∈ Icc (-L / 2) (L / 2) then (1 + Real.cos (2 * Real.pi * x / L)) / L else 0

lemma raisedCosineDensity_def (L x : ℝ) :
    raisedCosineDensity L x =
      if x ∈ Icc (-L / 2) (L / 2) then (1 + Real.cos (2 * Real.pi * x / L)) / L else 0 := by
  unfold raisedCosineDensity; rfl

/-- Nonnegativity of `raisedCosineDensity L` for $L > 0$. -/
theorem raisedCosineDensity_nonneg {L : ℝ} (hL : 0 < L) (x : ℝ) :
    0 ≤ raisedCosineDensity L x := by
  rw [raisedCosineDensity_def]
  split_ifs
  · have hcos : -1 ≤ Real.cos (2 * Real.pi * x / L) := Real.neg_one_le_cos _
    exact div_nonneg (by linarith) hL.le
  · exact le_rfl

/-- Normalization $\int_{-\infty}^{\infty} P_{\mathrm{RCD}}(x)\,dx = 1$ for $L > 0$. -/
theorem raisedCosineDensity_integral {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, raisedCosineDensity L x = 1 := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have heq : (fun x ↦ raisedCosineDensity L x) =
      fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then
        (1 + Real.cos (2 * Real.pi * x / L)) / L else 0 := by
    ext x; exact raisedCosineDensity_def L x
  rw [heq, integral_Icc_eq_intervalIntegral hab]
  let F : ℝ → ℝ := fun x ↦ (x + L / (2 * Real.pi) * Real.sin (2 * Real.pi * x / L)) / L
  have hderiv : ∀ x ∈ uIcc (-L / 2) (L / 2),
      HasDerivAt F ((1 + Real.cos (2 * Real.pi * x / L)) / L) x := by
    intro x _
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s / L) (2 * Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s / L))
        (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L)) x :=
      (Real.hasDerivAt_sin _).comp x harg
    have hnum : HasDerivAt (fun s : ℝ ↦ s + L / (2 * Real.pi) * Real.sin (2 * Real.pi * s / L))
        (1 + L / (2 * Real.pi) * (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L))) x :=
      (hasDerivAt_id x).add (hsin.const_mul (L / (2 * Real.pi)))
    convert hnum.div_const L using 1
    field_simp [hL.ne', Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp only [F]
  have hb : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [hL.ne']
  have ha : 2 * Real.pi * (-L / 2) / L = -Real.pi := by field_simp [hL.ne']
  rw [hb, ha, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp [hL.ne']
  ring

/-- Raw moments $M_1 = 0$, $M_2 = \frac{L^2(\pi^2 - 6)}{12\pi^2}$, and
$M_4 = \frac{L^4(\pi^4 - 20\pi^2 + 120)}{80\pi^4}$ of the raised cosine distribution
on $[-L/2, L/2]$ ($L > 0$). -/
theorem raisedCosineDensity_moments {L : ℝ} (hL : 0 < L) :
    (∫ x : ℝ, x ^ 1 * raisedCosineDensity L x) = 0 ∧
      (∫ x : ℝ, x ^ 2 * raisedCosineDensity L x) =
        L ^ 2 * (Real.pi ^ 2 - 6) / (12 * Real.pi ^ 2) ∧
      (∫ x : ℝ, x ^ 4 * raisedCosineDensity L x) =
        L ^ 4 * (Real.pi ^ 4 - 20 * Real.pi ^ 2 + 120) / (80 * Real.pi ^ 4) := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [hL.ne']
  have ha : 2 * Real.pi * (-L / 2) / L = -Real.pi := by field_simp [hL.ne']
  refine ⟨?_, ?_, ?_⟩
  · have heq1 : (fun x ↦ x ^ 1 * raisedCosineDensity L x) =
        fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then
          x * (1 + Real.cos (2 * Real.pi * x / L)) / L else 0 := by
      ext x; rw [raisedCosineDensity_def]; split_ifs <;> ring
    rw [heq1, integral_Icc_eq_intervalIntegral hab]
    let F₁ : ℝ → ℝ := fun x ↦
      (x ^ 2 / 2 + L / (2 * Real.pi) * x * Real.sin (2 * Real.pi * x / L) +
        (L / (2 * Real.pi)) ^ 2 * Real.cos (2 * Real.pi * x / L)) / L
    have hd₁ : ∀ x ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt F₁ (x * (1 + Real.cos (2 * Real.pi * x / L)) / L) x := by
      intro x _
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s / L) (2 * Real.pi / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s / L))
          (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L)) x :=
        (Real.hasDerivAt_sin _).comp x harg
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s / L))
          (-Real.sin (2 * Real.pi * x / L) * (2 * Real.pi / L)) x :=
        (Real.hasDerivAt_cos _).comp x harg
      have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
        convert ((hasDerivAt_id x).fun_pow 2).div_const 2 using 1
        · ext s; simp
        · norm_num
      have hm := ((hasDerivAt_id x).const_mul (L / (2 * Real.pi))).mul hsin
      have hc := hcos.const_mul ((L / (2 * Real.pi)) ^ 2)
      have hnum : HasDerivAt (fun s : ℝ ↦
          s ^ 2 / 2 + L / (2 * Real.pi) * s * Real.sin (2 * Real.pi * s / L) +
            (L / (2 * Real.pi)) ^ 2 * Real.cos (2 * Real.pi * s / L))
          (x + (L / (2 * Real.pi) * 1 * Real.sin (2 * Real.pi * x / L) +
            L / (2 * Real.pi) * x * (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L))) +
            (L / (2 * Real.pi)) ^ 2 * (-Real.sin (2 * Real.pi * x / L) * (2 * Real.pi / L))) x :=
        (hp2.add hm).add hc
      convert hnum.div_const L using 1
      field_simp [hL.ne', hpi]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F₁]
    rw [hb, ha, Real.sin_pi, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
    ring
  · have heq2 : (fun x ↦ x ^ 2 * raisedCosineDensity L x) =
        fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then
          x ^ 2 * (1 + Real.cos (2 * Real.pi * x / L)) / L else 0 := by
      ext x; rw [raisedCosineDensity_def]; split_ifs <;> ring
    rw [heq2, integral_Icc_eq_intervalIntegral hab]
    let u : ℝ := 2 * Real.pi / L
    have hu : u ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hpi) hL.ne'
    let F₂ : ℝ → ℝ := fun x ↦
      (x ^ 3 / 3 + x ^ 2 / u * Real.sin (u * x) +
        2 * x / u ^ 2 * Real.cos (u * x) - 2 / u ^ 3 * Real.sin (u * x)) / L
    have hd₂ : ∀ x ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt F₂ (x ^ 2 * (1 + Real.cos (2 * Real.pi * x / L)) / L) x := by
      intro x _
      have harg : HasDerivAt (fun s : ℝ ↦ u * s) u x := by
        simpa using (hasDerivAt_id x).const_mul u
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (u * s)) (Real.cos (u * x) * u) x :=
        (Real.hasDerivAt_sin _).comp x harg
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (u * s)) (-Real.sin (u * x) * u) x :=
        (Real.hasDerivAt_cos _).comp x harg
      have ht1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := by
        convert ((hasDerivAt_id x).fun_pow 3).div_const 3 using 1
        · ext s; simp
        · norm_num
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / u) (2 * x / u) x := by
        convert ((hasDerivAt_id x).fun_pow 2).div_const u using 1
        · ext s; simp
        · norm_num
      have ht3 : HasDerivAt (fun s : ℝ ↦ 2 * s / u ^ 2) (2 / u ^ 2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).div_const (u ^ 2)
      have hnum : HasDerivAt (fun s : ℝ ↦
          s ^ 3 / 3 + s ^ 2 / u * Real.sin (u * s) +
            2 * s / u ^ 2 * Real.cos (u * s) - 2 / u ^ 3 * Real.sin (u * s))
          (x ^ 2 + (2 * x / u * Real.sin (u * x) + x ^ 2 / u * (Real.cos (u * x) * u)) +
            (2 / u ^ 2 * Real.cos (u * x) + 2 * x / u ^ 2 * (-Real.sin (u * x) * u)) -
            2 / u ^ 3 * (Real.cos (u * x) * u)) x :=
        ((ht1.add (ht2.mul hsin)).add (ht3.mul hcos)).sub (hsin.const_mul (2 / u ^ 3))
      convert hnum.div_const L using 1
      have hux : u * x = 2 * Real.pi * x / L := by dsimp only [u]; ring
      rw [hux]
      field_simp [hL.ne', hu]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F₂]
    have hub : u * (L / 2) = Real.pi := by dsimp only [u]; field_simp [hL.ne']
    have hua : u * (-L / 2) = -Real.pi := by dsimp only [u]; field_simp [hL.ne']
    rw [hub, hua, Real.sin_pi, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
    dsimp only [u]
    field_simp [hL.ne', hpi]
    ring
  · have heq4 : (fun x ↦ x ^ 4 * raisedCosineDensity L x) =
        fun x ↦ if x ∈ Icc (-L / 2) (L / 2) then
          x ^ 4 * (1 + Real.cos (2 * Real.pi * x / L)) / L else 0 := by
      ext x; rw [raisedCosineDensity_def]; split_ifs <;> ring
    rw [heq4, integral_Icc_eq_intervalIntegral hab]
    let u : ℝ := 2 * Real.pi / L
    have hu : u ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hpi) hL.ne'
    let F₄ : ℝ → ℝ := fun x ↦
      (x ^ 5 / 5 + x ^ 4 / u * Real.sin (u * x) + 4 * x ^ 3 / u ^ 2 * Real.cos (u * x) -
        12 * x ^ 2 / u ^ 3 * Real.sin (u * x) - 24 * x / u ^ 4 * Real.cos (u * x) +
        24 / u ^ 5 * Real.sin (u * x)) / L
    have hd₄ : ∀ x ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt F₄ (x ^ 4 * (1 + Real.cos (2 * Real.pi * x / L)) / L) x := by
      intro x _
      have harg : HasDerivAt (fun s : ℝ ↦ u * s) u x := by
        simpa using (hasDerivAt_id x).const_mul u
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (u * s)) (Real.cos (u * x) * u) x :=
        (Real.hasDerivAt_sin _).comp x harg
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (u * s)) (-Real.sin (u * x) * u) x :=
        (Real.hasDerivAt_cos _).comp x harg
      have ht1 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (x ^ 4) x := by
        convert ((hasDerivAt_id x).fun_pow 5).div_const 5 using 1
        · ext s; simp
        · norm_num
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / u) (4 * x ^ 3 / u) x := by
        convert ((hasDerivAt_id x).fun_pow 4).div_const u using 1
        · ext s; simp
        · norm_num
      have ht3 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 / u ^ 2) (12 * x ^ 2 / u ^ 2) x := by
        convert (((hasDerivAt_id x).fun_pow 3).const_mul 4).div_const (u ^ 2) using 1
        · ext s; simp
        · norm_num; ring
      have ht4 : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2 / u ^ 3) (24 * x / u ^ 3) x := by
        convert (((hasDerivAt_id x).fun_pow 2).const_mul 12).div_const (u ^ 3) using 1
        · ext s; simp
        · norm_num; ring
      have ht5 : HasDerivAt (fun s : ℝ ↦ 24 * s / u ^ 4) (24 / u ^ 4) x := by
        simpa using ((hasDerivAt_id x).const_mul 24).div_const (u ^ 4)
      have hnum : HasDerivAt (fun s : ℝ ↦
          s ^ 5 / 5 + s ^ 4 / u * Real.sin (u * s) + 4 * s ^ 3 / u ^ 2 * Real.cos (u * s) -
            12 * s ^ 2 / u ^ 3 * Real.sin (u * s) - 24 * s / u ^ 4 * Real.cos (u * s) +
            24 / u ^ 5 * Real.sin (u * s))
          (x ^ 4 + (4 * x ^ 3 / u * Real.sin (u * x) + x ^ 4 / u * (Real.cos (u * x) * u)) +
            (12 * x ^ 2 / u ^ 2 * Real.cos (u * x) + 4 * x ^ 3 / u ^ 2 * (-Real.sin (u * x) * u)) -
            (24 * x / u ^ 3 * Real.sin (u * x) + 12 * x ^ 2 / u ^ 3 * (Real.cos (u * x) * u)) -
            (24 / u ^ 4 * Real.cos (u * x) + 24 * x / u ^ 4 * (-Real.sin (u * x) * u)) +
            24 / u ^ 5 * (Real.cos (u * x) * u)) x :=
        ((((ht1.add (ht2.mul hsin)).add (ht3.mul hcos)).sub (ht4.mul hsin)).sub
          (ht5.mul hcos)).add (hsin.const_mul (24 / u ^ 5))
      convert hnum.div_const L using 1
      have hux : u * x = 2 * Real.pi * x / L := by dsimp only [u]; ring
      rw [hux]
      field_simp [hL.ne', hu]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₄
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F₄]
    have hub : u * (L / 2) = Real.pi := by dsimp only [u]; field_simp [hL.ne']
    have hua : u * (-L / 2) = -Real.pi := by dsimp only [u]; field_simp [hL.ne']
    rw [hub, hua, Real.sin_pi, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
    dsimp only [u]
    field_simp [hL.ne', hpi]
    ring

/-- Exact excess kurtosis $K_E = \frac{6(90 - \pi^4)}{5(\pi^2 - 6)^2}$ and Binder cumulant
$U_4 = \frac{2(\pi^4 - 90)}{5(\pi^2 - 6)^2}$ of the raised cosine distribution
(Fig. 1 caption line 57 and Section V line 280 of `arXiv:2408.16876v1`). -/
theorem raisedCosine_excessKurtosis_and_binderCumulant {L : ℝ} (hL : 0 < L) :
    excessKurtosis (cumulantTwo 0 (L ^ 2 * (Real.pi ^ 2 - 6) / (12 * Real.pi ^ 2)))
        (cumulantFour 0 (L ^ 2 * (Real.pi ^ 2 - 6) / (12 * Real.pi ^ 2)) 0
          (L ^ 4 * (Real.pi ^ 4 - 20 * Real.pi ^ 2 + 120) / (80 * Real.pi ^ 4))) =
      6 * (90 - Real.pi ^ 4) / (5 * (Real.pi ^ 2 - 6) ^ 2) ∧
    binderCumulant (L ^ 2 * (Real.pi ^ 2 - 6) / (12 * Real.pi ^ 2))
        (L ^ 4 * (Real.pi ^ 4 - 20 * Real.pi ^ 2 + 120) / (80 * Real.pi ^ 4)) =
      2 * (Real.pi ^ 4 - 90) / (5 * (Real.pi ^ 2 - 6) ^ 2) := by
  have hpi2 : Real.pi ^ 2 - 6 ≠ 0 := by nlinarith [Real.pi_gt_three]
  simp only [excessKurtosis_def, binderCumulant_def, cumulantTwo_def, cumulantFour_def]
  refine ⟨?_, ?_⟩
  · field_simp [hL.ne', Real.pi_ne_zero, hpi2]; ring
  · field_simp [hL.ne', Real.pi_ne_zero, hpi2]; ring

/-- Numerical enclosure $0.1979 < U_4^{\mathrm{RCD}} < 0.1980$ confirming the limiting value
$0.19792\ldots$ quoted in Fig. 1 caption (line 57) and Section V (line 280) of
`arXiv:2408.16876v1`. -/
theorem raisedCosine_binderCumulant_bounds :
    (0.1979 : ℝ) < 2 * (Real.pi ^ 4 - 90) / (5 * (Real.pi ^ 2 - 6) ^ 2) ∧
      2 * (Real.pi ^ 4 - 90) / (5 * (Real.pi ^ 2 - 6) ^ 2) < 0.1980 := by
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hhi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi2_lo : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.86961 : ℝ) := by nlinarith
  have hpi4_lo : (97.409 : ℝ) < Real.pi ^ 4 := by
    have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  have hpi4_hi : Real.pi ^ 4 < (97.4093 : ℝ) := by
    have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  have hden_lo : (74.869 : ℝ) < 5 * (Real.pi ^ 2 - 6) ^ 2 := by nlinarith
  have hden_hi : 5 * (Real.pi ^ 2 - 6) ^ 2 < (74.87 : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < 5 * (Real.pi ^ 2 - 6) ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Discrete characteristic function of `raisedCosineDensity L`: $Z_0 = 1$, $Z_{\pm 1} = 1/2$,
and $Z_q = 0$ for $|q| \ge 2$ (Section V, lines 264 and 276–278 of `arXiv:2408.16876v1`). -/
theorem raisedCosine_discreteCharFun {L : ℝ} (hL : 0 < L) (q : ℤ) :
    discreteCharFun (raisedCosineDensity L) L q =
      if q = 0 then 1 else if q = 1 ∨ q = -1 then 1 / 2 else 0 := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have heq : (fun x : ℝ ↦
      Complex.exp (Complex.I * ((discreteWavevector L q : ℝ) : ℂ) * (x : ℂ)) *
        (raisedCosineDensity L x : ℂ)) =
      indicator (Icc (-L / 2) (L / 2)) (fun x : ℝ ↦
        (Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) +
          1 / 2 * Complex.exp
            (Complex.I * ((2 * Real.pi / L * ((q + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ)) +
          1 / 2 * Complex.exp
            (Complex.I * ((2 * Real.pi / L * ((q - 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ))) *
          ((1 / L : ℝ) : ℂ)) := by
    ext x
    rw [raisedCosineDensity_def, discreteWavevector_def]
    by_cases hx : x ∈ Icc (-L / 2) (L / 2)
    · simp only [hx, ↓reduceIte, indicator_of_mem]
      set θ : ℝ := 2 * Real.pi * x / L
      have hcos : ((Real.cos θ : ℝ) : ℂ) =
          (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
        have hp' := Complex.exp_ofReal_mul_I θ
        have hm' := Complex.exp_ofReal_mul_I (-θ)
        have hneg : ((-θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by push_cast; ring
        rw [hneg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hm'
        linear_combination -(1 / 2 : ℂ) * hp' - (1 / 2 : ℂ) * hm'
      have hp : (θ : ℂ) * Complex.I =
          Complex.I * ((2 * Real.pi / L * ((q + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ) -
          Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ) := by
        dsimp only [θ]; push_cast; ring
      have hm : -((θ : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi / L * ((q - 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ) -
          Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ) := by
        dsimp only [θ]; push_cast; ring
      have hcast : (((1 + Real.cos θ) / L : ℝ) : ℂ) =
          (1 + ((Real.cos θ : ℝ) : ℂ)) / (L : ℂ) := by push_cast; ring
      rw [hcast, hcos, hm, hp, Complex.exp_sub, Complex.exp_sub]
      have hexp0 : Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      push_cast
      field_simp [hexp0, hL0]
      ring
    · simp [hx]
  rw [discreteCharFun_def, charFunOfDensity_def, heq,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const]
  have hint :
      (∫ x in (-L / 2)..(L / 2),
        (Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) +
          1 / 2 * Complex.exp
            (Complex.I * ((2 * Real.pi / L * ((q + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ)) +
          1 / 2 * Complex.exp
            (Complex.I * ((2 * Real.pi / L * ((q - 1 : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ)))) =
      (if q = 0 then (L : ℂ) else 0) +
        1 / 2 * (if q + 1 = 0 then (L : ℂ) else 0) +
        1 / 2 * (if q - 1 = 0 then (L : ℂ) else 0) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_wavevector_interval hL q,
      integral_exp_wavevector_interval hL (q + 1),
      integral_exp_wavevector_interval hL (q - 1)]
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [hint]
  by_cases hq0 : q = 0
  · subst hq0; simp [hL0]
  · simp only [hq0, ↓reduceIte]
    by_cases hq1 : q = 1
    · subst hq1; simp [hL0]
    · by_cases hqm1 : q = -1
      · subst hqm1; simp [hL0]
      · have hqp : q + 1 ≠ 0 := by omega
        have hqm : q - 1 ≠ 0 := by omega
        simp [hq1, hqm1, hqp, hqm]

/-- Geometric Binder cumulant $U_4^{\mathrm{GBC}} = 2/3$ for the raised cosine distribution
($L > 0$). -/
theorem raisedCosine_geometricBinderCumulant {L : ℝ} (hL : 0 < L) :
    geometricBinderCumulant L
      (discreteCharFun (raisedCosineDensity L) L 1)
      (discreteCharFun (raisedCosineDensity L) L 2) = 2 / 3 := by
  rw [raisedCosine_discreteCharFun hL 1, raisedCosine_discreteCharFun hL 2]
  simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero]
  norm_num [geometricBinderCumulant_def, gbcFourthCumulant_def, gbcSecondCumulant_def]
  field_simp [hL.ne', Real.pi_ne_zero]
  ring

end Papers.arxiv_2408_16876
