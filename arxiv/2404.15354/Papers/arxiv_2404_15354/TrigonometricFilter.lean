module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v2), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15354.Defs
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Parameter-Efficient Trigonometric Graph Filters

This module formalizes the trigonometric polynomial graph filter, its Fourier coefficient
representation on `[0, 2π / ω]`, the windowed Fourier transform reduction, the angular-frequency
Riemann-Lebesgue theorem on `ℝ^d`, and the parameter-efficiency decay theorem from Section 4.1
and Appendix C of Li, Yang, Liang, and Luo (`arXiv:2404.15354v2`), proved entirely under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.15354».trigoFilter` and `Papers.«arxiv-2404.15354».trigoSpectralConv`:
  truncated trigonometric polynomial filter `f_Trigo` and its matrix-valued spectral convolution.
* `Papers.«arxiv-2404.15354».trigoAlpha` and `Papers.«arxiv-2404.15354».trigoBeta`:
  sine and cosine Fourier coefficients on `[0, 2π / ω]`, together with exact coefficient recovery
  and high-frequency vanishing on `trigoFilter`.
* `Papers.«arxiv-2404.15354».windowedFilter`, `Papers.«arxiv-2404.15354».angularFourierTransform`,
  and `Papers.«arxiv-2404.15354».angularFourierTransformEuclidean`: indicator extension to `ℝ`,
  one-dimensional angular Fourier transform, and `d`-dimensional Euclidean angular Fourier
  transform.
* `Papers.«arxiv-2404.15354».riemann_lebesgue_angular`: decay at infinity of the `d`-dimensional
  angular Fourier transform.
* `Papers.«arxiv-2404.15354».tendsto_trigoAlpha_trigoBeta_atTop_zero`: high-frequency decay
  `lim_{k → ∞} α_k = 0` and `lim_{k → ∞} β_k = 0` for any integrable filter on `[0, 2π / ω]`,
  instantiated on the Gaussian benchmark filter `targetFilterF1`.

## Source correspondence

* Section 4.1 (`TFGNN.tex:576-596`, `eq:trigonometric-filter`, `theorem:finiteterms`,
  `eq:finiteterms`): `trigoFilter`, `trigoSpectralConv`, `two_lt_two_pi_div_of_mem_Ioo`,
  `Icc_zero_two_subset_period`, `tendsto_trigoAlpha_trigoBeta_atTop_zero`.
* Appendix C (`appendix.tex:119-174`, `comp-walpha-wbeta-1`, `tilde-f`, `FT-tilde-f-1`,
  `riem-lebes`, `eq-riem-lebes`, `FT-tilde-f-2`, `FT-tilde-f-3`, `FT-tilde-f-4`,
  `comp-walpha-wbeta-2`): `trigoAlpha`, `trigoBeta`, `trigoAlpha_trigoFilter_of_mem`,
  `trigoBeta_trigoFilter_of_mem`, `windowedFilter`, `angularFourierTransform`,
  `angularFourierTransform_eq_euler`, `riemann_lebesgue_angular`,
  `tendsto_angularFourierTransform_atTop_zero`, `tendsto_angularFourierTransform_atTop_zero_iff`,
  `tendsto_setIntegral_cos_sin_period_atTop_zero`.
* Appendix E.1 (`appendix.tex:261`, Table 3): `targetFilterF1`,
  `tendsto_trigoAlpha_trigoBeta_targetFilterF1`.
-/

public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Filter Topology Matrix

/-! ### Section 4.1: Trigonometric Graph Filter and Period Coverage -/

/-- Truncated trigonometric polynomial filter
`f_Trigo(x) = ∑_{k=0}^K (α_k sin(k ω x) + β_k cos(k ω x))` (`eq:trigonometric-filter`). -/
noncomputable def trigoFilter (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (α k * Real.sin ((k : ℝ) * ω * x) + β k * Real.cos ((k : ℝ) * ω * x))

theorem trigoFilter_def (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) :
    trigoFilter K ω α β = fun x ↦
      ∑ k ∈ Finset.range (K + 1),
        (α k * Real.sin ((k : ℝ) * ω * x) + β k * Real.cos ((k : ℝ) * ω * x)) := by rfl

@[simp] theorem trigoFilter_apply (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (x : ℝ) :
    trigoFilter K ω α β x =
      ∑ k ∈ Finset.range (K + 1),
        (α k * Real.sin ((k : ℝ) * ω * x) + β k * Real.cos ((k : ℝ) * ω * x)) := by rfl

/-- Continuity of the truncated trigonometric polynomial filter `trigoFilter K ω α β`. -/
theorem continuous_trigoFilter (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) :
    Continuous (trigoFilter K ω α β) := by
  rw [trigoFilter_def]
  fun_prop

/-- Integrability of `trigoFilter K ω α β` on any compact interval `[a, b]`. -/
theorem integrableOn_trigoFilter (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (trigoFilter K ω α β) (Set.Icc a b) volume :=
  (continuous_trigoFilter K ω α β).continuousOn.integrableOn_Icc

/-- Matrix-valued trigonometric spectral graph convolution
`U diag(f_Trigo(λ)) Uᵀ X` (`eq:trigonometric-filter`). -/
noncomputable def trigoSpectralConv {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  spectralFilterMat U lam (trigoFilter K ω α β) X

theorem trigoSpectralConv_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    trigoSpectralConv U lam K ω α β X = spectralFilterMat U lam (trigoFilter K ω α β) X := by rfl

@[simp] theorem trigoSpectralConv_eq_mul {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    trigoSpectralConv U lam K ω α β X =
      U * Matrix.diagonal (trigoFilter K ω α β ∘ lam) * Uᵀ * X := by
  rw [trigoSpectralConv_def, spectralFilterMat_def]

/-- When the base frequency satisfies `ω ∈ (0, π)`, the fundamental period `2π / ω` strictly
exceeds `2`. -/
theorem two_lt_two_pi_div_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi) :
    2 < 2 * Real.pi / ω := by
  rw [lt_div_iff₀ hω.1]
  linarith [hω.2]

/-- When `ω ∈ (0, π)`, the normalized Laplacian spectral interval `[0, 2]` is contained in the
fundamental period interval `[0, 2π / ω]`. -/
theorem Icc_zero_two_subset_period {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi) :
    Set.Icc (0 : ℝ) 2 ⊆ Set.Icc 0 (2 * Real.pi / ω) :=
  Set.Icc_subset_Icc_right (two_lt_two_pi_div_of_mem_Ioo hω).le

/-- Every ascending normalized Laplacian eigenvalue of a finite simple graph lies inside the
fundamental period interval `[0, 2π / ω]` whenever `ω ∈ (0, π)`. -/
theorem normLapEigenvaluesAsc_mem_period {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi) (i : Fin n) :
    normLapEigenvaluesAsc G i ∈ Set.Icc 0 (2 * Real.pi / ω) :=
  Icc_zero_two_subset_period hω
    ⟨normLapEigenvaluesAsc_nonneg G i, normLapEigenvaluesAsc_le_two G i⟩

/-! ### Fourier Coefficients and Exact Trigonometric Orthogonality on `[0, 2π / ω]` -/

/-- Sine Fourier coefficient `(ω / π) ∫_{0}^{2π / ω} f(x) sin(k ω x) dx`
(`comp-walpha-wbeta-1`). -/
noncomputable def trigoAlpha (ω : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.sin ((k : ℝ) * ω * x)

theorem trigoAlpha_def (ω : ℝ) (f : ℝ → ℝ) :
    trigoAlpha ω f = fun k : ℕ ↦
      (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.sin ((k : ℝ) * ω * x) := by
  rfl

theorem trigoAlpha_apply (ω : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    trigoAlpha ω f k =
      (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.sin ((k : ℝ) * ω * x) := by
  rfl

/-- Cosine Fourier coefficient `(ω / π) ∫_{0}^{2π / ω} f(x) cos(k ω x) dx`
(`comp-walpha-wbeta-1`). -/
noncomputable def trigoBeta (ω : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.cos ((k : ℝ) * ω * x)

theorem trigoBeta_def (ω : ℝ) (f : ℝ → ℝ) :
    trigoBeta ω f = fun k : ℕ ↦
      (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.cos ((k : ℝ) * ω * x) := by
  rfl

theorem trigoBeta_apply (ω : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    trigoBeta ω f k =
      (ω / Real.pi) * ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.cos ((k : ℝ) * ω * x) := by
  rfl

/-- At index `k = 0`, the sine Fourier coefficient `trigoAlpha ω f 0` vanishes identically. -/
@[simp] theorem trigoAlpha_zero (ω : ℝ) (f : ℝ → ℝ) : trigoAlpha ω f 0 = 0 := by
  simp [trigoAlpha_apply]

private lemma sin_int_mul_two_pi (m : ℤ) : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
  have h := Real.sin_periodic.int_mul m 0
  rwa [zero_add, Real.sin_zero] at h

private lemma cos_int_mul_two_pi (m : ℤ) : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
  have h := Real.cos_periodic.int_mul m 0
  rwa [zero_add, Real.cos_zero] at h

private lemma intervalIntegral_sin_int_mul_two_pi (m : ℤ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * u)) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hmR, mul_zero, integral_sin,
      Real.cos_zero, cos_int_mul_two_pi, sub_self, smul_zero]

private lemma intervalIntegral_cos_int_mul_two_pi {m : ℤ} (hm : m ≠ 0) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * u)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hmR, mul_zero, integral_cos,
    sin_int_mul_two_pi, Real.sin_zero, sub_self, smul_zero]

private lemma sub_mul_eq_intCast (j k : ℕ) (u : ℝ) :
    (j : ℝ) * u - (k : ℝ) * u = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * u := by
  push_cast; ring

private lemma add_mul_eq_intCast (j k : ℕ) (u : ℝ) :
    (j : ℝ) * u + (k : ℝ) * u = (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * u := by
  push_cast; ring

private lemma intervalIntegral_sin_mul_cos_two_pi (j k : ℕ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) = 0 := by
  have hfun : (fun u : ℝ ↦ Real.sin ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) =
      fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sin ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * u) +
        Real.sin ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * u)) := by
    ext u
    have h := Real.two_mul_sin_mul_cos ((j : ℝ) * u) ((k : ℝ) * u)
    rw [sub_mul_eq_intCast, add_mul_eq_intCast] at h; linarith
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral_sin_int_mul_two_pi, intervalIntegral_sin_int_mul_two_pi]
  ring

private lemma intervalIntegral_sin_mul_sin_two_pi (j k : ℕ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((j : ℝ) * u) * Real.sin ((k : ℝ) * u)) =
      if j = k ∧ 1 ≤ k then Real.pi else 0 := by
  have hfun : (fun u : ℝ ↦ Real.sin ((j : ℝ) * u) * Real.sin ((k : ℝ) * u)) =
      fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * u) -
        Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * u)) := by
    ext u
    have h := Real.two_mul_sin_mul_sin ((j : ℝ) * u) ((k : ℝ) * u)
    rw [sub_mul_eq_intCast, add_mul_eq_intCast] at h; linarith
  by_cases hjk : j = k
  · subst hjk
    by_cases hk1 : 1 ≤ j
    · simp only [true_and, hk1, ↓reduceIte]
      have hsum_ne : ((j : ℤ) + (j : ℤ)) ≠ 0 := by omega
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral_cos_int_mul_two_pi hsum_ne]
      simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
    · have hj0 : j = 0 := by omega
      subst hj0; simp
  · simp only [hjk, false_and, ↓reduceIte]
    have hsub_ne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have hadd_ne : ((j : ℤ) + (k : ℤ)) ≠ 0 := by omega
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral_cos_int_mul_two_pi hsub_ne,
      intervalIntegral_cos_int_mul_two_pi hadd_ne]; ring

private lemma intervalIntegral_cos_mul_cos_two_pi (j k : ℕ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) =
      if j = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hfun : (fun u : ℝ ↦ Real.cos ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) =
      fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * u) +
        Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * u)) := by
    ext u
    have h := Real.two_mul_cos_mul_cos ((j : ℝ) * u) ((k : ℝ) * u)
    rw [sub_mul_eq_intCast, add_mul_eq_intCast] at h; linarith
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte]
      have hsum_ne : ((j : ℤ) + (j : ℤ)) ≠ 0 := by omega
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral_cos_int_mul_two_pi hsum_ne]
      simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, add_zero]; ring
  · simp only [hjk, ↓reduceIte]
    have hsub_ne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have hadd_ne : ((j : ℤ) + (k : ℤ)) ≠ 0 := by omega
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral_cos_int_mul_two_pi hsub_ne,
      intervalIntegral_cos_int_mul_two_pi hadd_ne]; ring

private lemma setIntegral_period_comp_omega {ω : ℝ} (hω : 0 < ω) (h : ℝ → ℝ) :
    (∫ x in Set.Icc 0 (2 * Real.pi / ω), h (ω * x)) =
      ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
  have hT : 0 ≤ 2 * Real.pi / ω := div_nonneg Real.two_pi_pos.le hω.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_mul_left (f := h) hω.ne', mul_zero,
    mul_div_cancel₀ _ hω.ne', smul_eq_mul]

private lemma setIntegral_trigoTerm_mul_sin {ω : ℝ} (hω : 0 < ω) (a b : ℝ) (j k : ℕ) :
    (∫ x in Set.Icc 0 (2 * Real.pi / ω),
        (a * Real.sin ((j : ℝ) * ω * x) + b * Real.cos ((j : ℝ) * ω * x)) *
          Real.sin ((k : ℝ) * ω * x)) =
      if j = k ∧ 1 ≤ k then a * (Real.pi / ω) else 0 := by
  let g : ℝ → ℝ := fun u ↦
    (a * Real.sin ((j : ℝ) * u) + b * Real.cos ((j : ℝ) * u)) * Real.sin ((k : ℝ) * u)
  have hchg : (fun x : ℝ ↦
      (a * Real.sin ((j : ℝ) * ω * x) + b * Real.cos ((j : ℝ) * ω * x)) *
        Real.sin ((k : ℝ) * ω * x)) = fun x : ℝ ↦ g (ω * x) := by ext x; simp only [g, mul_assoc]
  have hexp : g = fun u : ℝ ↦ a * (Real.sin ((j : ℝ) * u) * Real.sin ((k : ℝ) * u)) +
      b * (Real.sin ((k : ℝ) * u) * Real.cos ((j : ℝ) * u)) := by ext u; dsimp only [g]; ring
  rw [hchg, setIntegral_period_comp_omega hω g, hexp,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sin_mul_sin_two_pi, intervalIntegral_sin_mul_cos_two_pi, mul_zero, add_zero]
  split_ifs <;> ring

private lemma setIntegral_trigoTerm_mul_cos {ω : ℝ} (hω : 0 < ω) (a b : ℝ) (j k : ℕ) :
    (∫ x in Set.Icc 0 (2 * Real.pi / ω),
        (a * Real.sin ((j : ℝ) * ω * x) + b * Real.cos ((j : ℝ) * ω * x)) *
          Real.cos ((k : ℝ) * ω * x)) =
      if j = k then (if k = 0 then b * (2 * Real.pi / ω) else b * (Real.pi / ω)) else 0 := by
  let g : ℝ → ℝ := fun u ↦
    (a * Real.sin ((j : ℝ) * u) + b * Real.cos ((j : ℝ) * u)) * Real.cos ((k : ℝ) * u)
  have hchg : (fun x : ℝ ↦
      (a * Real.sin ((j : ℝ) * ω * x) + b * Real.cos ((j : ℝ) * ω * x)) *
        Real.cos ((k : ℝ) * ω * x)) = fun x : ℝ ↦ g (ω * x) := by ext x; simp only [g, mul_assoc]
  have hexp : g = fun u : ℝ ↦ a * (Real.sin ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) +
      b * (Real.cos ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) := by ext u; dsimp only [g]; ring
  rw [hchg, setIntegral_period_comp_omega hω g, hexp,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sin_mul_cos_two_pi, intervalIntegral_cos_mul_cos_two_pi, mul_zero, zero_add]
  split_ifs <;> ring

private lemma trigoAlpha_trigoFilter_eq {K : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ) (k : ℕ) :
    trigoAlpha ω (trigoFilter K ω α β) k = if 1 ≤ k ∧ k ≤ K then α k else 0 := by
  rw [trigoAlpha_apply]
  have hsum : (fun x : ℝ ↦ trigoFilter K ω α β x * Real.sin ((k : ℝ) * ω * x)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
        (α j * Real.sin ((j : ℝ) * ω * x) + β j * Real.cos ((j : ℝ) * ω * x)) *
          Real.sin ((k : ℝ) * ω * x) := by ext x; simp [trigoFilter_apply, Finset.sum_mul]
  rw [hsum, MeasureTheory.integral_finsetSum _
    (fun j _ ↦ (Continuous.continuousOn (by fun_prop)).integrableOn_Icc)]
  by_cases hk : 1 ≤ k ∧ k ≤ K
  · simp only [hk]
    rw [Finset.sum_eq_single k]
    · rw [setIntegral_trigoTerm_mul_sin hω]
      simp only [true_and, hk.1, ↓reduceIte]
      field_simp [hω.ne', Real.pi_pos.ne']
    · intro j _ hjk; rw [setIntegral_trigoTerm_mul_sin hω]; simp [hjk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2))).elim
  · simp only [hk, ↓reduceIte]
    suffices hzero : (∑ j ∈ Finset.range (K + 1),
        ∫ x in Set.Icc 0 (2 * Real.pi / ω),
          (α j * Real.sin ((j : ℝ) * ω * x) + β j * Real.cos ((j : ℝ) * ω * x)) *
            Real.sin ((k : ℝ) * ω * x)) = 0 by rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [setIntegral_trigoTerm_mul_sin hω]
    have hcond : ¬ (j = k ∧ 1 ≤ k) := by
      have hjlt : j < K + 1 := Finset.mem_range.mp hj
      omega
    simp [hcond]

private lemma trigoBeta_trigoFilter_eq {K : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ) (k : ℕ) :
    trigoBeta ω (trigoFilter K ω α β) k =
      if k ≤ K then (if k = 0 then 2 * β 0 else β k) else 0 := by
  rw [trigoBeta_apply]
  have hsum : (fun x : ℝ ↦ trigoFilter K ω α β x * Real.cos ((k : ℝ) * ω * x)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
        (α j * Real.sin ((j : ℝ) * ω * x) + β j * Real.cos ((j : ℝ) * ω * x)) *
          Real.cos ((k : ℝ) * ω * x) := by ext x; simp [trigoFilter_apply, Finset.sum_mul]
  rw [hsum, MeasureTheory.integral_finsetSum _
    (fun j _ ↦ (Continuous.continuousOn (by fun_prop)).integrableOn_Icc)]
  by_cases hk : k ≤ K
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [setIntegral_trigoTerm_mul_cos hω]; simp only [↓reduceIte]
      split_ifs with hk0
      · subst hk0; field_simp [hω.ne', Real.pi_pos.ne']
      · field_simp [hω.ne', Real.pi_pos.ne']
    · intro j _ hjk; rw [setIntegral_trigoTerm_mul_cos hω]; simp [hjk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · simp only [hk, ↓reduceIte]
    suffices hzero : (∑ j ∈ Finset.range (K + 1),
        ∫ x in Set.Icc 0 (2 * Real.pi / ω),
          (α j * Real.sin ((j : ℝ) * ω * x) + β j * Real.cos ((j : ℝ) * ω * x)) *
            Real.cos ((k : ℝ) * ω * x)) = 0 by rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    rw [setIntegral_trigoTerm_mul_cos hω]; simp [hjk]

/-- Exact sine Fourier coefficient recovery on `trigoFilter`: for `0 < ω` and `1 ≤ k ≤ K`,
`trigoAlpha ω (trigoFilter K ω α β) k = α k` (`comp-walpha-wbeta-1`). -/
theorem trigoAlpha_trigoFilter_of_mem {K k : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    trigoAlpha ω (trigoFilter K ω α β) k = α k := by
  rw [trigoAlpha_trigoFilter_eq hω]; simp [hk1, hkK]

/-- Exact cosine Fourier coefficient recovery on `trigoFilter`: for `0 < ω` and `1 ≤ k ≤ K`,
`trigoBeta ω (trigoFilter K ω α β) k = β k` (`comp-walpha-wbeta-1`). -/
theorem trigoBeta_trigoFilter_of_mem {K k : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    trigoBeta ω (trigoFilter K ω α β) k = β k := by
  have hk0 : k ≠ 0 := by omega
  rw [trigoBeta_trigoFilter_eq hω]; simp [hkK, hk0]

/-- High-frequency sine Fourier coefficients of `trigoFilter K ω α β` vanish identically for all
`k > K`. -/
theorem trigoAlpha_trigoFilter_of_gt {K k : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ)
    (hk : K < k) :
    trigoAlpha ω (trigoFilter K ω α β) k = 0 := by
  have hnot : ¬ k ≤ K := by omega
  rw [trigoAlpha_trigoFilter_eq hω]; simp [hnot]

/-- High-frequency cosine Fourier coefficients of `trigoFilter K ω α β` vanish identically for all
`k > K`. -/
theorem trigoBeta_trigoFilter_of_gt {K k : ℕ} {ω : ℝ} (hω : 0 < ω) (α β : ℕ → ℝ)
    (hk : K < k) :
    trigoBeta ω (trigoFilter K ω α β) k = 0 := by
  have hnot : ¬ k ≤ K := by omega
  rw [trigoBeta_trigoFilter_eq hω]; simp [hnot]

/-! ### Appendix C: Windowed Extension, Angular Fourier Transform & Riemann-Lebesgue -/

/-- Windowed extension `f'(x)` coinciding with `f(x)` on `[0, 2π / ω]` and `0` outside
(`tilde-f`). -/
noncomputable def windowedFilter (ω : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Set.Icc 0 (2 * Real.pi / ω)).indicator f

theorem windowedFilter_def (ω : ℝ) (f : ℝ → ℝ) :
    windowedFilter ω f = (Set.Icc 0 (2 * Real.pi / ω)).indicator f := by rfl

@[simp] theorem windowedFilter_of_mem {ω x : ℝ} (f : ℝ → ℝ)
    (hx : x ∈ Set.Icc 0 (2 * Real.pi / ω)) :
    windowedFilter ω f x = f x :=
  Set.indicator_of_mem hx f

@[simp] theorem windowedFilter_of_notMem {ω x : ℝ} (f : ℝ → ℝ)
    (hx : x ∉ Set.Icc 0 (2 * Real.pi / ω)) :
    windowedFilter ω f x = 0 :=
  Set.indicator_of_notMem hx f

/-- `windowedFilter ω f` is integrable on `ℝ` if and only if `f` is integrable on
`[0, 2π / ω]`. -/
theorem integrable_windowedFilter_iff {ω : ℝ} {f : ℝ → ℝ} :
    Integrable (windowedFilter ω f) volume ↔
      IntegrableOn f (Set.Icc 0 (2 * Real.pi / ω)) volume :=
  MeasureTheory.integrable_indicator_iff measurableSet_Icc

/-- One-dimensional angular-frequency Fourier transform
`F(Ω) = ∫_{ℝ} g(x) exp(-i Ω x) dx` (`FT-tilde-f-1`). -/
noncomputable def angularFourierTransform (g : ℝ → ℝ) (Ω : ℝ) : ℂ :=
  ∫ x : ℝ, (g x : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (x : ℂ))

theorem angularFourierTransform_def (g : ℝ → ℝ) :
    angularFourierTransform g = fun Ω : ℝ ↦
      ∫ x : ℝ, (g x : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (x : ℂ)) := by rfl

theorem angularFourierTransform_apply (g : ℝ → ℝ) (Ω : ℝ) :
    angularFourierTransform g Ω =
      ∫ x : ℝ, (g x : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (x : ℂ)) := by rfl

/-- Euler expansion `F(Ω) = ∫_{ℝ} g(x) (cos(Ω x) - i sin(Ω x)) dx` (`FT-tilde-f-1`). -/
theorem angularFourierTransform_eq_euler (g : ℝ → ℝ) (Ω : ℝ) :
    angularFourierTransform g Ω =
      ∫ x : ℝ, (g x : ℂ) * (Complex.cos (Ω * x) - Complex.I * Complex.sin (Ω * x)) := by
  rw [angularFourierTransform_apply]
  congr 1 with x; congr 1
  have hexp : (-Complex.I * (Ω : ℂ) * (x : ℂ)) = (-(Ω * x : ℂ)) * Complex.I := by ring
  rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

/-- Multidimensional angular-frequency Fourier transform
`G(Ω) = ∫_{ℝ^d} exp(-i ⟪x, Ω⟫) g(x) dx` on `EuclideanSpace ℝ (Fin d)` (`riem-lebes`). -/
noncomputable def angularFourierTransformEuclidean {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (Ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x Ω : ℂ)) • g x

theorem angularFourierTransformEuclidean_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (Ω : EuclideanSpace ℝ (Fin d)) :
    angularFourierTransformEuclidean g Ω =
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x Ω : ℂ)) • g x := by
  rfl

private lemma fourierChar_neg_inner_two_pi_inv_smul {d : ℕ}
    (x Ω : EuclideanSpace ℝ (Fin d)) :
    (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • Ω)) : ℂ) =
      Complex.exp (-Complex.I * (inner ℝ x Ω : ℂ)) := by
  rw [Real.fourierChar_apply]
  congr 1
  rw [inner_smul_right]
  have hreal : 2 * Real.pi * -(2 * Real.pi)⁻¹ * inner ℝ x Ω = -inner ℝ x Ω := by
    field_simp [Real.pi_pos.ne']
  have hreal' : 2 * Real.pi * -((2 * Real.pi)⁻¹ * inner ℝ x Ω) = -inner ℝ x Ω := by
    linarith [hreal]
  rw [hreal']; push_cast; ring

/-- Angular-frequency Riemann-Lebesgue theorem along `Filter.cocompact` on `ℝ^d`
(`riem-lebes`, `eq-riem-lebes`). -/
theorem riemann_lebesgue_angular_cocompact {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    Tendsto (fun Ω ↦ ‖angularFourierTransformEuclidean g Ω‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have heq : (fun Ω ↦ angularFourierTransformEuclidean g Ω) =
      fun Ω ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • Ω)) • g x := by
    ext Ω; rw [angularFourierTransformEuclidean_def]; congr 1 with x
    rw [Circle.smul_def, fourierChar_neg_inner_two_pi_inv_smul]
  have hscale : Tendsto (fun Ω : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • Ω)
      (cocompact (EuclideanSpace ℝ (Fin d))) (cocompact (EuclideanSpace ℝ (Fin d))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : EuclideanSpace ℝ (Fin d)) ?_
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    have hpos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
    have hdist : (fun Ω : EuclideanSpace ℝ (Fin d) ↦ dist ((2 * Real.pi)⁻¹ • Ω) 0) =
        fun Ω ↦ (2 * Real.pi)⁻¹ * ‖Ω‖ := by
      ext Ω; rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
    rw [hdist]
    exact (tendsto_id.const_mul_atTop hpos).comp tendsto_comap
  have hlim : Tendsto (fun Ω ↦ angularFourierTransformEuclidean g Ω)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [heq]
    exact (tendsto_integral_exp_inner_smul_cocompact g).comp hscale
  exact (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).comp hlim

/-- Angular-frequency Riemann-Lebesgue theorem as `‖Ω‖ → ∞` (`Filter.comap norm Filter.atTop`)
on `ℝ^d` (`riem-lebes`, `eq-riem-lebes`). -/
theorem riemann_lebesgue_angular {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    Tendsto (fun Ω ↦ ‖angularFourierTransformEuclidean g Ω‖)
      (comap norm atTop) (𝓝 0) := by
  rw [comap_norm_atTop, Metric.cobounded_eq_cocompact]
  exact riemann_lebesgue_angular_cocompact g

/-! ### Appendix C Chain and Theorem 4.1 (`theorem:finiteterms`) -/

/-- One-dimensional angular Fourier transform decay as `Ω → +∞` (`FT-tilde-f-2`). -/
theorem tendsto_angularFourierTransform_atTop_zero (g : ℝ → ℝ) :
    Tendsto (angularFourierTransform g) atTop (𝓝 0) := by
  have heq : angularFourierTransform g =
      fun Ω : ℝ ↦ ∫ x : ℝ, Real.fourierChar (-(x * ((2 * Real.pi)⁻¹ * Ω))) • (g x : ℂ) := by
    ext Ω; rw [angularFourierTransform_apply]; congr 1 with x
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * -(x * ((2 * Real.pi)⁻¹ * Ω))) : ℂ) * Complex.I =
        -Complex.I * (Ω : ℂ) * (x : ℂ) := by
      have hr : 2 * Real.pi * -(x * ((2 * Real.pi)⁻¹ * Ω)) = -(Ω * x) := by
        field_simp [Real.pi_pos.ne']
      rw [hr]; push_cast; ring
    rw [harg, mul_comm]
  have hscale : Tendsto (fun Ω : ℝ ↦ (2 * Real.pi)⁻¹ * Ω) (cocompact ℝ) (cocompact ℝ) :=
    Filter.tendsto_cocompact_mul_left₀ (inv_ne_zero Real.two_pi_pos.ne')
  have hcocomp : Tendsto (angularFourierTransform g) (cocompact ℝ) (𝓝 0) := by
    rw [heq]
    exact (Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (g x : ℂ))).comp hscale
  have hle : (atTop : Filter ℝ) ≤ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    exact le_sup_right
  exact hcocomp.mono_left hle

private lemma integrable_mul_cos {g : ℝ → ℝ} (hg : Integrable g volume) (Ω : ℝ) :
    Integrable (fun x : ℝ ↦ g x * Real.cos (Ω * x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.cos (Ω * x)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hbdd : ∀ᵐ x : ℝ ∂volume, ‖Real.cos (Ω * x)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  simpa [mul_comm] using hg.bdd_mul hmeas hbdd

private lemma integrable_mul_sin {g : ℝ → ℝ} (hg : Integrable g volume) (Ω : ℝ) :
    Integrable (fun x : ℝ ↦ g x * Real.sin (Ω * x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.sin (Ω * x)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hbdd : ∀ᵐ x : ℝ ∂volume, ‖Real.sin (Ω * x)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _)
  simpa [mul_comm] using hg.bdd_mul hmeas hbdd

/-- Real-and-imaginary integral decomposition of `angularFourierTransform g Ω` for integrable
real-valued `g : ℝ → ℝ`. -/
theorem angularFourierTransform_eq_cos_sub_I_sin {g : ℝ → ℝ} (hg : Integrable g volume)
    (Ω : ℝ) :
    angularFourierTransform g Ω =
      ((∫ x : ℝ, g x * Real.cos (Ω * x) : ℝ) : ℂ) -
        Complex.I * ((∫ x : ℝ, g x * Real.sin (Ω * x) : ℝ) : ℂ) := by
  rw [angularFourierTransform_eq_euler]
  have hcos : Integrable (fun x : ℝ ↦ ((g x * Real.cos (Ω * x) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_mul_cos hg Ω)
  have hsin : Integrable (fun x : ℝ ↦ Complex.I * ((g x * Real.sin (Ω * x) : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp (integrable_mul_sin hg Ω)).const_mul Complex.I
  have hfun : (fun x : ℝ ↦ (g x : ℂ) * (Complex.cos (Ω * x) - Complex.I * Complex.sin (Ω * x))) =
      fun x : ℝ ↦ ((g x * Real.cos (Ω * x) : ℝ) : ℂ) -
        Complex.I * ((g x * Real.sin (Ω * x) : ℝ) : ℂ) := by
    ext x
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hfun, MeasureTheory.integral_sub hcos hsin, MeasureTheory.integral_const_mul]
  congr 1
  · exact Complex.ofRealCLM.integral_comp_comm (integrable_mul_cos hg Ω)
  · congr 1; exact Complex.ofRealCLM.integral_comp_comm (integrable_mul_sin hg Ω)

/-- Equivalence between `lim_{Ω → +∞} F(Ω) = 0` and simultaneous vanishing of the cosine and sine
transforms for integrable real-valued `g : ℝ → ℝ` (`FT-tilde-f-3`). -/
theorem tendsto_angularFourierTransform_atTop_zero_iff {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (angularFourierTransform g) atTop (𝓝 0) ↔
      Tendsto (fun Ω : ℝ ↦ ∫ x : ℝ, g x * Real.cos (Ω * x)) atTop (𝓝 0) ∧
        Tendsto (fun Ω : ℝ ↦ ∫ x : ℝ, g x * Real.sin (Ω * x)) atTop (𝓝 0) := by
  constructor
  · intro hF
    have hre : (fun Ω : ℝ ↦ ∫ x : ℝ, g x * Real.cos (Ω * x)) =
        fun Ω : ℝ ↦ (angularFourierTransform g Ω).re := by
      ext Ω; rw [angularFourierTransform_eq_cos_sub_I_sin hg Ω]; simp
    have him : (fun Ω : ℝ ↦ ∫ x : ℝ, g x * Real.sin (Ω * x)) =
        fun Ω : ℝ ↦ -(angularFourierTransform g Ω).im := by
      ext Ω; rw [angularFourierTransform_eq_cos_sub_I_sin hg Ω]; simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact (Complex.continuous_re.tendsto' 0 0 Complex.zero_re).comp hF
    · rw [him]
      exact ((continuous_neg.comp Complex.continuous_im).tendsto' 0 0 (by simp)).comp hF
  · rintro ⟨hcos, hsin⟩
    rw [funext (angularFourierTransform_eq_cos_sub_I_sin hg)]
    have hcosC : Tendsto (fun Ω : ℝ ↦ ((∫ x : ℝ, g x * Real.cos (Ω * x) : ℝ) : ℂ))
        atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hcos
    have hsin0 : Tendsto (fun Ω : ℝ ↦ ((∫ x : ℝ, g x * Real.sin (Ω * x) : ℝ) : ℂ))
        atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hsin
    have hsinC : Tendsto
        (fun Ω : ℝ ↦ Complex.I * ((∫ x : ℝ, g x * Real.sin (Ω * x) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa using hsin0.const_mul Complex.I
    simpa using hcosC.sub hsinC

private lemma integral_windowedFilter_mul_cos (ω : ℝ) (f : ℝ → ℝ) (Ω : ℝ) :
    (∫ x : ℝ, windowedFilter ω f x * Real.cos (Ω * x)) =
      ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.cos (Ω * x) := by
  have hind : (fun x : ℝ ↦ windowedFilter ω f x * Real.cos (Ω * x)) =
      (Set.Icc 0 (2 * Real.pi / ω)).indicator (fun x ↦ f x * Real.cos (Ω * x)) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 (2 * Real.pi / ω) <;> simp [windowedFilter, hx]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc]

private lemma integral_windowedFilter_mul_sin (ω : ℝ) (f : ℝ → ℝ) (Ω : ℝ) :
    (∫ x : ℝ, windowedFilter ω f x * Real.sin (Ω * x)) =
      ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.sin (Ω * x) := by
  have hind : (fun x : ℝ ↦ windowedFilter ω f x * Real.sin (Ω * x)) =
      (Set.Icc 0 (2 * Real.pi / ω)).indicator (fun x ↦ f x * Real.sin (Ω * x)) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 (2 * Real.pi / ω) <;> simp [windowedFilter, hx]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc]

/-- Vanishing of the finite-period cosine and sine integrals as `Ω → +∞` for any `f` integrable
on `[0, 2π / ω]` (`FT-tilde-f-4`). -/
theorem tendsto_setIntegral_cos_sin_period_atTop_zero {ω : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc 0 (2 * Real.pi / ω)) volume) :
    Tendsto (fun Ω : ℝ ↦ ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.cos (Ω * x))
        atTop (𝓝 0) ∧
      Tendsto (fun Ω : ℝ ↦ ∫ x in Set.Icc 0 (2 * Real.pi / ω), f x * Real.sin (Ω * x))
        atTop (𝓝 0) := by
  have hg : Integrable (windowedFilter ω f) volume := integrable_windowedFilter_iff.mpr hf
  obtain ⟨hcos, hsin⟩ :=
    (tendsto_angularFourierTransform_atTop_zero_iff hg).mp
      (tendsto_angularFourierTransform_atTop_zero (windowedFilter ω f))
  simp_rw [integral_windowedFilter_mul_cos] at hcos
  simp_rw [integral_windowedFilter_mul_sin] at hsin
  exact ⟨hcos, hsin⟩

/-- Parameter-efficiency decay theorem (`theorem:finiteterms`, `eq:finiteterms`,
`comp-walpha-wbeta-2`): for any `ω > 0` and any filter `f` integrable on `[0, 2π / ω]`, both
Fourier coefficient sequences `trigoAlpha ω f` and `trigoBeta ω f` converge to `0` as `k → ∞`. -/
theorem tendsto_trigoAlpha_trigoBeta_atTop_zero {ω : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc 0 (2 * Real.pi / ω)) volume) :
    Tendsto (trigoAlpha ω f) atTop (𝓝 0) ∧
      Tendsto (trigoBeta ω f) atTop (𝓝 0) := by
  obtain ⟨hcos, hsin⟩ := tendsto_setIntegral_cos_sin_period_atTop_zero hf
  have hfreq : Tendsto (fun k : ℕ ↦ (k : ℝ) * ω) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hω
  have halpha : Tendsto (trigoAlpha ω f) atTop (𝓝 0) := by
    rw [trigoAlpha_def]
    simpa [mul_assoc] using (hsin.comp hfreq).const_mul (ω / Real.pi)
  have hbeta : Tendsto (trigoBeta ω f) atTop (𝓝 0) := by
    rw [trigoBeta_def]
    simpa [mul_assoc] using (hcos.comp hfreq).const_mul (ω / Real.pi)
  exact ⟨halpha, hbeta⟩

/-- Specialization of `tendsto_trigoAlpha_trigoBeta_atTop_zero` to base frequencies
`ω ∈ (0, π)`. -/
theorem tendsto_trigoAlpha_trigoBeta_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc 0 (2 * Real.pi / ω)) volume) :
    Tendsto (trigoAlpha ω f) atTop (𝓝 0) ∧
      Tendsto (trigoBeta ω f) atTop (𝓝 0) :=
  tendsto_trigoAlpha_trigoBeta_atTop_zero hω.1 hf

/-- Continuous-filter corollary of `tendsto_trigoAlpha_trigoBeta_atTop_zero`: if `f` is continuous
on `[0, 2π / ω]` and `ω > 0`, then `trigoAlpha ω f k → 0` and `trigoBeta ω f k → 0`. -/
theorem tendsto_trigoAlpha_trigoBeta_of_continuousOn {ω : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (2 * Real.pi / ω))) :
    Tendsto (trigoAlpha ω f) atTop (𝓝 0) ∧
      Tendsto (trigoBeta ω f) atTop (𝓝 0) :=
  tendsto_trigoAlpha_trigoBeta_atTop_zero hω hf.integrableOn_Icc

/-! ### Benchmark Target-Filter Instantiation (`table-datasets-expressions`, `f_1`) -/

/-- Double-Gaussian benchmark target filter
`f_1(x) = exp(-20 (x - 0.5)^2) + exp(-20 (x - 1.5)^2)` (`table-datasets-expressions`). -/
noncomputable def targetFilterF1 (x : ℝ) : ℝ :=
  Real.exp (-20 * (x - 0.5) ^ 2) + Real.exp (-20 * (x - 1.5) ^ 2)

theorem targetFilterF1_def :
    targetFilterF1 = fun x ↦
      Real.exp (-20 * (x - 0.5) ^ 2) + Real.exp (-20 * (x - 1.5) ^ 2) := by rfl

theorem targetFilterF1_apply (x : ℝ) :
    targetFilterF1 x =
      Real.exp (-20 * (x - 0.5) ^ 2) + Real.exp (-20 * (x - 1.5) ^ 2) := by rfl

/-- Continuity of the double-Gaussian benchmark target filter `targetFilterF1`. -/
theorem continuous_targetFilterF1 : Continuous targetFilterF1 := by
  rw [targetFilterF1_def]
  fun_prop

/-- Intended-domain instantiation of the parameter-efficiency theorem on the nonconstant
double-Gaussian target filter `targetFilterF1` at base frequency `ω = π / 2 ∈ (0, π)`. -/
theorem tendsto_trigoAlpha_trigoBeta_targetFilterF1 :
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      1 < targetFilterF1 0.5 ∧
      Tendsto (trigoAlpha (Real.pi / 2) targetFilterF1) atTop (𝓝 0) ∧
      Tendsto (trigoBeta (Real.pi / 2) targetFilterF1) atTop (𝓝 0) := by
  have hω : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := by
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  have hval : 1 < targetFilterF1 0.5 := by
    rw [targetFilterF1_apply]
    have hpos : 0 < Real.exp (-20 * (0.5 - 1.5 : ℝ) ^ 2) := Real.exp_pos _
    have h1 : Real.exp (-20 * (0.5 - 0.5 : ℝ) ^ 2) = 1 := by simp
    linarith
  exact ⟨hω, hval,
    tendsto_trigoAlpha_trigoBeta_of_continuousOn hω.1 continuous_targetFilterF1.continuousOn⟩

end Papers.arxiv_2404_15354
