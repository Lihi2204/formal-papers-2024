module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Lagrange
import Papers.arxiv_2406_07889.LimitingODE

/-!
# Multiplier Smoothness Classes, Landau–Kolmogorov Bounds, and Flux Regularity

Smoothness, Landau–Kolmogorov uniform derivative estimates, Taylor remainder bounds, and
uniform Lipschitz estimates for the multiplier classes `IsInThetaClass`, `IsInHolderThetaClass`,
and the multiplier flux `J(t) = θ(t) x_t = multiplierFlux x₀ θ t`.

## Main declarations

* `Papers.«arxiv-2406.07889».IsInThetaClass.contDiff`,
  `Papers.«arxiv-2406.07889».IsInThetaClass.exists_bound_iteratedDeriv`,
  `Papers.«arxiv-2406.07889».IsInThetaClass.abs_sub_taylor_le`: smoothness, uniform derivative
  bounds via Taylor remainder and Lagrange interpolation, and Taylor remainder for `Θ_k(L, L₁)`.
* `Papers.«arxiv-2406.07889».IsInHolderThetaClass.contDiff`,
  `Papers.«arxiv-2406.07889».IsInHolderThetaClass.exists_bound_iteratedDeriv`,
  `Papers.«arxiv-2406.07889».IsInHolderThetaClass.abs_sub_taylor_le`: smoothness, uniform
  derivative bounds, and fractional Taylor remainder for `Θ_{k+γ}(L, L_γ)`.
* `Papers.«arxiv-2406.07889».limitingODE_contDiff_succ` and
  `Papers.«arxiv-2406.07889».multiplierFlux_contDiff`: higher regularity of `x_t` and `J(t)`.
* `Papers.«arxiv-2406.07889».exists_lipschitz_iteratedDeriv_multiplierFlux` and
  `Papers.«arxiv-2406.07889».exists_taylor_bound_multiplierFlux`: uniform derivative, Lipschitz,
  and Taylor remainder bounds on `multiplierFlux` across `Θ_{k+1}(L, L₁)`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Sections 4–6 (multiplier
  classes `Θ_k`, `Θ_ρ`, and Taylor expansions of `J(t) = θ(t) x_t` and `θ(t)`).

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Continuity and Taylor remainder from Hölder derivatives -/

private lemma continuous_of_holder_ineq {f : ℝ → ℝ} {C α : ℝ} (hα : 0 < α)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α) :
    Continuous f := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg (f 1 - f 0)).trans (hf 1 0)
    simpa [abs_one, Real.one_rpow] using h1
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htend : Tendsto (fun x : ℝ ↦ C * |x - y| ^ α) (𝓝 y) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ |x - y|) (𝓝 y) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ |x - y|) (𝓝 y) (𝓝 |y - y|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto y
      simpa only [sub_self, abs_zero] using h0
    have hrpow : Tendsto (fun x : ℝ ↦ |x - y| ^ α) (𝓝 y) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ |x - y| ^ α) (𝓝 y) (𝓝 ((0 : ℝ) ^ α)) :=
        (Real.continuous_rpow_const hα.le).tendsto 0 |>.comp hsub
      simpa only [Real.zero_rpow hα.ne'] using h0
    simpa only [mul_zero] using hrpow.const_mul C
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun {x} hx ↦ ?_⟩
  have hball := hδ hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))]
    at hball
  rw [Real.dist_eq]
  exact (hf x y).trans_lt (by simpa [Real.dist_eq] using hball)

private lemma contDiff_of_holder_iteratedDeriv {k : ℕ} {C α : ℝ} {θ : ℝ → ℝ} (hα : 0 < α)
    (hdiff : ∀ j < k, Differentiable ℝ (iteratedDeriv j θ))
    (hhol : ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ C * |x - y| ^ α) :
    ContDiff ℝ k θ := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, hdiff⟩
  rcases hm.eq_or_lt with rfl | hm_lt
  · exact continuous_of_holder_ineq hα hhol
  · exact (hdiff m hm_lt).continuous

private lemma abs_sub_le_of_mem_uIoo {t x ξ : ℝ} (hξ : ξ ∈ uIoo t x) :
    |ξ - t| ≤ |x - t| := by
  rcases le_total t x with htx | hxt
  · rw [uIoo_of_le htx] at hξ
    rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr htx)]
    exact sub_le_sub_right hξ.2.le t
  · rw [uIoo_of_ge hxt] at hξ
    rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_nonpos (sub_nonpos.mpr hxt)]
    linarith [hξ.1]

private lemma mem_Icc_of_mem_uIoo {a b t x ξ : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b)
    (hξ : ξ ∈ uIoo t x) :
    ξ ∈ Icc a b :=
  uIcc_subset_Icc ht hx (Ioo_subset_Icc_self hξ)

private lemma abs_sub_taylor_of_holder_succ {m : ℕ} {C α : ℝ} {θ : ℝ → ℝ} (hα : 0 < α)
    (hdiff : ∀ j < m + 1, Differentiable ℝ (iteratedDeriv j θ))
    (hhol : ∀ x y : ℝ, |iteratedDeriv (m + 1) θ x - iteratedDeriv (m + 1) θ y| ≤ C * |x - y| ^ α)
    (t x : ℝ) :
    |θ x -
        ∑ j ∈ Finset.range (m + 2),
          iteratedDeriv j θ t * (x - t) ^ j / (Nat.factorial j : ℝ)| ≤
      (C / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ ((m + 1 : ℝ) + α) := by
  have hC : 0 ≤ C := by
    have h1 :=
      (abs_nonneg (iteratedDeriv (m + 1) θ 1 - iteratedDeriv (m + 1) θ 0)).trans (hhol 1 0)
    simpa [abs_one, Real.one_rpow] using h1
  have hcd : ContDiff ℝ (m + 1 : ℕ) θ := contDiff_of_holder_iteratedDeriv hα hdiff hhol
  rcases eq_or_ne t x with rfl | htx
  · rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
      iteratedDeriv_zero, sub_self]
    have hsum0 : ∑ j ∈ Finset.range (m + 1),
        iteratedDeriv (j + 1) θ t * (0 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hsum0, zero_add, sub_self, abs_zero, Real.zero_rpow (by positivity), mul_zero]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := θ) (n := m) htx hcd.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc t x) := uniqueDiffOn_uIcc htx
    have htaylor_eq : taylorWithinEval θ m (uIcc t x) t x =
        ∑ j ∈ Finset.range (m + 1),
          iteratedDeriv j θ t * (x - t) ^ j / (Nat.factorial j : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcdj : ContDiffAt ℝ j θ t :=
        (hcd.of_le (Nat.cast_le.mpr (hj_le.trans m.le_succ))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdj left_mem_uIcc, smul_eq_mul]
      ring
    have hsplit :
        ∑ j ∈ Finset.range (m + 2),
            iteratedDeriv j θ t * (x - t) ^ j / (Nat.factorial j : ℝ) =
          taylorWithinEval θ m (uIcc t x) t x +
            iteratedDeriv (m + 1) θ t * (x - t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [Finset.sum_range_succ, htaylor_eq]
    have hdiff_eq :
        θ x -
            ∑ j ∈ Finset.range (m + 2),
              iteratedDeriv j θ t * (x - t) ^ j / (Nat.factorial j : ℝ) =
          (iteratedDeriv (m + 1) θ ξ - iteratedDeriv (m + 1) θ t) *
            (x - t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [hsplit, ← sub_sub, hrem]
      ring
    rw [hdiff_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfact_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hξt : |ξ - t| ≤ |x - t| := abs_sub_le_of_mem_uIoo hξ
    have hrpow_le : |ξ - t| ^ α ≤ |x - t| ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) hξt hα.le
    calc |iteratedDeriv (m + 1) θ ξ - iteratedDeriv (m + 1) θ t| * |x - t| ^ (m + 1) /
          (Nat.factorial (m + 1) : ℝ)
        ≤ (C * |ξ - t| ^ α) * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          gcongr
          exact hhol ξ t
      _ ≤ (C * |x - t| ^ α) * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          gcongr
      _ = (C / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ ((m + 1 : ℝ) + α) := by
          rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr htx.symm)),
            show ((m + 1 : ℝ)) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          ring

/-- Lagrange Taylor remainder bound on `[a, b]` for a `C^{m + 1}` function whose `(m + 1)`-th
derivative is uniformly bounded by `M` on `[a, b]`. -/
theorem abs_sub_taylor_of_contDiff_bound_on {m : ℕ} {a b M : ℝ} {f : ℝ → ℝ}
    (hcd : ContDiff ℝ (m + 1 : ℕ) f)
    (hbdd : ∀ z ∈ Icc a b, |iteratedDeriv (m + 1) f z| ≤ M)
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x -
        ∑ j ∈ Finset.range (m + 1),
          iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ)| ≤
      (M / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ (m + 1) := by
  rcases eq_or_ne t x with rfl | htx
  · rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
      iteratedDeriv_zero, sub_self]
    have hsum0 : ∑ j ∈ Finset.range m,
        iteratedDeriv (j + 1) f t * (0 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hsum0, zero_add, sub_self, abs_zero, zero_pow m.succ_ne_zero, mul_zero]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := m) htx hcd.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc t x) := uniqueDiffOn_uIcc htx
    have htaylor_eq : taylorWithinEval f m (uIcc t x) t x =
        ∑ j ∈ Finset.range (m + 1),
          iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcdj : ContDiffAt ℝ j f t :=
        (hcd.of_le (Nat.cast_le.mpr (hj_le.trans m.le_succ))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdj left_mem_uIcc, smul_eq_mul]
      ring
    rw [← htaylor_eq, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfact_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hξ_mem : ξ ∈ Icc a b := mem_Icc_of_mem_uIoo ht hx hξ
    calc |iteratedDeriv (m + 1) f ξ| * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
        ≤ M * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          gcongr
          exact hbdd ξ hξ_mem
      _ = (M / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ (m + 1) := by ring

/-- Lagrange Taylor remainder bound on `[a, b]` for a `C^{m + 1}` function whose `(m + 1)`-th
derivative is `M`-Lipschitz on `[a, b]`. -/
theorem abs_sub_taylor_of_contDiff_lipschitz_on {m : ℕ} {a b M : ℝ} {f : ℝ → ℝ}
    (hcd : ContDiff ℝ (m + 1 : ℕ) f)
    (hlip : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |iteratedDeriv (m + 1) f z - iteratedDeriv (m + 1) f w| ≤
      M * |z - w|)
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x -
        ∑ j ∈ Finset.range (m + 2),
          iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ)| ≤
      (M / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ (m + 2) := by
  rcases eq_or_ne t x with rfl | htx
  · rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
      iteratedDeriv_zero, sub_self]
    have hsum0 : ∑ j ∈ Finset.range (m + 1),
        iteratedDeriv (j + 1) f t * (0 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hsum0, zero_add, sub_self, abs_zero, zero_pow (m + 1).succ_ne_zero, mul_zero]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := m) htx hcd.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc t x) := uniqueDiffOn_uIcc htx
    have htaylor_eq : taylorWithinEval f m (uIcc t x) t x =
        ∑ j ∈ Finset.range (m + 1),
          iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcdj : ContDiffAt ℝ j f t :=
        (hcd.of_le (Nat.cast_le.mpr (hj_le.trans m.le_succ))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdj left_mem_uIcc, smul_eq_mul]
      ring
    have hsplit :
        ∑ j ∈ Finset.range (m + 2),
            iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ) =
          taylorWithinEval f m (uIcc t x) t x +
            iteratedDeriv (m + 1) f t * (x - t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [Finset.sum_range_succ, htaylor_eq]
    have hdiff_eq :
        f x -
            ∑ j ∈ Finset.range (m + 2),
              iteratedDeriv j f t * (x - t) ^ j / (Nat.factorial j : ℝ) =
          (iteratedDeriv (m + 1) f ξ - iteratedDeriv (m + 1) f t) *
            (x - t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [hsplit, ← sub_sub, hrem]
      ring
    rw [hdiff_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfact_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hξ_mem : ξ ∈ Icc a b := mem_Icc_of_mem_uIoo ht hx hξ
    have hξt : |ξ - t| ≤ |x - t| := abs_sub_le_of_mem_uIoo hξ
    have hM : 0 ≤ M := by
      have hsub := (abs_nonneg _).trans (hlip x hx t ht)
      exact nonneg_of_mul_nonneg_left hsub (abs_pos.mpr (sub_ne_zero.mpr htx.symm))
    calc |iteratedDeriv (m + 1) f ξ - iteratedDeriv (m + 1) f t| * |x - t| ^ (m + 1) /
          (Nat.factorial (m + 1) : ℝ)
        ≤ (M * |ξ - t|) * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          gcongr
          exact hlip ξ hξ_mem t ht
      _ ≤ (M * |x - t|) * |x - t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          gcongr
      _ = (M / (Nat.factorial (m + 1) : ℝ)) * |x - t| ^ (m + 2) := by
          rw [pow_succ']
          ring

/-! ### Landau–Kolmogorov derivative bounds via Lagrange interpolation -/

private lemma eval_iterate_derivative_taylorPoly {m j : ℕ} (hj : j ≤ m + 1) (f : ℝ → ℝ) (t : ℝ) :
    (Polynomial.derivative^[j]
      (∑ i ∈ Finset.range (m + 2),
        Polynomial.C (iteratedDeriv i f t / (Nat.factorial i : ℝ)) *
          (Polynomial.X - Polynomial.C t) ^ i)).eval t =
      iteratedDeriv j f t := by
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ i ∈ Finset.range (m + 2),
      (Polynomial.derivative^[j]
        (Polynomial.C (iteratedDeriv i f t / (Nat.factorial i : ℝ)) *
          (Polynomial.X - Polynomial.C t) ^ i)).eval t =
        if i = j then iteratedDeriv j f t else 0 := fun i _ ↦ by
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_sub_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, nsmul_eq_mul]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hdf : i.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hij
      simp [hij.ne, hdf]
    · simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
      have hfact : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      field_simp [hfact]
    · have hne : i - j ≠ 0 := Nat.sub_ne_zero_of_lt hij
      simp [hij.ne', zero_pow hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff.mpr hj]

private noncomputable def lagrangeDerivFactor (k j : ℕ) : ℝ :=
  (Nat.factorial j : ℝ) * ∑ i ∈ Finset.range (k + 1),
    (|∏ r ∈ (Finset.range (k + 1)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
      ∑ u ∈ ((Finset.range (k + 1)).erase i).powersetCard (k + 1 - (j + 1)),
        ∏ a ∈ u, (a : ℝ)

private lemma lagrangeDerivFactor_nonneg (k j : ℕ) : 0 ≤ lagrangeDerivFactor k j := by
  dsimp only [lagrangeDerivFactor]
  positivity

private lemma exists_bound_iteratedDeriv_of_holder {k : ℕ} {α L C : ℝ} (hα : 0 < α) :
    ∃ M > 0, ∀ θ : ℝ → ℝ,
      (∀ t : ℝ, |θ t| ≤ L) →
      (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) →
      (∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ C * |x - y| ^ α) →
      ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j θ t| ≤ M := by
  cases k with
  | zero =>
    refine ⟨max L 0 + 1, by positivity, fun θ hbdd _ _ j hj t ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [iteratedDeriv_zero]
    exact (hbdd t).trans (by linarith [le_max_left L 0])
  | succ m =>
    let K_val : ℝ :=
      max L 0 + max C 0 * ((m + 1 : ℝ) ^ ((m + 1 : ℝ) + α)) / (Nat.factorial (m + 1) : ℝ)
    let F_sum : ℝ := ∑ j ∈ Finset.range (m + 2), lagrangeDerivFactor (m + 1) j
    refine ⟨1 + K_val * F_sum, by
      have hK : 0 ≤ K_val := by positivity
      have hF : 0 ≤ F_sum := Finset.sum_nonneg fun j _ ↦ lagrangeDerivFactor_nonneg _ _
      positivity, fun θ hbdd hdiff hhol j hj t ↦ ?_⟩
    have hL : 0 ≤ L := (abs_nonneg _).trans (hbdd 0)
    have hC : 0 ≤ C := by
      have h1 :=
        (abs_nonneg (iteratedDeriv (m + 1) θ 1 - iteratedDeriv (m + 1) θ 0)).trans (hhol 1 0)
      simpa [abs_one, Real.one_rpow] using h1
    let Q : Polynomial ℝ :=
      ∑ i ∈ Finset.range (m + 2),
        Polynomial.C (iteratedDeriv i θ t / (Nat.factorial i : ℝ)) *
          (Polynomial.X - Polynomial.C t) ^ i
    let s : Finset ℕ := Finset.range (m + 2)
    let v : ℕ → ℝ := fun i ↦ t + (i : ℝ)
    have hinj : Set.InjOn v s := fun i _ r _ hir ↦ by
      dsimp only [v] at hir
      exact Nat.cast_injective (add_left_cancel hir)
    have hdeg_lt : Q.degree < (#s : WithBot ℕ) := by
      rw [Finset.card_range]
      refine (Polynomial.degree_sum_le s _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (m + 2))).mpr fun i hi ↦ ?_
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have h1 : (Polynomial.C (iteratedDeriv i θ t / (Nat.factorial i : ℝ))).degree ≤ 0 :=
        Polynomial.degree_C_le
      have h2 : ((Polynomial.X - Polynomial.C t) ^ i).degree ≤ (i : WithBot ℕ) :=
        (Polynomial.degree_pow_le (Polynomial.X - Polynomial.C t) i).trans
          (by simp [Polynomial.degree_X_sub_C])
      have hi_lt : i < m + 2 := Finset.mem_range.mp hi
      calc (Polynomial.C (iteratedDeriv i θ t / (Nat.factorial i : ℝ))).degree +
            ((Polynomial.X - Polynomial.C t) ^ i).degree
          ≤ 0 + (i : WithBot ℕ) := add_le_add h1 h2
        _ = (i : WithBot ℕ) := zero_add _
        _ < ((m + 2 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi_lt
    have hQ_eval : ∀ i ∈ s, |Q.eval (v i)| ≤ K_val := fun i hi ↦ by
      have hi_le : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hrem := abs_sub_taylor_of_holder_succ hα hdiff hhol t (v i)
      have hQ_eq : Q.eval (v i) =
          ∑ r ∈ Finset.range (m + 2),
            iteratedDeriv r θ t * (v i - t) ^ r / (Nat.factorial r : ℝ) := by
        simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [← hQ_eq] at hrem
      have hvi : |v i - t| = (i : ℝ) := by
        dsimp only [v]; rw [add_sub_cancel_left, Nat.abs_cast]
      have hpow_le : (i : ℝ) ^ ((m + 1 : ℝ) + α) ≤ (m + 1 : ℝ) ^ ((m + 1 : ℝ) + α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg i) (by exact_mod_cast hi_le) (by positivity)
      calc |Q.eval (v i)|
          ≤ |θ (v i)| + |θ (v i) - Q.eval (v i)| := by
            have := abs_sub_le (Q.eval (v i)) (θ (v i)) 0
            simp only [sub_zero] at this
            rw [add_comm, abs_sub_comm (Q.eval (v i)) (θ (v i))] at this
            exact this
        _ ≤ L + (C / (Nat.factorial (m + 1) : ℝ)) * |v i - t| ^ ((m + 1 : ℝ) + α) :=
            add_le_add (hbdd (v i)) hrem
        _ ≤ max L 0 +
              (max C 0 / (Nat.factorial (m + 1) : ℝ)) * (m + 1 : ℝ) ^ ((m + 1 : ℝ) + α) := by
            rw [hvi]
            refine add_le_add (le_max_left L 0) ?_
            exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
              hpow_le (Real.rpow_nonneg (Nat.cast_nonneg i) _) (by positivity)
        _ = K_val := by dsimp only [K_val]; ring
    have hj_lt : j < #s := by rw [Finset.card_range]; exact Nat.lt_succ_of_le hj
    have hlag := Lagrange.eval_iterate_derivative_eq_sum hinj hdeg_lt hj_lt t
    rw [eval_iterate_derivative_taylorPoly hj θ t] at hlag
    have hK_nn : 0 ≤ K_val := by positivity
    have hderiv_le : |iteratedDeriv j θ t| ≤ lagrangeDerivFactor (m + 1) j * K_val := by
      rw [hlag, Finset.card_range, abs_mul, Nat.abs_cast]
      dsimp only [lagrangeDerivFactor]
      rw [mul_assoc (Nat.factorial j : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |∑ i ∈ Finset.range (m + 2),
              (Q.eval (v i) / ∏ r ∈ (Finset.range (m + 2)).erase i, (v i - v r)) *
                ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                  ∏ a ∈ u, (t - v a)|
          ≤ ∑ i ∈ Finset.range (m + 2),
              |(Q.eval (v i) / ∏ r ∈ (Finset.range (m + 2)).erase i, (v i - v r)) *
                ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                  ∏ a ∈ u, (t - v a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 2),
              (|∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
                (∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                  ∏ a ∈ u, (a : ℝ)) * K_val := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hv_diff :
                ∏ r ∈ (Finset.range (m + 2)).erase i, (v i - v r) =
                  ∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ)) :=
              Finset.prod_congr rfl fun r _ ↦ by dsimp only [v]; ring
            have hprod_a :
                |∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                    ∏ a ∈ u, (t - v a)| ≤
                  ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                    ∏ a ∈ u, (a : ℝ) := by
              calc |∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      ∏ a ∈ u, (t - v a)|
                  ≤ ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      |∏ a ∈ u, (t - v a)| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      ∏ a ∈ u, (a : ℝ) := by
                    refine Finset.sum_congr rfl fun u _ ↦ ?_
                    rw [Finset.abs_prod]
                    refine Finset.prod_congr rfl fun a _ ↦ ?_
                    dsimp only [v]; rw [sub_add_cancel_left, abs_neg, Nat.abs_cast]
            rw [abs_mul, abs_div, hv_diff, div_eq_mul_inv]
            calc |Q.eval (v i)| *
                  (|∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
                  |∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      ∏ a ∈ u, (t - v a)|
                ≤ K_val * (|∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
                    ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      ∏ a ∈ u, (a : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hQ_eval i hi) (by positivity))
                    hprod_a (abs_nonneg _) (by positivity)
              _ = (|∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
                    (∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                      ∏ a ∈ u, (a : ℝ)) * K_val := by ring
        _ = (∑ i ∈ Finset.range (m + 2),
              (|∏ r ∈ (Finset.range (m + 2)).erase i, ((i : ℝ) - (r : ℝ))|)⁻¹ *
                ∑ u ∈ ((Finset.range (m + 2)).erase i).powersetCard (m + 2 - (j + 1)),
                  ∏ a ∈ u, (a : ℝ)) * K_val := (Finset.sum_mul _ _ _).symm
    have hfactor_le : lagrangeDerivFactor (m + 1) j ≤ F_sum :=
      Finset.single_le_sum (fun r _ ↦ lagrangeDerivFactor_nonneg (m + 1) r)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    calc |iteratedDeriv j θ t| ≤ lagrangeDerivFactor (m + 1) j * K_val := hderiv_le
      _ ≤ F_sum * K_val := mul_le_mul_of_nonneg_right hfactor_le hK_nn
      _ ≤ 1 + K_val * F_sum := by linarith

/-! ### API for `IsInThetaClass` and `IsInHolderThetaClass` -/

namespace IsInThetaClass

/-- Pointwise bound `|θ t| ≤ L` for `θ ∈ IsInThetaClass k L L₁`. -/
theorem abs_le {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ} (hθ : IsInThetaClass k L L₁ θ) (t : ℝ) :
    |θ t| ≤ L :=
  (isInThetaClass_iff k L L₁ θ |>.mp hθ).1 t

/-- Differentiability of `iteratedDeriv j θ` for `j < k` when `θ ∈ IsInThetaClass k L L₁`. -/
theorem differentiable_iteratedDeriv {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) {j : ℕ} (hj : j < k) :
    Differentiable ℝ (iteratedDeriv j θ) :=
  (isInThetaClass_iff k L L₁ θ |>.mp hθ).2.1 j hj

/-- Global `L₁`-Lipschitz bound on `iteratedDeriv k θ` for `θ ∈ IsInThetaClass k L L₁`. -/
theorem lipschitz_iteratedDeriv {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) (x y : ℝ) :
    |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ L₁ * |x - y| :=
  (isInThetaClass_iff k L L₁ θ |>.mp hθ).2.2 x y

/-- Any function in `IsInThetaClass k L L₁` is `C^k` on `ℝ`. -/
theorem contDiff {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ} (hθ : IsInThetaClass k L L₁ θ) :
    ContDiff ℝ k θ :=
  contDiff_of_holder_iteratedDeriv zero_lt_one (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
    fun x y ↦ by simpa only [Real.rpow_one] using hθ.lipschitz_iteratedDeriv x y

/-- Any function in `IsInThetaClass k L L₁` is continuous on `ℝ`. -/
theorem continuous {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ} (hθ : IsInThetaClass k L L₁ θ) :
    Continuous θ :=
  hθ.contDiff.continuous

/-- Every iterated derivative of order `j ≤ k` of `θ ∈ IsInThetaClass k L L₁` is continuous. -/
theorem continuous_iteratedDeriv {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) {j : ℕ} (hj : j ≤ k) :
    Continuous (iteratedDeriv j θ) :=
  hθ.contDiff.continuous_iteratedDeriv j (Nat.cast_le.mpr hj)

/-- Any function in `IsInThetaClass k L L₁` is a.e. strongly measurable with respect to any
measure on `ℝ`. -/
theorem aestronglyMeasurable {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) {μ : Measure ℝ} :
    AEStronglyMeasurable θ μ :=
  hθ.continuous.aestronglyMeasurable

/-- Landau–Kolmogorov uniform bound on derivatives up to order `k` for `IsInThetaClass k L L₁`. -/
theorem exists_bound_iteratedDeriv (k : ℕ) (L L₁ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass k L L₁ θ →
      ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j θ t| ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_iteratedDeriv_of_holder (k := k) (α := 1) (L := L)
    (C := L₁) zero_lt_one
  refine ⟨M, hM_pos, fun θ hθ ↦ hM θ hθ.abs_le (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
    fun x y ↦ ?_⟩
  simpa only [Real.rpow_one] using hθ.lipschitz_iteratedDeriv x y

/-- Taylor remainder estimate for `IsInThetaClass k L L₁`:
`|θ y - ∑ j ∈ range (k + 1), θ^{(j)}(t) (y - t)^j / j!| ≤ (L₁ / k!) |y - t|^{k + 1}`. -/
theorem abs_sub_taylor_le {k : ℕ} {L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) (y t : ℝ) :
    |θ y -
        ∑ j ∈ Finset.range (k + 1),
          iteratedDeriv j θ t * (y - t) ^ j / (Nat.factorial j : ℝ)| ≤
      (L₁ / (Nat.factorial k : ℝ)) * |y - t| ^ (k + 1) := by
  cases k with
  | zero =>
    simpa using hθ.lipschitz_iteratedDeriv y t
  | succ m =>
    have hrem := abs_sub_taylor_of_holder_succ (m := m) zero_lt_one
      (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
      (fun x z ↦ by simpa only [Real.rpow_one] using hθ.lipschitz_iteratedDeriv x z) t y
    simpa only [show ((m + 1 : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] using hrem

end IsInThetaClass

namespace IsInHolderThetaClass

/-- Pointwise bound `|θ t| ≤ L` for `θ ∈ IsInHolderThetaClass k γ L Lγ`. -/
theorem abs_le {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInHolderThetaClass k γ L Lγ θ) (t : ℝ) :
    |θ t| ≤ L :=
  (isInHolderThetaClass_iff k γ L Lγ θ |>.mp hθ).1 t

/-- Differentiability of `iteratedDeriv j θ` for `j < k` in `IsInHolderThetaClass`. -/
theorem differentiable_iteratedDeriv {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInHolderThetaClass k γ L Lγ θ) {j : ℕ} (hj : j < k) :
    Differentiable ℝ (iteratedDeriv j θ) :=
  (isInHolderThetaClass_iff k γ L Lγ θ |>.mp hθ).2.1 j hj

/-- Global `γ`-Hölder bound on `iteratedDeriv k θ` for `IsInHolderThetaClass k γ L Lγ`. -/
theorem holder_iteratedDeriv {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInHolderThetaClass k γ L Lγ θ) (x y : ℝ) :
    |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ Lγ * |x - y| ^ γ :=
  (isInHolderThetaClass_iff k γ L Lγ θ |>.mp hθ).2.2 x y

/-- Any function in `IsInHolderThetaClass k γ L Lγ` with `0 < γ` is `C^k` on `ℝ`. -/
theorem contDiff {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ} (hθ : IsInHolderThetaClass k γ L Lγ θ)
    (hγ : 0 < γ) :
    ContDiff ℝ k θ :=
  contDiff_of_holder_iteratedDeriv hγ (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
    hθ.holder_iteratedDeriv

/-- Any function in `IsInHolderThetaClass k γ L Lγ` with `0 < γ` is continuous on `ℝ`. -/
theorem continuous {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ} (hθ : IsInHolderThetaClass k γ L Lγ θ)
    (hγ : 0 < γ) :
    Continuous θ :=
  (hθ.contDiff hγ).continuous

/-- Any function in `IsInHolderThetaClass k γ L Lγ` with `0 < γ` is a.e. strongly measurable. -/
theorem aestronglyMeasurable {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInHolderThetaClass k γ L Lγ θ) (hγ : 0 < γ) {μ : Measure ℝ} :
    AEStronglyMeasurable θ μ :=
  (hθ.continuous hγ).aestronglyMeasurable

/-- Landau–Kolmogorov uniform bound on derivatives up to order `k` for
`IsInHolderThetaClass k γ L Lγ` (`0 < γ`). -/
theorem exists_bound_iteratedDeriv (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (L Lγ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInHolderThetaClass k γ L Lγ θ →
      ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j θ t| ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_iteratedDeriv_of_holder (k := k) (α := γ) (L := L)
    (C := Lγ) hγ
  exact ⟨M, hM_pos, fun θ hθ ↦ hM θ hθ.abs_le (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
    hθ.holder_iteratedDeriv⟩

/-- Taylor remainder estimate for `IsInHolderThetaClass k γ L Lγ` (`0 < γ`):
`|θ y - ∑ j ∈ range (k + 1), θ^{(j)}(t) (y - t)^j / j!| ≤ (Lγ / k!) |y - t|^{k + γ}`. -/
theorem abs_sub_taylor_le {k : ℕ} {γ L Lγ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInHolderThetaClass k γ L Lγ θ) (hγ : 0 < γ) (y t : ℝ) :
    |θ y -
        ∑ j ∈ Finset.range (k + 1),
          iteratedDeriv j θ t * (y - t) ^ j / (Nat.factorial j : ℝ)| ≤
      (Lγ / (Nat.factorial k : ℝ)) * |y - t| ^ ((k : ℝ) + γ) := by
  cases k with
  | zero =>
    simpa using hθ.holder_iteratedDeriv y t
  | succ m =>
    have hrem := abs_sub_taylor_of_holder_succ hγ (fun _ hj ↦ hθ.differentiable_iteratedDeriv hj)
      hθ.holder_iteratedDeriv t y
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hrem

end IsInHolderThetaClass

/-! ### Multiplier flux smoothness, derivative bounds, and Lipschitz regularity -/

/-- Pointwise bound on `multiplierFlux` on `[0, T]` when `|θ| ≤ L` on `[0, T]`. -/
theorem multiplierFlux_abs_le {x₀ T L t : ℝ} {θ : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hθ : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    |multiplierFlux x₀ θ t| ≤ L * |x₀| * Real.exp (L * t) := by
  rw [multiplierFlux_apply, abs_mul]
  calc |θ t| * |limitingODE x₀ θ t|
      ≤ L * (|x₀| * Real.exp (L * t)) :=
        mul_le_mul (hθ t ht) (limitingODE_bound ht hθ) (abs_nonneg _)
          ((abs_nonneg _).trans (hθ t ht))
    _ = L * |x₀| * Real.exp (L * t) := by ring

/-- Differentiability of `limitingODE x₀ θ` with derivative `multiplierFlux x₀ θ` when `θ` is
continuous. -/
theorem hasDerivAt_limitingODE_of_continuous (x₀ : ℝ) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (t : ℝ) :
    HasDerivAt (limitingODE x₀ θ) (multiplierFlux x₀ θ t) t := by
  rw [limitingODE_def]
  have hF : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, θ s) (θ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hθ.intervalIntegrable 0 t)
      (hθ.stronglyMeasurableAtFilter _ _) hθ.continuousAt
  have hcomp := ((Real.hasDerivAt_exp _).comp t hF).const_mul x₀
  refine hcomp.congr_deriv ?_
  rw [multiplierFlux_apply, limitingODE_apply]
  ring

/-- Derivative identity `deriv (limitingODE x₀ θ) = multiplierFlux x₀ θ` for continuous `θ`. -/
theorem deriv_limitingODE_of_continuous (x₀ : ℝ) {θ : ℝ → ℝ} (hθ : Continuous θ) :
    deriv (limitingODE x₀ θ) = multiplierFlux x₀ θ :=
  funext fun t ↦ (hasDerivAt_limitingODE_of_continuous x₀ hθ t).deriv

/-- Smoothness gain for the limiting ODE: if `θ ∈ IsInThetaClass k L L₁`, then `limitingODE x₀ θ`
is `C^{k + 1}` on `ℝ`. -/
theorem limitingODE_contDiff_succ {k : ℕ} {x₀ L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) :
    ContDiff ℝ (k + 1 : ℕ) (limitingODE x₀ θ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, θ s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (θ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hθ.continuous.intervalIntegrable 0 t)
      (hθ.continuous.stronglyMeasurableAtFilter _ _) hθ.continuous.continuousAt
  have hF_cd : ContDiff ℝ (k + 1 : ℕ) F := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hF_deriv t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv F = θ from funext fun t ↦ (hF_deriv t).deriv]
    exact hθ.contDiff
  have hexp_cd : ContDiff ℝ (k + 1 : ℕ) (fun t ↦ Real.exp (F t)) :=
    (Real.contDiff_exp.of_le le_top).comp hF_cd
  simpa only [limitingODE_def] using contDiff_const.mul hexp_cd

/-- If `θ ∈ IsInThetaClass k L L₁`, then `multiplierFlux x₀ θ` is `C^k` on `ℝ`. -/
theorem multiplierFlux_contDiff {k : ℕ} {x₀ L L₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsInThetaClass k L L₁ θ) :
    ContDiff ℝ k (multiplierFlux x₀ θ) := by
  have hODE_cd : ContDiff ℝ k (limitingODE x₀ θ) :=
    (limitingODE_contDiff_succ hθ).of_le (Nat.cast_le.mpr k.le_succ)
  simpa only [multiplierFlux_def] using hθ.contDiff.mul hODE_cd

/-- Uniform bound on all derivatives up to order `k + 1` of `limitingODE x₀ θ` on `[0, T]`
across `θ ∈ IsInThetaClass k L L₁`. -/
theorem exists_bound_iteratedDeriv_limitingODE (k : ℕ) (x₀ T L L₁ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass k L L₁ θ →
      ∀ j ≤ k + 1, ∀ t ∈ Icc 0 T, |iteratedDeriv j (limitingODE x₀ θ) t| ≤ M := by
  obtain ⟨Mθ, hMθ_pos, hMθ⟩ := IsInThetaClass.exists_bound_iteratedDeriv k L L₁
  suffices hstep : ∀ m ≤ k + 1, ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass k L L₁ θ →
      ∀ j ≤ m, ∀ t ∈ Icc 0 T, |iteratedDeriv j (limitingODE x₀ θ) t| ≤ M from
    hstep (k + 1) le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨|x₀| * Real.exp (max L 0 * max T 0) + 1, by positivity, fun θ hθ j hj t ht ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [iteratedDeriv_zero]
    have hbdd := limitingODE_bound (x₀ := x₀) ht (fun s _ ↦ hθ.abs_le s)
    have hexp : Real.exp (L * t) ≤ Real.exp (max L 0 * max T 0) :=
      Real.exp_le_exp.mpr (mul_le_mul (le_max_left L 0) (ht.2.trans (le_max_left T 0)) ht.1
        (le_max_right L 0))
    exact (hbdd.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg x₀))).trans (by linarith)
  | succ m ih =>
    intro hm
    obtain ⟨Mm, hMm_pos, hMm⟩ := ih (Nat.le_of_succ_le hm)
    let M : ℝ := max Mm ((2 : ℝ) ^ m * Mθ * Mm)
    refine ⟨M, lt_of_lt_of_le hMm_pos (le_max_left _ _), fun θ hθ j hj t ht ↦ ?_⟩
    rcases hj.eq_or_lt with rfl | hj_lt
    · have hm_le_k : m ≤ k := Nat.succ_le_succ_iff.mp hm
      have hODE_cd : ContDiff ℝ (k + 1 : ℕ) (limitingODE x₀ θ) := limitingODE_contDiff_succ hθ
      have hcd_θ : ContDiffAt ℝ m θ t :=
        (hθ.contDiff.of_le (Nat.cast_le.mpr hm_le_k)).contDiffAt
      have hcd_x : ContDiffAt ℝ m (limitingODE x₀ θ) t :=
        (hODE_cd.of_le (Nat.cast_le.mpr (hm_le_k.trans k.le_succ))).contDiffAt
      have hmf : multiplierFlux x₀ θ = θ * limitingODE x₀ θ := by rw [multiplierFlux_def]; rfl
      rw [iteratedDeriv_succ', deriv_limitingODE_of_continuous x₀ hθ.continuous, hmf,
        iteratedDeriv_mul hcd_θ hcd_x]
      calc |∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i θ t *
                iteratedDeriv (m - i) (limitingODE x₀ θ) t|
          ≤ ∑ i ∈ Finset.range (m + 1),
              |(m.choose i : ℝ) * iteratedDeriv i θ t *
                iteratedDeriv (m - i) (limitingODE x₀ θ) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mθ * Mm := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_mul, Nat.abs_cast]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hMθ θ hθ i (hi_le.trans hm_le_k) t) (Nat.cast_nonneg _))
              (hMm θ hθ (m - i) (Nat.sub_le m i) t ht) (abs_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (Mθ * Mm) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (2 : ℝ) ^ m * Mθ * Mm := by
            have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            rw [hsum]; ring
        _ ≤ M := le_max_right _ _
    · exact (hMm θ hθ j (Nat.lt_succ_iff.mp hj_lt) t ht).trans (le_max_left _ _)

/-- Uniform bound on all derivatives up to order `k` of `multiplierFlux x₀ θ` on `[0, T]`
across `θ ∈ IsInThetaClass k L L₁`. -/
theorem exists_bound_iteratedDeriv_multiplierFlux (k : ℕ) (x₀ T L L₁ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass k L L₁ θ →
      ∀ j ≤ k, ∀ t ∈ Icc 0 T, |iteratedDeriv j (multiplierFlux x₀ θ) t| ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_iteratedDeriv_limitingODE k x₀ T L L₁
  refine ⟨M, hM_pos, fun θ hθ j hj t ht ↦ ?_⟩
  rw [← deriv_limitingODE_of_continuous x₀ hθ.continuous, ← iteratedDeriv_succ']
  exact hM θ hθ (j + 1) (Nat.succ_le_succ hj) t ht

/-- Uniform derivative bound and uniform Lipschitz bound for `iteratedDeriv k (multiplierFlux x₀ θ)`
on `[0, T]` across all `θ ∈ IsInThetaClass k L L₁`. -/
theorem exists_lipschitz_iteratedDeriv_multiplierFlux (k : ℕ) (x₀ T L L₁ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass k L L₁ θ →
      (∀ j ≤ k, ∀ t ∈ Icc 0 T, |iteratedDeriv j (multiplierFlux x₀ θ) t| ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
        |iteratedDeriv k (multiplierFlux x₀ θ) t - iteratedDeriv k (multiplierFlux x₀ θ) s| ≤
          M * |t - s| := by
  obtain ⟨Mθ, hMθ_pos, hMθ⟩ := IsInThetaClass.exists_bound_iteratedDeriv k L L₁
  obtain ⟨Mx, hMx_pos, hMx⟩ := exists_bound_iteratedDeriv_limitingODE k x₀ T L L₁
  let M : ℝ := max Mx ((2 : ℝ) ^ k * (Mθ + max Mθ L₁) * Mx)
  refine ⟨M, lt_of_lt_of_le hMx_pos (le_max_left _ _), fun θ hθ ↦ ?_⟩
  refine ⟨fun j hj t ht ↦ ?_, fun t ht s hs ↦ ?_⟩
  · rw [← deriv_limitingODE_of_continuous x₀ hθ.continuous, ← iteratedDeriv_succ']
    exact (hMx θ hθ (j + 1) (Nat.succ_le_succ hj) t ht).trans (le_max_left _ _)
  · have hODE_cd : ContDiff ℝ (k + 1 : ℕ) (limitingODE x₀ θ) := limitingODE_contDiff_succ hθ
    have hcd_θ_t : ContDiffAt ℝ k θ t := hθ.contDiff.contDiffAt
    have hcd_θ_s : ContDiffAt ℝ k θ s := hθ.contDiff.contDiffAt
    have hcd_x_t : ContDiffAt ℝ k (limitingODE x₀ θ) t :=
      (hODE_cd.of_le (Nat.cast_le.mpr k.le_succ)).contDiffAt
    have hcd_x_s : ContDiffAt ℝ k (limitingODE x₀ θ) s :=
      (hODE_cd.of_le (Nat.cast_le.mpr k.le_succ)).contDiffAt
    have hmf : multiplierFlux x₀ θ = θ * limitingODE x₀ θ := by rw [multiplierFlux_def]; rfl
    have hmul_t := iteratedDeriv_mul hcd_θ_t hcd_x_t
    have hmul_s := iteratedDeriv_mul hcd_θ_s hcd_x_s
    rw [hmf, hmul_t, hmul_s, ← Finset.sum_sub_distrib]
    have hθ_lip (i : ℕ) (hi : i ≤ k) :
        |iteratedDeriv i θ t - iteratedDeriv i θ s| ≤ max Mθ L₁ * |t - s| := by
      rcases hi.eq_or_lt with rfl | hi_lt
      · exact (hθ.lipschitz_iteratedDeriv t s).trans
          (mul_le_mul_of_nonneg_right (le_max_right Mθ L₁) (abs_nonneg _))
      · have hdiff_i : Differentiable ℝ (iteratedDeriv i θ) := hθ.differentiable_iteratedDeriv hi_lt
        have hlip :
            LipschitzWith (Real.toNNReal Mθ) (iteratedDeriv i θ) := by
          refine lipschitzWith_of_nnNorm_deriv_le hdiff_i fun r ↦ ?_
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hMθ_pos.le,
            ← iteratedDeriv_succ]
          exact hMθ θ hθ (i + 1) hi_lt r
        have hdist := hlip.dist_le_mul t s
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMθ_pos.le] at hdist
        exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left Mθ L₁) (abs_nonneg _))
    have hx_lip (m : ℕ) (hm : m ≤ k) :
        |iteratedDeriv m (limitingODE x₀ θ) t - iteratedDeriv m (limitingODE x₀ θ) s| ≤
          Mx * |t - s| := by
      have hdiff_m : Differentiable ℝ (iteratedDeriv m (limitingODE x₀ θ)) :=
        hODE_cd.differentiable_iteratedDeriv m (Nat.cast_lt.mpr (Nat.lt_succ_of_le hm))
      have hlip :
          LipschitzOnWith (Real.toNNReal Mx) (iteratedDeriv m (limitingODE x₀ θ)) (Icc 0 T) := by
        refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_deriv_le
          (fun r _ ↦ hdiff_m r) fun r hr ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hMx_pos.le,
          ← iteratedDeriv_succ]
        exact hMx θ hθ (m + 1) (Nat.succ_le_succ hm) r hr
      have hdist := hlip.dist_le_mul t ht s hs
      rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMx_pos.le] at hdist
    have hterm_lip (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        |(k.choose i : ℝ) * iteratedDeriv i θ t * iteratedDeriv (k - i) (limitingODE x₀ θ) t -
            (k.choose i : ℝ) * iteratedDeriv i θ s * iteratedDeriv (k - i) (limitingODE x₀ θ) s| ≤
          (k.choose i : ℝ) * (Mθ + max Mθ L₁) * Mx * |t - s| := by
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit :
          (k.choose i : ℝ) * iteratedDeriv i θ t * iteratedDeriv (k - i) (limitingODE x₀ θ) t -
              (k.choose i : ℝ) * iteratedDeriv i θ s * iteratedDeriv (k - i) (limitingODE x₀ θ) s =
            (k.choose i : ℝ) *
              (iteratedDeriv i θ t *
                  (iteratedDeriv (k - i) (limitingODE x₀ θ) t -
                    iteratedDeriv (k - i) (limitingODE x₀ θ) s) +
                (iteratedDeriv i θ t - iteratedDeriv i θ s) *
                  iteratedDeriv (k - i) (limitingODE x₀ θ) s) := by ring
      rw [hsplit, abs_mul, Nat.abs_cast]
      have htri := abs_add_le
        (iteratedDeriv i θ t *
          (iteratedDeriv (k - i) (limitingODE x₀ θ) t -
            iteratedDeriv (k - i) (limitingODE x₀ θ) s))
        ((iteratedDeriv i θ t - iteratedDeriv i θ s) *
          iteratedDeriv (k - i) (limitingODE x₀ θ) s)
      rw [abs_mul, abs_mul] at htri
      have h1 :
          |iteratedDeriv i θ t| *
              |iteratedDeriv (k - i) (limitingODE x₀ θ) t -
                iteratedDeriv (k - i) (limitingODE x₀ θ) s| ≤
            Mθ * (Mx * |t - s|) :=
        mul_le_mul (hMθ θ hθ i hi_le t) (hx_lip (k - i) (Nat.sub_le k i)) (abs_nonneg _)
          hMθ_pos.le
      have h2 :
          |iteratedDeriv i θ t - iteratedDeriv i θ s| *
              |iteratedDeriv (k - i) (limitingODE x₀ θ) s| ≤
            (max Mθ L₁ * |t - s|) * Mx :=
        mul_le_mul (hθ_lip i hi_le) (hMx θ hθ (k - i) ((Nat.sub_le k i).trans k.le_succ) s hs)
          (abs_nonneg _) (by positivity)
      calc (k.choose i : ℝ) *
            |iteratedDeriv i θ t *
                (iteratedDeriv (k - i) (limitingODE x₀ θ) t -
                  iteratedDeriv (k - i) (limitingODE x₀ θ) s) +
              (iteratedDeriv i θ t - iteratedDeriv i θ s) *
                iteratedDeriv (k - i) (limitingODE x₀ θ) s|
          ≤ (k.choose i : ℝ) * (Mθ * (Mx * |t - s|) + (max Mθ L₁ * |t - s|) * Mx) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (Nat.cast_nonneg _)
        _ = (k.choose i : ℝ) * (Mθ + max Mθ L₁) * Mx * |t - s| := by ring
    calc |∑ i ∈ Finset.range (k + 1),
            ((k.choose i : ℝ) * iteratedDeriv i θ t *
                iteratedDeriv (k - i) (limitingODE x₀ θ) t -
              (k.choose i : ℝ) * iteratedDeriv i θ s *
                iteratedDeriv (k - i) (limitingODE x₀ θ) s)|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |(k.choose i : ℝ) * iteratedDeriv i θ t *
                iteratedDeriv (k - i) (limitingODE x₀ θ) t -
              (k.choose i : ℝ) * iteratedDeriv i θ s *
                iteratedDeriv (k - i) (limitingODE x₀ θ) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mθ + max Mθ L₁) * Mx * |t - s| :=
          Finset.sum_le_sum hterm_lip
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Mθ + max Mθ L₁) * Mx * |t - s| := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = (2 : ℝ) ^ k * (Mθ + max Mθ L₁) * Mx * |t - s| := by
          have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hsum]
      _ ≤ M * |t - s| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Uniform derivative and Taylor remainder bounds of orders `k` and `k + 1` on `[0, T]` for
`multiplierFlux x₀ θ` across `θ ∈ IsInThetaClass (k + 1) L L₁`. -/
theorem exists_taylor_bound_multiplierFlux (k : ℕ) (x₀ T L L₁ : ℝ) :
    ∃ M > 0, ∀ θ : ℝ → ℝ, IsInThetaClass (k + 1) L L₁ θ →
      (∀ j ≤ k + 1, ∀ t ∈ Icc 0 T, |iteratedDeriv j (multiplierFlux x₀ θ) t| ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
        |multiplierFlux x₀ θ y -
            ∑ j ∈ Finset.range (k + 1),
              iteratedDeriv j (multiplierFlux x₀ θ) t * (y - t) ^ j / (Nat.factorial j : ℝ)| ≤
          (M / (Nat.factorial (k + 1) : ℝ)) * |y - t| ^ (k + 1) ∧
        |multiplierFlux x₀ θ y -
            ∑ j ∈ Finset.range (k + 2),
              iteratedDeriv j (multiplierFlux x₀ θ) t * (y - t) ^ j / (Nat.factorial j : ℝ)| ≤
          (M / (Nat.factorial (k + 1) : ℝ)) * |y - t| ^ (k + 2) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_lipschitz_iteratedDeriv_multiplierFlux (k + 1) x₀ T L L₁
  refine ⟨M, hM_pos, fun θ hθ ↦ ?_⟩
  have hcd := multiplierFlux_contDiff (x₀ := x₀) hθ
  refine ⟨(hM θ hθ).1, fun t ht y hy ↦ ⟨?_, ?_⟩⟩
  · exact abs_sub_taylor_of_contDiff_bound_on hcd
      (fun z hz ↦ (hM θ hθ).1 (k + 1) le_rfl z hz) ht hy
  · exact abs_sub_taylor_of_contDiff_lipschitz_on hcd (hM θ hθ).2 ht hy

end Papers.arxiv_2406_07889
