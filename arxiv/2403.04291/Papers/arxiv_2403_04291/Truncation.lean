module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Papers.arxiv_2403_04291.Continuous

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation Errors, Composite Trapezoidal Bounds, and Biased Reference Solutions

1D Taylor finite-difference bounds, 2D periodic composite trapezoidal quadrature estimates,
spatial truncation bounds for $\Delta_h$ and $\nabla_h^+ \cdot ((\mathcal{A} w)\nabla_h^- v)$,
biased reference solutions $(p_h, n_h, \phi_h)$ and scaling factors
$(\epsilon_p, \epsilon_n, \epsilon_\phi)$, uniform reference bounds, and Lemma 3.2 (local
truncation error estimates for CNFDP) from Section 2.2 (`\eqref{eq:ini}`) and Section 3.1
(`\eqref{eq:ref}`–`\eqref{eq:factor}`, `\eqref{eq:lc1}`–`\eqref{eq:lc5}`)
of `arXiv:2403.04291`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace Papers.arxiv_2403_04291

/-! ### 1. One-Dimensional Taylor Finite-Difference Bounds -/
section Taylor1D

private lemma iteratedDerivWithin_subset_eq {f : ℝ → ℝ} {s t : Set ℝ} {x : ℝ} {n : ℕ}
    (st : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ n f t)
    (hx : x ∈ s) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset st hs ht hf hx]
private lemma abs_sub_taylorWithinEval_le {f : ℝ → ℝ} {t : Set ℝ} {x₀ x M : ℝ} {n : ℕ}
    (ht : UniqueDiffOn ℝ t) (hsub : Set.uIcc x₀ x ⊆ t) (hf : ContDiffOn ℝ (n + 1) f t)
    (hM : ∀ y ∈ t, |iteratedDerivWithin (n + 1) f t y| ≤ M) :
    |f x - taylorWithinEval f n t x₀ x| ≤ M * |x - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x₀ = x
  · subst hx; simp [taylorWithinEval_self]
  · have hu := uniqueDiffOn_uIcc hx; have hfs := hf.mono hsub
    have hd : DifferentiableOn ℝ (iteratedDerivWithin n f (Set.uIcc x₀ x)) (Set.uIoo x₀ x) :=
      (hfs.differentiableOn_iteratedDerivWithin (by norm_cast; simp) hu).mono
        Set.Ioo_subset_Icc_self
    obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange hx hfs.of_succ hd
    have hpoly : taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = taylorWithinEval f n t x₀ x := by
      rw [taylor_within_apply, taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [iteratedDerivWithin_subset_eq hsub hu ht (hf.of_le (by exact_mod_cast hk'))
        Set.left_mem_uIcc]
    have hder := iteratedDerivWithin_subset_eq hsub hu ht hf (Set.Ioo_subset_Icc_self hξ)
    rw [← hpoly, heq, hder, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hM ξ (hsub (Set.Ioo_subset_Icc_self hξ))) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _)
private lemma taylor1_eq (f : ℝ → ℝ) (t : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 t x₀ x = f x₀ + (x - x₀) * derivWithin f t x₀ := by
  simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, smul_eq_mul]
private lemma taylor2_eq (f : ℝ → ℝ) (t : Set ℝ) (x₀ x : ℝ) : taylorWithinEval f 2 t x₀ x =
    f x₀ + (x - x₀) * derivWithin f t x₀ + (x - x₀) ^ 2 / 2 * iteratedDerivWithin 2 f t x₀ := by
  rw [taylorWithinEval_succ, taylor1_eq, smul_eq_mul]
  simp only [Nat.factorial, Nat.cast_one, mul_one]; ring
private lemma abs_taylor1_le {f : ℝ → ℝ} {t : Set ℝ} {x₀ x M : ℝ} (ht : UniqueDiffOn ℝ t)
    (hsub : Set.uIcc x₀ x ⊆ t) (hf : ContDiffOn ℝ 2 f t)
    (hM : ∀ y ∈ t, |iteratedDerivWithin 2 f t y| ≤ M) :
    |f x - (f x₀ + (x - x₀) * derivWithin f t x₀)| ≤ M * |x - x₀| ^ 2 / 2 := by
  have h := abs_sub_taylorWithinEval_le (n := 1) ht hsub hf hM
  rw [taylor1_eq] at h; exact h.trans_eq (by simp [Nat.factorial])
private lemma abs_combo_taylor1_le {f : ℝ → ℝ} {t : Set ℝ} {x₁ x₂ m a b M : ℝ}
    (ht : UniqueDiffOn ℝ t) (h1 : Set.uIcc m x₁ ⊆ t) (h2 : Set.uIcc m x₂ ⊆ t)
    (hf : ContDiffOn ℝ 2 f t) (hM : ∀ y ∈ t, |iteratedDerivWithin 2 f t y| ≤ M)
    (hab : a + b = 1) (hmom : a * (x₁ - m) + b * (x₂ - m) = 0) :
    |a * f x₁ + b * f x₂ - f m| ≤ (|a| * |x₁ - m| ^ 2 + |b| * |x₂ - m| ^ 2) * M / 2 := by
  have e1 := mul_le_mul_of_nonneg_left (abs_taylor1_le ht h1 hf hM) (abs_nonneg a)
  have e2 := mul_le_mul_of_nonneg_left (abs_taylor1_le ht h2 hf hM) (abs_nonneg b)
  rw [show a * f x₁ + b * f x₂ - f m = a * (f x₁ - (f m + (x₁ - m) * derivWithin f t m)) +
      b * (f x₂ - (f m + (x₂ - m) * derivWithin f t m)) by
    have := congrArg (· * f m) hab; have := congrArg (· * derivWithin f t m) hmom; linarith]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; linarith
private lemma abs_symmDiff_taylor2_le {f : ℝ → ℝ} {t : Set ℝ} {m δ M : ℝ}
    (ht : UniqueDiffOn ℝ t) (hp : Set.uIcc m (m + δ) ⊆ t) (hm : Set.uIcc m (m - δ) ⊆ t)
    (hδ : 0 < δ) (hf : ContDiffOn ℝ 3 f t) (hM : ∀ y ∈ t, |iteratedDerivWithin 3 f t y| ≤ M) :
    |(f (m + δ) - f (m - δ)) / (2 * δ) - derivWithin f t m| ≤ M * δ ^ 2 / 6 := by
  let R (s : ℝ) := f (m + s) -
    (f m + s * derivWithin f t m + s ^ 2 / 2 * iteratedDerivWithin 2 f t m)
  have hR : ∀ s, Set.uIcc m (m + s) ⊆ t → |R s| ≤ M * |s| ^ 3 / 6 := fun s hs ↦ by
    have h := abs_sub_taylorWithinEval_le (n := 2) ht hs hf hM
    rw [taylor2_eq, add_sub_cancel_left] at h; exact h.trans_eq (by simp [Nat.factorial])
  have ep := hR δ hp; have em := hR (-δ) (by simpa [sub_eq_add_neg] using hm)
  rw [abs_of_pos hδ] at ep; rw [abs_neg, abs_of_pos hδ] at em
  rw [show (f (m + δ) - f (m - δ)) / (2 * δ) - derivWithin f t m = (R δ - R (-δ)) / (2 * δ) by
      dsimp only [R]; rw [← sub_eq_add_neg]; field_simp [hδ.ne']; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]
  exact (abs_sub (R δ) (R (-δ))).trans
    (by linarith [show M * δ ^ 2 / 6 * (2 * δ) = M * δ ^ 3 / 3 by ring])
/-- Mean value inequality on `[0, T]` for `C¹` functions with bounded `derivWithin`. -/
theorem abs_sub_le_mul_of_derivWithin_bound {T M₁ t₁ t₂ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T)) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, |derivWithin f (Set.Icc 0 T) t| ≤ M₁) :
    |f t₂ - f t₁| ≤ M₁ * |t₂ - t₁| := by
  by_cases h12 : t₁ = t₂
  · subst h12; simp
  · have hT : 0 < T := by
      rcases lt_or_gt_of_ne h12 with h | h <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    simpa [taylor_within_zero_eval] using abs_sub_taylorWithinEval_le (n := 0) (uniqueDiffOn_Icc hT)
      (Set.uIcc_subset_Icc ht₁ ht₂) hf (fun y hy ↦ by simpa [iteratedDerivWithin_one] using hM y hy)
/-- Mean value inequality on `ℝ` for `C¹` functions with bounded `deriv`. -/
theorem abs_sub_le_mul_of_deriv_bound {M₁ x₁ x₂ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ x, |deriv f x| ≤ M₁) : |f x₂ - f x₁| ≤ M₁ * |x₂ - x₁| := by
  simpa [taylor_within_zero_eval] using abs_sub_taylorWithinEval_le (n := 0) (t := Set.univ)
    (x₀ := x₁) (x := x₂) uniqueDiffOn_univ (Set.subset_univ _) hf.contDiffOn
    (fun y _ ↦ by simpa [iteratedDerivWithin_one, derivWithin_univ] using hM y)
/-- Second-order centered averaging bound `|(f(x+h) + 2 f(x) + f(x-h))/4 - f(x)| ≤ M₂ h²/4`. -/
theorem abs_centerAvg_sub_le {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (x h : ℝ) :
    |(f (x + h) + 2 * f x + f (x - h)) / 4 - f x| ≤ M₂ * h ^ 2 / 4 := by
  have hc := abs_combo_taylor1_le (x₁ := x + h) (x₂ := x - h) (m := x) (a := 1 / 2) (b := 1 / 2)
    uniqueDiffOn_univ (Set.subset_univ _) (Set.subset_univ _) hf.contDiffOn
    (fun y _ ↦ by simpa [iteratedDerivWithin_univ] using hM y) (by norm_num) (by ring)
  rw [add_sub_cancel_left, sub_sub_cancel_left, sq_abs, sq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc
  rw [show (f (x + h) + 2 * f x + f (x - h)) / 4 - f x =
      ((1 / 2 : ℝ) * f (x + h) + (1 / 2) * f (x - h) - f x) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
/-- Uniform second-difference bound `|(f(x+h) - 2 f(x) + f(x-h))/h²| ≤ M₂` for `C²` functions. -/
theorem abs_centerDiff2_le_of_deriv2_bound {f : ℝ → ℝ} {M₂ h : ℝ} (hf : ContDiff ℝ 2 f)
    (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (x : ℝ) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2| ≤ M₂ := by
  have h1 := abs_centerAvg_sub_le hf hM x h
  rw [show (f (x + h) + 2 * f x + f (x - h)) / 4 - f x = (f (x + h) - 2 * f x + f (x - h)) / 4 by
    ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  rw [abs_div, abs_of_pos (pow_pos hh 2), div_le_iff₀ (pow_pos hh 2)]; linarith
/-- Centered first-difference truncation error `|(f(x+h) - f(x-h))/(2h) - f'(x)| ≤ M₃ h²/6`. -/
theorem abs_centerDiff1_sub_deriv_le {f : ℝ → ℝ} {M₃ h : ℝ} (hf : ContDiff ℝ 3 f)
    (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 3 f y| ≤ M₃) (x : ℝ) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ M₃ * h ^ 2 / 6 := by
  simpa [derivWithin_univ] using abs_symmDiff_taylor2_le (m := x) (δ := h) uniqueDiffOn_univ
    (Set.subset_univ _) (Set.subset_univ _) hh hf.contDiffOn
    (fun y _ ↦ by simpa [iteratedDerivWithin_univ] using hM y)
/-- Centered second-difference truncation error `|(f(x+h) - 2 f(x) + f(x-h))/h² - f''(x)|`. -/
theorem abs_centerDiff2_sub_deriv2_le {f : ℝ → ℝ} {M₄ h : ℝ} (hf : ContDiff ℝ 4 f)
    (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M₄) (x : ℝ) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ M₄ * h ^ 2 / 12 := by
  let R (s : ℝ) := f (x + s) - (f x + s * deriv f x + s ^ 2 / 2 * iteratedDeriv 2 f x +
    s ^ 3 / 6 * iteratedDeriv 3 f x)
  have hR : ∀ s, |R s| ≤ M₄ * |s| ^ 4 / 24 := fun s ↦ by
    have h1 := abs_sub_taylorWithinEval_le (n := 3) (t := Set.univ) (x₀ := x) (x := x + s)
      uniqueDiffOn_univ (Set.subset_univ _) hf.contDiffOn
      (fun z _ ↦ by simpa [iteratedDerivWithin_univ] using hM z)
    rw [taylorWithinEval_succ, taylor2_eq, smul_eq_mul, add_sub_cancel_left, derivWithin_univ,
      iteratedDerivWithin_univ, iteratedDerivWithin_univ] at h1
    norm_num [Nat.factorial] at h1; exact h1.trans_eq' (by dsimp only [R]; congr 1; ring)
  have hp := hR h; have hm := hR (-h); rw [abs_of_pos hh] at hp; rw [abs_neg, abs_of_pos hh] at hm
  rw [show (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x =
      (R h + R (-h)) / h ^ 2 by dsimp only [R]; rw [← sub_eq_add_neg]; field_simp [hh.ne']; ring,
    abs_div, abs_of_pos (pow_pos hh 2), div_le_iff₀ (pow_pos hh 2)]
  exact (abs_add_le (R h) (R (-h))).trans
    (by linarith [show M₄ * h ^ 2 / 12 * h ^ 2 = M₄ * h ^ 4 / 12 by ring])
/-- Forward difference error `|(f τ - f 0) / τ - derivWithin f (Icc 0 T) 0| ≤ M₂ * τ / 2`. -/
theorem abs_fwdDiff_sub_derivWithin_le {T M₂ τ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) t| ≤ M₂) :
    |(f τ - f 0) / τ - derivWithin f (Set.Icc 0 T) 0| ≤ M₂ * τ / 2 := by
  have hT : 0 < T := lt_of_lt_of_le hτ hτT
  have h := abs_taylor1_le (x₀ := 0) (x := τ) (uniqueDiffOn_Icc hT)
    (Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hτ.le, hτT⟩) hf hM; rw [sub_zero, abs_of_pos hτ] at h
  rw [show (f τ - f 0) / τ - derivWithin f (Set.Icc 0 T) 0 =
      (f τ - (f 0 + τ * derivWithin f (Set.Icc 0 T) 0)) / τ by field_simp [hτ.ne']; ring,
    abs_div, abs_of_pos hτ, div_le_iff₀ hτ]; exact h.trans_eq (by ring)
/-- Midpoint difference error `|(f(a+τ) - f(a))/τ - f'(a + τ/2)| ≤ M₃ * τ² / 24`. -/
theorem abs_midpointDiff_sub_derivWithin_le {T M₃ τ a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T)) (hτ : 0 < τ) (ha : a ∈ Set.Icc 0 T)
    (haτ : a + τ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 3 f (Set.Icc 0 T) t| ≤ M₃) :
    |(f (a + τ) - f a) / τ - derivWithin f (Set.Icc 0 T) (a + τ / 2)| ≤ M₃ * τ ^ 2 / 24 := by
  have hm : a + τ / 2 ∈ Set.Icc 0 T := ⟨by linarith [ha.1], by linarith [haτ.2]⟩
  have hp : a + τ / 2 + τ / 2 = a + τ := by ring
  have hq : a + τ / 2 - τ / 2 = a := by ring
  have h1 := abs_symmDiff_taylor2_le (m := a + τ / 2) (δ := τ / 2)
    (uniqueDiffOn_Icc (by linarith [ha.1, haτ.2])) (by rw [hp]; exact Set.uIcc_subset_Icc hm haτ)
    (by rw [hq]; exact Set.uIcc_subset_Icc hm ha) (half_pos hτ) hf hM
  rw [hp, hq, show 2 * (τ / 2) = τ by ring] at h1; exact h1.trans_eq (by ring)
/-- Midpoint averaging error `|(f(a+τ) + f(a))/2 - f(a + τ/2)| ≤ M₂ * τ² / 8`. -/
theorem abs_midpointAvg_sub_le {T M₂ τ a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) (hτ : 0 < τ) (ha : a ∈ Set.Icc 0 T)
    (haτ : a + τ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) t| ≤ M₂) :
    |(f (a + τ) + f a) / 2 - f (a + τ / 2)| ≤ M₂ * τ ^ 2 / 8 := by
  have hm : a + τ / 2 ∈ Set.Icc 0 T := ⟨by linarith [ha.1], by linarith [haτ.2]⟩
  have hc := abs_combo_taylor1_le (x₁ := a + τ) (x₂ := a) (m := a + τ / 2) (a := 1 / 2) (b := 1 / 2)
    (uniqueDiffOn_Icc (by linarith [ha.1, haτ.2])) (Set.uIcc_subset_Icc hm haτ)
    (Set.uIcc_subset_Icc hm ha) hf hM (by norm_num) (by ring)
  rw [show a + τ - (a + τ / 2) = τ / 2 by ring, show a - (a + τ / 2) = -(τ / 2) by ring,
    sq_abs, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc
  exact (hc.trans_eq' (by congr 1; ring)).trans_eq (by ring)
/-- Adams–Bashforth midpoint extrapolation error `|(3/2)f(a) - (1/2)f(a-τ) - f(a+τ/2)|`. -/
theorem abs_extrap_sub_midpoint_le {T M₂ τ a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) (hτ : 0 < τ) (ha₁ : a - τ ∈ Set.Icc 0 T)
    (ha₂ : a + τ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) t| ≤ M₂) :
    |(3 / 2 : ℝ) * f a - (1 / 2) * f (a - τ) - f (a + τ / 2)| ≤ (3 / 4) * M₂ * τ ^ 2 := by
  have ha : a ∈ Set.Icc 0 T := ⟨by linarith [ha₁.1], by linarith [ha₂.2]⟩
  have hm : a + τ / 2 ∈ Set.Icc 0 T := ⟨by linarith [ha₁.1], by linarith [ha₂.2]⟩
  have hc := abs_combo_taylor1_le (x₁ := a) (x₂ := a - τ) (m := a + τ / 2) (a := 3 / 2)
    (b := -(1 / 2)) (uniqueDiffOn_Icc (by linarith [ha₁.1, ha₂.2])) (Set.uIcc_subset_Icc hm ha)
    (Set.uIcc_subset_Icc hm ha₁) hf hM (by norm_num) (by ring)
  rw [show a - (a + τ / 2) = -(τ / 2) by ring, show a - τ - (a + τ / 2) = -(3 * τ / 2) by ring,
    sq_abs, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc
  exact (hc.trans_eq' (by congr 1; ring)).trans_eq (by ring)
end Taylor1D

/-! ### 2. 2D Periodic Composite Trapezoidal Rule and Spatial Operator Truncation -/

section PeriodicGridAndQuadrature
private lemma contDiff_sliceX {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (y : ℝ) :
    ContDiff ℝ k (fun x ↦ f (x, y)) := hf.comp (contDiff_id.prodMk contDiff_const)
private lemma contDiff_sliceY {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (x : ℝ) :
    ContDiff ℝ k (fun y ↦ f (x, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
private lemma partialT_zero_eq (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    partialT T 0 u t = u t := funext (partialT_zero T u t)
private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
private lemma abs_mul_scale {a b A B s : ℝ} (ha : |a| ≤ A * s) (hb : |b| ≤ B) :
    |a * b| ≤ (A * B) * s := (abs_mul_le_mul ha hb).trans_eq (by ring)
private lemma abs_mul_abs_scale {a b A B s : ℝ} (ha : |a| ≤ A * s) (hb : |b| ≤ B) :
    |a| * |b| ≤ (A * B) * s := by rw [← abs_mul]; exact abs_mul_scale ha hb
private lemma abs_list_sum_le : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: t => (abs_add_le a t.sum).trans (add_le_add le_rfl (abs_list_sum_le t))
private lemma add_le_mul_add {a b C x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ C) (hb : b ≤ C) :
    a * x + b * y ≤ C * (x + y) := by
  have := mul_le_mul_of_nonneg_right ha hx; have := mul_le_mul_of_nonneg_right hb hy; linarith
private lemma zmod_add_one_val_mul_meshSize (L : ℝ) (N : ℕ) [NeZero N] (i : ZMod N) :
    ((i + 1).val : ℝ) * meshSize L N = (i.val : ℝ) * meshSize L N + meshSize L N ∨
      ((i + 1).val : ℝ) * meshSize L N + L = (i.val : ℝ) * meshSize L N + meshSize L N := by
  have hi : i.val < N := ZMod.val_lt i
  have hval : (i + 1).val = (i.val + 1) % N := by
    rw [← ZMod.val_natCast (n := N), Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  by_cases hlt : i.val + 1 < N
  · left; rw [hval, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · right; have heq : i.val + 1 = N := by omega
    rw [hval, heq, Nat.mod_self, Nat.cast_zero, zero_mul, zero_add]
    calc L = (N : ℝ) * meshSize L N := (natCast_mul_meshSize L N).symm
      _ = ((i.val + 1 : ℕ) : ℝ) * meshSize L N := by rw [heq]
      _ = (i.val : ℝ) * meshSize L N + meshSize L N := by push_cast; ring
private lemma periodic_shift_add_one (a L : ℝ) (N : ℕ) [NeZero N] {g : ℝ → ℝ}
    (hg : ∀ x, g (x + L) = g x) (i : ZMod N) : g (a + ((i + 1).val : ℝ) * meshSize L N) =
      g (a + (i.val : ℝ) * meshSize L N + meshSize L N) := by
  rcases zmod_add_one_val_mul_meshSize L N i with h | h
  · rw [h, add_assoc]
  · rw [← hg (a + ((i + 1).val : ℝ) * meshSize L N), add_assoc, h, add_assoc]
private lemma periodic_shift_sub_one (a L : ℝ) (N : ℕ) [NeZero N] {g : ℝ → ℝ}
    (hg : ∀ x, g (x + L) = g x) (i : ZMod N) : g (a + ((i - 1).val : ℝ) * meshSize L N) =
      g (a + (i.val : ℝ) * meshSize L N - meshSize L N) := by
  have h := zmod_add_one_val_mul_meshSize L N (i - 1); rw [sub_add_cancel] at h
  rcases h with h | h
  · congr 1; linarith
  · rw [show a + ((i - 1).val : ℝ) * meshSize L N =
      (a + (i.val : ℝ) * meshSize L N - meshSize L N) + L by linarith, hg]
section Shifts
variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
/-- Shifting the `x`-index by `+1` on `interpGrid` shifts `x` by `+h` for bi-periodic `f`. -/
theorem interpGrid_shift_add_x (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    interpGrid aₗ bₗ L N f (p.1, p.2 + 1) =
      f ((gridPoint aₗ bₗ L N p).1 + meshSize L N, (gridPoint aₗ bₗ L N p).2) :=
  periodic_shift_add_one aₗ L N (g := fun x ↦ f (x, (gridPoint aₗ bₗ L N p).2))
    (fun x ↦ hf.1 (x, _)) p.2
/-- Shifting the `x`-index by `-1` on `interpGrid` shifts `x` by `-h` for bi-periodic `f`. -/
theorem interpGrid_shift_sub_x (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    interpGrid aₗ bₗ L N f (p.1, p.2 - 1) =
      f ((gridPoint aₗ bₗ L N p).1 - meshSize L N, (gridPoint aₗ bₗ L N p).2) :=
  periodic_shift_sub_one aₗ L N (g := fun x ↦ f (x, (gridPoint aₗ bₗ L N p).2))
    (fun x ↦ hf.1 (x, _)) p.2
/-- Shifting the `y`-index by `+1` on `interpGrid` shifts `y` by `+h` for bi-periodic `f`. -/
theorem interpGrid_shift_add_y (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    interpGrid aₗ bₗ L N f (p.1 + 1, p.2) =
      f ((gridPoint aₗ bₗ L N p).1, (gridPoint aₗ bₗ L N p).2 + meshSize L N) :=
  periodic_shift_add_one bₗ L N (g := fun y ↦ f ((gridPoint aₗ bₗ L N p).1, y))
    (fun y ↦ hf.2 (_, y)) p.1
/-- Shifting the `y`-index by `-1` on `interpGrid` shifts `y` by `-h` for bi-periodic `f`. -/
theorem interpGrid_shift_sub_y (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    interpGrid aₗ bₗ L N f (p.1 - 1, p.2) =
      f ((gridPoint aₗ bₗ L N p).1, (gridPoint aₗ bₗ L N p).2 - meshSize L N) :=
  periodic_shift_sub_one bₗ L N (g := fun y ↦ f ((gridPoint aₗ bₗ L N p).1, y))
    (fun y ↦ hf.2 (_, y)) p.1
end Shifts
private lemma compositeTrapezoidal_periodic_eq_sum_zmod (a L : ℝ) (N : ℕ) [NeZero N]
    {g : ℝ → ℝ} (hg : g (a + L) = g a) : intervalIntegral.compositeTrapezoidal g a (a + L) N =
      meshSize L N * ∑ i : ZMod N, g (a + (i.val : ℝ) * meshSize L N) := by
  have hstep : intervalIntegral.trapezoidalStep a (a + L) N = meshSize L N := by
    rw [intervalIntegral.trapezoidalStep_def, add_sub_cancel_left, meshSize_def]
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g a (a + L) (NeZero.ne N),
    hstep, hg, show (g a + g a) / 2 = g (a + ((0 : ℕ) : ℝ) * meshSize L N) by simp]
  simp_rw [intervalIntegral.trapezoidalNode_def, hstep]; congr 1
  have hsum : g (a + ((0 : ℕ) : ℝ) * meshSize L N) +
      ∑ k ∈ Finset.Ico 1 N, g (a + (k : ℝ) * meshSize L N) =
      ∑ k ∈ Finset.range N, g (a + (k : ℝ) * meshSize L N) := by
    rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := NeZero.pos N; omega, Finset.sum_insert (by simp)]
  rw [hsum]; exact Finset.sum_bij (fun k _ ↦ (k : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ h1 k₂ h2 h ↦ by
      have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h1),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp h2)] at hv)
    (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩)
    (fun k hk ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)])
private lemma abs_integral_sub_compositeTrapezoidal_of_contDiff {a L M : ℝ} {N : ℕ} [NeZero N]
    {g : ℝ → ℝ} (hL : 0 < L) (hg : ContDiff ℝ 2 g) (hM : ∀ x, |iteratedDeriv 2 g x| ≤ M) :
    |(∫ x in a..(a + L), g x) - intervalIntegral.compositeTrapezoidal g a (a + L) N| ≤
      (L / 12) * M * (meshSize L N) ^ 2 := by
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  exact (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le (by linarith : a ≤ a + L)
    (NeZero.pos N) (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt) (fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hg1.differentiable (by simp) x).hasDerivAt)
    ((hg.continuous_iteratedDeriv' 2).intervalIntegrable a (a + L)) (fun x _ ↦ hM x)).trans_eq
    (by rw [add_sub_cancel_left, meshSize_def]; ring)
/-- 2D periodic composite trapezoidal quadrature error bound for `C²` bi-periodic functions. -/
theorem abs_squareIntegral_sub_l2Inner_interpGrid_le {aₗ bₗ L Mxx Myy : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 2 f) (hper : IsBiPeriodic L f)
    (hMxx : ∀ q, |partialX 2 f q| ≤ Mxx) (hMyy : ∀ q, |partialY 2 f q| ≤ Myy) :
    |squareIntegral aₗ bₗ L f - l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N)| ≤
      (L ^ 2 / 12) * (Mxx + Myy) * (meshSize L N) ^ 2 := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  let Ix : ℝ → ℝ := fun y ↦ ∫ x in aₗ..(aₗ + L), f (x, y)
  let Tx : ℝ → ℝ := fun y ↦ meshSize L N * ∑ i : ZMod N, f (aₗ + (i.val : ℝ) * meshSize L N, y)
  have hl2 : l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N) = meshSize L N * ∑ i : ZMod N,
      intervalIntegral.compositeTrapezoidal (fun y ↦ f (aₗ + (i.val : ℝ) * meshSize L N, y))
        bₗ (bₗ + L) N := by
    rw [l2Inner_def, dotProduct]
    simp only [interpGrid_apply, constOne_apply, mul_one, gridPoint_def, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; simp_rw [compositeTrapezoidal_periodic_eq_sum_zmod bₗ L N
      (g := fun y ↦ f (aₗ + (_ : ℝ) * meshSize L N, y)) (hper.2 (_, bₗ)), ← Finset.mul_sum]; ring
  have hIntTx : ∫ y in bₗ..(bₗ + L), Tx y =
      meshSize L N * ∑ i : ZMod N, ∫ y in bₗ..(bₗ + L), f (aₗ + (i.val : ℝ) * meshSize L N, y) := by
    simp only [Tx, intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_finsetSum fun i _ ↦
      (contDiff_sliceY hf _).continuous.intervalIntegrable bₗ (bₗ + L)
  have hIx_c : Continuous Ix := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ f (x, y)) (hf.continuous.comp (continuous_snd.prodMk continuous_fst)) _ _
  have hTx_c : Continuous Tx :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ (contDiff_sliceY hf _).continuous)
  have h1 : |(∫ y in bₗ..(bₗ + L), Ix y) - ∫ y in bₗ..(bₗ + L), Tx y| ≤
      (L ^ 2 / 12) * Mxx * (meshSize L N) ^ 2 := by
    rw [← intervalIntegral.integral_sub (hIx_c.intervalIntegrable _ _)
      (hTx_c.intervalIntegrable _ _)]
    calc |∫ y in bₗ..(bₗ + L), (Ix y - Tx y)| ≤ ∫ y in bₗ..(bₗ + L), |Ix y - Tx y| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _y in bₗ..(bₗ + L), ((L / 12) * Mxx * (meshSize L N) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hIx_c.sub hTx_c).abs.intervalIntegrable _ _) intervalIntegrable_const fun y _ ↦ by
              rw [show Tx y = intervalIntegral.compositeTrapezoidal (fun x ↦ f (x, y)) aₗ (aₗ + L) N
                from (compositeTrapezoidal_periodic_eq_sum_zmod aₗ L N
                  (g := fun x ↦ f (x, y)) (hper.1 (aₗ, y))).symm]
              exact abs_integral_sub_compositeTrapezoidal_of_contDiff hL (contDiff_sliceX hf y)
                (fun x ↦ hMxx (x, y))
      _ = (L ^ 2 / 12) * Mxx * (meshSize L N) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]; ring
  have h2 : |(∫ y in bₗ..(bₗ + L), Tx y) - l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N)| ≤
      (L ^ 2 / 12) * Myy * (meshSize L N) ^ 2 := by
    rw [hIntTx, hl2, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hh]
    calc meshSize L N * |∑ i : ZMod N, ((∫ y in bₗ..(bₗ + L), f (aₗ + i.val * meshSize L N, y)) -
            intervalIntegral.compositeTrapezoidal (fun y ↦ f (aₗ + i.val * meshSize L N, y))
              bₗ (bₗ + L) N)|
        ≤ meshSize L N * ∑ _i : ZMod N, ((L / 12) * Myy * (meshSize L N) ^ 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
            fun i _ ↦ abs_integral_sub_compositeTrapezoidal_of_contDiff hL (contDiff_sliceY hf _)
              (fun y ↦ hMyy (_, y)))) hh.le
      _ = (L ^ 2 / 12) * Myy * (meshSize L N) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          rw [← mul_assoc, mul_comm (meshSize L N) (N : ℝ), natCast_mul_meshSize]; ring
  rw [show squareIntegral aₗ bₗ L f - l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N) =
      ((∫ y in bₗ..(bₗ + L), Ix y) - ∫ y in bₗ..(bₗ + L), Tx y) +
      ((∫ y in bₗ..(bₗ + L), Tx y) - l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N)) by
    rw [squareIntegral_def]; ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
private lemma partialX_linear_comb {k : ℕ} {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (q : ℝ × ℝ) :
    partialX k (fun y ↦ a * f y + b * g y) q = a * partialX k f q + b * partialX k g q := by
  rw [partialX_def, iteratedDeriv_fun_add (contDiff_const.mul (contDiff_sliceX hf q.2)).contDiffAt
    (contDiff_const.mul (contDiff_sliceX hg q.2)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]; rfl
private lemma partialY_linear_comb {k : ℕ} {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (q : ℝ × ℝ) :
    partialY k (fun y ↦ a * f y + b * g y) q = a * partialY k f q + b * partialY k g q := by
  rw [partialY_def, iteratedDeriv_fun_add (contDiff_const.mul (contDiff_sliceY hf q.1)).contDiffAt
    (contDiff_const.mul (contDiff_sliceY hg q.1)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]; rfl
private lemma abs_partialX2_sub_le {L T M t₁ t₂ : ℝ} {u : ℝ → ℝ × ℝ → ℝ} (hT : 0 < T)
    (hu : IsPeriodicTimeSpaceSmooth L T 1 2 u) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, ∀ q, |partialX 2 (partialT T 1 u t) q| ≤ M) (q : ℝ × ℝ) :
    |partialX 2 (u t₂) q - partialX 2 (u t₁) q| ≤ M * |t₂ - t₁| :=
  abs_sub_le_mul_of_derivWithin_bound (f := fun t ↦ partialX 2 (u t) q)
    ((hu.contDiffOn_partialX (a := 2) le_rfl q).of_le (by norm_num)) ht₁ ht₂ fun s hs ↦ by
      rw [← iteratedDerivWithin_one, hu.iteratedDerivWithin_partialX_eq hT le_rfl le_rfl hs q]
      exact hM s hs q
private lemma abs_partialY2_sub_le {L T M t₁ t₂ : ℝ} {u : ℝ → ℝ × ℝ → ℝ} (hT : 0 < T)
    (hu : IsPeriodicTimeSpaceSmooth L T 1 2 u) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hM : ∀ t ∈ Set.Icc 0 T, ∀ q, |partialY 2 (partialT T 1 u t) q| ≤ M) (q : ℝ × ℝ) :
    |partialY 2 (u t₂) q - partialY 2 (u t₁) q| ≤ M * |t₂ - t₁| :=
  abs_sub_le_mul_of_derivWithin_bound (f := fun t ↦ partialY 2 (u t) q)
    ((hu.contDiffOn_partialY (b := 2) le_rfl q).of_le (by norm_num)) ht₁ ht₂ fun s hs ↦ by
      rw [← iteratedDerivWithin_one, hu.iteratedDerivWithin_partialY_eq hT le_rfl le_rfl hs q]
      exact hM s hs q
/-- Discrete mass time-increment bound `|⟨I_h u(t₂), 1⟩ - ⟨I_h u(t₁), 1⟩| ≤ C |t₂ - t₁| h²`
for `C¹([0, T]; C²_p)` functions with constant continuous mass. -/
theorem abs_l2Inner_interpGrid_sub_le_of_const_mass {aₗ bₗ L T Mxxt Myyt : ℝ} {N : ℕ} [NeZero N]
    {u : ℝ → ℝ × ℝ → ℝ} (hL : 0 < L) (hT : 0 < T) (hu : IsPeriodicTimeSpaceSmooth L T 1 2 u)
    (hmass : ∀ t ∈ Set.Icc 0 T, squareIntegral aₗ bₗ L (u t) = squareIntegral aₗ bₗ L (u 0))
    (hMxx : ∀ t ∈ Set.Icc 0 T, ∀ q, |partialX 2 (partialT T 1 u t) q| ≤ Mxxt)
    (hMyy : ∀ t ∈ Set.Icc 0 T, ∀ q, |partialY 2 (partialT T 1 u t) q| ≤ Myyt)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    |l2Inner L N (interpGrid aₗ bₗ L N (u t₂)) (constOne N) -
        l2Inner L N (interpGrid aₗ bₗ L N (u t₁)) (constOne N)| ≤
      (L ^ 2 / 12) * (Mxxt + Myyt) * |t₂ - t₁| * (meshSize L N) ^ 2 := by
  let f : ℝ × ℝ → ℝ := fun q ↦ u t₂ q - u t₁ q
  have hsq : squareIntegral aₗ bₗ L f = 0 := by
    rw [squareIntegral_sub aₗ bₗ L (hu.contDiff_eval ht₂).continuous
      (hu.contDiff_eval ht₁).continuous, hmass t₂ ht₂, hmass t₁ ht₁, sub_self]
  have hper : IsBiPeriodic L f := by
    rw [show f = fun q ↦ (1 : ℝ) * u t₂ q + (-1 : ℝ) * u t₁ q from funext fun _ ↦ by ring]
    exact ((hu.1 t₂ ht₂).const_mul 1).add ((hu.1 t₁ ht₁).const_mul (-1))
  have hMxx' : ∀ q, |partialX 2 f q| ≤ Mxxt * |t₂ - t₁| := fun q ↦ by
    rw [show partialX 2 f q = partialX 2 (u t₂) q - partialX 2 (u t₁) q from iteratedDeriv_fun_sub
      (contDiff_sliceX (hu.contDiff_eval ht₂) q.2).contDiffAt
      (contDiff_sliceX (hu.contDiff_eval ht₁) q.2).contDiffAt]
    exact abs_partialX2_sub_le hT hu ht₁ ht₂ hMxx q
  have hMyy' : ∀ q, |partialY 2 f q| ≤ Myyt * |t₂ - t₁| := fun q ↦ by
    rw [show partialY 2 f q = partialY 2 (u t₂) q - partialY 2 (u t₁) q from iteratedDeriv_fun_sub
      (contDiff_sliceY (hu.contDiff_eval ht₂) q.1).contDiffAt
      (contDiff_sliceY (hu.contDiff_eval ht₁) q.1).contDiffAt]
    exact abs_partialY2_sub_le hT hu ht₁ ht₂ hMyy q
  have hq := abs_squareIntegral_sub_l2Inner_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    ((hu.contDiff_eval ht₂).sub (hu.contDiff_eval ht₁)) hper hMxx' hMyy'
  rw [hsq, show interpGrid aₗ bₗ L N f = interpGrid aₗ bₗ L N (u t₂) -
    interpGrid aₗ bₗ L N (u t₁) from rfl, l2Inner_sub_left, zero_sub, abs_neg] at hq
  exact hq.trans_eq (by ring)
private lemma diffFwdX_diffBwdX_interpGrid_apply {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    let q := gridPoint aₗ bₗ L N p; let h := meshSize L N
    diffFwdX L N (diffBwdX L N (interpGrid aₗ bₗ L N f)) p =
      (f (q.1 + h, q.2) - 2 * f q + f (q.1 - h, q.2)) / h ^ 2 := by
  dsimp only; rw [diffFwdX_apply, diffBwdX_apply, diffBwdX_apply, add_sub_cancel_right,
    interpGrid_shift_add_x hf, interpGrid_shift_sub_x hf, interpGrid_apply, div_eq_inv_mul, sq,
    mul_inv]; ring
private lemma diffFwdY_diffBwdY_interpGrid_apply {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f) (p : ZMod N × ZMod N) :
    let q := gridPoint aₗ bₗ L N p; let h := meshSize L N
    diffFwdY L N (diffBwdY L N (interpGrid aₗ bₗ L N f)) p =
      (f (q.1, q.2 + h) - 2 * f q + f (q.1, q.2 - h)) / h ^ 2 := by
  dsimp only; rw [diffFwdY_apply, diffBwdY_apply, diffBwdY_apply, add_sub_cancel_right,
    interpGrid_shift_add_y hf, interpGrid_shift_sub_y hf, interpGrid_apply, div_eq_inv_mul, sq,
    mul_inv]; ring
/-- Pointwise 2D discrete Laplacian truncation error for `C⁴` bi-periodic functions. -/
theorem abs_laplacianH_interpGrid_sub_le {aₗ bₗ L Mx4 My4 : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 4 f) (hper : IsBiPeriodic L f)
    (hMx4 : ∀ q, |partialX 4 f q| ≤ Mx4) (hMy4 : ∀ q, |partialY 4 f q| ≤ My4)
    (p : ZMod N × ZMod N) :
    |laplacianH L N (interpGrid aₗ bₗ L N f) p - laplacian2D f (gridPoint aₗ bₗ L N p)| ≤
      ((Mx4 + My4) / 12) * (meshSize L N) ^ 2 := by
  have hh : 0 < meshSize L N := meshSize_pos hL; set q := gridPoint aₗ bₗ L N p
  have hx := abs_centerDiff2_sub_deriv2_le (contDiff_sliceX hf q.2) hh (fun x ↦ hMx4 (x, q.2)) q.1
  have hy := abs_centerDiff2_sub_deriv2_le (contDiff_sliceY hf q.1) hh (fun y ↦ hMy4 (q.1, y)) q.2
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, Pi.add_apply, diffFwdX_diffBwdX_interpGrid_apply hper,
    diffFwdY_diffBwdY_interpGrid_apply hper, laplacian2D_def, partialX_def, partialY_def,
    show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
private lemma abs_mul_sub_mul_le {a a₀ b b₀ A B₀ Ea Eb : ℝ}
    (ha : |a| ≤ A) (hb₀ : |b₀| ≤ B₀) (hea : |a - a₀| ≤ Ea) (heb : |b - b₀| ≤ Eb) :
    |a * b - a₀ * b₀| ≤ Ea * B₀ + A * Eb := by
  rw [show a * b - a₀ * b₀ = (a - a₀) * b₀ + a * (b - b₀) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_mul_le_mul hea hb₀) (abs_mul_le_mul ha heb))
private lemma abs_avg4_le {w : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x h : ℝ) :
    |(w (x + h) + 2 * w x + w (x - h)) / 4| ≤ M := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; have h2 := abs_add_le (w (x + h)) (2 * w x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith [abs_add_le (w (x + h) + 2 * w x) (w (x - h)), hM (x + h), hM x, hM (x - h)]
private lemma abs_centerDiff1_le {v : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hv : ContDiff ℝ 1 v)
    (hM : ∀ x, |deriv v x| ≤ M) (x : ℝ) : |(v (x + h) - v (x - h)) / (2 * h)| ≤ M := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * h)]
  have h1 := abs_sub_le_mul_of_deriv_bound hv hM (x₁ := x - h) (x₂ := x + h)
  rwa [show x + h - (x - h) = 2 * h by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)] at h1
private noncomputable def fdDiv1D (w v : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (((w (x + h) + w x) / 2) * ((v (x + h) - v x) / h) -
    ((w x + w (x - h)) / 2) * ((v x - v (x - h)) / h)) / h
private lemma fdDiv1D_eq_split {w v : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (x : ℝ) : fdDiv1D w v h x =
    ((w (x + h) + 2 * w x + w (x - h)) / 4) * ((v (x + h) - 2 * v x + v (x - h)) / h ^ 2) +
    ((v (x + h) - v (x - h)) / (2 * h)) * ((w (x + h) - w (x - h)) / (2 * h)) := by
  unfold fdDiv1D; field_simp [hh]; ring
private lemma abs_fdDiv1D_sub_le {w v : ℝ → ℝ} {Mw Mv h : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 3 w)
    (hv : ContDiff ℝ 4 v) (hMw : ∀ k ≤ 3, ∀ x, |iteratedDeriv k w x| ≤ Mw)
    (hMv : ∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k v x| ≤ Mv) (x : ℝ) :
    |fdDiv1D w v h x - (deriv w x * deriv v x + w x * iteratedDeriv 2 v x)| ≤
      (2 / 3) * Mw * Mv * h ^ 2 := by
  rw [fdDiv1D_eq_split hh.ne', show ∀ a b c d e f g : ℝ, a * b + c * d - (e * f + g) =
      (a * b - g) + (c * d - f * e) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_mul_sub_mul_le (abs_avg4_le (fun y ↦ by simpa using hMw 0 (by omega) y) x h)
      (hMv 2 (by omega) (by omega) x)
      (abs_centerAvg_sub_le (hw.of_le (by norm_num)) (hMw 2 (by omega)) x h)
      (abs_centerDiff2_sub_deriv2_le hv hh (hMv 4 (by omega) le_rfl) x))
    (abs_mul_sub_mul_le (abs_centerDiff1_le hh (hv.of_le (by norm_num))
        (fun y ↦ by simpa [iteratedDeriv_one] using hMv 1 le_rfl (by omega) y) x)
      (by simpa [iteratedDeriv_one] using hMw 1 (by omega) x)
      (abs_centerDiff1_sub_deriv_le (hv.of_le (by norm_num)) hh (hMv 3 (by omega) (by omega)) x)
      (abs_centerDiff1_sub_deriv_le hw hh (hMw 3 le_rfl) x))).trans_eq (by ring))
private lemma abs_fdDiv1D_le {w v : ℝ → ℝ} {Mw Mv h : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 1 w)
    (hv : ContDiff ℝ 2 v) (hMw : ∀ k ≤ 1, ∀ x, |iteratedDeriv k w x| ≤ Mw)
    (hMv : ∀ k, 1 ≤ k → k ≤ 2 → ∀ x, |iteratedDeriv k v x| ≤ Mv) (x : ℝ) :
    |fdDiv1D w v h x| ≤ 2 * Mw * Mv := by
  rw [fdDiv1D_eq_split hh.ne']; exact (abs_add_le _ _).trans ((add_le_add
    (abs_mul_le_mul (abs_avg4_le (fun y ↦ by simpa using hMw 0 (by omega) y) x h)
      (abs_centerDiff2_le_of_deriv2_bound hv hh (hMv 2 (by omega) le_rfl) x))
    (abs_mul_le_mul (abs_centerDiff1_le hh (hv.of_le one_le_two)
        (fun y ↦ by simpa [iteratedDeriv_one] using hMv 1 le_rfl (by omega) y) x)
      (abs_centerDiff1_le hh hw
        (fun y ↦ by simpa [iteratedDeriv_one] using hMw 1 le_rfl y) x))).trans_eq (by ring))
private lemma divAvgGrad_interpGrid_apply {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hw : IsBiPeriodic L w) (hv : IsBiPeriodic L v) (p : ZMod N × ZMod N) :
    let q := gridPoint aₗ bₗ L N p; let h := meshSize L N
    divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v) p =
      fdDiv1D (fun x ↦ w (x, q.2)) (fun x ↦ v (x, q.2)) h q.1 +
      fdDiv1D (fun y ↦ w (q.1, y)) (fun y ↦ v (q.1, y)) h q.2 := by
  dsimp only [fdDiv1D]; rw [divAvgGrad_def, Pi.add_apply, diffFwdX_apply, diffFwdY_apply]
  simp only [avgX_apply, avgY_apply, diffBwdX_apply, diffBwdY_apply, add_sub_cancel_right,
    interpGrid_shift_add_x hw, interpGrid_shift_sub_x hw, interpGrid_shift_add_y hw,
    interpGrid_shift_sub_y hw, interpGrid_shift_add_x hv, interpGrid_shift_sub_x hv,
    interpGrid_shift_add_y hv, interpGrid_shift_sub_y hv, interpGrid_apply, div_eq_inv_mul]
/-- Pointwise 2D truncation error for `divAvgGrad` on `C³_p` weight and `C⁴_p` potential. -/
theorem abs_divAvgGrad_interpGrid_sub_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 4 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ k ≤ 3, ∀ q, |partialX k w q| ≤ Mw ∧ |partialY k w q| ≤ Mw)
    (hMv : ∀ k, 1 ≤ k → k ≤ 4 → ∀ q, |partialX k v q| ≤ Mv ∧ |partialY k v q| ≤ Mv)
    (p : ZMod N × ZMod N) : |divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v) p -
        divGrad2D w v (gridPoint aₗ bₗ L N p)| ≤ (4 / 3) * Mw * Mv * (meshSize L N) ^ 2 := by
  have hh : 0 < meshSize L N := meshSize_pos hL; set q := gridPoint aₗ bₗ L N p
  have hx := abs_fdDiv1D_sub_le hh (contDiff_sliceX hw q.2) (contDiff_sliceX hv q.2)
    (fun k hk x ↦ (hMw k hk (x, q.2)).1) (fun k h1 h2 x ↦ (hMv k h1 h2 (x, q.2)).1) q.1
  have hy := abs_fdDiv1D_sub_le hh (contDiff_sliceY hw q.1) (contDiff_sliceY hv q.1)
    (fun k hk y ↦ (hMw k hk (q.1, y)).2) (fun k h1 h2 y ↦ (hMv k h1 h2 (q.1, y)).2) q.2
  rw [divAvgGrad_interpGrid_apply hw_per hv_per,
    divGrad2D_eq_expanded (hw.of_le (by norm_num)) (hv.of_le (by norm_num)),
    laplacian2D_def, partialX_one, partialX_one, partialY_one, partialY_one, partialX_def,
    partialY_def, show ∀ a b c d e f g : ℝ, a + b - (c + d + e * (f + g)) =
      (a - (c + e * f)) + (b - (d + e * g)) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
/-- Uniform pointwise bound `|divAvgGrad (I_h w) (I_h v) p| ≤ 4 Mw Mv` (`C¹_p` `w`, `C²_p` `v`). -/
theorem abs_divAvgGrad_interpGrid_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 2 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ k ≤ 1, ∀ q, |partialX k w q| ≤ Mw ∧ |partialY k w q| ≤ Mw)
    (hMv : ∀ k, 1 ≤ k → k ≤ 2 → ∀ q, |partialX k v q| ≤ Mv ∧ |partialY k v q| ≤ Mv)
    (p : ZMod N × ZMod N) :
    |divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v) p| ≤ 4 * Mw * Mv := by
  have hh : 0 < meshSize L N := meshSize_pos hL; set q := gridPoint aₗ bₗ L N p
  have hx := abs_fdDiv1D_le hh (contDiff_sliceX hw q.2) (contDiff_sliceX hv q.2)
    (fun k hk x ↦ (hMw k hk (x, q.2)).1) (fun k h1 h2 x ↦ (hMv k h1 h2 (x, q.2)).1) q.1
  have hy := abs_fdDiv1D_le hh (contDiff_sliceY hw q.1) (contDiff_sliceY hv q.1)
    (fun k hk y ↦ (hMw k hk (q.1, y)).2) (fun k h1 h2 y ↦ (hMv k h1 h2 (q.1, y)).2) q.2
  rw [divAvgGrad_interpGrid_apply hw_per hv_per]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
end PeriodicGridAndQuadrature

/-! ### 3. Biased Reference Solutions, Scaling Factors, and Uniform Reference Bounds -/

section BiasedReference
private def SmoothBound (T : ℝ) (kt ks : ℕ) (u : ℝ → ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ m ≤ kt, ∀ j ≤ ks, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
    |partialX j (partialT T m u t) q| ≤ M ∧ |partialY j (partialT T m u t) q| ≤ M
private lemma SmoothBound.eval {T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ} {M : ℝ}
    (h : SmoothBound T kt ks u M) {j : ℕ} (hj : j ≤ ks) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (q : ℝ × ℝ) : |partialX j (u t) q| ≤ M ∧ |partialY j (u t) q| ≤ M := by
  rw [← partialT_zero_eq T u t]; exact h 0 (Nat.zero_le _) j hj t ht q
private lemma SmoothBound.abs_le {T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ} {M : ℝ}
    (h : SmoothBound T kt ks u M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) : |u t q| ≤ M := by
  simpa only [partialX_zero] using (h.eval (Nat.zero_le ks) ht q).1
private lemma exists_smoothBound {L T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) :
    ∃ M ≥ 0, SmoothBound T kt ks u M := by
  classical
  let b (p : ℕ × ℕ) : ℝ := if h : p.1 ≤ kt ∧ p.2 ≤ ks then
    (hu.exists_bound_partialX hL h.1 h.2).choose + (hu.exists_bound_partialY hL h.1 h.2).choose
    else 0
  let S : Finset (ℕ × ℕ) := Finset.range (kt + 1) ×ˢ Finset.range (ks + 1)
  have hnn : ∀ p ∈ S, 0 ≤ b p := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    simp only [b, hm, hk, and_self, ↓reduceDIte]
    exact add_nonneg (hu.exists_bound_partialX hL hm hk).choose_spec.1
      (hu.exists_bound_partialY hL hm hk).choose_spec.1
  refine ⟨∑ p ∈ S, b p, Finset.sum_nonneg hnn, fun m hm k hk t ht q ↦ ?_⟩
  have hle := Finset.single_le_sum (a := (m, k)) hnn (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩)
  have hx := (hu.exists_bound_partialX hL hm hk).choose_spec
  have hy := (hu.exists_bound_partialY hL hm hk).choose_spec
  simp only [b, hm, hk, and_self, ↓reduceDIte] at hle
  exact ⟨(hx.2 t ht q).trans (by linarith [hy.1]), (hy.2 t ht q).trans (by linarith [hx.1])⟩
private lemma lInfNorm_le_of_forall {N : ℕ} [NeZero N] {u : GridFun N} {C : ℝ}
    (h : ∀ q, |u q| ≤ C) : lInfNorm N u ≤ C := Finset.sup'_le _ _ fun q _ ↦ h q
section RefDefs
variable (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N]
/-- Compatible discrete initial mass (`\eqref{eq:ini}`). -/
noncomputable def initMass (p₀ n₀ : ℝ × ℝ → ℝ) : ℝ :=
  max (l2Inner L N (interpGrid aₗ bₗ L N p₀) (constOne N))
    (l2Inner L N (interpGrid aₗ bₗ L N n₀) (constOne N))
/-- Mass-correction scaling factor $\epsilon_p(t)$ (`\eqref{eq:ref}`). -/
noncomputable def epsP (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (initMass aₗ bₗ L N (p 0) (n 0) - l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N)) /
    l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N)
/-- Mass-correction scaling factor $\epsilon_n(t)$ (`\eqref{eq:ref}`). -/
noncomputable def epsN (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (initMass aₗ bₗ L N (p 0) (n 0) - l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N)) /
    l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N)
/-- Mean-removal shift $\epsilon_\phi(t) = L^{-2}\langle I_h \phi(t), 1\rangle$. -/
noncomputable def epsPhi (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  l2Inner L N (interpGrid aₗ bₗ L N (φ t)) (constOne N) / L ^ 2
/-- Biased reference positive ion density $p_h(t) = (1 + \epsilon_p(t)) I_h p(t)$. -/
noncomputable def refP (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : GridFun N :=
  (1 + epsP aₗ bₗ L N p n t) • interpGrid aₗ bₗ L N (p t)
/-- Biased reference negative ion density $n_h(t) = (1 + \epsilon_n(t)) I_h n(t)$. -/
noncomputable def refN (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : GridFun N :=
  (1 + epsN aₗ bₗ L N p n t) • interpGrid aₗ bₗ L N (n t)
/-- Mean-zero reference potential $\phi_h(t) = I_h \phi(t) - \epsilon_\phi(t) \cdot 1$. -/
noncomputable def refPhi (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : GridFun N :=
  interpGrid aₗ bₗ L N (φ t) - epsPhi aₗ bₗ L N φ t • constOne N
theorem refP_def (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    refP aₗ bₗ L N p n t = (1 + epsP aₗ bₗ L N p n t) • interpGrid aₗ bₗ L N (p t) := rfl
theorem refN_def (p n : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    refN aₗ bₗ L N p n t = (1 + epsN aₗ bₗ L N p n t) • interpGrid aₗ bₗ L N (n t) := rfl
theorem refPhi_def (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    refPhi aₗ bₗ L N φ t = interpGrid aₗ bₗ L N (φ t) - epsPhi aₗ bₗ L N φ t • constOne N := rfl
/-- The discrete Laplacian ignores the constant shift in `refPhi`. -/
theorem laplacianH_refPhi (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    laplacianH L N (refPhi aₗ bₗ L N φ t) = laplacianH L N (interpGrid aₗ bₗ L N (φ t)) := by
  rw [refPhi, laplacianH_sub, laplacianH_smul,
    show laplacianH L N (constOne N) = 0 from laplacianH_const L N 1, smul_zero, sub_zero]
/-- Backward `x`-difference ignores the constant shift in `refPhi`. -/
theorem diffBwdX_refPhi (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    diffBwdX L N (refPhi aₗ bₗ L N φ t) = diffBwdX L N (interpGrid aₗ bₗ L N (φ t)) := by
  rw [refPhi, diffBwdX_sub, diffBwdX_smul,
    show diffBwdX L N (constOne N) = 0 from diffBwdX_const L N 1, smul_zero, sub_zero]
/-- Backward `y`-difference ignores the constant shift in `refPhi`. -/
theorem diffBwdY_refPhi (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    diffBwdY L N (refPhi aₗ bₗ L N φ t) = diffBwdY L N (interpGrid aₗ bₗ L N (φ t)) := by
  rw [refPhi, diffBwdY_sub, diffBwdY_smul,
    show diffBwdY L N (constOne N) = 0 from diffBwdY_const L N 1, smul_zero, sub_zero]
/-- Variable-coefficient divergence ignores the constant shift in `refPhi`. -/
theorem divAvgGrad_refPhi (w : GridFun N) (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    divAvgGrad L N w (refPhi aₗ bₗ L N φ t) = divAvgGrad L N w (interpGrid aₗ bₗ L N (φ t)) := by
  rw [divAvgGrad_def, divAvgGrad_def, diffBwdX_refPhi, diffBwdY_refPhi]
end RefDefs
/-- Second-order Adams–Bashforth extrapolation $\frac{3}{2} u^k - \frac{1}{2} u^{k-1}$. -/
noncomputable def extrapGrid {N : ℕ} (uPrev uCurr : GridFun N) : GridFun N :=
  (3 / 2 : ℝ) • uCurr - (1 / 2 : ℝ) • uPrev
section RefProps
variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {p n φ : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
/-- Simplification `1 + epsP t = M₀ / ⟨I_h p(t), 1⟩` when `⟨I_h p(t), 1⟩ ≠ 0`. -/
theorem one_add_epsP_eq (hp : l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N) ≠ 0) :
    1 + epsP aₗ bₗ L N p n t =
      initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N) := by
  rw [epsP]; field_simp [hp]; ring
/-- Simplification `1 + epsN t = M₀ / ⟨I_h n(t), 1⟩` when `⟨I_h n(t), 1⟩ ≠ 0`. -/
theorem one_add_epsN_eq (hn : l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N) ≠ 0) :
    1 + epsN aₗ bₗ L N p n t =
      initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N) := by
  rw [epsN]; field_simp [hn]; ring
/-- Exact discrete mass conservation `⟨p_h(t), 1⟩ = M₀` for `refP`. -/
theorem refP_mass (hp : l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N) ≠ 0) :
    l2Inner L N (refP aₗ bₗ L N p n t) (constOne N) = initMass aₗ bₗ L N (p 0) (n 0) := by
  rw [refP, l2Inner_smul_left, one_add_epsP_eq hp, div_mul_cancel₀ _ hp]
/-- Exact discrete mass conservation `⟨n_h(t), 1⟩ = M₀` for `refN`. -/
theorem refN_mass (hn : l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N) ≠ 0) :
    l2Inner L N (refN aₗ bₗ L N p n t) (constOne N) = initMass aₗ bₗ L N (p 0) (n 0) := by
  rw [refN, l2Inner_smul_left, one_add_epsN_eq hn, div_mul_cancel₀ _ hn]
/-- The reference potential `refPhi` lies in the mean-zero subspace `X₀`. -/
theorem refPhi_isMeanZero (hL : 0 < L) (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    IsMeanZero (refPhi aₗ bₗ L N φ t) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, refPhi, l2Inner_sub_left, l2Inner_smul_left,
    l2Inner_constOne_constOne, epsPhi, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne'), sub_self]
/-- Pointwise nonnegativity of `refP` when `1 + epsP ≥ 0` and `p t ≥ 0`. -/
theorem refP_nonneg (h1 : 0 ≤ 1 + epsP aₗ bₗ L N p n t) (hp : ∀ q, 0 ≤ p t q)
    (q : ZMod N × ZMod N) : 0 ≤ refP aₗ bₗ L N p n t q := mul_nonneg h1 (hp _)
/-- Pointwise nonnegativity of `refN` when `1 + epsN ≥ 0` and `n t ≥ 0`. -/
theorem refN_nonneg (h1 : 0 ≤ 1 + epsN aₗ bₗ L N p n t) (hn : ∀ q, 0 ≤ n t q)
    (q : ZMod N × ZMod N) : 0 ≤ refN aₗ bₗ L N p n t q := mul_nonneg h1 (hn _)
end RefProps
/-- Variable-coefficient divergence ignores the constant shift in extrapolated `refPhi`. -/
theorem divAvgGrad_extrapGrid_refPhi (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (w : GridFun N)
    (φ : ℝ → ℝ × ℝ → ℝ) (t₁ t₂ : ℝ) :
    divAvgGrad L N w (extrapGrid (refPhi aₗ bₗ L N φ t₁) (refPhi aₗ bₗ L N φ t₂)) =
      divAvgGrad L N w
        (extrapGrid (interpGrid aₗ bₗ L N (φ t₁)) (interpGrid aₗ bₗ L N (φ t₂))) := by
  rw [extrapGrid, extrapGrid, divAvgGrad_sub_right, divAvgGrad_sub_right, divAvgGrad_smul_right,
    divAvgGrad_smul_right, divAvgGrad_smul_right, divAvgGrad_smul_right, divAvgGrad_refPhi,
    divAvgGrad_refPhi]
/-- Scaling factor estimates `\eqref{eq:factor}`: positivity of discrete masses and `O(h²)` /
`O(|t₂ - t₁| h²)` bounds on `epsP`, `epsN`, `epsPhi` for sufficiently small `h < h₁`. -/
theorem exists_factor_bounds {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 1 2 p) (hn : IsPeriodicTimeSpaceSmooth L T 1 2 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ) :
    ∃ h₁ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ →
      (0 < initMass aₗ bₗ L N (p 0) (n 0)) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N) ∧
        0 < l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N) ∧
        0 ≤ 1 + epsP aₗ bₗ L N p n t ∧ 0 ≤ 1 + epsN aₗ bₗ L N p n t ∧
        |epsP aₗ bₗ L N p n t| + |epsN aₗ bₗ L N p n t| + |epsPhi aₗ bₗ L N φ t| ≤
          C * (meshSize L N) ^ 2) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |epsP aₗ bₗ L N p n t₂ - epsP aₗ bₗ L N p n t₁| +
        |epsN aₗ bₗ L N p n t₂ - epsN aₗ bₗ L N p n t₁| ≤ C * |t₂ - t₁| * (meshSize L N) ^ 2) := by
  obtain ⟨Mp, hMp, hbp⟩ := exists_smoothBound hp hL
  obtain ⟨Mn, hMn, hbn⟩ := exists_smoothBound hn hL
  obtain ⟨Mφ, hMφ, hbφ⟩ := exists_smoothBound hφ hL
  set m := squareIntegral aₗ bₗ L (p 0); have hm : 0 < m := hsol.2.1.1
  set K := (L ^ 2 / 6) * (Mp + Mn + Mφ + 1); have hK : 0 < K := by positivity
  set h₁ := Real.sqrt (m / (2 * K)); set C := max (8 * K / m + K / L ^ 2) (12 * K / m)
  refine ⟨h₁, Real.sqrt_pos.mpr (by positivity), C,
    lt_of_lt_of_le (by positivity : 0 < 12 * K / m) (le_max_right _ _), fun N _ hhlt ↦ ?_⟩
  set h := meshSize L N; have hh : 0 < h := meshSize_pos hL
  let mass (f : ℝ × ℝ → ℝ) := l2Inner L N (interpGrid aₗ bₗ L N f) (constOne N)
  set M₀ := initMass aₗ bₗ L N (p 0) (n 0)
  have hKh2 : K * h ^ 2 < m / 2 := by
    have hsq : h ^ 2 < m / (2 * K) := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m / (2 * K))]; nlinarith
    exact (mul_lt_mul_of_pos_left hsq hK).trans_eq (by field_simp [hK.ne'])
  have hquad : ∀ u Mu, IsPeriodicTimeSpaceSmooth L T 1 2 u → SmoothBound T 1 2 u Mu →
      Mu ≤ Mp + Mn + Mφ + 1 → ∀ t ∈ Set.Icc 0 T,
      |squareIntegral aₗ bₗ L (u t) - mass (u t)| ≤ K * h ^ 2 := fun u Mu hu hbu hle t ht ↦
    (abs_squareIntegral_sub_l2Inner_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
      (hu.contDiff_eval ht) (hu.1 t ht) (fun q ↦ (hbu.eval le_rfl ht q).1)
      (fun q ↦ (hbu.eval le_rfl ht q).2)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith [sq_nonneg L]) (sq_nonneg _))
  have hPerr : ∀ t ∈ Set.Icc 0 T, |m - mass (p t)| ≤ K * h ^ 2 := fun t ht ↦ by
    simpa only [hsol.mass_conservation_p hp hφ ht] using hquad p Mp hp hbp (by linarith) t ht
  have hNerr : ∀ t ∈ Set.Icc 0 T, |m - mass (n t)| ≤ K * h ^ 2 := fun t ht ↦ by
    simpa only [hsol.mass_conservation_n hn hφ ht, ← hsol.2.1.2] using
      hquad n Mn hn hbn (by linarith) t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hM0_err : |M₀ - m| ≤ K * h ^ 2 := by
    have h1 := abs_le.mp (hPerr 0 h0); have h2 := abs_le.mp (hNerr 0 h0)
    exact abs_le.mpr ⟨le_trans (by linarith [h1.2]) (sub_le_sub_right (le_max_left _ _) m),
      sub_le_iff_le_add'.mpr (max_le (by linarith [h1.1]) (by linarith [h2.1]))⟩
  have hM0_hi : M₀ < 3 * m / 2 := by linarith [(abs_le.mp hM0_err).2]
  have hM0_pos : 0 < M₀ := by linarith [(abs_le.mp hM0_err).1]
  have hPlo : ∀ t ∈ Set.Icc 0 T, m / 2 < mass (p t) :=
    fun t ht ↦ by linarith [(abs_le.mp (hPerr t ht)).2]
  have hNlo : ∀ t ∈ Set.Icc 0 T, m / 2 < mass (n t) :=
    fun t ht ↦ by linarith [(abs_le.mp (hNerr t ht)).2]
  have heps : ∀ I, m / 2 < I → |m - I| ≤ K * h ^ 2 → |(M₀ - I) / I| ≤ (4 * K / m) * h ^ 2 :=
    fun I hI hIe ↦ by
      have hIp : 0 < I := by linarith
      have hnum : |M₀ - I| ≤ 2 * K * h ^ 2 := by
        rw [show M₀ - I = (M₀ - m) + (m - I) by ring]; exact (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_of_pos hIp, div_le_iff₀ hIp]
      exact hnum.trans ((le_of_eq (by field_simp [hm.ne']; ring)).trans
        (mul_le_mul_of_nonneg_left hI.le (by positivity)))
  refine ⟨hM0_pos, fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · have hp_p : 0 < mass (p t) := by linarith [hPlo t ht]
    have hn_p : 0 < mass (n t) := by linarith [hNlo t ht]
    have hePhi : |epsPhi aₗ bₗ L N φ t| ≤ (K / L ^ 2) * h ^ 2 := by
      have hq := hquad φ Mφ hφ hbφ (by linarith) t ht; rw [hsol.2.2.1 t ht, zero_sub, abs_neg] at hq
      rw [epsPhi, abs_div, abs_of_pos (pow_pos hL 2), div_le_iff₀ (pow_pos hL 2)]
      exact hq.trans_eq (by field_simp [hL.ne'])
    refine ⟨hp_p, hn_p, by rw [one_add_epsP_eq hp_p.ne']; exact div_nonneg hM0_pos.le hp_p.le,
      by rw [one_add_epsN_eq hn_p.ne']; exact div_nonneg hM0_pos.le hn_p.le,
      (add_le_add (add_le_add (heps _ (hPlo t ht) (hPerr t ht)) (heps _ (hNlo t ht) (hNerr t ht)))
        hePhi).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sq_nonneg _)))⟩
  · have hdiff : ∀ u Mu, IsPeriodicTimeSpaceSmooth L T 1 2 u → SmoothBound T 1 2 u Mu →
        (∀ t ∈ Set.Icc 0 T, squareIntegral aₗ bₗ L (u t) = squareIntegral aₗ bₗ L (u 0)) →
        Mu ≤ Mp + Mn + Mφ + 1 → m / 2 < mass (u t₁) → m / 2 < mass (u t₂) →
        |(M₀ - mass (u t₂)) / mass (u t₂) - (M₀ - mass (u t₁)) / mass (u t₁)| ≤
          (6 * K / m) * |t₂ - t₁| * h ^ 2 := fun u Mu hu hbu hms hle hI1 hI2 ↦ by
      have hI1p : 0 < mass (u t₁) := by linarith
      have hI2p : 0 < mass (u t₂) := by linarith
      have hIdiff : |mass (u t₂) - mass (u t₁)| ≤ K * |t₂ - t₁| * h ^ 2 :=
        (abs_l2Inner_interpGrid_sub_le_of_const_mass (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hT hu hms
          (fun s hs q ↦ (hbu 1 le_rfl 2 le_rfl s hs q).1)
          (fun s hs q ↦ (hbu 1 le_rfl 2 le_rfl s hs q).2) ht₁ ht₂).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [K]; nlinarith [sq_nonneg L]) (abs_nonneg _)) (sq_nonneg _))
      rw [show (M₀ - mass (u t₂)) / mass (u t₂) - (M₀ - mass (u t₁)) / mass (u t₁) =
          -(M₀ * (mass (u t₂) - mass (u t₁)) / (mass (u t₁) * mass (u t₂))) by
        field_simp [hI1p.ne', hI2p.ne']; ring, abs_neg, abs_div, abs_mul, abs_of_pos hM0_pos,
        abs_of_pos (mul_pos hI1p hI2p), div_le_iff₀ (mul_pos hI1p hI2p)]
      exact (mul_le_mul hM0_hi.le hIdiff (abs_nonneg _) (by positivity)).trans
        ((le_of_eq (by field_simp [hm.ne']; ring)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hI1.le hI2.le (by positivity) hI1p.le) (by positivity)))
    exact (add_le_add (hdiff p Mp hp hbp (fun s hs ↦ hsol.mass_conservation_p hp hφ hs)
        (by linarith) (hPlo t₁ ht₁) (hPlo t₂ ht₂))
      (hdiff n Mn hn hbn (fun s hs ↦ hsol.mass_conservation_n hn hφ hs) (by linarith)
        (hNlo t₁ ht₁) (hNlo t₂ ht₂))).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) (sq_nonneg _)))
private lemma gradLInfNorm_interpGrid_le {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hper : IsBiPeriodic L f) (hM0 : 0 ≤ M)
    (hM : ∀ q, |partialX 1 f q| ≤ M ∧ |partialY 1 f q| ≤ M) :
    gradLInfNorm L N (interpGrid aₗ bₗ L N f) ≤ 2 * M := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  have h1d : ∀ {g : ℝ → ℝ} (x : ℝ), ContDiff ℝ 1 g → (∀ y, |deriv g y| ≤ M) →
      |(meshSize L N)⁻¹ * (g x - g (x - meshSize L N))| ≤ M := fun x hg hMg ↦ by
    rw [← div_eq_inv_mul, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    simpa [sub_sub_cancel, abs_of_pos hh] using abs_sub_le_mul_of_deriv_bound hg hMg
      (x₁ := x - meshSize L N) (x₂ := x)
  refine Finset.sup'_le _ _ fun p _ ↦ ?_; set q := gridPoint aₗ bₗ L N p
  have hdx : |diffBwdX L N (interpGrid aₗ bₗ L N f) p| ≤ M := by
    rw [diffBwdX_apply, interpGrid_apply, interpGrid_shift_sub_x hper]
    exact h1d q.1 (contDiff_sliceX hf q.2) fun x ↦ by simpa [partialX_one] using (hM (x, q.2)).1
  have hdy : |diffBwdY L N (interpGrid aₗ bₗ L N f) p| ≤ M := by
    rw [diffBwdY_apply, interpGrid_apply, interpGrid_shift_sub_y hper]
    exact h1d q.2 (contDiff_sliceY hf q.1) fun y ↦ by simpa [partialY_one] using (hM (q.1, y)).2
  rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * M)]; exact Real.sqrt_le_sqrt (by
    nlinarith [sq_abs (diffBwdX L N (interpGrid aₗ bₗ L N f) p),
      sq_abs (diffBwdY L N (interpGrid aₗ bₗ L N f) p),
      pow_le_pow_left₀ (abs_nonneg _) hdx 2, pow_le_pow_left₀ (abs_nonneg _) hdy 2])
/-- Uniform discrete $W^{1,\infty}$ and $W^{2,\infty}$ bounds on $(p_h(t), n_h(t), \phi_h(t))$. -/
theorem exists_ref_h2_inf_bounds {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 1 2 p) (hn : IsPeriodicTimeSpaceSmooth L T 1 2 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ) :
    ∃ h₁ > 0, ∃ B₂ > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ → ∀ t ∈ Set.Icc 0 T,
      lInfNorm N (refP aₗ bₗ L N p n t) + gradLInfNorm L N (refP aₗ bₗ L N p n t) +
        lInfNorm N (refN aₗ bₗ L N p n t) + gradLInfNorm L N (refN aₗ bₗ L N p n t) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ t) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ t))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ t))) ≤ B₂ := by
  obtain ⟨h₁, hh₁, C, hC, hfac⟩ := exists_factor_bounds hL hT hsol hp hn hφ
  obtain ⟨Mp, hMp, hbp⟩ := exists_smoothBound hp hL
  obtain ⟨Mn, hMn, hbn⟩ := exists_smoothBound hn hL
  obtain ⟨Mφ, hMφ, hbφ⟩ := exists_smoothBound hφ hL; set S := 1 + C * h₁ ^ 2
  refine ⟨h₁, hh₁, 3 * S * (Mp + Mn) + 4 * Mφ + 1, by positivity, fun N _ hhlt t ht ↦ ?_⟩
  have hh : 0 < meshSize L N := meshSize_pos hL; have hft := (hfac N hhlt).2.1 t ht
  have hch : C * (meshSize L N) ^ 2 ≤ C * h₁ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
  have hsmul : ∀ (c Mu : ℝ) (u : ℝ → ℝ × ℝ → ℝ), |c| ≤ S → 0 ≤ Mu →
      IsPeriodicTimeSpaceSmooth L T 1 2 u → SmoothBound T 1 2 u Mu →
      lInfNorm N (c • interpGrid aₗ bₗ L N (u t)) +
        gradLInfNorm L N (c • interpGrid aₗ bₗ L N (u t)) ≤ 3 * S * Mu :=
    fun c Mu u hc hMu hu hbu ↦ by
      rw [lInfNorm_smul, gradLInfNorm_smul]
      linarith [mul_le_mul hc (lInfNorm_le_of_forall (N := N) (u := interpGrid aₗ bₗ L N (u t))
          fun q ↦ hbu.abs_le ht (gridPoint aₗ bₗ L N q)) (lInfNorm_nonneg _ _) (by positivity),
        mul_le_mul hc (gradLInfNorm_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
          ((hu.contDiff_eval ht).of_le one_le_two) (hu.1 t ht) hMu (hbu.eval (by omega) ht))
          (gradLInfNorm_nonneg L N (interpGrid aₗ bₗ L N (u t))) (by positivity)]
  have h1e : ∀ e, |e| ≤ C * (meshSize L N) ^ 2 → |1 + e| ≤ S := fun e he ↦
    (abs_add_le 1 e).trans (by rw [abs_one]; linarith)
  have hφ1 : gradLInfNorm L N (refPhi aₗ bₗ L N φ t) ≤ 2 * Mφ := by
    rw [gradLInfNorm_def]; simp_rw [diffBwdX_refPhi, diffBwdY_refPhi]
    exact gradLInfNorm_interpGrid_le hL ((hφ.contDiff_eval ht).of_le one_le_two) (hφ.1 t ht) hMφ
      (hbφ.eval (by omega) ht)
  have hφxx : lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ t))) ≤ Mφ := by
    rw [diffBwdX_refPhi]; exact lInfNorm_le_of_forall fun q ↦ by
      rw [diffFwdX_diffBwdX_interpGrid_apply (hφ.1 t ht)]
      exact abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceX (hφ.contDiff_eval ht) _) hh
        (fun x ↦ (hbφ.eval le_rfl ht (x, _)).1) _
  have hφyy : lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ t))) ≤ Mφ := by
    rw [diffBwdY_refPhi]; exact lInfNorm_le_of_forall fun q ↦ by
      rw [diffFwdY_diffBwdY_interpGrid_apply (hφ.1 t ht)]
      exact abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceY (hφ.contDiff_eval ht) _) hh
        (fun y ↦ (hbφ.eval le_rfl ht (_, y)).2) _
  have h1p : |1 + epsP aₗ bₗ L N p n t| ≤ S := h1e _ (by
    linarith [hft.2.2.2.2, abs_nonneg (epsN aₗ bₗ L N p n t), abs_nonneg (epsPhi aₗ bₗ L N φ t)])
  have h1n : |1 + epsN aₗ bₗ L N p n t| ≤ S := h1e _ (by
    linarith [hft.2.2.2.2, abs_nonneg (epsP aₗ bₗ L N p n t), abs_nonneg (epsPhi aₗ bₗ L N φ t)])
  rw [refP, refN]; linarith [hsmul _ Mp p h1p hMp hp hbp, hsmul _ Mn n h1n hMn hn hbn]
/-- Uniform $L^\infty$ bound on $(p_h(t), n_h(t), \nabla_h^- \phi_h(t))$. -/
theorem exists_ref_inf_bounds {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 1 2 p) (hn : IsPeriodicTimeSpaceSmooth L T 1 2 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ) :
    ∃ h₁ > 0, ∃ B > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ → ∀ t ∈ Set.Icc 0 T,
      lInfNorm N (refP aₗ bₗ L N p n t) + lInfNorm N (refN aₗ bₗ L N p n t) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ t) ≤ B := by
  obtain ⟨h₁, hh₁, B₂, hB₂, hb⟩ := exists_ref_h2_inf_bounds hL hT hsol hp hn hφ
  exact ⟨h₁, hh₁, B₂, hB₂, fun N _ hhlt t ht ↦ by
    linarith [hb N hhlt t ht, gradLInfNorm_nonneg L N (refP aₗ bₗ L N p n t),
      gradLInfNorm_nonneg L N (refN aₗ bₗ L N p n t),
      lInfNorm_nonneg N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ t))),
      lInfNorm_nonneg N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ t)))]⟩
end BiasedReference
/-! ### 4. Local Truncation Errors and Lemma 3.2 -/
section LocalTruncation
section TruncDefs
variable (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N]
/-- Poisson local truncation error $R_\phi(t) = -\Delta_h \phi_h(t) - p_h(t) + n_h(t)$. -/
noncomputable def truncPhi (p n φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : GridFun N :=
  -laplacianH L N (refPhi aₗ bₗ L N φ t) - refP aₗ bₗ L N p n t + refN aₗ bₗ L N p n t
/-- First-step positive-ion local truncation error $R_p^0$ (`\eqref{eq:lc2}`). -/
noncomputable def truncP0 (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) : GridFun N :=
  τ⁻¹ • (refP aₗ bₗ L N p n τ - refP aₗ bₗ L N p n 0) - laplacianH L N (refP aₗ bₗ L N p n τ) -
    divAvgGrad L N (refP aₗ bₗ L N p n 0) (refPhi aₗ bₗ L N φ 0)
/-- First-step negative-ion local truncation error $R_n^0$ (`\eqref{eq:lc3}`). -/
noncomputable def truncN0 (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) : GridFun N :=
  τ⁻¹ • (refN aₗ bₗ L N p n τ - refN aₗ bₗ L N p n 0) - laplacianH L N (refN aₗ bₗ L N p n τ) +
    divAvgGrad L N (refN aₗ bₗ L N p n 0) (refPhi aₗ bₗ L N φ 0)
/-- General-step positive-ion local truncation error $R_p^k$ (`\eqref{eq:lc4}`). -/
noncomputable def truncP (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : GridFun N :=
  τ⁻¹ • (refP aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) - refP aₗ bₗ L N p n ((k : ℝ) * τ)) -
    (1 / 2 : ℝ) • laplacianH L N (refP aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) +
      refP aₗ bₗ L N p n ((k : ℝ) * τ)) -
    divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
      (refP aₗ bₗ L N p n ((k : ℝ) * τ))) (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
      (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)))
/-- General-step negative-ion local truncation error $R_n^k$ (`\eqref{eq:lc5}`). -/
noncomputable def truncN (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : GridFun N :=
  τ⁻¹ • (refN aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) - refN aₗ bₗ L N p n ((k : ℝ) * τ)) -
    (1 / 2 : ℝ) • laplacianH L N (refN aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) +
      refN aₗ bₗ L N p n ((k : ℝ) * τ)) +
    divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
      (refN aₗ bₗ L N p n ((k : ℝ) * τ))) (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
      (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)))
theorem truncPhi_def (p n φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : truncPhi aₗ bₗ L N p n φ t =
    -laplacianH L N (refPhi aₗ bₗ L N φ t) - refP aₗ bₗ L N p n t + refN aₗ bₗ L N p n t := rfl
theorem truncP0_def (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) : truncP0 aₗ bₗ L N τ p n φ =
    τ⁻¹ • (refP aₗ bₗ L N p n τ - refP aₗ bₗ L N p n 0) - laplacianH L N (refP aₗ bₗ L N p n τ) -
      divAvgGrad L N (refP aₗ bₗ L N p n 0) (refPhi aₗ bₗ L N φ 0) := rfl
theorem truncN0_def (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) : truncN0 aₗ bₗ L N τ p n φ =
    τ⁻¹ • (refN aₗ bₗ L N p n τ - refN aₗ bₗ L N p n 0) - laplacianH L N (refN aₗ bₗ L N p n τ) +
      divAvgGrad L N (refN aₗ bₗ L N p n 0) (refPhi aₗ bₗ L N φ 0) := rfl
theorem truncP_def (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : truncP aₗ bₗ L N τ p n φ k =
    τ⁻¹ • (refP aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) - refP aₗ bₗ L N p n ((k : ℝ) * τ)) -
      (1 / 2 : ℝ) • laplacianH L N (refP aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) +
        refP aₗ bₗ L N p n ((k : ℝ) * τ)) -
      divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
        (refP aₗ bₗ L N p n ((k : ℝ) * τ)))
        (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
          (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) := rfl
theorem truncN_def (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : truncN aₗ bₗ L N τ p n φ k =
    τ⁻¹ • (refN aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) - refN aₗ bₗ L N p n ((k : ℝ) * τ)) -
      (1 / 2 : ℝ) • laplacianH L N (refN aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) +
        refN aₗ bₗ L N p n ((k : ℝ) * τ)) +
      divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
        (refN aₗ bₗ L N p n ((k : ℝ) * τ)))
        (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
          (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) := rfl
end TruncDefs
/-- The Poisson local truncation error `truncPhi` has zero discrete mean. -/
theorem isMeanZero_truncPhi {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    {p n φ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (hp : l2Inner L N (interpGrid aₗ bₗ L N (p t)) (constOne N) ≠ 0)
    (hn : l2Inner L N (interpGrid aₗ bₗ L N (n t)) (constOne N) ≠ 0) :
    IsMeanZero (truncPhi aₗ bₗ L N p n φ t) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, truncPhi, l2Inner_add_left, l2Inner_sub_left,
    l2Inner_neg_left, l2Inner_laplacianH_constOne, refP_mass hp, refN_mass hn]; ring
private noncomputable def extrapFn (u : ℝ → ℝ × ℝ → ℝ) (tCurr tPrev : ℝ) : ℝ × ℝ → ℝ :=
  fun q ↦ (3 / 2 : ℝ) * u tCurr q + (-(1 / 2 : ℝ)) * u tPrev q
private lemma extrapFn_bounds {L T M tCurr tPrev : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u) (hbu : SmoothBound T 3 4 u M)
    (htC : tCurr ∈ Set.Icc 0 T) (htP : tPrev ∈ Set.Icc 0 T) :
    ContDiff ℝ 4 (extrapFn u tCurr tPrev) ∧ IsBiPeriodic L (extrapFn u tCurr tPrev) ∧
      ∀ j ≤ 4, ∀ y, |partialX j (extrapFn u tCurr tPrev) y| ≤ 2 * M ∧
        |partialY j (extrapFn u tCurr tPrev) y| ≤ 2 * M := by
  refine ⟨(contDiff_const.mul (hu.contDiff_eval htC)).add
      (contDiff_const.mul (hu.contDiff_eval htP)),
    ((hu.1 tCurr htC).const_mul _).add ((hu.1 tPrev htP).const_mul _), fun j hj y ↦ ?_⟩
  unfold extrapFn
  rw [partialX_linear_comb ((hu.contDiff_eval htC).of_le (by exact_mod_cast hj))
      ((hu.contDiff_eval htP).of_le (by exact_mod_cast hj)),
    partialY_linear_comb ((hu.contDiff_eval htC).of_le (by exact_mod_cast hj))
      ((hu.contDiff_eval htP).of_le (by exact_mod_cast hj))]
  constructor <;> refine (abs_add_le _ _).trans ?_ <;>
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] <;>
    linarith [(hbu.eval hj htC y).1, (hbu.eval hj htC y).2,
      (hbu.eval hj htP y).1, (hbu.eval hj htP y).2]
private lemma abs_laplacianH_interpGrid_le {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 2 f) (hper : IsBiPeriodic L f)
    (hM : ∀ q, |partialX 2 f q| ≤ M ∧ |partialY 2 f q| ≤ M) (p : ZMod N × ZMod N) :
    |laplacianH L N (interpGrid aₗ bₗ L N f) p| ≤ 2 * M := by
  have hh : 0 < meshSize L N := meshSize_pos hL; set q := gridPoint aₗ bₗ L N p
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, Pi.add_apply, diffFwdX_diffBwdX_interpGrid_apply hper,
    diffFwdY_diffBwdY_interpGrid_apply hper]
  exact (abs_add_le _ _).trans (by
    linarith [abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceX hf q.2) hh
        (fun x ↦ (hM (x, q.2)).1) q.1,
      abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceY hf q.1) hh (fun y ↦ (hM (q.1, y)).2) q.2])
private lemma abs_timeDiff_div_le {L T τ t₁ t₂ M : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hτ : 0 < τ) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hsub : |t₂ - t₁| = τ)
    (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u) (hbu : SmoothBound T 3 4 u M) (x : ℝ × ℝ) :
    |(u t₂ x - u t₁ x) / τ| ≤ M := by
  rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  simpa [hsub] using abs_sub_le_mul_of_derivWithin_bound (f := fun s ↦ u s x)
    ((hu.contDiffOn_eval x).of_le (by norm_num)) ht₁ ht₂ fun s hs ↦ by
      simpa [partialT_one] using (hbu 1 (by omega) 0 (by omega) s hs x).1
private lemma abs_eps_diff_div_le {τ t₁ t₂ Cfac h : ℝ} {ε : ℝ → ℝ} (hτ : 0 < τ)
    (hsub : |t₂ - t₁| = τ) (hε : |ε t₂ - ε t₁| ≤ Cfac * |t₂ - t₁| * h ^ 2) :
    |(ε t₂ - ε t₁) / τ| ≤ Cfac * h ^ 2 := by
  rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  simpa [hsub, mul_assoc, mul_comm, mul_left_comm] using hε
private lemma abs_lapH_smooth_sub_le {aₗ bₗ L T M t : ℝ} {N : ℕ} [NeZero N] {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u) (hbu : SmoothBound T 3 4 u M)
    (ht : t ∈ Set.Icc 0 T) (q : ZMod N × ZMod N) :
    |laplacianH L N (interpGrid aₗ bₗ L N (u t)) q - laplacian2D (u t) (gridPoint aₗ bₗ L N q)| ≤
      (M / 6) * (meshSize L N) ^ 2 :=
  (abs_laplacianH_interpGrid_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL (hu.contDiff_eval ht)
    (hu.1 t ht) (fun y ↦ (hbu.eval le_rfl ht y).1) (fun y ↦ (hbu.eval le_rfl ht y).2) q).trans_eq
    (by ring)
private lemma signed_trunc0_pointwise_bound {aₗ bₗ L T τ σ Mu Mφ Cfac : ℝ} {N : ℕ} [NeZero N]
    {u φ : ℝ → ℝ × ℝ → ℝ} {ε : ℝ → ℝ} (hL : 0 < L) (hT : 0 < T) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hσ : |σ| = 1) (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hCfac : 0 ≤ Cfac)
    (hbu : SmoothBound T 3 4 u Mu) (hbφ : SmoothBound T 3 4 φ Mφ) (hpde : ∀ t ∈ Set.Icc 0 T, ∀ q,
      partialT T 1 u t q = laplacian2D (u t) q + σ * divGrad2D (u t) (φ t) q)
    (hε1 : ∀ t ∈ Set.Icc 0 T, |ε t| ≤ Cfac * (meshSize L N) ^ 2) (hε2 : ∀ t₁ ∈ Set.Icc 0 T,
      ∀ t₂ ∈ Set.Icc 0 T, |ε t₂ - ε t₁| ≤ Cfac * |t₂ - t₁| * (meshSize L N) ^ 2)
    (q : ZMod N × ZMod N) :
    let I := interpGrid aₗ bₗ L N
    |(τ⁻¹ • ((1 + ε τ) • I (u τ) - (1 + ε 0) • I (u 0)) - laplacianH L N ((1 + ε τ) • I (u τ)) -
        σ • divAvgGrad L N ((1 + ε 0) • I (u 0)) (refPhi aₗ bₗ L N φ 0)) q| ≤
      (3 * Mu + 4 * Cfac * Mu + (4 / 3 + 4 * Cfac) * Mu * Mφ) * (τ + (meshSize L N) ^ 2) := by
  dsimp only; set h := meshSize L N; set x := gridPoint aₗ bₗ L N q
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩; have hτI : τ ∈ Set.Icc 0 T := ⟨hτ.le, hτT⟩
  have hsub : |τ - 0| = τ := by rw [sub_zero, abs_of_pos hτ]
  have hdt : |(u τ x - u 0 x) / τ - partialT T 1 u 0 x| ≤ Mu * τ / 2 := by
    rw [partialT_one]; exact abs_fwdDiff_sub_derivWithin_le
      ((hu.contDiffOn_eval x).of_le (by norm_num)) hτ hτT
      fun s hs ↦ by simpa [partialT_def] using (hbu 2 (by omega) 0 (by omega) s hs x).1
  have hlap_t : |laplacian2D (u τ) x - laplacian2D (u 0) x| ≤ 2 * Mu * τ := by
    have hu12 := hu.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 4)
    have hx := abs_partialX2_sub_le hT hu12 h0 hτI (fun s hs y ↦ (hbu 1 (by omega) 2 (by omega) s hs
      y).1) x
    have hy := abs_partialY2_sub_le hT hu12 h0 hτI (fun s hs y ↦ (hbu 1 (by omega) 2 (by omega) s hs
      y).2) x
    rw [hsub] at hx hy; rw [laplacian2D_def, laplacian2D_def,
      show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv_h := abs_divAvgGrad_interpGrid_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    ((hu.contDiff_eval h0).of_le (by norm_num)) (hφ.contDiff_eval h0) (hu.1 0 h0) (hφ.1 0 h0)
    (fun k hk y ↦ hbu.eval (by omega) h0 y) (fun k _ hk y ↦ hbφ.eval hk h0 y) q
  have hdiv_bd := abs_divAvgGrad_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    ((hu.contDiff_eval h0).of_le (by norm_num)) ((hφ.contDiff_eval h0).of_le (by norm_num))
    (hu.1 0 h0) (hφ.1 0 h0) (fun k hk y ↦ hbu.eval (by omega) h0 y)
    (fun k _ hk y ↦ hbφ.eval (by omega) h0 y) q
  have hlap_bd := abs_laplacianH_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    ((hu.contDiff_eval hτI).of_le (by norm_num)) (hu.1 τ hτI) (hbu.eval (by omega) hτI) q
  rw [laplacianH_smul, divAvgGrad_refPhi, divAvgGrad_smul_left]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, interpGrid_apply]
  set Lp := laplacianH L N (interpGrid aₗ bₗ L N (u τ)) q
  set Dg := divAvgGrad L N (interpGrid aₗ bₗ L N (u 0)) (interpGrid aₗ bₗ L N (φ 0)) q
  rw [show τ⁻¹ * ((1 + ε τ) * u τ x - (1 + ε 0) * u 0 x) - (1 + ε τ) * Lp - σ * ((1 + ε 0) * Dg) =
      [(u τ x - u 0 x) / τ - partialT T 1 u 0 x, -(Lp - laplacian2D (u τ) x),
        -(laplacian2D (u τ) x - laplacian2D (u 0) x), -(σ * (Dg - divGrad2D (u 0) (φ 0) x)),
        ((ε τ - ε 0) / τ) * u τ x, ε 0 * ((u τ x - u 0 x) / τ), -(ε τ * Lp), -(σ * (ε 0 * Dg))
      ].sum by
    simp only [List.sum_cons, List.sum_nil]; rw [hpde 0 h0 x]; field_simp [hτ.ne']; ring]
  refine (abs_list_sum_le _).trans ?_
  simp only [List.map, List.sum_cons, List.sum_nil, abs_neg, add_zero, abs_mul, hσ, one_mul]
  have b2 := abs_mul_abs_scale (abs_eps_diff_div_le hτ hsub (hε2 0 h0 τ hτI)) (hbu.abs_le hτI x)
  have b3 := abs_mul_abs_scale (hε1 0 h0) (abs_timeDiff_div_le hτ h0 hτI hsub hu hbu x)
  have b4 := (abs_mul_abs_scale (hε1 τ hτI) hlap_bd).trans_eq (by ring : _ = 2 * Cfac * Mu * h ^ 2)
  have b5 := (abs_mul_abs_scale (hε1 0 h0) hdiv_bd).trans_eq
    (by ring : _ = 4 * Cfac * Mu * Mφ * h ^ 2)
  have hnn : 0 ≤ Cfac * Mu ∧ 0 ≤ Mu * Mφ ∧ 0 ≤ Cfac * Mu * Mφ :=
    ⟨by positivity, by positivity, by positivity⟩
  exact (by linarith [abs_lapH_smooth_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hu hbu hτI q] :
      _ ≤ ((5 / 2) * Mu) * τ + (Mu / 6 + 4 * Cfac * Mu + (4 / 3 + 4 * Cfac) * Mu * Mφ) * h ^ 2
    ).trans (add_le_mul_add hτ.le (sq_nonneg h) (by linarith) (by linarith))
private lemma abs_partialX_extrap_sub_le {L T τ a M : ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hT : 0 < T)
    (hτ : 0 < τ) (ha : a ∈ Set.Icc 0 T) (ha₁ : a - τ ∈ Set.Icc 0 T) (ha₂ : a + τ ∈ Set.Icc 0 T)
    (hf : IsPeriodicTimeSpaceSmooth L T 3 4 f) (hbf : SmoothBound T 3 4 f M) {j : ℕ} (hj : j ≤ 2)
    (x : ℝ × ℝ) :
    |partialX j (extrapFn f a (a - τ)) x - partialX j (f (a + τ / 2)) x| ≤ (3 / 4) * M * τ ^ 2 ∧
    |partialY j (extrapFn f a (a - τ)) x - partialY j (f (a + τ / 2)) x| ≤ (3 / 4) * M * τ ^ 2 := by
  have hj4 : j ≤ 4 := (by omega); constructor
  · unfold extrapFn; rw [partialX_linear_comb ((hf.contDiff_eval ha).of_le (by exact_mod_cast hj4))
      ((hf.contDiff_eval ha₁).of_le (by exact_mod_cast hj4))]
    simpa only [neg_mul, ← sub_eq_add_neg] using abs_extrap_sub_midpoint_le
      ((hf.contDiffOn_partialX (a := j) (by omega) x).of_le (by norm_num)) hτ ha₁ ha₂ fun s hs ↦ by
        rw [hf.iteratedDerivWithin_partialX_eq hT (by omega) (by omega) hs x]
        exact (hbf 2 (by omega) j (by omega) s hs x).1
  · unfold extrapFn; rw [partialY_linear_comb ((hf.contDiff_eval ha).of_le (by exact_mod_cast hj4))
      ((hf.contDiff_eval ha₁).of_le (by exact_mod_cast hj4))]
    simpa only [neg_mul, ← sub_eq_add_neg] using abs_extrap_sub_midpoint_le
      ((hf.contDiffOn_partialY (b := j) (by omega) x).of_le (by norm_num)) hτ ha₁ ha₂ fun s hs ↦ by
        rw [hf.iteratedDerivWithin_partialY_eq hT (by omega) (by omega) hs x]
        exact (hbf 2 (by omega) j (by omega) s hs x).2
private lemma abs_divGrad2D_extrap_sub_midpoint_le {L T τ a Mu Mφ : ℝ} {u φ : ℝ → ℝ × ℝ → ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (ha₁ : a - τ ∈ Set.Icc 0 T) (ha₂ : a + τ ∈ Set.Icc 0 T)
    (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u) (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ)
    (hbu : SmoothBound T 3 4 u Mu) (hbφ : SmoothBound T 3 4 φ Mφ) (x : ℝ × ℝ) :
    |divGrad2D (extrapFn u a (a - τ)) (extrapFn φ a (a - τ)) x -
      divGrad2D (u (a + τ / 2)) (φ (a + τ / 2)) x| ≤ 9 * Mu * Mφ * τ ^ 2 := by
  have ha : a ∈ Set.Icc 0 T := ⟨by linarith [ha₁.1], by linarith [ha₂.2]⟩
  have hmid : a + τ / 2 ∈ Set.Icc 0 T := ⟨by linarith [ha₁.1], by linarith [ha₂.2]⟩
  obtain ⟨hwS_cd, _, hwS_bd⟩ := extrapFn_bounds hu hbu ha ha₁
  obtain ⟨hvS_cd, _, _⟩ := extrapFn_bounds hφ hbφ ha ha₁
  have hexu := fun j hj ↦ abs_partialX_extrap_sub_le (j := j) hT hτ ha ha₁ ha₂ hu hbu hj x
  have hexφ := fun j hj ↦ abs_partialX_extrap_sub_le (j := j) hT hτ ha ha₁ ha₂ hφ hbφ hj x
  rw [divGrad2D_eq_expanded (hwS_cd.of_le (by norm_num)) (hvS_cd.of_le (by norm_num)),
    divGrad2D_eq_expanded ((hu.contDiff_eval hmid).of_le (by norm_num))
      ((hφ.contDiff_eval hmid).of_le (by norm_num)), laplacian2D_def, laplacian2D_def,
    show ∀ a₁ b₁ c₁ d₁ e₁ f₁ g₁ a₂ b₂ c₂ d₂ e₂ f₂ g₂ : ℝ,
      a₁ * b₁ + c₁ * d₁ + e₁ * (f₁ + g₁) - (a₂ * b₂ + c₂ * d₂ + e₂ * (f₂ + g₂)) =
      [a₁ * b₁ - a₂ * b₂, c₁ * d₁ - c₂ * d₂, e₁ * f₁ - e₂ * f₂, e₁ * g₁ - e₂ * g₂].sum by
    intros; simp only [List.sum_cons, List.sum_nil]; ring]
  refine (abs_list_sum_le _).trans ?_; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
  have h0w : |extrapFn u a (a - τ) x| ≤ 2 * Mu := by
    simpa only [partialX_zero] using (hwS_bd 0 (by omega) x).1
  have h0e : |extrapFn u a (a - τ) x - u (a + τ / 2) x| ≤ (3 / 4) * Mu * τ ^ 2 := by
    simpa only [partialX_zero] using (hexu 0 (by omega)).1
  linarith [abs_mul_sub_mul_le (hwS_bd 1 (by omega) x).1 (hbφ.eval (by omega) hmid x).1
      (hexu 1 (by omega)).1 (hexφ 1 (by omega)).1,
    abs_mul_sub_mul_le (hwS_bd 1 (by omega) x).2 (hbφ.eval (by omega) hmid x).2
      (hexu 1 (by omega)).2 (hexφ 1 (by omega)).2,
    abs_mul_sub_mul_le h0w (hbφ.eval (by omega) hmid x).1 h0e (hexφ 2 le_rfl).1,
    abs_mul_sub_mul_le h0w (hbφ.eval (by omega) hmid x).2 h0e (hexφ 2 le_rfl).2,
    show (3 / 4) * Mu * τ ^ 2 * Mφ + 2 * Mu * ((3 / 4) * Mφ * τ ^ 2) =
      (9 / 4) * Mu * Mφ * τ ^ 2 by ring]
private lemma signed_truncK_pointwise_bound {aₗ bₗ L T τ σ Mu Mφ Cfac : ℝ} {N : ℕ} [NeZero N]
    {u φ : ℝ → ℝ × ℝ → ℝ} {ε : ℝ → ℝ} {k : ℕ} (hL : 0 < L) (hT : 0 < T) (hτ : 0 < τ)
    (hk : 1 ≤ k) (hkt : ((k + 1 : ℕ) : ℝ) * τ ≤ T) (hσ : |σ| = 1)
    (hu : IsPeriodicTimeSpaceSmooth L T 3 4 u) (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hCfac : 0 ≤ Cfac) (hbu : SmoothBound T 3 4 u Mu)
    (hbφ : SmoothBound T 3 4 φ Mφ) (hpde : ∀ t ∈ Set.Icc 0 T, ∀ q,
      partialT T 1 u t q = laplacian2D (u t) q + σ * divGrad2D (u t) (φ t) q)
    (hε1 : ∀ t ∈ Set.Icc 0 T, |ε t| ≤ Cfac * (meshSize L N) ^ 2) (hε2 : ∀ t₁ ∈ Set.Icc 0 T,
      ∀ t₂ ∈ Set.Icc 0 T, |ε t₂ - ε t₁| ≤ Cfac * |t₂ - t₁| * (meshSize L N) ^ 2)
    (q : ZMod N × ZMod N) :
    let I := interpGrid aₗ bₗ L N; let tP : ℝ := ((k - 1 : ℕ) : ℝ) * τ
    let tC : ℝ := (k : ℝ) * τ; let tN : ℝ := ((k + 1 : ℕ) : ℝ) * τ
    |(τ⁻¹ • ((1 + ε tN) • I (u tN) - (1 + ε tC) • I (u tC)) -
        (1 / 2 : ℝ) • laplacianH L N ((1 + ε tN) • I (u tN) + (1 + ε tC) • I (u tC)) -
        σ • divAvgGrad L N (extrapGrid ((1 + ε tP) • I (u tP)) ((1 + ε tC) • I (u tC)))
          (extrapGrid (refPhi aₗ bₗ L N φ tP) (refPhi aₗ bₗ L N φ tC))) q| ≤
      (Mu + 4 * Cfac * Mu + (9 + 16 * Cfac) * Mu * Mφ) * (τ ^ 2 + (meshSize L N) ^ 2) := by
  dsimp only; let I := interpGrid aₗ bₗ L N; set h := meshSize L N; set x := gridPoint aₗ bₗ L N q
  set tP : ℝ := ((k - 1 : ℕ) : ℝ) * τ; set tC : ℝ := (k : ℝ) * τ
  set tN : ℝ := ((k + 1 : ℕ) : ℝ) * τ; set tM : ℝ := tC + τ / 2
  have htP_eq : tP = tC - τ := by dsimp only [tP, tC]; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have htN_eq : tN = tC + τ := by dsimp only [tN, tC]; push_cast; ring
  have htP : tP ∈ Set.Icc 0 T := ⟨by positivity, by linarith [htP_eq, htN_eq]⟩
  have htC : tC ∈ Set.Icc 0 T := ⟨by positivity, by linarith [htN_eq]⟩
  have htN : tN ∈ Set.Icc 0 T := ⟨by positivity, hkt⟩
  have htM : tM ∈ Set.Icc 0 T := ⟨by dsimp only [tM]; linarith [htC.1],
    by dsimp only [tM]; linarith [htN_eq, hkt]⟩
  have hsub_τ : |tN - tC| = τ := by rw [htN_eq, add_sub_cancel_left, abs_of_pos hτ]
  set wS := extrapFn u tC tP; set vS := extrapFn φ tC tP
  obtain ⟨hwS_cd, hwS_per, hwS_bd⟩ := extrapFn_bounds hu hbu htC htP
  obtain ⟨hvS_cd, hvS_per, hvS_bd⟩ := extrapFn_bounds hφ hbφ htC htP
  have hdt : |(u tN x - u tC x) / τ - partialT T 1 u tM x| ≤ Mu * τ ^ 2 / 24 := by
    rw [htN_eq, partialT_one]; exact abs_midpointDiff_sub_derivWithin_le
      ((hu.contDiffOn_eval x).of_le (by norm_num)) hτ htC (htN_eq ▸ htN)
      fun s hs ↦ by simpa [partialT_def] using (hbu 3 le_rfl 0 (by omega) s hs x).1
  have hlap_bd : ∀ t ∈ Set.Icc 0 T, |ε t| * |laplacianH L N (I (u t)) q| ≤
      2 * Cfac * Mu * h ^ 2 := fun t ht ↦ (abs_mul_abs_scale (hε1 t ht)
    (abs_laplacianH_interpGrid_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
      ((hu.contDiff_eval ht).of_le (by norm_num)) (hu.1 t ht) (hbu.eval (by omega) ht) q)).trans_eq
    (by ring)
  have hdiv_bd : ∀ t ∈ Set.Icc 0 T, |ε t| * |divAvgGrad L N (I (u t)) (I vS) q| ≤
      8 * Cfac * Mu * Mφ * h ^ 2 := fun t ht ↦ (abs_mul_abs_scale (hε1 t ht)
    ((abs_divAvgGrad_interpGrid_le hL ((hu.contDiff_eval ht).of_le (by norm_num))
      (hvS_cd.of_le (by norm_num)) (hu.1 t ht) hvS_per (fun j hj y ↦ hbu.eval (by omega) ht y)
      (fun j _ hj y ↦ hvS_bd j (by omega) y) q).trans_eq (by ring : _ = 8 * Mu * Mφ))).trans_eq
    (by ring)
  have hlap_avg : |(laplacian2D (u tN) x + laplacian2D (u tC) x) / 2 -
      laplacian2D (u tM) x| ≤ Mu * τ ^ 2 / 4 := by
    have hx := abs_midpointAvg_sub_le ((hu.contDiffOn_partialX (a := 2) (by omega) x).of_le
      (by norm_num)) hτ htC (htN_eq ▸ htN) fun s hs ↦ by
        rw [hu.iteratedDerivWithin_partialX_eq hT (by omega) (by omega) hs x]
        exact (hbu 2 (by omega) 2 (by omega) s hs x).1
    have hy := abs_midpointAvg_sub_le ((hu.contDiffOn_partialY (b := 2) (by omega) x).of_le
      (by norm_num)) hτ htC (htN_eq ▸ htN) fun s hs ↦ by
        rw [hu.iteratedDerivWithin_partialY_eq hT (by omega) (by omega) hs x]
        exact (hbu 2 (by omega) 2 (by omega) s hs x).2
    rw [← htN_eq] at hx hy; rw [laplacian2D_def, laplacian2D_def, laplacian2D_def,
      show ∀ a b c d e f : ℝ, (a + b + (c + d)) / 2 - (e + f) = ((a + c) / 2 - e) +
        ((b + d) / 2 - f) by intros; ring]; exact (abs_add_le _ _).trans (by linarith)
  have hdiv_h : |divAvgGrad L N (I wS) (I vS) q - divGrad2D wS vS x| ≤ (16 / 3) * Mu * Mφ * h ^ 2 :=
    (abs_divAvgGrad_interpGrid_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
      (hwS_cd.of_le (by norm_num)) hvS_cd hwS_per hvS_per
      (fun j hj y ↦ hwS_bd j (by omega) y) (fun j _ hj y ↦ hvS_bd j hj y) q).trans_eq (by ring)
  have hdiv_t : |divGrad2D wS vS x - divGrad2D (u tM) (φ tM) x| ≤ 9 * Mu * Mφ * τ ^ 2 := by
    have h1 := abs_divGrad2D_extrap_sub_midpoint_le hT hτ (htP_eq ▸ htP) (htN_eq ▸ htN)
      hu hφ hbu hbφ x; rwa [← htP_eq] at h1
  have hvS_grid : extrapGrid (I (φ tP)) (I (φ tC)) = I vS := by
    ext p; simp only [extrapGrid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, I, interpGrid_apply,
      vS, extrapFn]; ring
  have hex_split : extrapGrid ((1 + ε tP) • I (u tP)) ((1 + ε tC) • I (u tC)) =
      I wS + ((3 / 2 * ε tC) • I (u tC) - (1 / 2 * ε tP) • I (u tP)) := by
    ext p; simp only [extrapGrid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, I,
      interpGrid_apply, wS, extrapFn]; ring
  rw [laplacianH_add, laplacianH_smul, laplacianH_smul, divAvgGrad_extrapGrid_refPhi, hvS_grid,
    hex_split, divAvgGrad_add_left, divAvgGrad_sub_left, divAvgGrad_smul_left, divAvgGrad_smul_left]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, I, interpGrid_apply]
  set LN := laplacianH L N (I (u tN)) q; set LC := laplacianH L N (I (u tC)) q
  set Ds := divAvgGrad L N (I wS) (I vS) q
  set DC := divAvgGrad L N (I (u tC)) (I vS) q; set DP := divAvgGrad L N (I (u tP)) (I vS) q
  rw [show τ⁻¹ * ((1 + ε tN) * u tN x - (1 + ε tC) * u tC x) -
      (1 / 2) * ((1 + ε tN) * LN + (1 + ε tC) * LC) -
      σ * (Ds + (3 / 2 * ε tC * DC - 1 / 2 * ε tP * DP)) = [
        (u tN x - u tC x) / τ - partialT T 1 u tM x,
        -((1 / 2) * (LN - laplacian2D (u tN) x)), -((1 / 2) * (LC - laplacian2D (u tC) x)),
        -((laplacian2D (u tN) x + laplacian2D (u tC) x) / 2 - laplacian2D (u tM) x),
        -(σ * (Ds - divGrad2D wS vS x)), -(σ * (divGrad2D wS vS x - divGrad2D (u tM) (φ tM) x)),
        ((ε tN - ε tC) / τ) * u tN x, ε tC * ((u tN x - u tC x) / τ),
        -((1 / 2) * (ε tN * LN)), -((1 / 2) * (ε tC * LC)),
        -(σ * ((3 / 2) * (ε tC * DC))), σ * ((1 / 2) * (ε tP * DP))].sum by
    simp only [List.sum_cons, List.sum_nil]; rw [hpde tM htM x]; field_simp [hτ.ne']; ring]
  refine (abs_list_sum_le _).trans ?_
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have h32 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  simp only [List.map, List.sum_cons, List.sum_nil, abs_neg, add_zero, abs_mul, hσ, one_mul, h12,
    h32]
  have b5 := abs_mul_abs_scale (abs_eps_diff_div_le hτ hsub_τ (hε2 tC htC tN htN))
    (hbu.abs_le htN x)
  have b6 := abs_mul_abs_scale (hε1 tC htC) (abs_timeDiff_div_le hτ htC htN hsub_τ hu hbu x)
  have hnn : 0 ≤ Cfac * Mu ∧ 0 ≤ Mu * Mφ ∧ 0 ≤ Cfac * Mu * Mφ :=
    ⟨by positivity, by positivity, by positivity⟩
  exact (by linarith [abs_lapH_smooth_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hu hbu htN q,
        abs_lapH_smooth_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hu hbu htC q,
        hlap_bd tN htN, hlap_bd tC htC, hdiv_bd tC htC, hdiv_bd tP htP] :
      _ ≤ ((7 / 24) * Mu + 9 * Mu * Mφ) * τ ^ 2 +
        (Mu / 6 + 4 * Cfac * Mu + (16 / 3 + 16 * Cfac) * Mu * Mφ) * h ^ 2).trans
    (add_le_mul_add (sq_nonneg τ) (sq_nonneg h) (by linarith) (by linarith))
/-- **Lemma 3.2**: under Assumption (A) (`C³([0, T]; C⁴_p(Ω))`), the
local truncation errors satisfy $\|R_\phi^k\| \le C h^2$, $\|R_p^0\| + \|R_n^0\| \le C(\tau + h^2)$,
and $\|R_p^k\| + \|R_n^k\| \le C(\tau^2 + h^2)$ for all $k \ge 1$ with $(k + 1)\tau \le T$. -/
theorem lemma_local_truncation {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 4 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 4 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) :
    ∃ h₁ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ → ∀ τ : ℝ, 0 < τ →
      (∀ k : ℕ, (k : ℝ) * τ ≤ T →
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ≤ C * (meshSize L N) ^ 2) ∧
      (τ ≤ T → l2Norm L N (truncP0 aₗ bₗ L N τ p n φ) + l2Norm L N (truncN0 aₗ bₗ L N τ p n φ) ≤
        C * (τ + (meshSize L N) ^ 2)) ∧
      (∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) * τ ≤ T →
        l2Norm L N (truncP aₗ bₗ L N τ p n φ k) + l2Norm L N (truncN aₗ bₗ L N τ p n φ k) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2)) := by
  obtain ⟨h₁, hh₁, Cfac, hCfac, hfac⟩ := exists_factor_bounds hL hT hsol
    (hp.mono (by omega) (by omega)) (hn.mono (by omega) (by omega)) (hφ.mono (by omega) (by omega))
  obtain ⟨Mp, hMp, hbp⟩ := exists_smoothBound hp hL
  obtain ⟨Mn, hMn, hbn⟩ := exists_smoothBound hn hL
  obtain ⟨Mφ, hMφ, hbφ⟩ := exists_smoothBound hφ hL; set M := Mp + Mn
  have hM : 0 ≤ M := add_nonneg hMp hMn
  set C := L * (Mφ / 6 + 3 * M + 4 * Cfac * M + (9 + 16 * Cfac) * M * Mφ + 1)
  refine ⟨h₁, hh₁, C, by positivity, fun N _ hhlt τ hτ ↦ ?_⟩; have hfacN := hfac N hhlt
  have hε1 : ∀ t ∈ Set.Icc 0 T, |epsP aₗ bₗ L N p n t| ≤ Cfac * (meshSize L N) ^ 2 ∧
      |epsN aₗ bₗ L N p n t| ≤ Cfac * (meshSize L N) ^ 2 := fun t ht ↦ by
    have h := (hfacN.2.1 t ht).2.2.2.2
    exact ⟨by linarith [abs_nonneg (epsN aₗ bₗ L N p n t), abs_nonneg (epsPhi aₗ bₗ L N φ t)],
      by linarith [abs_nonneg (epsP aₗ bₗ L N p n t), abs_nonneg (epsPhi aₗ bₗ L N φ t)]⟩
  have hε2 : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |epsP aₗ bₗ L N p n t₂ - epsP aₗ bₗ L N p n t₁| ≤ Cfac * |t₂ - t₁| * (meshSize L N) ^ 2 ∧
      |epsN aₗ bₗ L N p n t₂ - epsN aₗ bₗ L N p n t₁| ≤ Cfac * |t₂ - t₁| * (meshSize L N) ^ 2 :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      have h := hfacN.2.2 t₁ ht₁ t₂ ht₂
      exact ⟨by linarith [abs_nonneg (epsN aₗ bₗ L N p n t₂ - epsN aₗ bₗ L N p n t₁)],
        by linarith [abs_nonneg (epsP aₗ bₗ L N p n t₂ - epsP aₗ bₗ L N p n t₁)]⟩
  have hpdeP : ∀ t ∈ Set.Icc 0 T, ∀ q, partialT T 1 p t q = laplacian2D (p t) q +
      1 * divGrad2D (p t) (φ t) q := fun t ht q ↦ by linarith [(hsol.2.2.2 t ht q).1]
  have hpdeN : ∀ t ∈ Set.Icc 0 T, ∀ q, partialT T 1 n t q = laplacian2D (n t) q +
      (-1) * divGrad2D (n t) (φ t) q := fun t ht q ↦ by linarith [(hsol.2.2.2 t ht q).2.1]
  have hcomb : ∀ {u v : GridFun N} {A B s : ℝ}, 0 ≤ s → lInfNorm N u ≤ A * s →
      lInfNorm N v ≤ B * s → L * (A + B) ≤ C → l2Norm L N u + l2Norm L N v ≤ C * s :=
    fun hs hu hv hle ↦ (add_le_add (l2Norm_le_mul_lInfNorm hL.le _)
      (l2Norm_le_mul_lInfNorm hL.le _)).trans (by nlinarith)
  refine ⟨fun k hk ↦ ?_, fun hτT ↦ ?_, fun k hk hkt ↦ ?_⟩
  · set t := (k : ℝ) * τ; have ht : t ∈ Set.Icc 0 T := ⟨by positivity, hk⟩
    have hinf : lInfNorm N (truncPhi aₗ bₗ L N p n φ t) ≤
        (Mφ / 6 + Cfac * M) * (meshSize L N) ^ 2 := lInfNorm_le_of_forall fun q ↦ by
      set x := gridPoint aₗ bₗ L N q; rw [truncPhi, laplacianH_refPhi, refP, refN]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        interpGrid_apply]
      rw [show -laplacianH L N (interpGrid aₗ bₗ L N (φ t)) q -
          (1 + epsP aₗ bₗ L N p n t) * p t x + (1 + epsN aₗ bₗ L N p n t) * n t x =
          [-(laplacianH L N (interpGrid aₗ bₗ L N (φ t)) q - laplacian2D (φ t) x),
            -(epsP aₗ bₗ L N p n t * p t x), epsN aₗ bₗ L N p n t * n t x].sum by
        simp only [List.sum_cons, List.sum_nil]; linarith [(hsol.2.2.2 t ht x).2.2]]
      refine (abs_list_sum_le _).trans ?_
      simp only [List.map, List.sum_cons, List.sum_nil, abs_neg, add_zero]
      linarith [abs_lapH_smooth_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hφ hbφ ht q,
        abs_mul_scale (hε1 t ht).1 (hbp.abs_le ht x), abs_mul_scale (hε1 t ht).2 (hbn.abs_le ht x)]
    have hle : L * (Mφ / 6 + Cfac * M) ≤ C := mul_le_mul_of_nonneg_left (by
      have : 0 ≤ Cfac * M := (by positivity); have : 0 ≤ (9 + 16 * Cfac) * M * Mφ := by positivity
      linarith) hL.le
    exact (l2Norm_le_mul_lInfNorm hL.le _).trans (by nlinarith [sq_nonneg (meshSize L N)])
  · exact hcomb (by positivity) (lInfNorm_le_of_forall fun q ↦ by
        simpa only [truncP0, refP, one_smul] using signed_trunc0_pointwise_bound (aₗ := aₗ)
          (bₗ := bₗ) (N := N) (σ := 1) hL hT hτ hτT abs_one hp hφ hMp hMφ hCfac.le hbp hbφ
          hpdeP (fun t ht ↦ (hε1 t ht).1) (fun t₁ h1 t₂ h2 ↦ (hε2 t₁ h1 t₂ h2).1) q)
      (lInfNorm_le_of_forall fun q ↦ by
        simpa only [truncN0, refN, neg_smul, one_smul, sub_neg_eq_add] using
          signed_trunc0_pointwise_bound (aₗ := aₗ) (bₗ := bₗ) (N := N) (σ := -1) hL hT hτ hτT
            (by norm_num) hn hφ hMn hMφ hCfac.le hbn hbφ hpdeN (fun t ht ↦ (hε1 t ht).2)
            (fun t₁ h1 t₂ h2 ↦ (hε2 t₁ h1 t₂ h2).2) q)
      (mul_le_mul_of_nonneg_left (by
        have h1 : 0 ≤ M * Mφ := (by positivity); have h2 : 0 ≤ Cfac * M * Mφ := by positivity
        dsimp only [M]; nlinarith) hL.le)
  · exact hcomb (by positivity) (lInfNorm_le_of_forall fun q ↦ by
        simpa only [truncP, refP, one_smul] using signed_truncK_pointwise_bound (aₗ := aₗ)
          (bₗ := bₗ) (N := N) (σ := 1) hL hT hτ hk hkt abs_one hp hφ hMp hMφ hCfac.le hbp hbφ
          hpdeP (fun t ht ↦ (hε1 t ht).1) (fun t₁ h1 t₂ h2 ↦ (hε2 t₁ h1 t₂ h2).1) q)
      (lInfNorm_le_of_forall fun q ↦ by
        simpa only [truncN, refN, neg_smul, one_smul, sub_neg_eq_add] using
          signed_truncK_pointwise_bound (aₗ := aₗ) (bₗ := bₗ) (N := N) (σ := -1) hL hT hτ hk hkt
            (by norm_num) hn hφ hMn hMφ hCfac.le hbn hbφ hpdeN (fun t ht ↦ (hε1 t ht).2)
            (fun t₁ h1 t₂ h2 ↦ (hε2 t₁ h1 t₂ h2).2) q)
      (mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) hL.le)
end LocalTruncation

end Papers.arxiv_2403_04291
