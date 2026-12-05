module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Intervals

import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Literal Equality in Equation (e2)

In `main.tex` (`arXiv:2407.20023v1`), lines 84 and 87–88 define
$\mathcal{T}$ using only the terminal truncation index $l = \mathcal{I}$, whereas $\mathcal{S}(j)$
tests all intermediate truncation indices $j + 1 \le l \le \mathcal{I}$. As a result, $\mathcal{T}$
and $\mathcal{S}(0)$ can overlap on a set of positive Lebesgue measure, making the literal equality
in Equation `(\ref{e2})` (line 98) strictly false.

## Main declarations

In `namespace Papers.arxiv_2407_20023`:
- `erratum_e2_partition_overlap`: exhibits explicit parameters $(c_1, c_2, c_3, T)$ satisfying all
  standing assumptions of the paper ($c_1 > 1$, $c_2 > 0$, $0 < c_3 < 1$, $k = 1$,
  $T \ge \exp(\exp((10000 k)^2))$) for which $\mathcal{T} \cap \mathcal{S}(0)$ has strictly
  positive Lebesgue measure and the left-hand side of Equation `(\ref{e2})` is strictly less than
  its right-hand side.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2407_20023

/-! ### Elementary Analytic, Trigonometric, and Prime-Sum Helpers -/

private lemma setIntegral_le_add {s : Set ℝ} {f g h : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s)
    (hs : MeasurableSet s) (hle : ∀ t ∈ s, f t ≤ g t + h t) :
    ∫ t in s, f t ≤ (∫ t in s, g t) + ∫ t in s, h t :=
  (MeasureTheory.setIntegral_mono_on hf (hg.add hh) hs hle).trans_eq
    (MeasureTheory.integral_add hg hh)

private lemma integral_Icc_le_add {a b : ℝ} (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ t ∈ Set.Icc a b, f t ≤ g t + h t) :
    ∫ t in Set.Icc a b, f t ≤ (∫ t in Set.Icc a b, g t) + ∫ t in Set.Icc a b, h t :=
  setIntegral_le_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc
    hh.continuousOn.integrableOn_Icc measurableSet_Icc hle

private lemma integral_finsetSum_Icc {ι : Type*} {a b : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in Set.Icc a b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in Set.Icc a b, f i t :=
  MeasureTheory.integral_finsetSum s fun i hi ↦ (hf i hi).continuousOn.integrableOn_Icc

private lemma am_gm_weighted {a b r : ℝ} (hr : 0 < r) :
    2 * a * b ≤ r * a ^ 2 + (1 / r) * b ^ 2 := by
  have hmul : 2 * r * a * b ≤ r ^ 2 * a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (r * a - b)]
  have hdiv := div_le_div_of_nonneg_right hmul hr.le
  rwa [show 2 * r * a * b / r = 2 * a * b by field_simp,
    show (r ^ 2 * a ^ 2 + b ^ 2) / r = r * a ^ 2 + (1 / r) * b ^ 2 by field_simp] at hdiv

private lemma sq_sum_mul_sq_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ p ∈ s, u p) ^ 2 * (∑ q ∈ s, v q) ^ 2 =
      ∑ p₁ ∈ s, ∑ p₂ ∈ s, ∑ q₁ ∈ s, ∑ q₂ ∈ s, u p₁ * u p₂ * v q₁ * v q₂ := by
  simp only [sq]
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ by ring

private lemma abs_integral_cos_le {T ω : ℝ} (hT : 0 ≤ T) (hω : ω ≠ 0) :
    |∫ t in Set.Icc T (2 * T), Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    simpa [mul_div_cancel_right₀ _ hω] using ((Real.hasDerivAt_sin (ω * t)).comp t h1).div_const ω
  have heq : ∫ t in Set.Icc T (2 * T), Real.cos (ω * t) =
      (Real.sin (ω * (2 * T)) - Real.sin (ω * T)) / ω := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      sub_div]
  rw [heq, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  linarith [abs_sub (Real.sin (ω * (2 * T))) (Real.sin (ω * T)),
    Real.abs_sin_le_one (ω * (2 * T)), Real.abs_sin_le_one (ω * T)]

private lemma integral_cos_zero {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.Icc T (2 * T), Real.cos ((0 : ℝ) * t) = T := by
  simp only [zero_mul, Real.cos_zero, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * T - T)]
  ring

private lemma inv_le_abs_log_sub_log {n₁ n₂ : ℕ} {B : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂)
    (hB₁ : (n₁ : ℝ) ≤ B) (hB₂ : (n₂ : ℝ) ≤ B) (hB : 0 < B) :
    1 / B ≤ |Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ)| := by
  wlog hlt : n₁ < n₂ with H
  · rw [abs_sub_comm]
    exact H hn₂ hn₁ hne.symm hB₂ hB₁ hB (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (1 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
    have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
    linarith
  refine le_trans ?_ (neg_le_abs _)
  rw [← Real.log_div h1.ne' h2.ne']
  calc
    1 / B ≤ 1 / (n₂ : ℝ) := one_div_le_one_div_of_le h2 hB₂
    _ ≤ ((n₂ : ℝ) - (n₁ : ℝ)) / (n₂ : ℝ) := div_le_div_of_nonneg_right hdiff h2.le
    _ = 1 - (n₁ : ℝ) / (n₂ : ℝ) := by field_simp
    _ ≤ -Real.log ((n₁ : ℝ) / (n₂ : ℝ)) := by linarith [Real.log_le_sub_one_of_pos (div_pos h1 h2)]

private lemma abs_integral_cos_log_sub_log_le {T B : ℝ} {n₁ n₂ : ℕ}
    (hT : 0 ≤ T) (hB : 0 < B) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂)
    (hB₁ : (n₁ : ℝ) ≤ B) (hB₂ : (n₂ : ℝ) ≤ B) :
    |∫ t in Set.Icc T (2 * T), Real.cos ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ)) * t)| ≤
      2 * B := by
  have hsep := inv_le_abs_log_sub_log hn₁ hn₂ hne hB₁ hB₂ hB
  have hω : Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hsep; linarith [div_pos one_pos hB]
  refine (abs_integral_cos_le hT hω).trans ((div_le_iff₀ (abs_pos.mpr hω)).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ 2 * B)
  linarith [show 2 * B * (1 / B) = 2 by field_simp]

private lemma integral_cos_log_sub_log_ge {T B : ℝ} {n₁ n₂ : ℕ}
    (hT : 0 ≤ T) (hB : 0 < B) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hB₁ : (n₁ : ℝ) ≤ B) (hB₂ : (n₂ : ℝ) ≤ B) :
    -(2 * B) ≤ ∫ t in Set.Icc T (2 * T),
      Real.cos ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ)) * t) := by
  by_cases heq : n₁ = n₂
  · subst heq; rw [sub_self, integral_cos_zero hT]; linarith
  · linarith [(abs_le.mp (abs_integral_cos_log_sub_log_le hT hB hn₁ hn₂ heq hB₁ hB₂)).1]

private lemma cos_quad_eq_sum (x₁ x₂ y₁ y₂ : ℝ) :
    Real.cos x₁ * Real.cos x₂ * Real.cos y₁ * Real.cos y₂ =
      (1 / 8 : ℝ) * (
        Real.cos (x₁ - x₂ - (y₁ - y₂)) + Real.cos (x₁ - x₂ + (y₁ - y₂)) +
        Real.cos (x₁ - x₂ - (y₁ + y₂)) + Real.cos (x₁ - x₂ + (y₁ + y₂)) +
        Real.cos (x₁ + x₂ - (y₁ - y₂)) + Real.cos (x₁ + x₂ + (y₁ - y₂)) +
        Real.cos (x₁ + x₂ - (y₁ + y₂)) + Real.cos (x₁ + x₂ + (y₁ + y₂))) := by
  have hm : ∀ u v : ℝ, Real.cos u * Real.cos v = (1 / 2) * (Real.cos (u - v) + Real.cos (u + v)) :=
    fun u v ↦ by linarith [Real.cos_sub u v, Real.cos_add u v]
  rw [mul_assoc (Real.cos x₁ * Real.cos x₂), hm x₁ x₂, hm y₁ y₂]
  linarith [hm (x₁ - x₂) (y₁ - y₂), hm (x₁ - x₂) (y₁ + y₂),
    hm (x₁ + x₂) (y₁ - y₂), hm (x₁ + x₂) (y₁ + y₂)]

private lemma prod4_bounds {M a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M) (hdM : d ≤ M) :
    1 ≤ a * b * c * d ∧ ((a * b * c * d : ℕ) : ℝ) ≤ (M : ℝ) ^ 4 :=
  ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd, by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul haM hbM) hcM) hdM).trans_eq
      (by ring)⟩

private lemma log_prod4 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Real.log ((a * b * c * d : ℕ) : ℝ) =
      Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) + Real.log (d : ℝ) := by
  have hne : ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) ≠ 0 := fun hn ↦ Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero (hne ha) (hne hb)) (hne hc)) (hne hd),
    Real.log_mul (mul_ne_zero (hne ha) (hne hb)) (hne hc), Real.log_mul (hne ha) (hne hb)]

private lemma integral_cos_quad_ge {T : ℝ} {M p₁ p₂ q₁ q₂ : ℕ}
    (hT : 0 ≤ T) (hM : 1 ≤ M)
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hMp₁ : p₁ ≤ M) (hMp₂ : p₂ ≤ M) (hMq₁ : q₁ ≤ M) (hMq₂ : q₂ ≤ M) :
    (if p₁ = p₂ ∧ q₁ = q₂ then (1 / 4 : ℝ) * T else 0) - 2 * (M : ℝ) ^ 4 ≤
      ∫ t in Set.Icc T (2 * T),
        Real.cos (t * Real.log (p₁ : ℝ)) * Real.cos (t * Real.log (p₂ : ℝ)) *
        Real.cos (t * Real.log (q₁ : ℝ)) * Real.cos (t * Real.log (q₂ : ℝ)) := by
  have hB : (0 : ℝ) < (M : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (by omega)) 4
  let nL : Fin 8 → ℕ :=
    ![p₁ * q₂ * 1 * 1, p₁ * q₁ * 1 * 1, p₁ * 1 * 1 * 1, p₁ * q₁ * q₂ * 1,
      p₁ * p₂ * q₂ * 1, p₁ * p₂ * q₁ * 1, p₁ * p₂ * 1 * 1, p₁ * p₂ * q₁ * q₂]
  let nR : Fin 8 → ℕ :=
    ![p₂ * q₁ * 1 * 1, p₂ * q₂ * 1 * 1, p₂ * q₁ * q₂ * 1, p₂ * 1 * 1 * 1,
      q₁ * 1 * 1 * 1, q₂ * 1 * 1 * 1, q₁ * q₂ * 1 * 1, 1 * 1 * 1 * 1]
  let term : Fin 8 → ℝ → ℝ := fun k t ↦
    Real.cos ((Real.log (nL k : ℝ) - Real.log (nR k : ℝ)) * t)
  have hfun : (fun t : ℝ ↦
      Real.cos (t * Real.log (p₁ : ℝ)) * Real.cos (t * Real.log (p₂ : ℝ)) *
      Real.cos (t * Real.log (q₁ : ℝ)) * Real.cos (t * Real.log (q₂ : ℝ))) =
      fun t : ℝ ↦ (1 / 8 : ℝ) * ∑ k : Fin 8, term k t := by
    funext t; rw [cos_quad_eq_sum, Fin.sum_univ_eight]; dsimp [term, nL, nR]
    simp only [log_prod4, hp₁, hp₂, hq₁, hq₂, le_rfl, Nat.cast_one, Real.log_one, add_zero]
    congr 1; simp only [show ∀ a b c d : ℝ, t * a - t * b - (t * c - t * d) = (a + d - (b + c)) * t
        by intros; ring,
      show ∀ a b c d : ℝ, t * a - t * b + (t * c - t * d) = (a + c - (b + d)) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a - t * b - (t * c + t * d) = (a - (b + c + d)) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a - t * b + (t * c + t * d) = (a + c + d - b) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a + t * b - (t * c - t * d) = (a + b + d - c) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a + t * b + (t * c - t * d) = (a + b + c - d) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a + t * b - (t * c + t * d) = (a + b - (c + d)) * t by intros; ring,
      show ∀ a b c d : ℝ, t * a + t * b + (t * c + t * d) = (a + b + c + d - 0) * t by
        intros; ring]
  rw [hfun, MeasureTheory.integral_const_mul,
    integral_finsetSum_Icc Finset.univ fun _ _ ↦ by fun_prop, Fin.sum_univ_eight]
  have hge : ∀ k : Fin 8, -(2 * (M : ℝ) ^ 4) ≤ ∫ t in Set.Icc T (2 * T), term k t := fun k ↦ by
    have hL : 1 ≤ nL k ∧ (nL k : ℝ) ≤ (M : ℝ) ^ 4 := by
      fin_cases k <;> exact prod4_bounds (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have hR : 1 ≤ nR k ∧ (nR k : ℝ) ≤ (M : ℝ) ^ 4 := by
      fin_cases k <;> exact prod4_bounds (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    exact integral_cos_log_sub_log_ge hT hB hL.1 hR.1 hL.2 hR.2
  split_ifs with hdiag
  · rcases hdiag with ⟨rfl, rfl⟩
    have h0 : ∫ t in Set.Icc T (2 * T), term 0 t = T := by
      dsimp [term, nL, nR]; rw [sub_self, integral_cos_zero hT]
    have h1 : ∫ t in Set.Icc T (2 * T), term 1 t = T := by
      dsimp [term, nL, nR]; rw [sub_self, integral_cos_zero hT]
    linarith [h0, h1, hge 2, hge 3, hge 4, hge 5, hge 6, hge 7]
  · linarith [hge 0, hge 1, hge 2, hge 3, hge 4, hge 5, hge 6, hge 7]

private lemma integral_cosPrimeSum_pow_two_mul_le {s : Finset ℕ} {q M : ℕ} {T : ℝ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M)
    (c : ℕ → ℝ) (hT : 0 ≤ T) :
    ∫ t in Set.Icc T (2 * T), (∑ p ∈ s, c p * Real.cos (t * Real.log (p : ℝ))) ^ (2 * q) ≤
      (T + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) * (∑ p ∈ s, c p ^ 2) ^ q := by
  let g : ℝ → ℂ := fun t ↦ ∑ p ∈ s, (c p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hre : ∀ t : ℝ, (g t).re = ∑ p ∈ s, c p * Real.cos (t * Real.log (p : ℝ)) := fun t ↦ by
    dsimp [g]; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs p hp).pos
    have hcpow : (p : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        Complex.exp ((-(t * Real.log (p : ℝ)) : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]; congr 1; push_cast; ring
    rw [hcpow, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]
    simp [Real.cos_neg]
  have hmono : ∫ t in Set.Icc T (2 * T),
      (∑ p ∈ s, c p * Real.cos (t * Real.log (p : ℝ))) ^ (2 * q) ≤
      ∫ t in Set.Icc T (2 * T), ‖g t‖ ^ (2 * q) :=
    MeasureTheory.setIntegral_mono_on
      ((continuous_finsetSum s fun _ _ ↦ by fun_prop).pow _).continuousOn.integrableOn_Icc
      ((continuous_finsetSum s fun p hp ↦ continuous_const.mul
        ((continuous_const.mul Complex.continuous_ofReal).neg.const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr (hs p hp).ne_zero)))).norm.pow
        _).continuousOn.integrableOn_Icc measurableSet_Icc fun t _ ↦ by
          rw [← hre t, pow_mul, pow_mul, ← sq_abs]
          exact pow_le_pow_left₀ (sq_nonneg _)
            (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g t)) 2) q
  have hdir := AnalyticNumberTheory.integral_norm_sum_prime_cpow_pow_two_mul_le (q := q)
    hs hM hM_pos (fun p ↦ (c p : ℂ)) (by linarith : T ≤ 2 * T)
  rw [show ∑ p ∈ s, ‖(c p : ℂ)‖ ^ 2 = ∑ p ∈ s, c p ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs],
    show 2 * T - T = T by ring] at hdir
  exact hmono.trans hdir

private noncomputable def harperProfile (x : ℝ) : ℝ := Real.exp (-x) * (1 - x)

private lemma harperProfile_mvt {c₁ s : ℝ} (hc₁ : 1 < c₁) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 / 3 : ℝ) * (1 - 1 / c₁) * s ≤ harperProfile (s / c₁) - harperProfile s ∧
      harperProfile (s / c₁) - harperProfile s ≤ 2 * (1 - 1 / c₁) * s := by
  have hderiv : ∀ x : ℝ, HasDerivAt harperProfile (-Real.exp (-x) * (2 - x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hmul : HasDerivAt harperProfile (-Real.exp (-x) * (1 - x) + Real.exp (-x) * -1) x :=
      h1.mul (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ))
    convert hmul using 1; ring
  have hlt : s / c₁ < s := div_lt_self hs0 hc₁
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope harperProfile
    (fun x ↦ -Real.exp (-x) * (2 - x)) hlt
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
  have hsub : s - s / c₁ = (1 - 1 / c₁) * s := by ring
  have hdiff_eq : harperProfile (s / c₁) - harperProfile s =
      Real.exp (-ξ) * (2 - ξ) * ((1 - 1 / c₁) * s) := by
    have h1 := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope; rw [hsub] at h1; linarith
  have hξ0 : 0 ≤ ξ := (div_pos hs0 (by linarith)).le.trans hξ.1.le
  have hξ1 : ξ ≤ 1 := hξ.2.le.trans hs1
  have hexp_le : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-ξ) :=
    (one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).trans
      (by rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith))
  have hc_ge : (1 / 3 : ℝ) ≤ Real.exp (-ξ) * (2 - ξ) := by nlinarith
  have hc_le : Real.exp (-ξ) * (2 - ξ) ≤ 2 := by nlinarith [Real.exp_pos (-ξ)]
  have hεs_pos : 0 ≤ (1 - 1 / c₁) * s := by rw [← hsub]; exact (sub_pos.mpr hlt).le
  rw [hdiff_eq]; exact ⟨by nlinarith, by nlinarith⟩

private lemma mertens_diff_bounds {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log y) - Real.log (Real.log x) - 30 / Real.log x ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) ∧
    ∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) ≤
      Real.log (Real.log y) - Real.log (Real.log x) + 30 / Real.log x := by
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
  rw [Finset.sum_sdiff_eq_sub hsub, ← EulerProduct.mertensSecondSum_eq,
    ← EulerProduct.mertensSecondSum_eq]
  have hmx := abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    hx)
  have hmy := abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (hx.trans hxy))
  have h15 : 15 / Real.log y ≤ 15 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hxy)
  have h30 : 15 / Real.log x + 15 / Real.log x = 30 / Real.log x := by ring
  exact ⟨by linarith [hmx.2, hmy.1], by linarith [hmx.1, hmy.2]⟩

private lemma exists_riemannZeta_ne_zero_on_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t₁ ∈ Set.Ioo a b, riemannZeta ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I) ≠ 0 := by
  by_contra hall; push Not at hall
  let U : Set ℂ := {z : ℂ | z.re < 1}
  have hU_conv : Convex ℝ U := fun x hx y hy u v hu hv huv ↦ by
    change (u • x + v • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re < 1 := hx; have hy' : y.re < 1 := hy
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv; subst huv; simpa using hy'
    · nlinarith
  have hU_ana : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_riemannZeta fun h1 ↦ by
        have : z.re < 1 := hz; rw [h1, Complex.one_re] at this; exact lt_irrefl _ this)
      |>.differentiableWithinAt) (isOpen_lt Complex.continuous_re continuous_const)
  set t₀ : ℝ := (a + b) / 2; set z₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I
  have hcl : z₀ ∈ closure ({z : ℂ | riemannZeta z = 0} \ {z₀}) := by
    rw [Metric.mem_closure_iff]; intro r hr
    set δ : ℝ := min ((b - a) / 4) (r / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨(1 / 2 : ℂ) + ((t₀ + δ : ℝ) : ℂ) * Complex.I,
      ⟨hall (t₀ + δ) ⟨by dsimp [t₀]; linarith,
        by dsimp [t₀]; linarith [min_le_left ((b - a) / 4) (r / 2)]⟩,
        fun hz_eq ↦ by have him := congr_arg Complex.im hz_eq; simp [z₀] at him; linarith⟩, ?_⟩
    rw [dist_eq_norm, show z₀ - ((1 / 2 : ℂ) + ((t₀ + δ : ℝ) : ℂ) * Complex.I) =
        (-(δ : ℂ)) * Complex.I by dsimp [z₀]; push_cast; ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, Complex.norm_I,
      mul_one]
    linarith [min_le_right ((b - a) / 4) (r / 2)]
  have hζ0 : riemannZeta 0 = 0 :=
    hU_ana.eqOn_zero_of_preconnected_of_mem_closure hU_conv.isPreconnected
      (by change z₀.re < 1; simp [z₀]; norm_num) hcl (by change (0 : ℂ).re < 1; simp)
  rw [riemannZeta_zero] at hζ0; norm_num at hζ0

/-! ### Concrete Parameters and Harper Index Computation -/

private noncomputable def overlapU : ℝ := Real.exp 500
private noncomputable def overlapC1 : ℝ := 1 + 1 / (10 : ℝ) ^ 35
private noncomputable def overlapC2 : ℝ := 1000
private noncomputable def overlapT : ℝ := Real.exp (Real.exp overlapU)
private noncomputable def overlapEps : ℝ := 1 - 1 / overlapC1

private lemma overlapC1_gt_one : 1 < overlapC1 := by dsimp [overlapC1]; norm_num
private lemma overlapC1_le_two : overlapC1 ≤ 2 := by dsimp [overlapC1]; norm_num
private lemma overlapEps_ge : 1 / (2 * (10 : ℝ) ^ 35) ≤ overlapEps := by
  dsimp [overlapEps, overlapC1]; norm_num
private lemma overlapEps_le : overlapEps ≤ 1 / (10 : ℝ) ^ 35 := by
  dsimp [overlapEps, overlapC1]; norm_num
private lemma overlapU_ge : (10 : ℝ) ^ 150 ≤ overlapU := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (10 : ℝ) ^ 150 = ((10 : ℝ) ^ 3) ^ 50 := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ 10) ^ 50 := pow_le_pow_left₀ (by positivity) (by norm_num) 50
    _ = (2 : ℝ) ^ 500 := by rw [← pow_mul]
    _ ≤ (Real.exp 1) ^ 500 := pow_le_pow_left₀ (by positivity) he2 500
    _ = overlapU := by rw [← Real.exp_nat_mul]; dsimp [overlapU]; norm_num
private lemma overlapSqrtU_ge : (10 : ℝ) ^ 75 ≤ Real.sqrt overlapU :=
  Real.le_sqrt_of_sq_le ((show ((10 : ℝ) ^ 75) ^ 2 = (10 : ℝ) ^ 150 by rw [← pow_mul]).trans_le
    overlapU_ge)
private lemma overlapT_ge_threshold :
    Real.exp (Real.exp ((10000 * (1 : ℝ)) ^ 2)) ≤ overlapT :=
  Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
    ((by norm_num : (10000 * (1 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 150).trans overlapU_ge))
private lemma overlapT_gt_exp_one : Real.exp 1 < overlapT :=
  Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp overlapU, overlapU_ge,
    show (1 : ℝ) < (10 : ℝ) ^ 150 by norm_num])
private lemma overlapT_pos : 0 < overlapT := Real.exp_pos _
private lemma overlapT_ge_one : 1 ≤ overlapT := by
  linarith [overlapT_gt_exp_one, Real.add_one_le_exp (1 : ℝ)]
private lemma overlap_log_T : Real.log overlapT = Real.exp overlapU := Real.log_exp _
private lemma overlap_log_log_T : Real.log (Real.log overlapT) = overlapU := by
  rw [overlap_log_T, Real.log_exp]

private lemma overlapBeta_one : harperBeta overlapC1 overlapT 1 = Real.exp (-overlapC2 * 1) := by
  rw [harperBeta_succ, pow_zero, overlap_log_log_T]; dsimp [overlapU, overlapC2]
  rw [show -(1000 : ℝ) * 1 = -((2 : ℕ) * (500 : ℝ)) by norm_num, Real.exp_neg,
    Real.exp_nat_mul, one_div]

private lemma overlapIndex_eq_two : harperIndex overlapC1 overlapC2 1 overlapT = 2 := by
  have h2 := (two_le_harperIndex_of_beta_one_le overlapC1_gt_one overlapT_gt_exp_one
    overlapBeta_one.le).1
  by_contra hne
  have hle := (harperBeta_strictMono overlapC1_gt_one overlapT_gt_exp_one).monotone
    (by omega : 2 ≤ harperIndex overlapC1 overlapC2 1 overlapT - 1)
  have hsub := harperBeta_harperIndex_sub_one_le overlapC1 overlapC2 1 overlapT
    overlapC1_gt_one overlapT_gt_exp_one
  have hgt : Real.exp (-overlapC2 * 1) < harperBeta overlapC1 overlapT 2 := by
    rw [harperBeta_ratio overlapC1 overlapT le_rfl, overlapBeta_one]
    nlinarith [overlapC1_gt_one, Real.exp_pos (-overlapC2 * 1)]
  linarith

private noncomputable def overlapBeta1 : ℝ := harperBeta overlapC1 overlapT 1
private noncomputable def overlapBeta2 : ℝ := harperBeta overlapC1 overlapT 2
private noncomputable def overlapL1 : ℝ := overlapBeta1 * Real.log overlapT
private noncomputable def overlapL2 : ℝ := overlapBeta2 * Real.log overlapT
private noncomputable def overlapM1 : ℕ := ⌊overlapT ^ overlapBeta1⌋₊ + 1
private noncomputable def overlapM2 : ℕ := ⌊overlapT ^ overlapBeta2⌋₊ + 1

private lemma overlapBeta1_pos : 0 < overlapBeta1 :=
  harperBeta_pos (by linarith [overlapC1_gt_one]) overlapT_gt_exp_one le_rfl
private lemma overlapBeta2_pos : 0 < overlapBeta2 :=
  harperBeta_pos (by linarith [overlapC1_gt_one]) overlapT_gt_exp_one (by norm_num)
private lemma overlapBeta2_eq : overlapBeta2 = overlapC1 * overlapBeta1 :=
  harperBeta_ratio overlapC1 overlapT le_rfl
private lemma overlapBeta1_le_inv : overlapBeta1 ≤ 1 / (10 : ℝ) ^ 150 := by
  dsimp [overlapBeta1]; rw [harperBeta_succ, pow_zero, overlap_log_log_T]
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [overlapU_ge, show (1 : ℝ) ≤ (10 : ℝ) ^ 150 by norm_num])
private lemma overlapBeta2_lt_one_sixteenth : overlapBeta2 < 1 / 16 := by
  rw [overlapBeta2_eq]; nlinarith [overlapBeta1_le_inv, overlapC1_le_two, overlapBeta1_pos,
    show (2 : ℝ) * (1 / (10 : ℝ) ^ 150) < 1 / 16 by norm_num]
private lemma overlapL1_eq_exp : overlapL1 = Real.exp (overlapU - 1000) := by
  dsimp [overlapL1, overlapBeta1]
  rw [overlapBeta_one, overlap_log_T, ← Real.exp_add]; dsimp [overlapC2]; congr 1; ring
private lemma overlapL1_ge : (10 : ℝ) ^ 100 ≤ overlapL1 := by
  rw [overlapL1_eq_exp]; linarith [Real.add_one_le_exp (overlapU - 1000), overlapU_ge,
    show (10 : ℝ) ^ 100 + 1000 ≤ (10 : ℝ) ^ 150 by norm_num]
private lemma overlapL2_eq : overlapL2 = overlapC1 * overlapL1 := by
  dsimp [overlapL2, overlapL1]; rw [overlapBeta2_eq]; ring
private lemma overlap_T_rpow_beta1_div_four_ge :
    (10 : ℝ) ^ 50 ≤ overlapT ^ (overlapBeta1 / 4) := by
  rw [Real.rpow_def_of_pos overlapT_pos,
    show Real.log overlapT * (overlapBeta1 / 4) = overlapL1 / 4 by dsimp [overlapL1]; ring]
  linarith [Real.add_one_le_exp (overlapL1 / 4), overlapL1_ge,
    show (4 : ℝ) * (10 : ℝ) ^ 50 ≤ (10 : ℝ) ^ 100 by norm_num]

private lemma overlap_T_rpow_half_le_inv_T :
    overlapT ^ (1 / 2 : ℝ) ≤ (1 / (10 : ℝ) ^ 140) * overlapT := by
  have hge : (10 : ℝ) ^ 140 ≤ overlapT ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos overlapT_pos, overlap_log_T]
    linarith [Real.add_one_le_exp (Real.exp overlapU * (1 / 2)), Real.add_one_le_exp overlapU,
      overlapU_ge, show (2 : ℝ) * (10 : ℝ) ^ 140 ≤ (10 : ℝ) ^ 150 by norm_num]
  have hmul := mul_le_mul_of_nonneg_left hge (Real.rpow_pos_of_pos overlapT_pos (1 / 2 : ℝ)).le
  rw [← Real.rpow_add overlapT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
  have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (1 : ℝ) / (10 : ℝ) ^ 140)
  linarith [show overlapT ^ (1 / 2 : ℝ) * (10 : ℝ) ^ 140 * (1 / (10 : ℝ) ^ 140) =
    overlapT ^ (1 / 2 : ℝ) by field_simp]

private lemma overlapM1_pow_le_T_div {q : ℕ} (hq : q ≤ 8) :
    (overlapM1 : ℝ) ^ q ≤ (256 / (10 : ℝ) ^ 140) * overlapT := by
  have hM1_ge1 : (1 : ℝ) ≤ (overlapM1 : ℝ) := by
    dsimp [overlapM1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊overlapT ^ overlapBeta1⌋₊]
  have hM1_le : (overlapM1 : ℝ) ≤ 2 * overlapT ^ overlapBeta1 := by
    dsimp [overlapM1]; push_cast
    linarith [Nat.floor_le (Real.rpow_nonneg overlapT_pos.le overlapBeta1),
      Real.one_le_rpow overlapT_ge_one overlapBeta1_pos.le]
  have h8 : (overlapM1 : ℝ) ^ 8 ≤ 256 * overlapT ^ (1 / 2 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le 8
    rw [mul_pow, ← Real.rpow_natCast (overlapT ^ overlapBeta1) 8,
      ← Real.rpow_mul overlapT_pos.le] at h1
    have h3 : overlapT ^ (overlapBeta1 * (8 : ℕ)) ≤ overlapT ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by
        push_cast; linarith [overlapBeta1_le_inv,
          show (8 : ℝ) * (1 / (10 : ℝ) ^ 150) ≤ 1 / 2 by norm_num])
    norm_num at h1; linarith
  have hq8 := pow_le_pow_right₀ hM1_ge1 hq
  linarith [overlap_T_rpow_half_le_inv_T]

private lemma overlapM2_le_T_div : 2 * Real.pi * (overlapM2 : ℝ) ≤ overlapT := by
  have hM2_le : (overlapM2 : ℝ) ≤ 2 * overlapT ^ overlapBeta2 := by
    dsimp [overlapM2]; push_cast
    linarith [Nat.floor_le (Real.rpow_nonneg overlapT_pos.le overlapBeta2),
      Real.one_le_rpow overlapT_ge_one overlapBeta2_pos.le]
  have hpow : overlapT ^ overlapBeta2 ≤ overlapT ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by linarith [overlapBeta2_lt_one_sixteenth])
  have hstep : 2 * Real.pi * (overlapM2 : ℝ) ≤ 16 * overlapT ^ (1 / 2 : ℝ) := by
    nlinarith [Real.pi_pos, Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) overlapM2,
      Real.rpow_pos_of_pos overlapT_pos (1 / 2 : ℝ)]
  nlinarith [overlap_T_rpow_half_le_inv_T, overlapT_pos,
    show (16 : ℝ) / (10 : ℝ) ^ 140 ≤ 1 by norm_num]

/-! ### Prime Blocks, Coefficients, and Coefficient-Square Bounds -/

private noncomputable def overlapP1 : Finset ℕ := harperBlockPrimes overlapC1 overlapT 1
private noncomputable def overlapP2 : Finset ℕ := harperBlockPrimes overlapC1 overlapT 2
private noncomputable def overlapS (p : ℕ) : ℝ := Real.log (p : ℝ) / overlapL1
private noncomputable def overlapA (p : ℕ) : ℝ := harperProfile (overlapS p) / Real.sqrt (p : ℝ)
private noncomputable def overlapB (p : ℕ) : ℝ :=
  harperProfile (overlapS p / overlapC1) / Real.sqrt (p : ℝ)
private noncomputable def overlapD (p : ℕ) : ℝ := overlapB p - overlapA p
private noncomputable def overlapW (p : ℕ) : ℝ :=
  harperProfile (Real.log (p : ℝ) / overlapL2) / Real.sqrt (p : ℝ)

private lemma overlapP1_eq_primesLE : overlapP1 = Nat.primesLE ⌊overlapT ^ overlapBeta1⌋₊ := by
  ext p
  simp only [overlapP1, mem_harperBlockPrimes_iff overlapT_pos.le, Nat.sub_self, harperBeta_zero,
    Real.rpow_zero, Nat.mem_primesLE, Nat.le_floor_iff (Real.rpow_nonneg overlapT_pos.le _)]
  exact ⟨fun ⟨hp, _, hle⟩ ↦ ⟨hle, hp⟩,
    fun ⟨hle, hp⟩ ↦ ⟨hp, by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.two_le], hle⟩⟩

private lemma overlapS_bounds {p : ℕ} (hp : p ∈ overlapP1) :
    0 < overlapS p ∧ overlapS p ≤ 1 := by
  have hmem := (mem_harperBlockPrimes_iff overlapT_pos.le).mp hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmem.1.two_le
  have hL1_pos : 0 < overlapL1 := by linarith [overlapL1_ge]
  exact ⟨div_pos (Real.log_pos (by linarith)) hL1_pos, (div_le_one hL1_pos).mpr
    ((Real.log_le_log (by linarith) hmem.2.2).trans_eq (Real.log_rpow overlapT_pos _))⟩

private lemma harperProfile_bounds_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ harperProfile x ∧ harperProfile x ≤ 1 := by
  dsimp [harperProfile]
  have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_nonneg (Real.exp_pos _).le (by linarith), by nlinarith [Real.exp_pos (-x)]⟩

private lemma overlapA_bounds {p : ℕ} (hp : p ∈ overlapP1) :
    0 ≤ overlapA p ∧ overlapA p ≤ 1 / Real.sqrt (p : ℝ) := by
  obtain ⟨h0, h1⟩ := harperProfile_bounds_of_Icc (overlapS_bounds hp).1.le (overlapS_bounds hp).2
  exact ⟨div_nonneg h0 (Real.sqrt_nonneg _), div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)⟩

private lemma overlapD_bounds {p : ℕ} (hp : p ∈ overlapP1) :
    (1 / 3 : ℝ) * overlapEps * overlapS p / Real.sqrt (p : ℝ) ≤ overlapD p ∧
      overlapD p ≤ 2 * overlapEps * overlapS p / Real.sqrt (p : ℝ) := by
  obtain ⟨hlo, hhi⟩ :=
    harperProfile_mvt overlapC1_gt_one (overlapS_bounds hp).1 (overlapS_bounds hp).2
  rw [show overlapD p = (harperProfile (overlapS p / overlapC1) - harperProfile (overlapS p)) /
      Real.sqrt (p : ℝ) by dsimp [overlapD, overlapB, overlapA]; ring]
  exact ⟨div_le_div_of_nonneg_right hlo (Real.sqrt_nonneg _),
    div_le_div_of_nonneg_right hhi (Real.sqrt_nonneg _)⟩

private lemma overlapD_nonneg {p : ℕ} (hp : p ∈ overlapP1) : 0 ≤ overlapD p := by
  have hs0 := (overlapS_bounds hp).1; have hε0 : 0 ≤ overlapEps := by linarith [overlapEps_ge]
  exact (div_nonneg (by positivity) (Real.sqrt_nonneg _)).trans (overlapD_bounds hp).1

private lemma overlapW_bounds {p : ℕ} (hp : p ∈ overlapP2) :
    0 ≤ overlapW p ∧ overlapW p ≤ 1 / Real.sqrt (p : ℝ) := by
  have hmem := (mem_harperBlockPrimes_iff overlapT_pos.le).mp hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmem.1.two_le
  have hL2_pos : 0 < overlapL2 := by
    rw [overlapL2_eq]; exact mul_pos (by linarith [overlapC1_gt_one]) (by linarith [overlapL1_ge])
  obtain ⟨h0, h1⟩ := harperProfile_bounds_of_Icc
    (div_nonneg (Real.log_pos (by linarith)).le hL2_pos.le)
    ((div_le_one hL2_pos).mpr
      ((Real.log_le_log (by linarith) hmem.2.2).trans_eq (Real.log_rpow overlapT_pos _)))
  exact ⟨div_nonneg h0 (Real.sqrt_nonneg _), div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)⟩

private lemma harperG_re_eq_cosPrimeSum (i j : ℕ) (hj : j = 1 ∨ j = 2) (t : ℝ) :
    (harperG overlapC1 overlapT i j t).re =
      ∑ p ∈ harperBlockPrimes overlapC1 overlapT i,
        (harperProfile (Real.log (p : ℝ) / (harperBeta overlapC1 overlapT j * Real.log overlapT)) /
          Real.sqrt (p : ℝ)) * Real.cos (t * Real.log (p : ℝ)) := by
  rw [harperG_re]
  have hβ_pos : 0 < harperBeta overlapC1 overlapT j := by
    rcases hj with rfl | rfl; exacts [overlapBeta1_pos, overlapBeta2_pos]
  have hL_pos : 0 < harperBeta overlapC1 overlapT j * Real.log overlapT := by
    rw [overlap_log_T]; exact mul_pos hβ_pos (Real.exp_pos _)
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp).pos
  set L : ℝ := harperBeta overlapC1 overlapT j * Real.log overlapT
  have hlog_div : Real.log (overlapT ^ harperBeta overlapC1 overlapT j / (p : ℝ)) /
      Real.log (overlapT ^ harperBeta overlapC1 overlapT j) = 1 - Real.log (p : ℝ) / L := by
    rw [Real.log_div (Real.rpow_pos_of_pos overlapT_pos _).ne' hp_pos.ne',
      Real.log_rpow overlapT_pos, sub_div, div_self hL_pos.ne']
  rw [hlog_div, Real.rpow_add hp_pos, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos,
    harperProfile, show Real.log (p : ℝ) * (1 / L) = Real.log (p : ℝ) / L by ring, Real.exp_neg]
  have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hexp_ne : Real.exp (Real.log (p : ℝ) / L) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

private lemma overlap_T_beta1_ge_two : 2 ≤ overlapT ^ overlapBeta1 := by
  have hle := Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by linarith [overlapBeta1_pos] :
    overlapBeta1 / 4 ≤ overlapBeta1)
  linarith [overlap_T_rpow_beta1_div_four_ge, show (2 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]

private lemma sum_overlapA_sq_le : ∑ p ∈ overlapP1, overlapA p ^ 2 ≤ overlapU := by
  have h1 : ∑ p ∈ overlapP1, overlapA p ^ 2 ≤
      EulerProduct.mertensSecondSum (overlapT ^ overlapBeta1) := by
    rw [overlapP1_eq_primesLE, EulerProduct.mertensSecondSum_eq]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp1 : p ∈ overlapP1 := overlapP1_eq_primesLE ▸ hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp1).pos
    exact (pow_le_pow_left₀ (overlapA_bounds hp1).1 (overlapA_bounds hp1).2 2).trans_eq
      (by rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le])
  have hdiff := (mertens_diff_bounds (le_rfl : (2 : ℝ) ≤ 2) overlap_T_beta1_ge_two).2
  have hsub : Nat.primesLE ⌊(2 : ℝ)⌋₊ ⊆ Nat.primesLE ⌊overlapT ^ overlapBeta1⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono overlap_T_beta1_ge_two), hp.2⟩
  rw [Finset.sum_sdiff_eq_sub hsub, ← EulerProduct.mertensSecondSum_eq,
    ← EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_two] at hdiff
  have hlogL1 : Real.log (Real.log (overlapT ^ overlapBeta1)) = overlapU - 1000 := by
    rw [Real.log_rpow overlapT_pos, show overlapBeta1 * Real.log overlapT = overlapL1 from rfl,
      overlapL1_eq_exp, Real.log_exp]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloglog2_ge : -1 ≤ Real.log (Real.log 2) := by
    have h := Real.log_le_log (by positivity) hlog2_ge
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h30 : 30 / Real.log 2 ≤ 60 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

private lemma sum_overlapA_sq_ge : overlapU / 8 ≤ ∑ p ∈ overlapP1, overlapA p ^ 2 := by
  set x : ℝ := Real.exp 2; set y : ℝ := overlapT ^ (overlapBeta1 / 4)
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx_le_y : x ≤ y := by
    have hexp2 : x ≤ 9 := by
      rw [show x = (Real.exp 1) ^ 2 by dsimp [x]; rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith [overlap_T_rpow_beta1_div_four_ge, show (9 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
  set Q : Finset ℕ := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hQ_sub : Q ⊆ overlapP1 := fun p hp ↦ by
    rw [overlapP1_eq_primesLE, Nat.mem_primesLE]
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨hp'.1.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by linarith [overlapBeta1_pos]))), hp'.2⟩
  have hQ_le : (1 / 4 : ℝ) * ∑ p ∈ Q, (1 / (p : ℝ)) ≤ ∑ p ∈ overlapP1, overlapA p ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ sq_nonneg _)
    have hpy : (p : ℝ) ≤ y :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1).trans
        (Nat.floor_le (by linarith))
    have hp_pos : (0 : ℝ) < (p : ℝ) :=
      Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes (hQ_sub hp)).pos
    have hs_le : overlapS p ≤ 1 / 4 := (div_le_iff₀ (by linarith [overlapL1_ge])).mpr
      ((Real.log_le_log hp_pos hpy).trans_eq
        (by dsimp [y, overlapL1]; rw [Real.log_rpow overlapT_pos]; ring))
    have ha_ge : (1 / 2 : ℝ) / Real.sqrt (p : ℝ) ≤ overlapA p := div_le_div_of_nonneg_right
      (by dsimp [harperProfile]; nlinarith [Real.add_one_le_exp (-overlapS p)]) (Real.sqrt_nonneg _)
    exact (show (1 / 4 : ℝ) * (1 / (p : ℝ)) = ((1 / 2 : ℝ) / Real.sqrt (p : ℝ)) ^ 2 by
      rw [div_pow, Real.sq_sqrt hp_pos.le]; ring).trans_le
        (pow_le_pow_left₀ (by positivity) ha_ge 2)
  have hdiff := (mertens_diff_bounds hx2 hx_le_y).1
  rw [show Real.log x = 2 from Real.log_exp 2,
    show Real.log (Real.log y) = overlapU - 1000 - Real.log 4 by
      rw [show Real.log y = overlapL1 / 4 by
          dsimp [y, overlapL1]; rw [Real.log_rpow overlapT_pos]; ring,
        Real.log_div (by linarith [overlapL1_ge]) (by norm_num), overlapL1_eq_exp,
        Real.log_exp]] at hdiff
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    overlapU_ge, show (2050 : ℝ) ≤ (10 : ℝ) ^ 150 by norm_num]

private lemma sum_overlapD_sq_ge :
    overlapEps ^ 2 / 72 ≤ ∑ p ∈ overlapP1, overlapD p ^ 2 := by
  set x : ℝ := overlapT ^ (overlapBeta1 / 2); set y : ℝ := overlapT ^ overlapBeta1
  have hx_ge : (10 : ℝ) ^ 50 ≤ x := overlap_T_rpow_beta1_div_four_ge.trans
    (Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by linarith [overlapBeta1_pos]))
  have hx2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
  have hx_le_y : x ≤ y :=
    Real.rpow_le_rpow_of_exponent_le overlapT_ge_one (by linarith [overlapBeta1_pos])
  set Q : Finset ℕ := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hQ_sub : Q ⊆ overlapP1 := fun _ hp ↦ overlapP1_eq_primesLE.symm ▸ (Finset.mem_sdiff.mp hp).1
  have hQ_le : (overlapEps ^ 2 / 36) * ∑ p ∈ Q, (1 / (p : ℝ)) ≤
      ∑ p ∈ overlapP1, overlapD p ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ sq_nonneg _)
    have hp1 : p ∈ overlapP1 := hQ_sub hp
    have hpx : x < (p : ℝ) := (Nat.lt_floor_add_one x).trans_le (by
      exact_mod_cast (show ⌊x⌋₊ < p by
        by_contra hle; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr
          ⟨Nat.le_of_not_lt hle, (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2⟩)))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp1).pos
    have hs_ge : (1 / 2 : ℝ) ≤ overlapS p := (le_div_iff₀ (by linarith [overlapL1_ge])).mpr
      ((show (1 / 2 : ℝ) * overlapL1 = Real.log x by
          dsimp [x, overlapL1]; rw [Real.log_rpow overlapT_pos]; ring).trans_le
        (Real.log_le_log (by linarith) hpx.le))
    have hε0 : 0 ≤ overlapEps := by linarith [overlapEps_ge]
    have hd_ge : (overlapEps / 6) / Real.sqrt (p : ℝ) ≤ overlapD p :=
      (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)).trans
        (overlapD_bounds hp1).1
    exact (show (overlapEps ^ 2 / 36) * (1 / (p : ℝ)) = ((overlapEps / 6) / Real.sqrt (p : ℝ)) ^ 2
      by rw [div_pow, Real.sq_sqrt hp_pos.le]; ring).trans_le
      (pow_le_pow_left₀ (by positivity) hd_ge 2)
  have hdiff := (mertens_diff_bounds hx2 hx_le_y).1
  have hL1_pos : 0 < overlapL1 := by linarith [overlapL1_ge]
  rw [Real.log_rpow overlapT_pos, show overlapBeta1 * Real.log overlapT = overlapL1 from rfl,
    show Real.log x = overlapL1 / 2 by dsimp [x, overlapL1]; rw [Real.log_rpow overlapT_pos]; ring,
    Real.log_div hL1_pos.ne' (by norm_num)] at hdiff
  have h30 : 30 / (overlapL1 / 2) ≤ 1 / 10 := (div_le_iff₀ (by linarith)).mpr
    (by linarith [overlapL1_ge, show (600 : ℝ) ≤ (10 : ℝ) ^ 100 by norm_num])
  have hsum_ge : (1 / 2 : ℝ) ≤ ∑ p ∈ Q, (1 / (p : ℝ)) := by linarith [Real.log_two_gt_d9]
  nlinarith [sq_nonneg overlapEps]

private lemma sum_overlapS_div_le : ∑ p ∈ overlapP1, overlapS p / (p : ℝ) ≤ 2 := by
  have hm := abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le overlap_T_beta1_ge_two)
  rw [show ∑ p ∈ overlapP1, overlapS p / (p : ℝ) =
      (∑ p ∈ overlapP1, Real.log (p : ℝ) / (p : ℝ)) / overlapL1 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp [overlapS]; ring,
    div_le_iff₀ (by linarith [overlapL1_ge]), overlapP1_eq_primesLE]
  have hlog : Real.log (overlapT ^ overlapBeta1) = overlapL1 := Real.log_rpow overlapT_pos _
  linarith [hm.2, overlapL1_ge, show (7 : ℝ) ≤ (10 : ℝ) ^ 100 by norm_num]

private lemma sum_overlapD_sq_le :
    ∑ p ∈ overlapP1, overlapD p ^ 2 ≤ 8 * overlapEps ^ 2 := by
  have h1 : ∑ p ∈ overlapP1, overlapD p ^ 2 ≤
      4 * overlapEps ^ 2 * ∑ p ∈ overlapP1, overlapS p / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp).pos
    obtain ⟨hs0, hs1⟩ := overlapS_bounds hp
    exact (pow_le_pow_left₀ (overlapD_nonneg hp) (overlapD_bounds hp).2 2).trans
      ((show (2 * overlapEps * overlapS p / Real.sqrt (p : ℝ)) ^ 2 =
          4 * overlapEps ^ 2 * (overlapS p ^ 2 / (p : ℝ)) by
          rw [div_pow, Real.sq_sqrt hp_pos.le]; ring).trans_le
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) hp_pos.le)
          (by positivity)))
  linarith [mul_le_mul_of_nonneg_left sum_overlapS_div_le (by positivity : 0 ≤ 4 * overlapEps ^ 2)]

private lemma sum_overlapA_mul_D_le :
    ∑ p ∈ overlapP1, overlapA p * overlapD p ≤ 4 * overlapEps := by
  have h1 : ∑ p ∈ overlapP1, overlapA p * overlapD p ≤
      2 * overlapEps * ∑ p ∈ overlapP1, overlapS p / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp).pos
    exact (mul_le_mul (overlapA_bounds hp).2 (overlapD_bounds hp).2 (overlapD_nonneg hp)
      (by positivity)).trans_eq (by field_simp; rw [Real.sq_sqrt hp_pos.le]; ring)
  have hε0 : 0 ≤ overlapEps := by linarith [overlapEps_ge]
  linarith [mul_le_mul_of_nonneg_left sum_overlapS_div_le (by positivity : 0 ≤ 2 * overlapEps)]

private lemma sum_overlapW_sq_le :
    ∑ p ∈ overlapP2, overlapW p ^ 2 ≤ 2 / (10 : ℝ) ^ 35 := by
  have h1 : ∑ p ∈ overlapP2, overlapW p ^ 2 ≤ ∑ p ∈ overlapP2, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum fun p hp ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp).pos
      exact (pow_le_pow_left₀ (overlapW_bounds hp).1 (overlapW_bounds hp).2 2).trans_eq
        (by rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le])
  have hm := AnalyticNumberTheory.sum_inv_primes_Ioc_le overlap_T_beta1_ge_two
    (show overlapT ^ overlapBeta1 ≤ overlapT ^ overlapBeta2 from
      Real.rpow_le_rpow_of_exponent_le overlapT_ge_one
        (by rw [overlapBeta2_eq]; nlinarith [overlapC1_gt_one, overlapBeta1_pos]))
  have hL1_pos : 0 < overlapL1 := by linarith [overlapL1_ge]
  rw [Real.log_rpow overlapT_pos, show overlapBeta2 * Real.log overlapT = overlapC1 * overlapL1
    from overlapL2_eq, Real.log_rpow overlapT_pos,
    show overlapBeta1 * Real.log overlapT = overlapL1 from rfl,
    mul_div_cancel_right₀ _ hL1_pos.ne'] at hm
  have hlogc : Real.log overlapC1 ≤ 1 / (10 : ℝ) ^ 35 := by
    have h := Real.log_le_sub_one_of_pos (by linarith [overlapC1_gt_one] : 0 < overlapC1)
    dsimp [overlapC1] at h ⊢; linarith
  have h30 : 30 / overlapL1 ≤ 1 / (10 : ℝ) ^ 35 := (div_le_div_iff₀ hL1_pos (by positivity)).mpr
    (by linarith [overlapL1_ge, show (30 : ℝ) * (10 : ℝ) ^ 35 ≤ (10 : ℝ) ^ 100 by norm_num])
  change ∑ p ∈ overlapP2, (1 : ℝ) / (p : ℝ) ≤ _ at hm
  linarith

/-! ### Moment Bounds and Negative-Part Paley–Zygmund Argument -/

private noncomputable def overlapX (t : ℝ) : ℝ := (harperG overlapC1 overlapT 1 1 t).re
private noncomputable def overlapY (t : ℝ) : ℝ := (harperG overlapC1 overlapT 1 2 t).re
private noncomputable def overlapDf (t : ℝ) : ℝ := overlapY t - overlapX t
private noncomputable def overlapWf (t : ℝ) : ℝ := (harperG overlapC1 overlapT 2 2 t).re
private noncomputable def overlapF (t : ℝ) : ℝ := overlapY t ^ 2 - overlapX t ^ 2
private lemma continuous_overlapX : Continuous overlapX :=
  Complex.continuous_re.comp (continuous_harperG overlapC1 overlapT 1 1)
private lemma continuous_overlapY : Continuous overlapY :=
  Complex.continuous_re.comp (continuous_harperG overlapC1 overlapT 1 2)
private lemma continuous_overlapDf : Continuous overlapDf :=
  continuous_overlapY.sub continuous_overlapX
private lemma continuous_overlapWf : Continuous overlapWf :=
  Complex.continuous_re.comp (continuous_harperG overlapC1 overlapT 2 2)
private lemma continuous_overlapF : Continuous overlapF :=
  (continuous_overlapY.pow 2).sub (continuous_overlapX.pow 2)
private lemma overlapX_eq (t : ℝ) :
    overlapX t = ∑ p ∈ overlapP1, overlapA p * Real.cos (t * Real.log (p : ℝ)) :=
  harperG_re_eq_cosPrimeSum 1 1 (Or.inl rfl) t
private lemma overlapDf_eq (t : ℝ) :
    overlapDf t = ∑ p ∈ overlapP1, overlapD p * Real.cos (t * Real.log (p : ℝ)) := by
  dsimp [overlapDf, overlapY, overlapX]
  rw [harperG_re_eq_cosPrimeSum 1 2 (Or.inr rfl), harperG_re_eq_cosPrimeSum 1 1 (Or.inl rfl),
    ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp [overlapD, overlapB, overlapA, overlapS]
  rw [show harperBeta overlapC1 overlapT 2 * Real.log overlapT = overlapC1 * overlapL1 from
    overlapL2_eq, show harperBeta overlapC1 overlapT 1 * Real.log overlapT = overlapL1 from rfl,
    div_div, mul_comm overlapL1 overlapC1]; ring
private lemma overlapWf_eq (t : ℝ) :
    overlapWf t = ∑ p ∈ overlapP2, overlapW p * Real.cos (t * Real.log (p : ℝ)) :=
  harperG_re_eq_cosPrimeSum 2 2 (Or.inr rfl) t
private lemma overlapP1_le_M1 : ∀ p ∈ overlapP1, p ≤ overlapM1 := fun p hp ↦ by
  have := (Nat.mem_primesLE.mp (overlapP1_eq_primesLE ▸ hp)).1; dsimp [overlapM1]; omega
private lemma overlapP2_le_M2 : ∀ p ∈ overlapP2, p ≤ overlapM2 := fun p hp ↦ by
  have := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1; dsimp [overlapM2, overlapBeta2]
  omega

private lemma integral_overlapP1_pow_le {c : ℕ → ℝ} {S : ℝ} (hcS : ∑ p ∈ overlapP1, c p ^ 2 ≤ S)
    {q : ℕ} (hq : q ≤ 4) :
    ∫ t in Set.Icc overlapT (2 * overlapT),
        (∑ p ∈ overlapP1, c p * Real.cos (t * Real.log (p : ℝ))) ^ (2 * q) ≤
      2 * overlapT * (q.factorial : ℝ) * S ^ q := by
  have h := integral_cosPrimeSum_pow_two_mul_le (q := q)
    (fun _ hp ↦ prime_of_mem_harperBlockPrimes hp) overlapP1_le_M1
    (by dsimp [overlapM1]; omega) c overlapT_pos.le
  have h1 : overlapT + 2 * Real.pi * (overlapM1 : ℝ) ^ q ≤ 2 * overlapT := by
    have hMq := overlapM1_pow_le_T_div (by omega : q ≤ 8)
    have hnn : 0 ≤ (overlapM1 : ℝ) ^ q := by positivity
    nlinarith [Real.pi_pos, Real.pi_lt_four, overlapT_pos,
      show (8 : ℝ) * (256 / (10 : ℝ) ^ 140) ≤ 1 by norm_num]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcS q)
    (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) (by positivity [overlapT_pos]))

private lemma integral_overlapX_pow_le (q : ℕ) (hq : q ≤ 4) :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapX t ^ (2 * q) ≤
      2 * overlapT * (q.factorial : ℝ) * overlapU ^ q := by
  simpa only [overlapX_eq] using integral_overlapP1_pow_le sum_overlapA_sq_le hq
private lemma integral_overlapDf_pow_le (q : ℕ) (hq : q ≤ 4) :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapDf t ^ (2 * q) ≤
      2 * overlapT * (q.factorial : ℝ) * (8 * overlapEps ^ 2) ^ q := by
  simpa only [overlapDf_eq] using integral_overlapP1_pow_le sum_overlapD_sq_le hq
private lemma integral_overlapWf_sq_le :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapWf t ^ 2 ≤
      (4 / (10 : ℝ) ^ 35) * overlapT := by
  have h := integral_cosPrimeSum_pow_two_mul_le (q := 1)
    (fun _ hp ↦ prime_of_mem_harperBlockPrimes hp) overlapP2_le_M2
    (by dsimp [overlapM2]; omega) overlapW overlapT_pos.le
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [show (fun t : ℝ ↦ overlapWf t ^ 2) =
      fun t : ℝ ↦ (∑ p ∈ overlapP2, overlapW p * Real.cos (t * Real.log (p : ℝ))) ^ 2 from
      funext fun t ↦ by rw [overlapWf_eq]]
  have h1 : overlapT + 2 * Real.pi * (overlapM2 : ℝ) ≤ 2 * overlapT := by
    linarith [overlapM2_le_T_div]
  exact (h.trans (mul_le_mul h1 sum_overlapW_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity [overlapT_pos]))).trans_eq (by ring)

private lemma overlapP1_card_le_M1 : (overlapP1.card : ℝ) ≤ (overlapM1 : ℝ) := by
  have hsub : overlapP1 ⊆ Finset.range overlapM1 := fun p hp ↦ Finset.mem_range.mpr (by
    have := (Nat.mem_primesLE.mp (overlapP1_eq_primesLE ▸ hp)).1; dsimp [overlapM1]; omega)
  exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
private lemma sum_overlapA_le_M1 : ∑ p ∈ overlapP1, overlapA p ≤ (overlapM1 : ℝ) := by
  have h1 : ∑ p ∈ overlapP1, overlapA p ≤ ∑ _p ∈ overlapP1, (1 : ℝ) :=
    Finset.sum_le_sum fun p hp ↦ (overlapA_bounds hp).2.trans (div_le_one_of_le₀ (by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast (prime_of_mem_harperBlockPrimes hp).one_le :
        (1 : ℝ) ≤ (p : ℝ))) (Real.sqrt_nonneg _))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; exact h1.trans overlapP1_card_le_M1
private lemma sum_overlapD_le_two_M1 : ∑ p ∈ overlapP1, overlapD p ≤ 2 * (overlapM1 : ℝ) := by
  have h1 : ∑ p ∈ overlapP1, overlapD p ≤ ∑ _p ∈ overlapP1, (2 : ℝ) :=
    Finset.sum_le_sum fun p hp ↦ by
      have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt
          (by exact_mod_cast (prime_of_mem_harperBlockPrimes hp).one_le : (1 : ℝ) ≤ (p : ℝ))
      obtain ⟨hs0, hs1⟩ := overlapS_bounds hp
      have hε1 : overlapEps ≤ 1 := by
        linarith [overlapEps_le, show (1 : ℝ) / (10 : ℝ) ^ 35 ≤ 1 by norm_num]
      exact (overlapD_bounds hp).2.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith [overlapP1_card_le_M1]

private lemma integral_overlapX_mul_Df_le :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapX t * overlapDf t ≤
      (5 / 2 : ℝ) * overlapEps * overlapT := by
  have hexpand : (fun t : ℝ ↦ overlapX t * overlapDf t) =
      fun t : ℝ ↦ ∑ p ∈ overlapP1, ∑ q ∈ overlapP1, (overlapA p * overlapD q) *
        ((1 / 2 : ℝ) * Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t) +
         (1 / 2 : ℝ) * Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) := by
    funext t; rw [overlapX_eq, overlapDf_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcos : Real.cos (t * Real.log (p : ℝ)) * Real.cos (t * Real.log (q : ℝ)) =
        (1 / 2 : ℝ) * Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t) +
        (1 / 2 : ℝ) * Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t) := by
      have h1 := Real.cos_sub (t * Real.log (p : ℝ)) (t * Real.log (q : ℝ))
      have h2 := Real.cos_add (t * Real.log (p : ℝ)) (t * Real.log (q : ℝ))
      rw [show t * Real.log (p : ℝ) - t * Real.log (q : ℝ) =
        (Real.log (p : ℝ) - Real.log (q : ℝ)) * t by ring] at h1
      rw [show t * Real.log (p : ℝ) + t * Real.log (q : ℝ) =
        (Real.log (p : ℝ) + Real.log (q : ℝ)) * t by ring] at h2
      linarith
    rw [show overlapA p * Real.cos (t * Real.log (p : ℝ)) *
        (overlapD q * Real.cos (t * Real.log (q : ℝ))) = (overlapA p * overlapD q) *
        (Real.cos (t * Real.log (p : ℝ)) * Real.cos (t * Real.log (q : ℝ))) by ring, hcos]
  have hint_eq : ∫ t in Set.Icc overlapT (2 * overlapT), overlapX t * overlapDf t =
      ∑ p ∈ overlapP1, ∑ q ∈ overlapP1, (overlapA p * overlapD q) *
        ((1 / 2 : ℝ) * (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) +
         (1 / 2 : ℝ) * (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t))) := by
    rw [hexpand, integral_finsetSum_Icc _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum_Icc _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
        (by fun_prop : Continuous _).continuousOn.integrableOn_Icc,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hint_eq]
  have hM1_ge1 : (1 : ℝ) ≤ (overlapM1 : ℝ) := by
    dsimp [overlapM1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊overlapT ^ overlapBeta1⌋₊]
  have hsum_le :
      (∑ p ∈ overlapP1, ∑ q ∈ overlapP1, (overlapA p * overlapD q) *
        ((1 / 2 : ℝ) * (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) +
         (1 / 2 : ℝ) * (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)))) ≤
      ∑ p ∈ overlapP1, ∑ q ∈ overlapP1,
        ((if p = q then (1 / 2 : ℝ) * overlapT * (overlapA p * overlapD p) else 0) +
          (overlapA p * overlapD q) * (2 * (overlapM1 : ℝ))) :=
    Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ by
      have had0 := mul_nonneg (overlapA_bounds hp).1 (overlapD_nonneg hq)
      have hsum_ω : (1 : ℝ) ≤ Real.log (p : ℝ) + Real.log (q : ℝ) := by
        linarith [Real.log_le_log (by norm_num)
            (by exact_mod_cast (prime_of_mem_harperBlockPrimes hp).two_le : (2 : ℝ) ≤ p),
          Real.log_le_log (by norm_num)
            (by exact_mod_cast (prime_of_mem_harperBlockPrimes hq).two_le : (2 : ℝ) ≤ q),
          Real.log_two_gt_d9]
      have hplus : ∫ t in Set.Icc overlapT (2 * overlapT),
          Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t) ≤ 2 * (overlapM1 : ℝ) := by
        have habs := abs_integral_cos_le overlapT_pos.le
          (by linarith : Real.log (p : ℝ) + Real.log (q : ℝ) ≠ 0)
        have hdiv : 2 / |Real.log (p : ℝ) + Real.log (q : ℝ)| ≤ 2 := by
          rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; linarith
        linarith [(abs_le.mp habs).2]
      split_ifs with heq
      · subst heq; rw [sub_self, integral_cos_zero overlapT_pos.le]; nlinarith
      · have habs := abs_integral_cos_log_sub_log_le overlapT_pos.le
          (by linarith : (0 : ℝ) < overlapM1)
          (prime_of_mem_harperBlockPrimes hp).one_le (prime_of_mem_harperBlockPrimes hq).one_le heq
          (by exact_mod_cast overlapP1_le_M1 p hp) (by exact_mod_cast overlapP1_le_M1 q hq)
        nlinarith [(abs_le.mp habs).2]
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hsum_le
  rw [show (∑ p ∈ overlapP1,
        if p ∈ overlapP1 then (1 / 2 : ℝ) * overlapT * (overlapA p * overlapD p) else 0) =
        (1 / 2 : ℝ) * overlapT * ∑ p ∈ overlapP1, overlapA p * overlapD p by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦ by simp [hp],
      show ∑ p ∈ overlapP1, ∑ q ∈ overlapP1, (overlapA p * overlapD q) * (2 * (overlapM1 : ℝ)) =
        (∑ p ∈ overlapP1, overlapA p) * (∑ q ∈ overlapP1, overlapD q) * (2 * (overlapM1 : ℝ)) by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]] at hsum_le
  have hprod := mul_le_mul sum_overlapA_le_M1 sum_overlapD_le_two_M1
    (Finset.sum_nonneg fun q hq ↦ overlapD_nonneg hq) (by linarith)
  have hdiag := mul_le_mul_of_nonneg_left sum_overlapA_mul_D_le
    (by positivity [overlapT_pos] : 0 ≤ (1 / 2 : ℝ) * overlapT)
  have hM3 := overlapM1_pow_le_T_div (by norm_num : 3 ≤ 8)
  have hsmall : 4 * (256 / (10 : ℝ) ^ 140) ≤ (1 / 2 : ℝ) * overlapEps := by
    linarith [overlapEps_ge, show (4 : ℝ) * (256 / (10 : ℝ) ^ 140) ≤
      (1 / 2 : ℝ) * (1 / (2 * (10 : ℝ) ^ 35)) by norm_num]
  nlinarith [overlapT_pos, show (overlapM1 : ℝ) * (2 * (overlapM1 : ℝ)) * (2 * (overlapM1 : ℝ)) =
    4 * (overlapM1 : ℝ) ^ 3 by ring]

private lemma integral_overlapF_le :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ≤ 6 * overlapEps * overlapT := by
  have hsplit := integral_Icc_le_add (a := overlapT) (b := 2 * overlapT)
    overlapF (fun t ↦ 2 * (overlapX t * overlapDf t)) (fun t ↦ overlapDf t ^ 2)
    continuous_overlapF (continuous_const.mul (continuous_overlapX.mul continuous_overlapDf))
    (continuous_overlapDf.pow 2) (fun t _ ↦ by dsimp [overlapF, overlapDf]; linarith)
  rw [MeasureTheory.integral_const_mul] at hsplit
  have h2 := integral_overlapDf_pow_le 1 (by norm_num)
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at h2
  have hε : 16 * overlapEps ^ 2 ≤ overlapEps := by
    nlinarith [overlapEps_ge, overlapEps_le, show (16 : ℝ) * (1 / (10 : ℝ) ^ 35) ≤ 1 by norm_num]
  nlinarith [integral_overlapX_mul_Df_le, overlapT_pos]

private lemma integral_overlapX_sq_Df_sq_ge :
    (1 / 4000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 ≤
      ∫ t in Set.Icc overlapT (2 * overlapT), overlapX t ^ 2 * overlapDf t ^ 2 := by
  have hexpand : (fun t : ℝ ↦ overlapX t ^ 2 * overlapDf t ^ 2) =
      fun t : ℝ ↦ ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        (overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂) *
          (Real.cos (t * Real.log (p₁ : ℝ)) * Real.cos (t * Real.log (p₂ : ℝ)) *
           Real.cos (t * Real.log (q₁ : ℝ)) * Real.cos (t * Real.log (q₂ : ℝ))) := by
    funext t; rw [overlapX_eq, overlapDf_eq, sq_sum_mul_sq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_eq : ∫ t in Set.Icc overlapT (2 * overlapT), overlapX t ^ 2 * overlapDf t ^ 2 =
      ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        (overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂) *
          (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos (t * Real.log (p₁ : ℝ)) * Real.cos (t * Real.log (p₂ : ℝ)) *
            Real.cos (t * Real.log (q₁ : ℝ)) * Real.cos (t * Real.log (q₂ : ℝ))) := by
    rw [hexpand, integral_finsetSum_Icc _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum_Icc _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum_Icc _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum_Icc _ fun _ _ ↦ by fun_prop]
    exact Finset.sum_congr rfl fun _ _ ↦ MeasureTheory.integral_const_mul _ _
  rw [hint_eq]
  have h1 :
      ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        (overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂) *
          ((if p₁ = p₂ ∧ q₁ = q₂ then (1 / 4 : ℝ) * overlapT else 0) - 2 * (overlapM1 : ℝ) ^ 4) ≤
      ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        (overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂) *
          (∫ t in Set.Icc overlapT (2 * overlapT),
            Real.cos (t * Real.log (p₁ : ℝ)) * Real.cos (t * Real.log (p₂ : ℝ)) *
            Real.cos (t * Real.log (q₁ : ℝ)) * Real.cos (t * Real.log (q₂ : ℝ))) :=
    Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦
      Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦
        mul_le_mul_of_nonneg_left
          (integral_cos_quad_ge overlapT_pos.le (by dsimp [overlapM1]; omega)
            (prime_of_mem_harperBlockPrimes hp₁).one_le (prime_of_mem_harperBlockPrimes hp₂).one_le
            (prime_of_mem_harperBlockPrimes hq₁).one_le (prime_of_mem_harperBlockPrimes hq₂).one_le
            (overlapP1_le_M1 p₁ hp₁) (overlapP1_le_M1 p₂ hp₂)
            (overlapP1_le_M1 q₁ hq₁) (overlapP1_le_M1 q₂ hq₂))
          (mul_nonneg (mul_nonneg (mul_nonneg (overlapA_bounds hp₁).1 (overlapA_bounds hp₂).1)
            (overlapD_nonneg hq₁)) (overlapD_nonneg hq₂))
  have hdiag :
      ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂ *
          (if p₁ = p₂ ∧ q₁ = q₂ then (1 / 4 : ℝ) * overlapT else 0) =
      (1 / 4 : ℝ) * overlapT * (∑ p ∈ overlapP1, overlapA p ^ 2) *
        (∑ q ∈ overlapP1, overlapD q ^ 2) := by
    rw [mul_assoc ((1 / 4 : ℝ) * overlapT), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    rw [Finset.sum_eq_single p₁
      (fun p₂ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hne.symm])
      (fun h ↦ absurd hp₁ h), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [Finset.sum_eq_single q₁ (fun q₂ _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hq₁ h)]
    simp only [and_self, ↓reduceIte]; ring
  have hoff :
      ∑ p₁ ∈ overlapP1, ∑ p₂ ∈ overlapP1, ∑ q₁ ∈ overlapP1, ∑ q₂ ∈ overlapP1,
        overlapA p₁ * overlapA p₂ * overlapD q₁ * overlapD q₂ * (2 * (overlapM1 : ℝ) ^ 4) =
      2 * (overlapM1 : ℝ) ^ 4 * (∑ p ∈ overlapP1, overlapA p) ^ 2 *
        (∑ q ∈ overlapP1, overlapD q) ^ 2 := by
    rw [mul_assoc (2 * (overlapM1 : ℝ) ^ 4), sq_sum_mul_sq_sum]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h1; rw [hdiag, hoff] at h1
  have hmain := mul_le_mul_of_nonneg_left
    (mul_le_mul sum_overlapA_sq_ge sum_overlapD_sq_ge (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity [overlapT_pos] : 0 ≤ (1 / 4 : ℝ) * overlapT)
  have herr : 2 * (overlapM1 : ℝ) ^ 4 * (∑ p ∈ overlapP1, overlapA p) ^ 2 *
      (∑ q ∈ overlapP1, overlapD q) ^ 2 ≤
      (1 / 10000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 := by
    have h8 := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp ↦ (overlapA_bounds hp).1)
        sum_overlapA_le_M1 2) (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦ overlapD_nonneg hq)
        sum_overlapD_le_two_M1 2) (sq_nonneg _) (by positivity))
      (by positivity : 0 ≤ 2 * (overlapM1 : ℝ) ^ 4)
    have huε : (1 : ℝ) ≤ overlapU * overlapEps ^ 2 := by
      have := mul_le_mul overlapU_ge (pow_le_pow_left₀ (by positivity) overlapEps_ge 2)
        (by positivity) (by linarith [overlapU_ge])
      linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 150 * (1 / (2 * (10 : ℝ) ^ 35)) ^ 2 by norm_num]
    have hmul := le_mul_of_one_le_right
      (by positivity [overlapT_pos] : 0 ≤ (1 / 10000 : ℝ) * overlapT) huε
    nlinarith [overlapM1_pow_le_T_div (le_rfl : 8 ≤ 8), overlapT_pos,
      show 2 * (overlapM1 : ℝ) ^ 4 * ((overlapM1 : ℝ) ^ 2 * (2 * (overlapM1 : ℝ)) ^ 2) =
        8 * (overlapM1 : ℝ) ^ 8 by ring,
      show (8 : ℝ) * (256 / (10 : ℝ) ^ 140) ≤ 1 / 10000 by norm_num]
  have hpos : 0 ≤ overlapT * overlapU * overlapEps ^ 2 := by positivity [overlapT_pos, overlapU_ge]
  linarith

private lemma integral_overlapF_sq_ge :
    (1 / 4000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 ≤
      ∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ^ 2 := by
  have hmono := integral_Icc_le_add (a := overlapT) (b := 2 * overlapT)
    (fun t ↦ 2 * (overlapX t ^ 2 * overlapDf t ^ 2)) (fun t ↦ overlapF t ^ 2)
    (fun t ↦ overlapDf t ^ 4)
    (continuous_const.mul ((continuous_overlapX.pow 2).mul (continuous_overlapDf.pow 2)))
    (continuous_overlapF.pow 2) (continuous_overlapDf.pow 4) fun t _ ↦ by
      rw [show overlapF t = 2 * overlapX t * overlapDf t + overlapDf t ^ 2 by
        dsimp [overlapF, overlapDf]; ring]
      nlinarith [sq_nonneg (overlapX t * overlapDf t + overlapDf t ^ 2)]
  rw [MeasureTheory.integral_const_mul] at hmono
  have hD4 := integral_overlapDf_pow_le 2 (by norm_num)
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hD4
  have hε2 : overlapEps ^ 2 ≤ 1 := by
    nlinarith [overlapEps_ge, overlapEps_le, show (1 : ℝ) / (10 : ℝ) ^ 35 ≤ 1 by norm_num]
  have hD4_small := mul_le_mul_of_nonneg_left
    (by linarith [overlapU_ge, show (256 : ℝ) ≤ (1 / 4000 : ℝ) * (10 : ℝ) ^ 150 by norm_num] :
      256 * overlapEps ^ 2 ≤ (1 / 4000 : ℝ) * overlapU)
    (by positivity [overlapT_pos] : 0 ≤ overlapT * overlapEps ^ 2)
  linarith [integral_overlapX_sq_Df_sq_ge,
    show 2 * overlapT * 2 * (8 * overlapEps ^ 2) ^ 2 = overlapT * overlapEps ^ 2 *
      (256 * overlapEps ^ 2) by ring,
    show overlapT * overlapEps ^ 2 * ((1 / 4000 : ℝ) * overlapU) =
      (1 / 4000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 by ring]

private lemma overlapF_sq_le (t : ℝ) :
    overlapF t ^ 2 ≤ 8 * overlapX t ^ 2 * overlapDf t ^ 2 + 2 * overlapDf t ^ 4 := by
  rw [show overlapF t = 2 * overlapX t * overlapDf t + overlapDf t ^ 2 by
    dsimp [overlapF, overlapDf]; ring]
  nlinarith [sq_nonneg (2 * overlapX t * overlapDf t - overlapDf t ^ 2)]

private lemma integral_overlapF_pow_le_aux {q : ℕ} (hq : q ≤ 4) {c d r : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r)
    (hpt : ∀ t : ℝ, overlapF t ^ q ≤
      c * r * overlapX t ^ (2 * q) + (c / r + d) * overlapDf t ^ (2 * q)) :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ^ q ≤
      (c * r) * (2 * overlapT * (q.factorial : ℝ) * overlapU ^ q) +
      (c / r + d) * (2 * overlapT * (q.factorial : ℝ) * (8 * overlapEps ^ 2) ^ q) := by
  have hmono := integral_Icc_le_add (a := overlapT) (b := 2 * overlapT)
    (fun t ↦ overlapF t ^ q) (fun t ↦ c * r * overlapX t ^ (2 * q))
    (fun t ↦ (c / r + d) * overlapDf t ^ (2 * q))
    (continuous_overlapF.pow q) (continuous_const.mul (continuous_overlapX.pow (2 * q)))
    (continuous_const.mul (continuous_overlapDf.pow (2 * q))) (fun t _ ↦ hpt t)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  exact hmono.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_overlapX_pow_le q hq) (by positivity))
    (mul_le_mul_of_nonneg_left (integral_overlapDf_pow_le q hq) (by positivity)))

private lemma integral_overlapF_sq_le :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ^ 2 ≤
      1100 * overlapT * overlapU * overlapEps ^ 2 := by
  set r : ℝ := overlapEps ^ 2 / overlapU
  have hr_pos : 0 < r :=
    div_pos (sq_pos_of_pos (by linarith [overlapEps_ge])) (by linarith [overlapU_ge])
  have haux := integral_overlapF_pow_le_aux (q := 2) (by norm_num) (c := 4) (d := 2)
    (by norm_num) (by norm_num) hr_pos fun t ↦ by
      have h2 := mul_le_mul_of_nonneg_left
        (am_gm_weighted (a := overlapX t ^ 2) (b := overlapDf t ^ 2) hr_pos)
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith [overlapF_sq_le t, show 4 * (r * (overlapX t ^ 2) ^ 2 +
        1 / r * (overlapDf t ^ 2) ^ 2) = 4 * r * overlapX t ^ 4 + (4 / r) * overlapDf t ^ 4 by ring]
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at haux
  have hu_ne : overlapU ≠ 0 := (by linarith [overlapU_ge] : 0 < overlapU).ne'
  have hε_ne : overlapEps ≠ 0 := (by linarith [overlapEps_ge] : 0 < overlapEps).ne'
  have hε2 : overlapEps ^ 2 ≤ 1 := by
    nlinarith [overlapEps_ge, overlapEps_le, show (1 : ℝ) / (10 : ℝ) ^ 35 ≤ 1 by norm_num]
  have hsmall := mul_le_mul_of_nonneg_left
    (by linarith [overlapU_ge, show (512 : ℝ) ≤ 60 * (10 : ℝ) ^ 150 by norm_num] :
      512 * overlapEps ^ 2 ≤ 60 * overlapU)
    (by positivity [overlapT_pos] : 0 ≤ overlapT * overlapEps ^ 2)
  linarith [show 4 * r * (2 * overlapT * 2 * overlapU ^ 2) =
      16 * overlapT * overlapU * overlapEps ^ 2 by dsimp [r]; field_simp; ring,
    show (4 / r + 2) * (2 * overlapT * 2 * (8 * overlapEps ^ 2) ^ 2) =
      1024 * overlapT * overlapU * overlapEps ^ 2 + overlapT * overlapEps ^ 2 *
        (512 * overlapEps ^ 2) by dsimp [r]; field_simp; ring,
    show overlapT * overlapEps ^ 2 * (60 * overlapU) =
      60 * overlapT * overlapU * overlapEps ^ 2 by ring]

private lemma integral_overlapF_pow4_le :
    ∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ^ 4 ≤
      15000000 * overlapT * overlapU ^ 2 * overlapEps ^ 4 := by
  set r : ℝ := overlapEps ^ 4 / overlapU ^ 2
  have hr_pos : 0 < r :=
    div_pos (pow_pos (by linarith [overlapEps_ge]) 4) (sq_pos_of_pos (by linarith [overlapU_ge]))
  have haux := integral_overlapF_pow_le_aux (q := 4) le_rfl (c := 64) (d := 8)
    (by norm_num) (by norm_num) hr_pos fun t ↦ by
      have hb := pow_le_pow_left₀ (sq_nonneg _) (overlapF_sq_le t) 2
      have h1 : overlapF t ^ 4 ≤ 128 * overlapX t ^ 4 * overlapDf t ^ 4 + 8 * overlapDf t ^ 8 := by
        nlinarith [sq_nonneg (8 * overlapX t ^ 2 * overlapDf t ^ 2 - 2 * overlapDf t ^ 4),
          show (overlapF t ^ 2) ^ 2 = overlapF t ^ 4 by ring]
      have h2 := mul_le_mul_of_nonneg_left
        (am_gm_weighted (a := overlapX t ^ 4) (b := overlapDf t ^ 4) hr_pos)
        (by norm_num : (0 : ℝ) ≤ 64)
      linarith [show 64 * (r * (overlapX t ^ 4) ^ 2 + 1 / r * (overlapDf t ^ 4) ^ 2) =
        64 * r * overlapX t ^ 8 + (64 / r) * overlapDf t ^ 8 by ring]
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at haux
  have hu_ne : overlapU ≠ 0 := (by linarith [overlapU_ge] : 0 < overlapU).ne'
  have hε_ne : overlapEps ≠ 0 := (by linarith [overlapEps_ge] : 0 < overlapEps).ne'
  have hε4 : overlapEps ^ 4 ≤ 1 := by
    have hε2 : overlapEps ^ 2 ≤ 1 := by
      nlinarith [overlapEps_ge, overlapEps_le, show (1 : ℝ) / (10 : ℝ) ^ 35 ≤ 1 by norm_num]
    nlinarith [sq_nonneg overlapEps]
  have hu2 : (10 : ℝ) ^ 150 ≤ overlapU ^ 2 := by
    nlinarith [overlapU_ge, show (1 : ℝ) ≤ (10 : ℝ) ^ 150 by norm_num]
  have hsmall := mul_le_mul_of_nonneg_left
    (by linarith [show (1572864 : ℝ) ≤ 1000000 * (10 : ℝ) ^ 150 by norm_num] :
      1572864 * overlapEps ^ 4 ≤ 1000000 * overlapU ^ 2)
    (by positivity [overlapT_pos] : 0 ≤ overlapT * overlapEps ^ 4)
  have hpos : 0 ≤ overlapT * overlapU ^ 2 * overlapEps ^ 4 := by
    positivity [overlapT_pos, overlapU_ge]
  linarith [show 64 * r * (2 * overlapT * 24 * overlapU ^ 4) =
      3072 * overlapT * overlapU ^ 2 * overlapEps ^ 4 by dsimp [r]; field_simp; ring,
    show (64 / r + 8) * (2 * overlapT * 24 * (8 * overlapEps ^ 2) ^ 4) =
      12582912 * overlapT * overlapU ^ 2 * overlapEps ^ 4 + overlapT * overlapEps ^ 4 *
        (1572864 * overlapEps ^ 4) by dsimp [r]; field_simp; ring,
    show overlapT * overlapEps ^ 4 * (1000000 * overlapU ^ 2) =
      1000000 * overlapT * overlapU ^ 2 * overlapEps ^ 4 by ring]

private lemma integral_abs_overlapF_ge :
    (1 / (10 : ℝ) ^ 10) * overlapT * Real.sqrt overlapU * overlapEps ≤
      ∫ t in Set.Icc overlapT (2 * overlapT), |overlapF t| := by
  set lam : ℝ := 400000 * Real.sqrt overlapU * overlapEps
  have hlam_pos : 0 < lam := by
    positivity [Real.sqrt_pos.mpr (by linarith [overlapU_ge] : 0 < overlapU), overlapEps_ge]
  have hmono := integral_Icc_le_add (a := overlapT) (b := 2 * overlapT)
    (fun t ↦ overlapF t ^ 2) (fun t ↦ lam * |overlapF t|) (fun t ↦ overlapF t ^ 4 / lam ^ 2)
    (continuous_overlapF.pow 2) (continuous_const.mul continuous_overlapF.abs)
    ((continuous_overlapF.pow 4).div_const _) fun t _ ↦ by
      by_cases hle : |overlapF t| ≤ lam
      · have h1 : overlapF t ^ 2 ≤ lam * |overlapF t| := by
          rw [← sq_abs (overlapF t)]; nlinarith [abs_nonneg (overlapF t)]
        linarith [show 0 ≤ overlapF t ^ 4 / lam ^ 2 by positivity]
      · have hsq : lam ^ 2 ≤ overlapF t ^ 2 := by
          rw [← sq_abs (overlapF t)]; exact pow_le_pow_left₀ hlam_pos.le (not_le.mp hle).le 2
        have h1 : overlapF t ^ 2 ≤ overlapF t ^ 4 / lam ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hlam_pos)).mpr (by nlinarith [sq_nonneg (overlapF t)])
        linarith [show 0 ≤ lam * |overlapF t| by positivity]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div] at hmono
  have hsqU := Real.mul_self_sqrt (by linarith [overlapU_ge] : 0 ≤ overlapU)
  have hF4_div : (∫ t in Set.Icc overlapT (2 * overlapT), overlapF t ^ 4) / lam ^ 2 ≤
      (1 / 8000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hlam_pos),
      show lam ^ 2 = 160000000000 * overlapU * overlapEps ^ 2 by
        dsimp [lam]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [overlapU_ge])]; ring]
    have hpos : 0 ≤ overlapT * overlapU ^ 2 * overlapEps ^ 4 := by
      positivity [overlapT_pos, overlapU_ge]
    linarith [integral_overlapF_pow4_le,
      show (1 / 8000 : ℝ) * overlapT * overlapU * overlapEps ^ 2 *
        (160000000000 * overlapU * overlapEps ^ 2) =
        20000000 * overlapT * overlapU ^ 2 * overlapEps ^ 4 by ring]
  have hpos : 0 ≤ overlapT * overlapU * overlapEps ^ 2 := by positivity [overlapT_pos, overlapU_ge]
  refine le_of_mul_le_mul_left ?_ hlam_pos
  rw [show lam * ((1 / (10 : ℝ) ^ 10) * overlapT * Real.sqrt overlapU * overlapEps) =
      (400000 / (10 : ℝ) ^ 10) * overlapT * overlapU * overlapEps ^ 2 by
      dsimp [lam]; rw [show 400000 * Real.sqrt overlapU * overlapEps *
        ((1 / (10 : ℝ) ^ 10) * overlapT * Real.sqrt overlapU * overlapEps) =
        (400000 / (10 : ℝ) ^ 10) * overlapT * (Real.sqrt overlapU * Real.sqrt overlapU) *
          overlapEps ^ 2 by ring, hsqU]]
  nlinarith [integral_overlapF_sq_ge, show (400000 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 8000 by norm_num]

private lemma markov_sq_Icc {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g) (hc : 0 < c) :
    (volume {t ∈ Set.Icc overlapT (2 * overlapT) | c ≤ |g t|}).toReal * c ^ 2 ≤
      ∫ t in Set.Icc overlapT (2 * overlapT), g t ^ 2 := by
  set B : Set ℝ := {t ∈ Set.Icc overlapT (2 * overlapT) | c ≤ |g t|}
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ h ↦ h.1)
  have h1 : (volume B).toReal * c ^ 2 = ∫ _t in B, c ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
  have h2 : ∫ _t in B, c ^ 2 ≤ ∫ t in B, g t ^ 2 :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const hB_fin)
      ((hg.pow 2).continuousOn.integrableOn_Icc.mono_set fun _ h ↦ h.1)
      (measurableSet_Icc.inter (measurableSet_le measurable_const hg.abs.measurable))
      fun t ht ↦ by rw [← sq_abs (g t)]; exact pow_le_pow_left₀ hc.le ht.2 2
  exact (h1 ▸ h2).trans (MeasureTheory.setIntegral_mono_set
    (hg.pow 2).continuousOn.integrableOn_Icc (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h ↦ h.1))

private lemma exists_overlap_point :
    ∃ t₀ : ℝ, overlapT < t₀ ∧ t₀ < 2 * overlapT ∧
      |overlapY t₀| < |overlapX t₀| ∧ 1 < |overlapX t₀| ∧ |overlapX t₀| < overlapU ∧
      |overlapWf t₀| < 1 := by
  let Fneg : ℝ → ℝ := fun t ↦ max (-overlapF t) 0
  have hFneg_cont : Continuous Fneg := (continuous_overlapF.neg).max continuous_const
  have hIcc_fin : volume (Set.Icc overlapT (2 * overlapT)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  set S : ℝ := overlapT * Real.sqrt overlapU * overlapEps
  have hS_nn : 0 ≤ S := by positivity [overlapT_pos, Real.sqrt_nonneg overlapU, overlapEps_ge]
  have hint_Fneg : (1 / (10 : ℝ) ^ 11) * S ≤
      ∫ t in Set.Icc overlapT (2 * overlapT), Fneg t := by
    have heq : 2 * ∫ t in Set.Icc overlapT (2 * overlapT), Fneg t =
        (∫ t in Set.Icc overlapT (2 * overlapT), |overlapF t|) -
        (∫ t in Set.Icc overlapT (2 * overlapT), overlapF t) := by
      rw [← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub continuous_overlapF.abs.continuousOn.integrableOn_Icc
          continuous_overlapF.continuousOn.integrableOn_Icc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      dsimp [Fneg]; rcases le_or_gt 0 (overlapF t) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg h, max_eq_left (by linarith)]; ring
    have h6 := mul_le_mul_of_nonneg_left
      (by linarith [overlapSqrtU_ge,
        show (6 : ℝ) ≤ (1 / (2 * (10 : ℝ) ^ 10)) * (10 : ℝ) ^ 75 by norm_num] :
        (6 : ℝ) ≤ (1 / (2 * (10 : ℝ) ^ 10)) * Real.sqrt overlapU)
      (by positivity [overlapT_pos, overlapEps_ge] : 0 ≤ overlapT * overlapEps)
    have hF_abs := integral_abs_overlapF_ge
    rw [show (1 / (10 : ℝ) ^ 10) * overlapT * Real.sqrt overlapU * overlapEps =
      (1 / (10 : ℝ) ^ 10) * S by dsimp [S]; ring] at hF_abs
    linarith [integral_overlapF_le,
      show overlapT * overlapEps * 6 = 6 * overlapEps * overlapT by ring,
      show overlapT * overlapEps * ((1 / (2 * (10 : ℝ) ^ 10)) * Real.sqrt overlapU) =
        (1 / (2 * (10 : ℝ) ^ 10)) * S by dsimp [S]; ring]
  set A : Set ℝ := {t ∈ Set.Icc overlapT (2 * overlapT) | overlapF t < 0 ∧ 1 < |overlapX t|}
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter
    ((measurableSet_lt continuous_overlapF.measurable measurable_const).inter
      (measurableSet_lt measurable_const continuous_overlapX.abs.measurable))
  have hA_sub : A ⊆ Set.Icc overlapT (2 * overlapT) := fun _ ht ↦ ht.1
  have hint_A : (1 / (2 * (10 : ℝ) ^ 11)) * S ≤ ∫ t in A, Fneg t := by
    have hmono := setIntegral_le_add hFneg_cont.continuousOn.integrableOn_Icc
      (hFneg_cont.continuousOn.integrableOn_Icc.indicator hA_meas)
      (integrableOn_const (C := (1 : ℝ)) hIcc_fin) measurableSet_Icc fun t ht ↦ by
        by_cases hmem : t ∈ A
        · rw [Set.indicator_of_mem hmem]; linarith
        · rw [Set.indicator_of_notMem hmem, zero_add]; refine max_le ?_ (by norm_num)
          by_cases hF0 : overlapF t < 0
          · have hx1 : |overlapX t| ≤ 1 := by
              by_contra hgt; exact hmem ⟨ht, hF0, not_le.mp hgt⟩
            have hxsq : overlapX t ^ 2 ≤ 1 := by
              rw [← sq_abs (overlapX t)]; nlinarith [abs_nonneg (overlapX t)]
            dsimp [overlapF]; linarith [sq_nonneg (overlapY t)]
          · linarith
    rw [MeasureTheory.setIntegral_indicator hA_meas, Set.inter_eq_right.mpr hA_sub,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [overlapT_pos] : 0 ≤ 2 * overlapT - overlapT)] at hmono
    have hprod := mul_le_mul overlapSqrtU_ge overlapEps_ge (by positivity) (Real.sqrt_nonneg _)
    have h1 : (1 : ℝ) ≤ (1 / (2 * (10 : ℝ) ^ 11)) * Real.sqrt overlapU * overlapEps := by
      linarith [show (1 : ℝ) ≤ (1 / (2 * (10 : ℝ) ^ 11)) *
        ((10 : ℝ) ^ 75 * (1 / (2 * (10 : ℝ) ^ 35))) by norm_num]
    have hTle := mul_le_mul_of_nonneg_left h1 overlapT_pos.le
    linarith [show overlapT * ((1 / (2 * (10 : ℝ) ^ 11)) * Real.sqrt overlapU * overlapEps) =
      (1 / (2 * (10 : ℝ) ^ 11)) * S by dsimp [S]; ring]
  set η : ℝ := (10 : ℝ) ^ 15 * Real.sqrt overlapU * overlapEps
  have hη_pos : 0 < η := by
    positivity [Real.sqrt_pos.mpr (by linarith [overlapU_ge] : 0 < overlapU), overlapEps_ge]
  have hvolA : (1 / (10 : ℝ) ^ 27) * overlapT ≤ (volume A).toReal := by
    have hmono := setIntegral_le_add (hFneg_cont.continuousOn.integrableOn_Icc.mono_set hA_sub)
      (g := fun t ↦ overlapF t ^ 2 / (2 * η))
      (((continuous_overlapF.pow 2).div_const (2 * η)).continuousOn.integrableOn_Icc.mono_set
        hA_sub)
      (integrableOn_const (C := η / 2) (ne_top_of_le_ne_top hIcc_fin (measure_mono hA_sub)))
      hA_meas fun t _ ↦ by
        have hsq : Fneg t ^ 2 ≤ overlapF t ^ 2 := by
          dsimp [Fneg]; rcases le_or_gt 0 (-overlapF t) with h | h
          · rw [max_eq_left h]; ring_nf; exact le_rfl
          · rw [max_eq_right h.le]; simp [sq_nonneg]
        have ham := am_gm_weighted (a := Fneg t) (b := (1 : ℝ)) (r := 1 / η)
          (one_div_pos.mpr hη_pos)
        rw [show (1 / (1 / η)) * (1 : ℝ) ^ 2 = η by field_simp,
          show (1 / η) * Fneg t ^ 2 = Fneg t ^ 2 / η by ring] at ham
        exact (by linarith [show Fneg t ^ 2 / (2 * η) = (Fneg t ^ 2 / η) / 2 by ring] :
          Fneg t ≤ Fneg t ^ 2 / (2 * η) + η / 2).trans
          (add_le_add (div_le_div_of_nonneg_right hsq (by linarith [hη_pos] : 0 ≤ 2 * η)) le_rfl)
    rw [MeasureTheory.integral_div, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real_def] at hmono
    have hFA : ∫ t in A, overlapF t ^ 2 ≤ 1100 * overlapT * overlapU * overlapEps ^ 2 :=
      (MeasureTheory.setIntegral_mono_set (continuous_overlapF.pow 2).continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hA_sub)).trans integral_overlapF_sq_le
    have hF2_div : (∫ t in A, overlapF t ^ 2) / (2 * η) ≤ (1 / (4 * (10 : ℝ) ^ 11)) * S := by
      rw [div_le_iff₀ (by positivity)]
      have hsq := Real.mul_self_sqrt (by linarith [overlapU_ge] : 0 ≤ overlapU)
      have hpos : 0 ≤ overlapT * overlapU * overlapEps ^ 2 := by
        positivity [overlapT_pos, overlapU_ge]
      linarith [show (1 / (4 * (10 : ℝ) ^ 11)) * S * (2 * η) =
          5000 * overlapT * overlapU * overlapEps ^ 2 by
        dsimp [S, η]; calc
          _ = 5000 * overlapT * (Real.sqrt overlapU * Real.sqrt overlapU) *
              overlapEps ^ 2 := by ring
          _ = _ := by rw [hsq]]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < η / 2)
    rw [show (1 / (10 : ℝ) ^ 27) * overlapT * (η / 2) = (1 / (2 * (10 : ℝ) ^ 12)) * S by
      dsimp [S, η]; ring]
    nlinarith [show (1 : ℝ) / (2 * (10 : ℝ) ^ 12) ≤ 1 / (4 * (10 : ℝ) ^ 11) by norm_num]
  set B₁ : Set ℝ := {t ∈ Set.Icc overlapT (2 * overlapT) | 1 ≤ |overlapWf t|}
  set B₂ : Set ℝ := {t ∈ Set.Icc overlapT (2 * overlapT) | overlapU ≤ |overlapX t|}
  set B₃ : Set ℝ := {overlapT, 2 * overlapT}
  have hB₁_fin : volume B₁ ≠ ⊤ := ne_top_of_le_ne_top hIcc_fin (measure_mono fun _ h ↦ h.1)
  have hB₂_fin : volume B₂ ≠ ⊤ := ne_top_of_le_ne_top hIcc_fin (measure_mono fun _ h ↦ h.1)
  have hvolB₁ : (volume B₁).toReal ≤ (4 / (10 : ℝ) ^ 35) * overlapT := by
    simpa [B₁] using (markov_sq_Icc continuous_overlapWf one_pos).trans integral_overlapWf_sq_le
  have hvolB₂ : (volume B₂).toReal ≤ (1 / (10 : ℝ) ^ 35) * overlapT := by
    have hu_pos : 0 < overlapU := by linarith [overlapU_ge]
    have hX2 := integral_overlapX_pow_le 1 (by norm_num)
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hX2
    have h4 := mul_le_mul_of_nonneg_left
      (by linarith [overlapU_ge, show (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 35) * (10 : ℝ) ^ 150 by norm_num] :
        (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 35) * overlapU)
      (by positivity [overlapT_pos] : 0 ≤ overlapT * overlapU)
    exact le_of_mul_le_mul_right (((markov_sq_Icc continuous_overlapX hu_pos).trans hX2).trans
      (by linarith [show overlapT * overlapU * 2 = 2 * overlapT * overlapU by ring,
        show overlapT * overlapU * ((1 / (10 : ℝ) ^ 35) * overlapU) =
          (1 / (10 : ℝ) ^ 35) * overlapT * overlapU ^ 2 by ring])) (sq_pos_of_pos hu_pos)
  have hne : (A \ (B₁ ∪ B₂ ∪ B₃)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : volume A ≤ volume B₁ + volume B₂ + volume B₃ :=
      (measure_mono hemp).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    rw [(Set.toFinite B₃).measure_zero volume, add_zero] at hle
    have htr : (volume A).toReal ≤ (volume B₁).toReal + (volume B₂).toReal := by
      rw [← ENNReal.toReal_add hB₁_fin hB₂_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB₁_fin, hB₂_fin⟩) hle
    nlinarith [overlapT_pos, show (5 : ℝ) / (10 : ℝ) ^ 35 < 1 / (10 : ℝ) ^ 27 by norm_num]
  obtain ⟨t₀, ht₀A, ht₀B⟩ := hne
  have hY_lt : |overlapY t₀| < |overlapX t₀| := by
    have hsq : |overlapY t₀| ^ 2 < |overlapX t₀| ^ 2 := by
      rw [sq_abs, sq_abs]; have := ht₀A.2.1; dsimp [overlapF] at this; linarith
    nlinarith [abs_nonneg (overlapY t₀), abs_nonneg (overlapX t₀)]
  exact ⟨t₀, lt_of_le_of_ne ht₀A.1.1 fun h ↦ ht₀B (Or.inr (Or.inl h.symm)),
    lt_of_le_of_ne ht₀A.1.2 fun h ↦ ht₀B (Or.inr (Or.inr h)), hY_lt, ht₀A.2.2,
    lt_of_not_ge fun hge ↦ ht₀B (Or.inl (Or.inr ⟨ht₀A.1, hge⟩)),
    lt_of_not_ge fun hge ↦ ht₀B (Or.inl (Or.inl ⟨ht₀A.1, hge⟩))⟩

/-! ### Main Counterexample Theorem -/

/-- Counterexample disproving the literal equality in Equation `(\ref{e2})` of
`main.tex` (`arXiv:2407.20023v1`, lines 84, 87–88, 94, 98) under
all standing assumptions of the paper: there exist $c_1 > 1$, $c_2 > 0$, $0 < c_3 < 1$, and
$T \ge \exp(\exp((10000 \cdot 1)^2))$ such that $\mathcal{T}_{1, T} \cap \mathcal{S}_{1, T}(0)$
has strictly positive Lebesgue measure and the dyadic second moment is strictly less than the sum
of integrals over $\mathcal{T}_{1, T}$ and $\mathcal{S}_{1, T}(j)$. -/
theorem erratum_e2_partition_overlap :
    ∃ c₁ c₂ c₃ T : ℝ,
      1 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₃ < 1 ∧
      Real.exp (Real.exp ((10000 * (1 : ℝ)) ^ 2)) ≤ T ∧
      0 < MeasureTheory.volume
        (harperSetT c₁ c₂ c₃ 1 T ∩ harperSetS c₁ c₂ c₃ 1 T 0) ∧
      zetaDyadicMoment 1 T <
        (∫ t in harperSetT c₁ c₂ c₃ 1 T,
          ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * (1 : ℝ))) +
        ∑ j ∈ Finset.range (harperIndex c₁ c₂ 1 T),
          ∫ t in harperSetS c₁ c₂ c₃ 1 T j,
            ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * (1 : ℝ)) := by
  obtain ⟨t₀, ht₀_gt, ht₀_lt, hY_lt, hX_gt, hX_lt, hW_lt⟩ := exists_overlap_point
  set m : ℝ := (max 1 |overlapY t₀| + |overlapX t₀|) / 2
  have hmax_lt : max 1 |overlapY t₀| < |overlapX t₀| := max_lt hX_gt hY_lt
  have hm_gt1 : 1 < m := by dsimp [m]; linarith [le_max_left (1 : ℝ) |overlapY t₀|]
  have hm_lt_u : m < overlapU := by dsimp [m]; linarith
  have hY_lt_m : |overlapY t₀| < m := by dsimp [m]; linarith [le_max_right (1 : ℝ) |overlapY t₀|]
  have hm_lt_X : m < |overlapX t₀| := by dsimp [m]; linarith
  set c₃ : ℝ := Real.log m / 1000
  have hc₃_pos : 0 < c₃ := div_pos (Real.log_pos hm_gt1) (by norm_num)
  have hc₃_lt1 : c₃ < 1 := by
    have hlogm := Real.log_lt_log (by linarith) hm_lt_u
    dsimp [overlapU] at hlogm; rw [Real.log_exp] at hlogm; dsimp [c₃]; linarith
  have hβ1_rpow : overlapBeta1 ^ (-c₃) = m := by
    dsimp [overlapBeta1, c₃]; rw [overlapBeta_one]; dsimp [overlapC2]
    rw [← Real.exp_mul, show -(1000 : ℝ) * 1 * -(Real.log m / 1000) = Real.log m by ring,
      Real.exp_log (by linarith)]
  have hβ2_rpow_gt1 : 1 < overlapBeta2 ^ (-c₃) := by
    rw [Real.rpow_neg overlapBeta2_pos.le c₃]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos overlapBeta2_pos c₃)).mpr (by
      simpa using Real.rpow_lt_rpow overlapBeta2_pos.le
        (overlapBeta2_lt_one_sixteenth.trans (by norm_num : (1 / 16 : ℝ) < 1)) hc₃_pos)
  let O : Set ℝ :=
    Set.Ioo overlapT (2 * overlapT) ∩ {t : ℝ | |overlapY t| < overlapBeta1 ^ (-c₃)} ∩
    {t : ℝ | |overlapWf t| < overlapBeta2 ^ (-c₃)} ∩ {t : ℝ | overlapBeta1 ^ (-c₃) < |overlapX t|}
  have hO_open : IsOpen O :=
    ((isOpen_Ioo.inter (isOpen_lt continuous_overlapY.abs continuous_const)).inter
      (isOpen_lt continuous_overlapWf.abs continuous_const)).inter
      (isOpen_lt continuous_const continuous_overlapX.abs)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hO_open t₀
    ⟨⟨⟨⟨ht₀_gt, ht₀_lt⟩, by rwa [hβ1_rpow]⟩, hW_lt.trans hβ2_rpow_gt1⟩, by rwa [hβ1_rpow]⟩
  set a : ℝ := t₀ - δ; set b : ℝ := t₀ + δ
  have hab : a < b := by linarith
  set ST : Set ℝ := harperSetT overlapC1 overlapC2 c₃ 1 overlapT
  set STF : Set ℝ := harperSetTFull overlapC1 overlapC2 c₃ 1 overlapT
  set SS0 : Set ℝ := harperSetS overlapC1 overlapC2 c₃ 1 overlapT 0
  have hIoo_inter : Set.Ioo a b ⊆ ST ∩ SS0 := fun t ht ↦ by
    obtain ⟨⟨⟨ht_icc, htY⟩, htW⟩, htX⟩ := hball (show t ∈ Metric.ball t₀ δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have htIcc : t ∈ Set.Icc overlapT (2 * overlapT) := ⟨ht_icc.1.le, ht_icc.2.le⟩
    refine ⟨mem_harperSetT_iff.mpr ⟨htIcc, fun i hi ↦ ?_⟩,
      mem_harperSetS_iff.mpr ⟨htIcc, fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega, 1,
        by rw [overlapIndex_eq_two, Finset.mem_Icc]; omega, htX⟩⟩
    rw [overlapIndex_eq_two] at hi ⊢
    rcases (by rw [Finset.mem_Icc] at hi; omega : i = 1 ∨ i = 2) with rfl | rfl
    exacts [htY.le, htW.le]
  have hvol_pos : 0 < volume (ST ∩ SS0) :=
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab) :
      0 < volume (Set.Ioo a b)).trans_le (measure_mono hIoo_inter)
  have hIoo_diff : Set.Ioo a b ⊆ ST \ STF := fun t ht ↦
    let ⟨htT, htS⟩ := hIoo_inter ht
    ⟨htT, fun htF ↦ Set.disjoint_left.mp
      (disjoint_harperSetTFull_harperSetS overlapC1 overlapC2 c₃ 1 overlapT 0) htF htS⟩
  obtain ⟨t₁, ht₁_Ioo, hζ_ne⟩ := exists_riemannZeta_ne_zero_on_Ioo hab
  let g : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (1 : ℝ))
  have hg_pos : 0 < g t₁ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ_ne) _
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter (isOpen_lt continuous_const
      (continuous_norm_riemannZeta_rpow (k := 1) (by norm_num))))
    t₁ ⟨ht₁_Ioo, by change g t₁ / 2 < g t₁; linarith⟩
  set J : Set ℝ := Set.Ioo (t₁ - r) (t₁ + r)
  have hJ_sub : J ⊆ Set.Ioo a b ∩ {t : ℝ | g t₁ / 2 < g t} := fun t ht ↦ hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdiff_int : IntegrableOn g (ST \ STF) :=
    (integrableOn_norm_riemannZeta_rpow (by norm_num) overlapT).mono_set
      (fun _ h ↦ harperSetT_subset_Icc overlapC1 overlapC2 c₃ 1 overlapT h.1)
  have hdiff_pos : 0 < ∫ t in ST \ STF, g t := by
    have h2 : (2 * r) * (g t₁ / 2) = ∫ _t in J, (g t₁ / 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ (t₁ + r) - (t₁ - r))]; ring
    have h3 : ∫ _t in J, (g t₁ / 2) ≤ ∫ t in J, g t := MeasureTheory.setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (hdiff_int.mono_set fun t ht ↦ hIoo_diff (hJ_sub ht).1) measurableSet_Ioo
      fun t ht ↦ (hJ_sub ht).2.le
    have h4 : ∫ t in J, g t ≤ ∫ t in ST \ STF, g t := MeasureTheory.setIntegral_mono_set hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun t ht ↦ hIoo_diff (hJ_sub ht).1)
    nlinarith
  have hT_split : ∫ t in ST, g t = (∫ t in STF, g t) + ∫ t in ST \ STF, g t := by
    have hsub : STF ⊆ ST := harperSetTFull_subset_harperSetT _ _ _ _ _
    conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_harperSetT _ _ _ _ _).diff (measurableSet_harperSetTFull _ _ _ _ _))
      ((integrableOn_norm_riemannZeta_rpow (by norm_num) overlapT).mono_set
        (harperSetTFull_subset_Icc _ _ _ _ _)) hdiff_int
  refine ⟨overlapC1, overlapC2, c₃, overlapT, overlapC1_gt_one, by dsimp [overlapC2]; norm_num,
    hc₃_pos, hc₃_lt1, overlapT_ge_threshold, hvol_pos, ?_⟩
  rw [zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS overlapC1 overlapC2 c₃
    (by norm_num) overlapT_pos.le]
  dsimp [g] at hT_split hdiff_pos ⊢; linarith

end Papers.arxiv_2407_20023
