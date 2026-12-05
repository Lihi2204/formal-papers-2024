module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Probability.Moments.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Scaling Regime, Finite-Graph Kuramoto ODE, Discrete Comparison, and Tail Bounds

Formalizes four foundational ingredients for the continuum limit of the homogeneous Kuramoto
model on random geometric graphs:
(1) the scaling regime `IsScalingRegime` (`ε n ∈ (0, 1)`, `ε n → 0`,
`(ε n)^(d + 2) * n / log n → ∞`) and super-polynomial exponential decay summability;
(2) global well-posedness, uniqueness on `[0, T]`, shift invariance, and sum conservation for the
finite-graph Kuramoto ODE `kuramotoSol`;
(3) the discrete comparison principle `discrete_comparison_principle` on `[0, T]` and `[0, ∞)` with
nonnegative weights `a t i j ≥ 0`; and
(4) two-sided Hoeffding and Bernoulli Bernstein concentration inequalities.

## Main declarations

- `IsScalingRegime`, `isScalingRegime_iff`, `IsScalingRegime.summable_poly_mul_exp_neg`,
  `IsScalingRegime.summable_poly_mul_exp_neg_d`, `IsScalingRegime.eventually_ceil_inv_pow_four_le`,
  `IsScalingRegime.eventually_ceil_inv_pow_four_le_sq`, `exists_isScalingRegime`,
  `exists_not_isScalingRegime`.
- `kuramotoField`, `kuramotoLipschitzConst`, `lipschitzWith_kuramotoField`,
  `norm_kuramotoField_sub_le`, `kuramotoSol`, `kuramotoSol_zero`, `hasDerivAt_kuramotoSol`,
  `continuous_kuramotoSol`, `eq_kuramotoSol_on_Icc`, `kuramotoSol_add_const`, `sum_kuramotoSol_eq`.
- `discrete_comparison_principle`, `discrete_comparison_principle_Ici`.
- `hoeffding_two_sided_bound`, `hoeffding_two_sided_bound_of_abs_le`,
  `bernstein_bernoulli_bound`, `bernstein_bernoulli_bound_of_measureReal_eq`,
  `bernstein_bernoulli_lower_tail`, `integral_eq_measureReal_one_of_ae_zero_or_one`.

## Source correspondence (`main_black.tex`)

- Lines 293--305, 339--340: `kuramotoField`, `lipschitzWith_kuramotoField`,
  `kuramotoSol`, `kuramotoSol_zero`, `hasDerivAt_kuramotoSol`, `eq_kuramotoSol_on_Icc`.
- Line 430: `kuramotoSol_add_const`, `sum_kuramotoSol_eq`.
- Lines 441--446: `IsScalingRegime`,
  `IsScalingRegime.summable_poly_mul_exp_neg`, `IsScalingRegime.summable_poly_mul_exp_neg_d`,
  `IsScalingRegime.eventually_ceil_inv_pow_four_le`.
- Lines 460--464: `bernstein_bernoulli_bound`,
  `bernstein_bernoulli_bound_of_measureReal_eq`, `bernstein_bernoulli_lower_tail`.
- Lines 972--999: `discrete_comparison_principle`,
  `discrete_comparison_principle_Ici` (generalized to nonnegative `a t i j ≥ 0`).
- Lines 1039--1042: `hoeffding_two_sided_bound`, `hoeffding_two_sided_bound_of_abs_le`.

## Formalization Notes

- Line 462: source writes `-2\lambda^2 / (v + \lambda/3)` instead of the
  valid classical Bernstein exponent `-\lambda^2 / (2(v + \lambda/3))` formalized here.
- Lines 992--998 (`\label{max-disc}` proof): an arbitrary minimizer `i_*` at `t_*` need not have
  `(d/dt) w(t_*, i_*) ≤ 0`; we extract a persistent minimizer along `s_k ↓ t_*` via pigeonhole.
- Line 1102: `⌈T ε⁻⁴⌉` is bounded by `T n^{4/(d+2)} + 1` once `(ε n)^(d+2) n ≥ 1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2402_15311

/-! ### Condition `assump-eps`: admissible scaling regimes -/

section ScalingRegime

/-- Admissible scaling regime for the interaction radius `ε : ℕ → ℝ` in dimension `d`:
`0 < ε n < 1` for every `n`, `ε n → 0`, and `(ε n) ^ (d + 2) * n / log n → ∞`. -/
def IsScalingRegime (d : ℕ) (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 < ε n ∧ ε n < 1) ∧
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (ε n) ^ (d + 2) * (n : ℝ) / Real.log n) atTop atTop

@[simp, grind =]
theorem isScalingRegime_iff {d : ℕ} {ε : ℕ → ℝ} :
    IsScalingRegime d ε ↔
      (∀ n, 0 < ε n ∧ ε n < 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (ε n) ^ (d + 2) * (n : ℝ) / Real.log n) atTop atTop :=
  Iff.rfl

namespace IsScalingRegime

variable {d : ℕ} {ε : ℕ → ℝ}

/-- Every radius `ε n` in a scaling regime is strictly positive. -/
theorem pos (hε : IsScalingRegime d ε) (n : ℕ) : 0 < ε n :=
  (hε.1 n).1

/-- Every radius `ε n` in a scaling regime is strictly less than `1`. -/
theorem lt_one (hε : IsScalingRegime d ε) (n : ℕ) : ε n < 1 :=
  (hε.1 n).2

/-- The radius `ε n` tends to `0` as `n → ∞`. -/
theorem tendsto_zero (hε : IsScalingRegime d ε) : Tendsto ε atTop (𝓝 0) :=
  hε.2.1

/-- The rescaled ratio `(ε n) ^ (d + 2) * n / log n` tends to `+∞` as `n → ∞`. -/
theorem tendsto_ratio (hε : IsScalingRegime d ε) :
    Tendsto (fun n : ℕ ↦ (ε n) ^ (d + 2) * (n : ℝ) / Real.log n) atTop atTop :=
  hε.2.2

/-- Under `IsScalingRegime d ε`, for every `C > 0` and polynomial degree `p : ℕ`, the sequence
`n ^ p * exp (-C * (ε n) ^ (d + 2) * n)` is summable. -/
theorem summable_poly_mul_exp_neg (hε : IsScalingRegime d ε) {C : ℝ} (hC : 0 < C) (p : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-C * (ε n) ^ (d + 2) * n)) := by
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      ((p : ℝ) + 2) / C ≤ (ε n) ^ (d + 2) * (n : ℝ) / Real.log n :=
    hε.tendsto_ratio.eventually_ge_atTop (((p : ℝ) + 2) / C)
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) ^ p * Real.exp (-C * (ε n) ^ (d + 2) * n)‖ ≤ 1 / (n : ℝ) ^ 2 := by
    filter_upwards [hev_ratio, eventually_ge_atTop 2] with n hn_rat hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hCmul : ((p : ℝ) + 2) * Real.log n ≤ C * (ε n) ^ (d + 2) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog_pos).mp hn_rat) hC.le
      have h2 : C * (((p : ℝ) + 2) / C * Real.log n) = ((p : ℝ) + 2) * Real.log n := by
        field_simp [hC.ne']
      linarith
    have hpow : Real.exp (-C * (ε n) ^ (d + 2) * n) ≤ ((n : ℝ) ^ (p + 2))⁻¹ := by
      have hexp_le : -C * (ε n) ^ (d + 2) * (n : ℝ) ≤ -(((p : ℝ) + 2) * Real.log n) := by
        linarith
      refine (Real.exp_le_exp.mpr hexp_le).trans_eq ?_
      rw [show -(((p : ℝ) + 2) * Real.log n) = Real.log n * (-(p + 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le]
      norm_cast
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      (n : ℝ) ^ p * Real.exp (-C * (ε n) ^ (d + 2) * n)
        ≤ (n : ℝ) ^ p * ((n : ℝ) ^ (p + 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / (n : ℝ) ^ 2 := by rw [pow_add]; field_simp [hn_pos.ne']
  exact Summable.of_norm_bounded_eventually
    (by simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    (Nat.cofinite_eq_atTop ▸ hev)

/-- Under `IsScalingRegime d ε`, for every `C > 0` and polynomial degree `p : ℕ`, the sequence
`n ^ p * exp (-C * (ε n) ^ d * n)` is summable. -/
theorem summable_poly_mul_exp_neg_d (hε : IsScalingRegime d ε) {C : ℝ} (hC : 0 < C) (p : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-C * (ε n) ^ d * n)) := by
  refine Summable.of_norm_bounded (hε.summable_poly_mul_exp_neg hC p) fun n ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (ε n) ^ (d + 2) ≤ (ε n) ^ d :=
    pow_le_pow_of_le_one (hε.pos n).le (hε.lt_one n).le (Nat.le_add_right d 2)
  have hmul : C * (ε n) ^ (d + 2) * (n : ℝ) ≤ C * (ε n) ^ d * (n : ℝ) := by gcongr
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Under `IsScalingRegime d ε`, for every `T > 0`, eventually
`⌈T / (ε n) ^ 4⌉ ≤ T * n ^ (4 / (d + 2)) + 1`. -/
theorem eventually_ceil_inv_pow_four_le (hε : IsScalingRegime d ε) {T : ℝ} (hT : 0 < T) :
    ∃ N : ℕ, ∀ n ≥ N,
      (Nat.ceil (T / (ε n) ^ 4) : ℝ) ≤ T * (n : ℝ) ^ (4 / ((d + 2 : ℕ) : ℝ)) + 1 := by
  refine eventually_atTop.mp ?_
  filter_upwards [hε.tendsto_ratio.eventually_ge_atTop 1, eventually_ge_atTop 3] with
      n hn_rat hn3
  have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hexp1 : Real.exp 1 ≤ n := Real.exp_one_lt_d9.le.trans (by linarith)
  have hlog_ge : 1 ≤ Real.log n := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h1
  have hprod : 1 ≤ (ε n) ^ (d + 2) * (n : ℝ) := by
    have hmul := (le_div_iff₀ (by linarith : 0 < Real.log n)).mp hn_rat
    linarith
  have hε_pos : 0 < ε n := hε.pos n
  have hinv_le : 1 / (ε n) ^ (d + 2) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (pow_pos hε_pos (d + 2))]; linarith
  have hrpow : (1 / (ε n) ^ (d + 2)) ^ (4 / ((d + 2 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ (4 / ((d + 2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
  have hd2_ne : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow4 : (1 / (ε n) ^ (d + 2)) ^ (4 / ((d + 2 : ℕ) : ℝ)) = 1 / (ε n) ^ 4 := by
    rw [one_div, ← inv_pow, ← Real.rpow_natCast (ε n)⁻¹,
      ← Real.rpow_mul (inv_nonneg.mpr hε_pos.le), mul_div_cancel₀ _ hd2_ne]
    norm_cast
    rw [one_div, inv_pow]
  have hceil : (Nat.ceil (T / (ε n) ^ 4) : ℝ) ≤ T / (ε n) ^ 4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hTmul : T / (ε n) ^ 4 ≤ T * (n : ℝ) ^ (4 / ((d + 2 : ℕ) : ℝ)) := by
    rw [div_eq_mul_one_div, ← hpow4]
    exact mul_le_mul_of_nonneg_left hrpow hT.le
  linarith

/-- In dimension `d ≥ 1`, under `IsScalingRegime d ε`, for every `T > 0`, eventually
`⌈T / (ε n) ^ 4⌉ ≤ (T + 1) * n ^ 2`. -/
theorem eventually_ceil_inv_pow_four_le_sq (hε : IsScalingRegime d ε) (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.ceil (T / (ε n) ^ 4) : ℝ) ≤ (T + 1) * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := hε.eventually_ceil_inv_pow_four_le hT
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have h1 := hN n (le_trans (le_max_left N 1) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hd3 : (3 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d + 2)
  have hexp_le : 4 / ((d + 2 : ℕ) : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hrpow_le : (n : ℝ) ^ (4 / ((d + 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hrpow_le hT.le
  linarith

end IsScalingRegime

/-- Positive witness for `IsScalingRegime`: `ε n = 1 / log (n + 3)` satisfies `IsScalingRegime d`
for every dimension `d : ℕ`. -/
theorem exists_isScalingRegime (d : ℕ) : ∃ ε : ℕ → ℝ, IsScalingRegime d ε := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨fun n ↦ 1 / Real.log ((n : ℝ) + 3), ?_, ?_, ?_⟩
  · intro n
    have hexp : Real.exp 1 < (n : ℝ) + 3 :=
      Real.exp_one_lt_d9.trans_le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hlog : 1 < Real.log ((n : ℝ) + 3) := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h1
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hlog⟩
  · have hinv : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 3))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp ht).inv_tendsto_atTop
    simpa only [one_div] using hinv
  · have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ ((d + 3 : ℕ) : ℝ) / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop ((d + 3 : ℕ) : ℝ) one_pos).tendsto_div_nhds_zero
    have h_div_add3 :
        Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 3) ^ (d + 3) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_natCast] using h0.comp ht
    have h_shift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 3 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      field_simp [(by positivity : (0 : ℝ) < n).ne']
    have h_div_n :
        Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 3) ^ (d + 3) / (n : ℝ)) atTop (𝓝 0) := by
      have hmul := h_div_add3.mul h_shift
      rw [zero_mul] at hmul
      refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      field_simp [(by positivity : (0 : ℝ) < n).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 3).ne']
    have h_gt0 :
        Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 3) ^ (d + 3) / (n : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h_div_n, eventually_ge_atTop 1 |>.mono fun n hn ↦ div_pos
        (pow_pos (Real.log_pos (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])) _)
        (by positivity)⟩
    have h_inv :
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n : ℝ) + 3) ^ (d + 3)) atTop atTop := by
      simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h_gt0
    refine tendsto_atTop_mono' atTop ?_ h_inv
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log n ≤ Real.log ((n : ℝ) + 3) := Real.log_le_log hn_pos (by linarith)
    have hpow_le : Real.log ((n : ℝ) + 3) ^ (d + 2) * Real.log n ≤
        Real.log ((n : ℝ) + 3) ^ (d + 3) := by
      rw [show d + 3 = (d + 2) + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_left hlog_le (pow_nonneg (hlog_pos.le.trans hlog_le) (d + 2))
    rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left hn_pos.le
      (mul_pos (pow_pos (hlog_pos.trans_le hlog_le) _) hlog_pos) hpow_le

/-- Negative witness for `IsScalingRegime`: the constant sequence `ε n = 1 / 2` does not satisfy
`IsScalingRegime d`. -/
theorem exists_not_isScalingRegime (d : ℕ) : ∃ ε : ℕ → ℝ, ¬ IsScalingRegime d ε := by
  refine ⟨fun _ ↦ (1 / 2 : ℝ), fun h ↦ ?_⟩
  have hlim : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero
  norm_num at hlim

end ScalingRegime

/-! ### Finite-graph homogeneous Kuramoto ODE -/

section KuramotoODE

/-- Kuramoto vector field on `Fin n → ℝ` with weight matrix `W : Fin n → Fin n → ℝ`:
`(kuramotoField W u) i = ∑ j : Fin n, W i j * sin (u j - u i)`. -/
noncomputable def kuramotoField {n : ℕ} (W : Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j * Real.sin (u j - u i)

/-- Definitional expansion of `kuramotoField`. -/
theorem kuramotoField_def {n : ℕ} (W : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    kuramotoField W u = fun i ↦ ∑ j : Fin n, W i j * Real.sin (u j - u i) :=
  rfl

@[simp, grind =]
theorem kuramotoField_apply {n : ℕ} (W : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    kuramotoField W u i = ∑ j : Fin n, W i j * Real.sin (u j - u i) :=
  rfl

/-- Shift invariance of the Kuramoto vector field under uniform phase translations. -/
theorem kuramotoField_add_const {n : ℕ} (W : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (c : ℝ) :
    kuramotoField W (fun i ↦ u i + c) = kuramotoField W u := by
  ext i
  simp only [kuramotoField_apply, add_sub_add_right_eq_sub]

/-- For any symmetric weight matrix `W`, the total sum of the Kuramoto vector field vanishes. -/
theorem sum_kuramotoField_eq_zero {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : ∀ i j : Fin n, W i j = W j i) (u : Fin n → ℝ) :
    ∑ i : Fin n, kuramotoField W u i = 0 := by
  have hswap : ∑ i : Fin n, ∑ j : Fin n, W i j * Real.sin (u j - u i) =
      -(∑ i : Fin n, ∑ j : Fin n, W i j * Real.sin (u j - u i)) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, W i j * Real.sin (u j - u i)
        = ∑ j : Fin n, ∑ i : Fin n, W i j * Real.sin (u j - u i) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -(W j i * Real.sin (u i - u j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hW i j, ← neg_sub (u i) (u j), Real.sin_neg, mul_neg]
      _ = -(∑ i : Fin n, ∑ j : Fin n, W i j * Real.sin (u j - u i)) := by
          simp only [Finset.sum_neg_distrib]
  simp only [kuramotoField_apply]
  linarith

/-- Explicit global Lipschitz constant `2 * ∑ i, ∑ j, |W i j|` for `kuramotoField W` under the
sup-norm on `Fin n → ℝ`. -/
noncomputable def kuramotoLipschitzConst {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ≥0 :=
  ⟨2 * ∑ i : Fin n, ∑ j : Fin n, |W i j|, by positivity⟩

/-- Definitional expansion of `kuramotoLipschitzConst`. -/
theorem kuramotoLipschitzConst_def {n : ℕ} (W : Fin n → Fin n → ℝ) :
    (kuramotoLipschitzConst W : ℝ) = 2 * ∑ i : Fin n, ∑ j : Fin n, |W i j| :=
  rfl

/-- `kuramotoField W` is globally Lipschitz on `Fin n → ℝ` with constant
`kuramotoLipschitzConst W`. -/
theorem lipschitzWith_kuramotoField {n : ℕ} (W : Fin n → Fin n → ℝ) :
    LipschitzWith (kuramotoLipschitzConst W) (kuramotoField W) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, kuramotoField_apply, kuramotoField_apply,
    ← Finset.sum_sub_distrib]
  have hsum :
      |∑ j : Fin n, (W i j * Real.sin (u j - u i) - W i j * Real.sin (v j - v i))| ≤
        ∑ j : Fin n, |W i j| * (2 * ‖u - v‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |Real.sin (u j - u i) - Real.sin (v j - v i)|
        ≤ |(u j - u i) - (v j - v i)| := Real.abs_sin_sub_sin_le _ _
      _ = |(u j - v j) - (u i - v i)| := by ring_nf
      _ ≤ |u j - v j| + |u i - v i| := abs_sub _ _
      _ ≤ ‖u - v‖ + ‖u - v‖ :=
          add_le_add (norm_le_pi_norm (u - v) j) (norm_le_pi_norm (u - v) i)
      _ = 2 * ‖u - v‖ := by ring
  calc
    |∑ j : Fin n, (W i j * Real.sin (u j - u i) - W i j * Real.sin (v j - v i))|
      ≤ ∑ j : Fin n, |W i j| * (2 * ‖u - v‖) := hsum
    _ = (2 * ∑ j : Fin n, |W i j|) * ‖u - v‖ := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (kuramotoLipschitzConst W : ℝ) * ‖u - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [kuramotoLipschitzConst_def]
        have hle : ∑ j : Fin n, |W i j| ≤ ∑ i' : Fin n, ∑ j : Fin n, |W i' j| :=
          Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin n, |W i' j|)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        linarith

/-- Explicit strictly positive global Lipschitz bound for `kuramotoField W` on `Fin n → ℝ`. -/
theorem norm_kuramotoField_sub_le {n : ℕ} (W : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    ‖kuramotoField W u - kuramotoField W v‖ ≤
      (1 + 2 * ∑ i : Fin n, ∑ j : Fin n, |W i j|) * ‖u - v‖ := by
  have h := (lipschitzWith_kuramotoField W).norm_sub_le u v
  rw [kuramotoLipschitzConst_def] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

/-- Global solution `ℝ → Fin n → ℝ` of the finite-graph homogeneous Kuramoto ODE with weight
matrix `W` and initial condition `u₀`. -/
noncomputable def kuramotoSol {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  ODE.globalSolution (kuramotoField W) (lipschitzWith_kuramotoField W) u₀

/-- Definitional expansion of `kuramotoSol`. -/
theorem kuramotoSol_def {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ) :
    kuramotoSol W u₀ = ODE.globalSolution (kuramotoField W) (lipschitzWith_kuramotoField W) u₀ :=
  rfl

/-- At `t = 0`, `kuramotoSol W u₀` equals the initial condition `u₀`. -/
@[simp, grind =]
theorem kuramotoSol_zero {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ) :
    kuramotoSol W u₀ 0 = u₀ :=
  ODE.globalSolution_zero (kuramotoField W) (lipschitzWith_kuramotoField W) u₀

/-- `kuramotoSol W u₀` is continuous in time. -/
theorem continuous_kuramotoSol {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ) :
    Continuous (kuramotoSol W u₀) :=
  ODE.continuous_globalSolution_apply (kuramotoField W) (lipschitzWith_kuramotoField W) u₀

/-- Each coordinate `t ↦ kuramotoSol W u₀ t i` is differentiable at every `t : ℝ` and satisfies
the finite-graph Kuramoto equation. -/
theorem hasDerivAt_kuramotoSol {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ)
    (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ kuramotoSol W u₀ s i)
      (∑ j : Fin n, W i j * Real.sin (kuramotoSol W u₀ t j - kuramotoSol W u₀ t i)) t :=
  (hasDerivAt_pi.mp
    (ODE.hasDerivAt_globalSolution (kuramotoField W) (lipschitzWith_kuramotoField W) u₀ t)) i

/-- Uniqueness of solutions to the finite-graph Kuramoto ODE on any compact interval `[0, T]`
with `T ≥ 0`. -/
theorem eq_kuramotoSol_on_Icc {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {v : ℝ → Fin n → ℝ} (hv0 : v 0 = u₀)
    (hv_deriv : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ v s i) (kuramotoField W (v t) i) (Set.Icc 0 T) t) :
    Set.EqOn v (kuramotoSol W u₀) (Set.Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | _
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hv0, kuramotoSol_zero]
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun i t ht ↦ (hv_deriv t ht i).continuousWithinAt
  have hv_right : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt v (kuramotoField W (v t)) (Set.Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    exact ((hv_deriv t (Ico_subset_Icc_self ht) i).mono
      (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)
  have hk_cont : ContinuousOn (kuramotoSol W u₀) (Set.Icc 0 T) :=
    (continuous_kuramotoSol W u₀).continuousOn
  have hk_right : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (kuramotoSol W u₀) (kuramotoField W (kuramotoSol W u₀ t)) (Set.Ici t) t := by
    intro t _
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    exact (hasDerivAt_kuramotoSol W u₀ t i).hasDerivWithinAt
  exact ODE_solution_unique (v := fun _ ↦ kuramotoField W)
    (fun _ ↦ lipschitzWith_kuramotoField W) hv_cont hv_right hk_cont hk_right
    (by rw [hv0, kuramotoSol_zero])

/-- Shift invariance of the Kuramoto flow: adding a uniform constant `c` to the initial phase
vector translates the entire global trajectory by `c`. -/
theorem kuramotoSol_add_const {n : ℕ} (W : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ) (c t : ℝ)
    (i : Fin n) :
    kuramotoSol W (fun j ↦ u₀ j + c) t i = kuramotoSol W u₀ t i + c := by
  let γ : ℝ → Fin n → ℝ := fun s j ↦ kuramotoSol W u₀ s j + c
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (kuramotoField W (γ s)) s := by
    intro s
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have hd := (hasDerivAt_kuramotoSol W u₀ s j).add_const c
    have hfield : kuramotoField W (γ s) j = kuramotoField W (kuramotoSol W u₀ s) j :=
      congrFun (kuramotoField_add_const W (kuramotoSol W u₀ s) c) j
    rw [← kuramotoField_apply, ← hfield] at hd
    exact hd
  have huniq := ODE.eq_globalSolution (kuramotoField W) (lipschitzWith_kuramotoField W) hγ_deriv
  have hγ0 : γ 0 = fun j ↦ u₀ j + c := by
    ext j
    simp [γ]
  rw [hγ0, ← kuramotoSol_def] at huniq
  exact congrFun (congrFun huniq.symm t) i

/-- Conservation of the total sum `∑ i, kuramotoSol W u₀ t i = ∑ i, u₀ i` for every symmetric
weight matrix `W`. -/
theorem sum_kuramotoSol_eq {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : ∀ i j : Fin n, W i j = W j i) (u₀ : Fin n → ℝ) (t : ℝ) :
    ∑ i : Fin n, kuramotoSol W u₀ t i = ∑ i : Fin n, u₀ i := by
  let S : ℝ → ℝ := fun s ↦ ∑ i : Fin n, kuramotoSol W u₀ s i
  have hS_deriv : ∀ s : ℝ, HasDerivAt S 0 s := by
    intro s
    have hsum : HasDerivAt S (∑ i : Fin n, kuramotoField W (kuramotoSol W u₀ s) i) s :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_kuramotoSol W u₀ s i
    rwa [sum_kuramotoField_eq_zero hW (kuramotoSol W u₀ s)] at hsum
  have hconst : S t = S 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hS_deriv s).differentiableAt)
      (fun s ↦ (hS_deriv s).deriv) t 0
  simpa [S] using hconst

end KuramotoODE

/-! ### Discrete comparison principle (`max-disc`) -/

section DiscreteComparison

private lemma continuousOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {tset : Set ℝ} {f : ℝ → ι → ℝ} (hf : ∀ i, ContinuousOn (fun t ↦ f t i) tset) :
    ContinuousOn (fun t ↦ s.inf' hs (f t)) tset := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using hf k
  | cons k s hks hs' ih =>
      have hcons : (fun t ↦ (s.cons k hks).inf' (Finset.cons_nonempty hks) (f t)) =
          fun t ↦ f t k ⊓ s.inf' hs' (f t) := by
        ext t; exact Finset.inf'_cons hs' (f t)
      rw [hcons]; exact (hf k).inf ih

/-- **Discrete comparison principle** on `[0, T]` (`T ≥ 0`): if `u` and `v` are continuous on
`[0, T]` and differentiable within `[0, T]` on `[0, T)`, with `v 0 i ≤ u 0 i` and
`v' t i - ∑ j, a t i j * (v t j - v t i) < u' t i - ∑ j, a t i j * (u t j - u t i)`
for nonnegative weights `a t i j ≥ 0`, then `v t i ≤ u t i` on `[0, T]`. -/
theorem discrete_comparison_principle {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {a : ℝ → Fin n → Fin n → ℝ}
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ i j : Fin n, 0 ≤ a t i j)
    {u v u' v' : ℝ → Fin n → ℝ}
    (hu_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ u t i) (Set.Icc 0 T))
    (hv_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ v t i) (Set.Icc 0 T))
    (hu_deriv : ∀ t ∈ Set.Ico 0 T, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ u s i) (u' t i) (Set.Icc 0 T) t)
    (hv_deriv : ∀ t ∈ Set.Ico 0 T, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Icc 0 T) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, ∀ i : Fin n,
      v' t i - ∑ j : Fin n, a t i j * (v t j - v t i) <
        u' t i - ∑ j : Fin n, a t i j * (u t j - u t i))
    (h0 : ∀ i : Fin n, v 0 i ≤ u 0 i) :
    ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, v t i ≤ u t i := by
  rcases hT.eq_or_lt with rfl | _
  · intro t ht i
    rw [show t = 0 from le_antisymm ht.2 ht.1]; exact h0 i
  by_contra hneg
  push Not at hneg
  rcases hneg with ⟨t₀, ht₀, i₀, hi₀⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let w : ℝ → Fin n → ℝ := fun t i ↦ u t i - v t i
  let w' : ℝ → Fin n → ℝ := fun t i ↦ u' t i - v' t i
  let m : ℝ → ℝ := fun t ↦ (Finset.univ : Finset (Fin n)).inf' hne (w t)
  have hw_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ w t i) (Set.Icc 0 T) :=
    fun i ↦ (hu_cont i).sub (hv_cont i)
  have hm_cont : ContinuousOn m (Set.Icc 0 T) := continuousOn_finset_inf' hne hw_cont
  have hm0 : 0 ≤ m 0 := (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sub_nonneg.mpr (h0 i)
  have hm_t₀ : m t₀ < 0 :=
    (Finset.inf'_le (fun i ↦ w t₀ i) (Finset.mem_univ i₀)).trans_lt (sub_neg.mpr hi₀)
  let S : Set ℝ := {t ∈ Set.Icc 0 T | m t < 0}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hm_t₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t_star : ℝ := sInf S
  have ht_star_ge0 : 0 ≤ t_star := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have ht_star_le_t₀ : t_star ≤ t₀ := csInf_le hS_bdd ⟨ht₀, hm_t₀⟩
  have ht_star_mem : t_star ∈ Set.Icc 0 T := ⟨ht_star_ge0, ht_star_le_t₀.trans ht₀.2⟩
  have hm_ge0 : ∀ t ∈ Set.Ico 0 t_star, 0 ≤ m t := fun t ht ↦ by
    by_contra hlt
    exact absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_star_mem.2⟩, not_le.mp hlt⟩)
      (not_le_of_gt ht.2)
  have hm_star_nonneg : 0 ≤ m t_star := by
    rcases ht_star_ge0.eq_or_lt with h0_eq | ht_star_pos
    · simpa [← h0_eq] using hm0
    · have hclos : t_star ∈ closure (Set.Ico 0 t_star) := by
        rw [closure_Ico ht_star_pos.ne]; exact ⟨ht_star_pos.le, le_rfl⟩
      have hsub : Set.Ico 0 t_star ⊆ Set.Icc 0 T := fun _ ht ↦ ⟨ht.1, ht.2.le.trans ht_star_mem.2⟩
      have hne1 : (𝓝[Ico 0 t_star] t_star).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
      exact ge_of_tendsto ((hm_cont.continuousWithinAt ht_star_mem).mono hsub)
        (eventually_mem_nhdsWithin.mono fun t ht ↦ hm_ge0 t ht)
  have hm_star_nonpos : m t_star ≤ 0 := by
    have hsub : S ⊆ Set.Icc 0 T := fun _ ht ↦ ht.1
    have hne2 : (𝓝[S] t_star).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hS_ne hS_bdd)
    exact le_of_tendsto ((hm_cont.continuousWithinAt ht_star_mem).mono hsub)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ ht.2.le)
  have hm_star_eq : m t_star = 0 := le_antisymm hm_star_nonpos hm_star_nonneg
  have ht_star_Ico : t_star ∈ Set.Ico 0 T :=
    ⟨ht_star_ge0, (lt_of_le_of_ne ht_star_le_t₀ (fun h ↦ by subst h; linarith)).trans_le ht₀.2⟩
  choose seq hseq_mem hseq_lt using
    fun k : ℕ ↦ exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t_star (by positivity :
      (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  have hseq_gt : ∀ k : ℕ, t_star < seq k := fun k ↦
    lt_of_le_of_ne (csInf_le hS_bdd (hseq_mem k))
      fun heq ↦ lt_irrefl 0 (by simpa [← heq, hm_star_eq] using (hseq_mem k).2)
  have hseq_tendsto : Tendsto seq atTop (𝓝 t_star) := by
    have hupper := (tendsto_const_nhds (x := t_star)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ (hseq_gt k).le) (fun k ↦ (hseq_lt k).le)
  have hmin_idx : ∀ k : ℕ, ∃ j : Fin n, w (seq k) j = m (seq k) := fun k ↦
    let ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (w (seq k))
    ⟨j, hj.symm⟩
  choose idx hidx_eq using hmin_idx
  obtain ⟨i_star, hi_star_inf⟩ := Finite.exists_infinite_fiber idx
  have hfreq : ∃ᶠ k : ℕ in atTop, idx k = i_star := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hi_star_inf).exists_gt N
    exact ⟨k, hk_gt.le, hk_mem⟩
  have hw_star_le : w t_star i_star ≤ 0 := by
    have hcont_i : Tendsto (fun k ↦ w (seq k) i_star) atTop (𝓝 (w t_star i_star)) :=
      (hw_cont i_star t_star ht_star_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall fun k ↦ (hseq_mem k).1⟩)
    refine le_of_tendsto_of_frequently hcont_i (hfreq.mono fun k hk ↦ ?_)
    rw [show w (seq k) i_star = m (seq k) by rw [← hk]; exact hidx_eq k]
    exact (hseq_mem k).2.le
  have hw_star_eq : w t_star i_star = 0 :=
    le_antisymm hw_star_le (hm_star_eq ▸ Finset.inf'_le (w t_star) (Finset.mem_univ i_star))
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, a t_star i_star j * (w t_star j - w t_star i_star) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha t_star ht_star_mem i_star j)
      (sub_nonneg.mpr <| by
        rw [hw_star_eq, ← hm_star_eq]
        exact Finset.inf'_le _ (Finset.mem_univ j))
  have hw'_pos : 0 < w' t_star i_star := by
    have hdiff := hineq t_star ht_star_Ico i_star
    have hrew : w' t_star i_star - ∑ j : Fin n, a t_star i_star j * (w t_star j - w t_star i_star) =
        (u' t_star i_star - ∑ j : Fin n, a t_star i_star j * (u t_star j - u t_star i_star)) -
        (v' t_star i_star - ∑ j : Fin n, a t_star i_star j * (v t_star j - v t_star i_star)) := by
      simp only [w, w']
      have hmul_sub : ∀ j : Fin n,
          a t_star i_star j * ((u t_star j - v t_star j) - (u t_star i_star - v t_star i_star)) =
            a t_star i_star j * (u t_star j - u t_star i_star) -
              a t_star i_star j * (v t_star j - v t_star i_star) := fun j ↦ by ring
      simp only [hmul_sub, Finset.sum_sub_distrib]; ring
    linarith
  have hslope_lim : Tendsto (fun k : ℕ ↦ slope (fun s ↦ w s i_star) t_star (seq k))
      atTop (𝓝 (w' t_star i_star)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp
      ((hu_deriv t_star ht_star_Ico i_star).sub (hv_deriv t_star ht_star_Ico i_star))).comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hseq_tendsto, Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1, (hseq_gt k).ne'⟩⟩)
  have hev_slope_pos : ∀ᶠ k : ℕ in atTop, 0 < slope (fun s ↦ w s i_star) t_star (seq k) :=
    hslope_lim.eventually (Ioi_mem_nhds hw'_pos)
  have hfreq_slope_neg : ∃ᶠ k : ℕ in atTop, slope (fun s ↦ w s i_star) t_star (seq k) < 0 := by
    refine hfreq.mono fun k hk ↦ ?_
    rw [slope_def_field, hw_star_eq, sub_zero]
    have hnum : w (seq k) i_star < 0 := by
      rw [show w (seq k) i_star = m (seq k) by rw [← hk]; exact hidx_eq k]
      exact (hseq_mem k).2
    exact div_neg_of_neg_of_pos hnum (sub_pos.mpr (hseq_gt k))
  exact (hev_slope_pos.and_frequently hfreq_slope_neg).exists.elim fun _ ⟨hp, hn⟩ ↦
    lt_asymm hp hn

/-- **Discrete comparison principle** on `[0, ∞)`: global version on `Set.Ici 0` for
right-differentiable curves with nonnegative weights `a t i j ≥ 0`. -/
theorem discrete_comparison_principle_Ici {n : ℕ}
    {a : ℝ → Fin n → Fin n → ℝ}
    (ha : ∀ t ∈ Set.Ici 0, ∀ i j : Fin n, 0 ≤ a t i j)
    {u v u' v' : ℝ → Fin n → ℝ}
    (hu_deriv : ∀ t ∈ Set.Ici 0, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ u s i) (u' t i) (Set.Ici 0) t)
    (hv_deriv : ∀ t ∈ Set.Ici 0, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Ici 0) t)
    (hineq : ∀ t ∈ Set.Ici 0, ∀ i : Fin n,
      v' t i - ∑ j : Fin n, a t i j * (v t j - v t i) <
        u' t i - ∑ j : Fin n, a t i j * (u t j - u t i))
    (h0 : ∀ i : Fin n, v 0 i ≤ u 0 i) :
    ∀ t ∈ Set.Ici 0, ∀ i : Fin n, v t i ≤ u t i := by
  intro t ht i
  have hT : 0 ≤ t := ht
  exact discrete_comparison_principle hT (fun s hs ↦ ha s hs.1)
    (fun j s hs ↦ (hu_deriv s hs.1 j).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun j s hs ↦ (hv_deriv s hs.1 j).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs j ↦ (hu_deriv s hs.1 j).mono Icc_subset_Ici_self)
    (fun s hs j ↦ (hv_deriv s hs.1 j).mono Icc_subset_Ici_self)
    (fun s hs j ↦ hineq s hs.1 j) h0 t (right_mem_Icc.mpr hT) i

end DiscreteComparison

/-! ### Hoeffding and Bernoulli Bernstein concentration inequalities -/

section Concentration

/-- **Two-sided Hoeffding inequality** for finite sums of independent bounded random variables. -/
theorem hoeffding_two_sided_bound {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ι → Ω → ℝ} {s : Finset ι} {a b : ι → ℝ} {δ : ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ i ∈ s, AEMeasurable (Y i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hδ : 0 < δ) (hsum : 0 < ∑ i ∈ s, (b i - a i) ^ 2) :
    μ.real {ω | δ ≤ |∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      2 * Real.exp (-2 * δ ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Z : ι → Ω → ℝ := fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂μ
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω', Y i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hZ_subG : ∀ i ∈ s, HasSubgaussianMGF (Z i) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (hb i hi)
  have hZ_neg_indep : iIndepFun (fun i ω ↦ -Z i ω) μ :=
    hZ_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hZ_neg_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ -Z i ω) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i hi ↦ (hZ_subG i hi).neg
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG hδ.le
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_neg_indep hZ_neg_subG hδ.le
  have hsum_neg : {ω | δ ≤ -∑ i ∈ s, Z i ω} = {ω | δ ≤ ∑ i ∈ s, -Z i ω} := by
    simp only [Finset.sum_neg_distrib]
  have hexp_eq :
      -δ ^ 2 / (2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
        -2 * δ ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    have hterm : ∀ i ∈ s,
        (((‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b i - a i) ^ 2 / 4 := by
      intro i _
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, div_pow, sq_abs]
      norm_num
    rw [NNReal.coe_sum, Finset.sum_congr rfl hterm, ← Finset.sum_div]
    field_simp [hsum.ne']
    norm_num
  rw [hexp_eq] at hupper hlower
  calc
    μ.real {ω | δ ≤ |∑ i ∈ s, Z i ω|}
      ≤ μ.real {ω | δ ≤ ∑ i ∈ s, Z i ω} + μ.real {ω | δ ≤ -∑ i ∈ s, Z i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ = μ.real {ω | δ ≤ ∑ i ∈ s, Z i ω} + μ.real {ω | δ ≤ ∑ i ∈ s, -Z i ω} := by
        rw [hsum_neg]
    _ ≤ Real.exp (-2 * δ ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) +
          Real.exp (-2 * δ ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * δ ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by ring

/-- **Symmetric two-sided Hoeffding inequality** for independent random variables bounded almost
everywhere by `|Y i ω| ≤ M` with `M > 0` on a nonempty finset `s`. -/
theorem hoeffding_two_sided_bound_of_abs_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ι → Ω → ℝ} {s : Finset ι} {M δ : ℝ}
    (h_indep : iIndepFun Y μ) (hs : s.Nonempty) (h_meas : ∀ i ∈ s, AEMeasurable (Y i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |Y i ω| ≤ M) (hM : 0 < M) (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * s.card * M ^ 2)) := by
  have hb' : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-M) M := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using abs_le.mp hω
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hsum_eq : ∑ _i ∈ s, (M - (-M)) ^ 2 = 4 * (s.card : ℝ) * M ^ 2 := by
    simp only [sub_neg_eq_add, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_pos : 0 < ∑ _i ∈ s, (M - (-M)) ^ 2 := by
    rw [hsum_eq]
    positivity
  have hbound := hoeffding_two_sided_bound h_indep h_meas hb' hδ hsum_pos
  rw [hsum_eq] at hbound
  refine hbound.trans_eq ?_
  congr 2
  field_simp [hs_pos.ne', hM.ne']
  norm_num

/-- For any almost everywhere `{0, 1}`-valued, `AEMeasurable` random variable on a measure space,
the Bochner expectation equals the measure of the event `{ω | X ω = 1}`. -/
theorem integral_eq_measureReal_one_of_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ}
    (h_meas : AEMeasurable X μ) (h_bool : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) :
    ∫ ω, X ω ∂μ = μ.real {ω | X ω = 1} := by
  let Y : Ω → ℝ := h_meas.mk X
  have hXY : X =ᵐ[μ] Y := h_meas.ae_eq_mk
  have hY_ind : Y =ᵐ[μ] Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hXY, h_bool] with ω hω hb
    rcases hω ▸ hb with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0]
    · rw [Set.indicator_of_mem (by simp [h1]), h1]
  have hset_ae : {ω | X ω = 1} =ᵐ[μ] {ω | Y ω = 1} := hXY.mono fun ω hω ↦ by simp [hω]
  calc
    ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ := integral_congr_ae hXY
    _ = ∫ ω, Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) ω ∂μ := integral_congr_ae hY_ind
    _ = μ.real {ω | Y ω = 1} :=
      integral_indicator_one (h_meas.measurable_mk (measurableSet_singleton 1))
    _ = μ.real {ω | X ω = 1} := (measureReal_congr hset_ae).symm

private lemma bernoulli_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h_meas : AEMeasurable X μ) (h_bool : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) : Integrable X μ :=
  Integrable.of_mem_Icc 0 1 h_meas
    (h_bool.mono fun _ h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]))

private lemma bernoulli_mean_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h_meas : AEMeasurable X μ) (h_bool : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    {p : ℝ} (hp : ∫ ω, X ω ∂μ = p) : 0 ≤ p ∧ p ≤ 1 := by
  have hint := bernoulli_integrable h_meas h_bool
  have h0 : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg_of_ae
    (h_bool.mono fun _ h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]))
  have h1 : ∫ ω, X ω ∂μ ≤ 1 := by
    simpa using integral_mono_ae hint (integrable_const (1 : ℝ))
      (h_bool.mono fun _ h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]))
  rw [hp] at h0 h1; exact ⟨h0, h1⟩

private lemma bernoulli_centered_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h_meas : AEMeasurable X μ) (h_bool : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    {p : ℝ} (hp : ∫ ω, X ω ∂μ = p) : ∫ ω, (X ω - p) ^ 2 ∂μ ≤ p := by
  have hint := bernoulli_integrable h_meas h_bool
  have heq : (fun ω ↦ (X ω - p) ^ 2) =ᵐ[μ] fun ω ↦ (1 - 2 * p) * X ω + p ^ 2 := by
    filter_upwards [h_bool] with ω hω
    rcases hω with h0 | h1 <;> [simp [h0]; (simp [h1]; ring)]
  rw [integral_congr_ae heq, integral_add (hint.const_mul _) (integrable_const _),
    integral_const_mul, hp, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]
  nlinarith [sq_nonneg p]

private lemma bernoulli_sub_mean_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h_meas : AEMeasurable X μ) (h_bool : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    {p : ℝ} (hp : ∫ ω, X ω ∂μ = p) : μ[fun ω ↦ X ω - p] = 0 := by
  simpa [integral_sub (bernoulli_integrable h_meas h_bool) (integrable_const p)] using
    sub_eq_zero.mpr hp

private lemma bernoulli_sum_sq_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bool : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = p) :
    ∑ i ∈ s, ∫ ω, (X i ω - p) ^ 2 ∂μ ≤ s.card * p :=
  (Finset.sum_le_sum fun i hi ↦
    bernoulli_centered_sq_integral_le (h_meas i hi) (h_bool i hi) (h_mean i hi)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma exp_neg_bernstein_mono {v M r : ℝ} (hv : 0 ≤ v) (hvM : v ≤ M) (hr : 0 < r) :
    Real.exp (-r ^ 2 / (2 * (v + 1 * r / 3))) ≤ Real.exp (-r ^ 2 / (2 * (M + r / 3))) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)

/-- **Two-sided Bernstein inequality** for sums of independent `{0, 1}`-valued random variables
with common mean `p`. -/
theorem bernstein_bernoulli_bound {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {p r : ℝ}
    (h_indep : iIndepFun X μ) (hs : s.Nonempty)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bool : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = p) (hr : 0 < r) :
    μ.real {ω | r ≤ |∑ i ∈ s, (X i ω - p)|} ≤
      2 * Real.exp (-r ^ 2 / (2 * (s.card * p + r / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨hp0, hp1⟩ := bernoulli_mean_bounds (h_meas i₀ hi₀) (h_bool i₀ hi₀) (h_mean i₀ hi₀)
  let Z : ι → Ω → ℝ := fun i ω ↦ X i ω - p
  have hZ_abs : ∀ i ∈ s, ∀ᵐ ω ∂μ, |Z i ω| ≤ 1 := fun i hi ↦
    (h_bool i hi).mono fun ω hω ↦ by
      rcases hω with h0 | h1 <;> rw [abs_le] <;>
        constructor <;> linarith [show Z i ω = X i ω - p from rfl]
  have hbern := iIndepFun.measureReal_abs_sum_ge_le_of_abs_le
    (h_indep.comp (fun _ x ↦ x - p) fun _ ↦ measurable_id.sub_const p) (s := s) (b := 1)
    (fun i hi ↦ (h_meas i hi).sub_const p)
    (fun i hi ↦ bernoulli_sub_mean_zero (h_meas i hi) (h_bool i hi) (h_mean i hi)) hZ_abs hr.le
  refine hbern.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact exp_neg_bernstein_mono (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (bernoulli_sum_sq_le h_meas h_bool h_mean) hr

/-- **Two-sided Bernstein inequality** for sums of independent `{0, 1}`-valued random variables
parameterized by `μ.real {ω | X i ω = 1} = p`. -/
theorem bernstein_bernoulli_bound_of_measureReal_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} {p r : ℝ}
    (h_indep : iIndepFun X μ) (hs : s.Nonempty)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bool : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (h_prob : ∀ i ∈ s, μ.real {ω | X i ω = 1} = p) (hr : 0 < r) :
    μ.real {ω | r ≤ |∑ i ∈ s, (X i ω - p)|} ≤
      2 * Real.exp (-r ^ 2 / (2 * (s.card * p + r / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  exact bernstein_bernoulli_bound h_indep hs h_meas h_bool (fun i hi ↦
    (integral_eq_measureReal_one_of_ae_zero_or_one (h_meas i hi) (h_bool i hi)).trans
      (h_prob i hi)) hr

/-- **Lower-tail Bernstein specialization** at `λ = s.card * p / 2` for independent
`{0, 1}`-valued random variables with positive mean `p > 0`. -/
theorem bernstein_bernoulli_lower_tail {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (h_indep : iIndepFun X μ) (hs : s.Nonempty)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bool : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = p) (hp : 0 < p) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ s.card * p / 2} ≤
      Real.exp (-(3 / 28 : ℝ) * s.card * p) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨_, hp1⟩ := bernoulli_mean_bounds (h_meas i₀ hi₀) (h_bool i₀ hi₀) (h_mean i₀ hi₀)
  let Z : ι → Ω → ℝ := fun i ω ↦ p - X i ω
  have hZ_L2 : ∀ i ∈ s, MemLp (Z i) 2 μ := fun i hi ↦
    MemLp.of_bound ((aemeasurable_const.sub (h_meas i hi)).aestronglyMeasurable) 1
      ((h_bool i hi).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        rcases hω with h0 | h1 <;> constructor <;> linarith [show Z i ω = p - X i ω from rfl])
  have hZ_mean : ∀ i ∈ s, μ[Z i] = 0 := fun i hi ↦ by
    have h0 := bernoulli_sub_mean_zero (h_meas i hi) (h_bool i hi) (h_mean i hi)
    rw [show (fun ω ↦ Z i ω) = fun ω ↦ -(X i ω - p) by ext ω; simp [Z], integral_neg, h0,
      neg_zero]
  have hZ_le : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ≤ 1 := fun i hi ↦
    (h_bool i hi).mono fun ω hω ↦ by
      rcases hω with h0 | h1 <;> linarith [show Z i ω = p - X i ω from rfl]
  have hr_pos : 0 < (s.card : ℝ) * p / 2 := by positivity
  have hbern := iIndepFun.measureReal_sum_ge_le_of_ae_le
    (h_indep.comp (fun _ x ↦ p - x) fun _ ↦ measurable_const.sub measurable_id)
    (s := s) (b := 1) (ε := s.card * p / 2) hZ_L2 hZ_mean hZ_le hr_pos.le
  have hset : {ω | ∑ i ∈ s, X i ω ≤ s.card * p / 2} =
      {ω | s.card * p / 2 ≤ ∑ i ∈ s, Z i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  have hv_le : ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ ≤ s.card * p := by
    have hsq : ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, (X i ω - p) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
        simp only [Z]; ring)
    exact hsq ▸ bernoulli_sum_sq_le h_meas h_bool h_mean
  have hmono := exp_neg_bernstein_mono
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hv_le hr_pos
  have hexp_eq :
      -(s.card * p / 2) ^ 2 / (2 * (s.card * p + (s.card * p / 2) / 3)) =
        -(3 / 28 : ℝ) * s.card * p := by
    field_simp [hs_pos.ne', hp.ne']; ring
  rw [hset]
  exact hbern.trans (hmono.trans_eq (by rw [hexp_eq]))

end Concentration

end Papers.arxiv_2402_15311
