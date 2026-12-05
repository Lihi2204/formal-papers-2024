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

import PaperLib.NumberTheory.ZetaMoments.SoundararajanMoment
import PaperLib.NumberTheory.ZetaMoments.SoundararajanTail
import PaperLib.NumberTheory.ZetaMoments.SoundararajanBounds

/-!
# Explicit $O(k^2)$ Soundararajan Conditional Dyadic Moment Bound

Formalizes the paper's explicit $k$-dependence calculation for Soundararajan's conditional moment
bound at $s = 64 k^2$ (`main.tex`, lines 158–164 and 174–266,
Equation `\label{d3}`), establishing that under `RiemannHypothesis`, there exists an absolute
constant $C > 0$ (independent of $k$ and $T$) such that for every $k \ge 1$ and all sufficiently
large $T$,
$$\int_T^{2T} \left|\zeta\left(\frac{1}{2} + it\right)\right|^{2k} dt \le
  C k^2 T (\log T)^{65 k^2}.$$

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `integral_regime2_unsplit_bound_le`: unsplit Gaussian–`erf` bound on the intermediate regime
  $[L_2, \frac{1}{2} L_2 L_3]$ at $a = 1 / (64 L_2)$ corresponding to $s = 64 k^2$.
- `soundararajan_moment_d3`: explicit $D_3(k) = O(k^2)$ conditional dyadic moment bound at
  exponent $65 k^2$.
- `soundararajan_moment_d3_nonvacuous`: intended-domain non-vacuity check at $k = 1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Abstract (line 34) and Section 2 (lines 158–164, 174–266).

## Formalization notes

See `Papers/arxiv_2407_20023/README.md` (`## Formalization Notes`, §4) and
`Papers/arxiv_2407_20023/Errata.lean`.
Specifically, the proof uses the repaired denominator $2k$ (rather than $2 T_1$) in the layer-cake
first integral and estimates the fourth integral on $[T_3, \infty)$ directly via
$V \log V \ge 33(2k + 1) V$ rather than splitting at $e^{33(2k + 1)}$.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2407_20023

private lemma exp_ge_self_of_ge {M : ℝ} (hM : 100 ≤ M) : 100 ≤ Real.exp M :=
  (by linarith : (100 : ℝ) ≤ M + 1).trans (Real.add_one_le_exp M)

private lemma log_ge_of_exp_exp_exp_le {M T : ℝ} (hM : 1 ≤ M)
    (hT : Real.exp (Real.exp (Real.exp M)) ≤ T) :
    M ≤ Real.log (Real.log (Real.log T)) ∧
      Real.exp M ≤ Real.log (Real.log T) ∧
      Real.exp (Real.exp M) ≤ Real.log T ∧
      Real.exp (Real.exp 1) < T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have h1 : Real.exp (Real.exp M) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
  have h2 : Real.exp M ≤ Real.log (Real.log T) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  have h3 : M ≤ Real.log (Real.log (Real.log T)) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)
  have h4 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp M)) := by
    apply Real.exp_lt_exp.mpr
    apply Real.exp_lt_exp.mpr
    have h2m : (2 : ℝ) ≤ M + 1 := by linarith
    exact lt_of_lt_of_le one_lt_two (h2m.trans (Real.add_one_le_exp M))
  exact ⟨h3, h2, h1, h4.trans_le hT⟩

/-- Regime 2 unsplit Gaussian–`erf` integral bound on $[L_2, \frac{1}{2} L_2 L_3]$ at
$a = 1 / (64 L_2)$ for $s = 64 k^2$. -/
theorem integral_regime2_unsplit_bound_le {b₂ k T L₂ L₃ : ℝ} (hb₂ : 0 < b₂) (hk : 1 ≤ k)
    (hT : 0 < T) (hL₂ : 1 ≤ L₂) (hL₃ : 2 ≤ L₃) :
    ∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃),
        Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt L₂) *
            Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ≤
      b₂ * (32 + 512 * Real.sqrt Real.pi) * k * T * L₂ * Real.exp (64 * k ^ 2 * L₂) := by
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_pos : 0 < L₃ := by linarith
  have hsqrt_pos : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr hL₂_pos
  have hsqrt_le : Real.sqrt L₂ ≤ L₂ := by
    have : 1 ≤ Real.sqrt L₂ := Real.one_le_sqrt.mpr hL₂
    nlinarith [Real.sq_sqrt hL₂_pos.le]
  let T₃ : ℝ := (1 / 2 : ℝ) * L₂ * L₃
  have hle_dom : L₂ ≤ T₃ := by dsimp only [T₃]; nlinarith
  let a₂ : ℝ := 1 / (64 * L₂)
  have ha₂_pos : 0 < a₂ := by positivity
  have hpt : ∀ V ∈ Set.Icc L₂ T₃,
      Real.exp (2 * k * V) * (b₂ * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ≤
      (b₂ * T / Real.sqrt L₂) * (V * Real.exp (2 * k * V - a₂ * V ^ 2)) := fun V hV ↦ by
    have hV_nn : 0 ≤ V := by linarith [hV.1]
    have h78 : (1 / 8 : ℝ) ≤ 1 - 7 * V / (4 * L₂ * L₃) := by
      have : 7 * V / (4 * L₂ * L₃) ≤ 7 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        calc 7 * V ≤ 7 * T₃ := by linarith [hV.2]
          _ = 7 / 8 * (4 * L₂ * L₃) := by dsimp only [T₃]; ring
      linarith
    have hsq64 : (1 / 64 : ℝ) ≤ (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 := by
      calc (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h78 2
    have hexp_le : 2 * k * V + -(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 ≤
        2 * k * V - a₂ * V ^ 2 := by
      have : a₂ * V ^ 2 ≤ (V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 := by
        rw [show a₂ * V ^ 2 = (V ^ 2 / L₂) * (1 / 64) by dsimp only [a₂]; ring]
        exact mul_le_mul_of_nonneg_left hsq64 (by positivity)
      linarith
    have hfac : Real.exp (2 * k * V) * (b₂ * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) =
        (b₂ * T / Real.sqrt L₂) *
          (V * Real.exp (2 * k * V + -(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) := by
      rw [Real.exp_add]; ring
    rw [hfac]; gcongr
  have hl_cont : Continuous fun V : ℝ ↦ Real.exp (2 * k * V) * (b₂ * T * (V / Real.sqrt L₂) *
      Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) := by fun_prop
  have hr_cont : Continuous fun V : ℝ ↦ (b₂ * T / Real.sqrt L₂) *
      (V * Real.exp (2 * k * V - a₂ * V ^ 2)) := by fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := volume) hle_dom
    (hl_cont.intervalIntegrable (μ := volume) L₂ T₃)
    (hr_cont.intervalIntegrable (μ := volume) L₂ T₃) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  have hgauss := PaperLib.NumberTheory.ZetaMoments.integral_mul_exp_sub_mul_sq_le
    ha₂_pos (by linarith : 0 ≤ k) L₂ T₃
  have ha₂_inv : 1 / a₂ = 64 * L₂ := by dsimp only [a₂]; rw [one_div_one_div]
  have hsqrt_a₂ : 1 / Real.sqrt a₂ = 8 * Real.sqrt L₂ := by
    rw [one_div, ← Real.sqrt_inv, ← one_div, ha₂_inv, show 64 * L₂ = 8 ^ 2 * L₂ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hpref : (1 / (2 * a₂) + (k / a₂) * (Real.sqrt Real.pi / Real.sqrt a₂)) / Real.sqrt L₂ ≤
      (32 + 512 * Real.sqrt Real.pi) * k * L₂ := by
    have h1 : 1 / (2 * a₂) / Real.sqrt L₂ = 32 * Real.sqrt L₂ := by
      have hsq := Real.mul_self_sqrt hL₂_pos.le
      rw [show 1 / (2 * a₂) = (1 / 2) * (1 / a₂) by ring, ha₂_inv]
      field_simp [hsqrt_pos.ne']; linarith
    have h2 : (k / a₂) * (Real.sqrt Real.pi / Real.sqrt a₂) / Real.sqrt L₂ =
        512 * Real.sqrt Real.pi * k * L₂ := by
      rw [show k / a₂ = k * (1 / a₂) by ring,
        show Real.sqrt Real.pi / Real.sqrt a₂ = Real.sqrt Real.pi * (1 / Real.sqrt a₂) by ring,
        ha₂_inv, hsqrt_a₂]
      field_simp [hsqrt_pos.ne']; ring
    have hle1 : 32 * Real.sqrt L₂ ≤ 32 * k * L₂ := by nlinarith [hsqrt_le, hk]
    rw [add_div, h1, h2]; linarith
  have hk2_eq : k ^ 2 / a₂ = 64 * k ^ 2 * L₂ := by
    rw [show k ^ 2 / a₂ = k ^ 2 * (1 / a₂) by ring, ha₂_inv]; ring
  calc ∫ V in L₂..T₃, _
      ≤ (b₂ * T / Real.sqrt L₂) * (Real.exp (k ^ 2 / a₂) *
          (1 / (2 * a₂) + (k / a₂) * (Real.sqrt Real.pi / Real.sqrt a₂))) :=
        hint.trans (mul_le_mul_of_nonneg_left hgauss (by positivity))
    _ = b₂ * T * Real.exp (64 * k ^ 2 * L₂) *
          ((1 / (2 * a₂) + (k / a₂) * (Real.sqrt Real.pi / Real.sqrt a₂)) / Real.sqrt L₂) := by
        rw [hk2_eq]; ring
    _ ≤ b₂ * T * Real.exp (64 * k ^ 2 * L₂) * ((32 + 512 * Real.sqrt Real.pi) * k * L₂) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
    _ = b₂ * (32 + 512 * Real.sqrt Real.pi) * k * T * L₂ * Real.exp (64 * k ^ 2 * L₂) := by ring

/-- Explicit $O(k^2)$ Soundararajan dyadic moment bound at $s = 64 k^2$ under
`RiemannHypothesis`: there exists an absolute constant $C > 0$ such that for all $k \ge 1$ and
sufficiently large $T$, $\int_T^{2T} |\zeta(1/2 + i t)|^{2k}\,dt \le C k^2 T (\log T)^{65 k^2}$. -/
theorem soundararajan_moment_d3 (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ C * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
  obtain ⟨b₁, b₂, b₃, T_tail, hb₁, hb₂, hb₃, hT_tail_gt, hbound⟩ :=
    RiemannZeta.exists_soundararajan_tail_measure_bound_of_rh hRH
  let C : ℝ := 1 + 2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) +
    2 * b₂ * (32 + 512 * Real.sqrt Real.pi) + 2 * b₃
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  let M₀ : ℝ := max 100 (99 * k)
  let T₀ : ℝ := max T_tail (Real.exp (Real.exp (Real.exp M₀)))
  refine ⟨T₀, hT_tail_gt.le.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT_tail : T_tail ≤ T := (le_max_left _ _).trans hT
  have hT_exp3 : Real.exp (Real.exp (Real.exp M₀)) ≤ T := (le_max_right _ _).trans hT
  have hM₀_ge100 : 100 ≤ M₀ := le_max_left _ _
  obtain ⟨hL₃_M₀, hL₂_expM₀, hlogT_exp2, hT_gt_e2⟩ :=
    log_ge_of_exp_exp_exp_le (by linarith) hT_exp3
  let L₂ : ℝ := Real.log (Real.log T)
  let L₃ : ℝ := Real.log L₂
  have hT_pos : 0 < T := lt_trans (Real.exp_pos _) hT_gt_e2
  have hlogT_gt1 : 1 < Real.log T :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos M₀)) hlogT_exp2
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log hlogT_pos).symm
  have hL₂_exp99 : Real.exp (99 * k) ≤ L₂ :=
    (Real.exp_le_exp.mpr (le_max_right _ _)).trans hL₂_expM₀
  have hL₃_99 : 99 * k ≤ L₃ := (le_max_right _ _).trans hL₃_M₀
  have hL₂_100 : 100 ≤ L₂ := (exp_ge_self_of_ge hM₀_ge100).trans hL₂_expM₀
  have hL₃_8 : 8 ≤ L₃ := (by linarith : (8 : ℝ) ≤ 100).trans (hM₀_ge100.trans hL₃_M₀)
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_pos : 0 < L₃ := by linarith
  have hsplit := RiemannZeta.integral_zeta_rpow_split_le hb₁ hb₃ hT_tail_gt hbound hk hT_tail
    hL₂_exp99 hL₃_99 hL₂_100 hL₃_8
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have hL₂_exp_k2 : L₂ ≤ Real.exp (k ^ 2 * L₂) := by
    have h1 : 1 ≤ k ^ 2 := by nlinarith
    have h2 : L₂ ≤ k ^ 2 * L₂ := le_mul_of_one_le_left hL₂_pos.le h1
    linarith [Real.add_one_le_exp (k ^ 2 * L₂)]
  have h0_exp : Real.exp (20 * k * Real.sqrt L₂) ≤ (Real.log T) ^ (65 * k ^ 2) := by
    have h20_le : 20 * k * Real.sqrt L₂ ≤ 65 * k ^ 2 * L₂ := by
      have hsqrt_le : Real.sqrt L₂ ≤ L₂ := by
        have h1 : 1 ≤ Real.sqrt L₂ :=
          Real.one_le_sqrt.mpr ((by norm_num : (1 : ℝ) ≤ 100).trans hL₂_100)
        nlinarith [Real.mul_self_sqrt hL₂_pos.le]
      nlinarith [hk_sq]
    rw [Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1_exp : L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) ≤ (Real.log T) ^ (65 * k ^ 2) := by
    have hhalf : 1 / 2 ≤ 1 - 4 / L₃ := by
      have : 4 / L₃ ≤ 1 / 2 := (div_le_iff₀ hL₃_pos).mpr (by linarith)
      linarith
    have hfrac : k ^ 2 * L₂ / (1 - 4 / L₃) ≤ 2 * k ^ 2 * L₂ := by
      rw [div_le_iff₀ (by positivity)]
      calc k ^ 2 * L₂ = 2 * k ^ 2 * L₂ * (1 / 2) := by ring
        _ ≤ 2 * k ^ 2 * L₂ * (1 - 4 / L₃) := by gcongr
    calc L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃))
        ≤ Real.exp (k ^ 2 * L₂) * Real.exp (2 * k ^ 2 * L₂) :=
          mul_le_mul hL₂_exp_k2 (Real.exp_le_exp.mpr hfrac) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (3 * k ^ 2 * L₂) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (65 * k ^ 2 * L₂) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg k, hL₂_pos])
      _ = (Real.log T) ^ (65 * k ^ 2) := by
          rw [Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp, mul_comm]
  have hr2 := integral_regime2_unsplit_bound_le hb₂ hk hT_pos
    ((by norm_num : (1 : ℝ) ≤ 100).trans hL₂_100) ((by norm_num : (2 : ℝ) ≤ 8).trans hL₃_8)
  have h2_exp : L₂ * Real.exp (64 * k ^ 2 * L₂) ≤ (Real.log T) ^ (65 * k ^ 2) := by
    calc L₂ * Real.exp (64 * k ^ 2 * L₂)
        ≤ Real.exp (k ^ 2 * L₂) * Real.exp (64 * k ^ 2 * L₂) :=
          mul_le_mul_of_nonneg_right hL₂_exp_k2 (Real.exp_pos _).le
      _ = Real.exp (65 * k ^ 2 * L₂) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.log T) ^ (65 * k ^ 2) := by
          rw [Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp, mul_comm]
  have hlogT_pow_ge1 : 1 ≤ (Real.log T) ^ (65 * k ^ 2) :=
    Real.one_le_rpow hlogT_gt1.le (by positivity)
  have h_T0 : T * Real.exp (20 * k * Real.sqrt L₂) ≤
      k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
    have h1 : T ≤ k ^ 2 * T := le_mul_of_one_le_left hT_pos.le (by nlinarith)
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h0_exp (by positivity))
  have h_T1 : 2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * L₂ *
        Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) ≤
      2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
    rw [mul_assoc (2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T)]
    exact mul_le_mul_of_nonneg_left h1_exp (by positivity)
  have h_T2 : 2 * k * (∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
        (b₂ * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2))) ≤
      2 * b₂ * (32 + 512 * Real.sqrt Real.pi) * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
    have h2' := mul_le_mul_of_nonneg_left hr2 (by linarith : 0 ≤ 2 * k)
    have h2'' : 2 * k * (b₂ * (32 + 512 * Real.sqrt Real.pi) * k * T * L₂ *
          Real.exp (64 * k ^ 2 * L₂)) ≤
        2 * b₂ * (32 + 512 * Real.sqrt Real.pi) * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
      rw [show 2 * k * (b₂ * (32 + 512 * Real.sqrt Real.pi) * k * T * L₂ *
          Real.exp (64 * k ^ 2 * L₂)) =
          2 * b₂ * (32 + 512 * Real.sqrt Real.pi) * k ^ 2 * T *
            (L₂ * Real.exp (64 * k ^ 2 * L₂)) by ring]
      exact mul_le_mul_of_nonneg_left h2_exp (by positivity)
    exact h2'.trans h2''
  have h_T3 : 2 * b₃ * k * T ≤ 2 * b₃ * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) := by
    have h1 : 2 * b₃ * k * T ≤ 2 * b₃ * k ^ 2 * T := by gcongr
    exact h1.trans (le_mul_of_one_le_right (by positivity) hlogT_pow_ge1)
  have h_sum := add_le_add (add_le_add (add_le_add h_T0 h_T1) h_T2) h_T3
  dsimp only [L₂, L₃] at h_sum
  rw [zetaDyadicMoment_def]
  exact hsplit.trans (h_sum.trans_eq (by dsimp [C]; ring))

/-- Intended-domain non-vacuity check instantiating `soundararajan_moment_d3` at $k = 1$. -/
theorem soundararajan_moment_d3_nonvacuous (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ ≥ Real.exp (Real.exp 1),
      zetaDyadicMoment 1 T₀ ≤ C * (1 : ℝ) ^ 2 * T₀ * (Real.log T₀) ^ (65 * (1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := soundararajan_moment_d3 hRH
  obtain ⟨T₀, hT₀, hb⟩ := hbd 1 le_rfl
  exact ⟨C, hC, T₀, hT₀, hb T₀ le_rfl⟩

/-- Companion to `soundararajan_moment_d3` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem soundararajan_moment_d3_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ C * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) :=
  soundararajan_moment_d3 hRH

/-- Companion to `soundararajan_moment_d3_nonvacuous` proved under standard Lean axioms from
explicit `RiemannHypothesis`. -/
theorem soundararajan_moment_d3_nonvacuous_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ ≥ Real.exp (Real.exp 1),
      zetaDyadicMoment 1 T₀ ≤ C * (1 : ℝ) ^ 2 * T₀ * (Real.log T₀) ^ (65 * (1 : ℝ) ^ 2) :=
  soundararajan_moment_d3_nonvacuous hRH

end Papers.arxiv_2407_20023
