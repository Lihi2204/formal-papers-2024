module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.HarperBounds
public import Papers.arxiv_2407_20023.PrimeSquareBounds
public import Papers.arxiv_2407_20023.SoundararajanD3
public import PaperLib.NumberTheory.ZetaMoments.PrimeTailMarkov

import Papers.arxiv_2407_20023.HarperSetup
import PaperLib.NumberTheory.ZetaMoments.LogZetaUpper
import PaperLib.NumberTheory.ZetaMoments.SoundararajanTail
import PaperLib.NumberTheory.ZetaMoments.SoundararajanBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Moment Upper Bound and Soundararajan Prerequisites

Completes the formalization of Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds
for Moments of the Riemann Zeta Function* (`arXiv:2407.20023v1`), assembling:
- Soundararajan's conditional log-zeta upper bound (`proposition_logap`, `proposition_logap_exp`),
- Soundararajan's conditional upper-tail measure theorem (`theorem_soundararajan_tail`),
- Soundararajan's conditional dyadic moment bounds (`soundararajan_moment_bound`,
  `soundararajan_moment_d3`),
- the Cauchy--Schwarz exceptional-set estimate on $\mathcal{S}_{k, T}(0)$, and
- the main explicit conditional moment theorem (`theorem_main`): under `RiemannHypothesis`, there
  exists an absolute constant $C > 0$ such that for all $k \ge 0$ and all sufficiently large $T$,
  $\int_T^{2T} |\zeta(1/2 + i t)|^{2k}\,dt \le C \exp(\exp(18.63\,k))\,T (\log T)^{k^2}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `proposition_logap`, `proposition_logap_exp`: conditional log-zeta and exponential upper bounds
  at $\lambda = 1$ (Section 2, Proposition `\label{logap}`).
- `theorem_soundararajan_tail`: Soundararajan's three-regime upper-tail measure theorem
  (Section 2, Theorem `\label{theorem2}`).
- `soundararajan_moment_bound`, `soundararajan_moment_d3`: conditional dyadic moment bounds with
  $D_3(k, s)$ and explicit $O(k^2)$ coefficient (Section 2, lines 156–157 and `\label{d3}`).
- `theorem_main`: main explicit upper bound for all $k \ge 0$ with absolute implicit constant
  (Section 1, Theorem `\label{theorem1}`).
- `theorem_main_nonvacuous`: intended-domain non-vacuity instantiation at $k \in \{0, 1/2, 1\}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Lines 56–61, lines 144–172 (proof), and lines 347–361 (Section 4):
  `theorem_main`.
- Lines 69–74: `proposition_logap`, `proposition_logap_exp`.
- Lines 156–164 & 263–266: `soundararajan_moment_bound`, `soundararajan_moment_d3`.
- Lines 176–184: `theorem_soundararajan_tail`.

## Formalization notes

See `Papers/arxiv_2407_20023/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2407_20023/Errata.lean`. The proof of
`theorem_main` uses the rational parameter triple $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$
(with $c_2 = 18.6 < 18.63$), omits the spurious $\mathcal{I}$ factor on line 153, repairs the
missing $2k$ multiplier in Lemmas 3 and 4, and handles the $0 \le k < 1$ range via the $k = 1$
Harper partition.
-/

@[expose] public section

open MeasureTheory Finset

namespace Papers.arxiv_2407_20023

/-! ### Proposition 2.1: Conditional Log-Zeta Upper Bound -/

/-- Soundararajan's conditional upper bound on $\log|\zeta(1/2 + i t)|$ at $\lambda = 1$ under
`RiemannHypothesis`, for $2 \le x \le T^2$ and $t \in [T, 2T]$ away from zeros of $\zeta$. -/
theorem proposition_logap (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
          Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N := by
  obtain ⟨N, hN, T₀, hT₀, hbd⟩ := RiemannZeta.exists_log_norm_riemannZeta_half_add_le_of_rh hRH
  refine ⟨N, hN, T₀, hT₀, fun T hT x hx t ht hζ ↦ ?_⟩
  have h1 := hbd 1 ⟨by norm_num, by norm_num⟩ T hT x hx t ht hζ
  simpa only [show ((1 + 1 : ℝ) / 2) = 1 by norm_num, one_mul] using h1

/-- Exponential form of `proposition_logap`, valid at every $t \in [T, 2T]$ without requiring
$\zeta(1/2 + i t) \ne 0$. -/
theorem proposition_logap_exp (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N) := by
  obtain ⟨N, hN, T₀, hT₀, hbd⟩ := RiemannZeta.exists_norm_riemannZeta_half_add_le_of_rh hRH
  refine ⟨N, hN, T₀, hT₀, fun T hT x hx t ht ↦ ?_⟩
  have h1 := hbd 1 ⟨by norm_num, by norm_num⟩ T hT x hx t ht
  simpa only [show ((1 + 1 : ℝ) / 2) = 1 by norm_num, one_mul] using h1

/-! ### Theorem 2 and Soundararajan Moment Bounds -/

/-- Soundararajan's conditional three-regime upper-tail measure theorem on
$S(T, V) = \{t \in [T, 2T] : |\zeta(1/2 + i t)| \ge e^V\}$ under `RiemannHypothesis`. -/
theorem theorem_soundararajan_tail (hRH : RiemannHypothesis) :
    ∃ (b₁ b₂ b₃ T₀ : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ V : ℝ, 3 ≤ V →
        let L₂ := Real.log (Real.log T)
        let L₃ := Real.log L₂
        (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₁ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
        (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
        ((1 / 2 : ℝ) * L₂ * L₃ < V →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)) :=
  RiemannZeta.exists_soundararajan_tail_measure_bound_of_rh hRH

/-- Soundararajan's conditional dyadic moment bound with arbitrary slack $s > 0$ for $k \ge 1$. -/
theorem soundararajan_moment_bound (hRH : RiemannHypothesis) {k s : ℝ} (hk : 1 ≤ k) (hs : 0 < s) :
    ∃ D₃ : ℝ, 0 < D₃ ∧ ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ D₃ * T * (Real.log T) ^ (k ^ 2 + s) :=
  RiemannZeta.exists_zetaDyadicMoment_le_of_rh_of_pos hRH hk hs

/-! ### Elementary Cauchy--Schwarz and Exceptional-Set $\mathcal{S}(0)$ Bounds -/

private lemma setIntegral_le_sqrt_measure_mul_integral_sq {T : ℝ} (hT : 0 ≤ T)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS_sub : S ⊆ Set.Icc T (2 * T))
    {g : ℝ → ℝ} (hg_cont : Continuous g) :
    ∫ t in S, g t ≤ Real.sqrt ((volume S).toReal * ∫ t in T..(2 * T), g t ^ 2) := by
  have hIcc_int : IntegrableOn g (Set.Icc T (2 * T)) := hg_cont.continuousOn.integrableOn_Icc
  have hIcc_int2 : IntegrableOn (fun t ↦ g t ^ 2) (Set.Icc T (2 * T)) :=
    (hg_cont.pow 2).continuousOn.integrableOn_Icc
  have hS_int : IntegrableOn g S := hIcc_int.mono_set hS_sub
  have hS_int2 : IntegrableOn (fun t ↦ g t ^ 2) S := hIcc_int2.mono_set hS_sub
  have hvol_lt_top : volume S < ⊤ := (measure_mono hS_sub).trans_lt isCompact_Icc.measure_lt_top
  have hsq_le_Icc : ∫ t in S, g t ^ 2 ≤ ∫ t in T..(2 * T), g t ^ 2 := by
    have h1 := setIntegral_mono_set hIcc_int2
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (g t)) (Filter.Eventually.of_forall hS_sub)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h1
    exact h1
  set μS : ℝ := (volume S).toReal
  set I₂ : ℝ := ∫ t in S, g t ^ 2
  have hμS_nn : 0 ≤ μS := ENNReal.toReal_nonneg
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg hSm fun t _ ↦ sq_nonneg (g t)
  have hstep : ∫ t in S, g t ≤ Real.sqrt (μS * I₂) := by
    by_cases hμ0 : μS = 0
    · have hvol0 : volume S = 0 := (ENNReal.toReal_eq_zero_iff (volume S)).mp hμ0 |>.resolve_right
        hvol_lt_top.ne
      rw [setIntegral_measure_zero _ hvol0]; exact Real.sqrt_nonneg _
    · have hμ_pos : 0 < μS := lt_of_le_of_ne hμS_nn (Ne.symm hμ0)
      have h_amgm : ∀ a : ℝ, 0 < a → ∫ t in S, g t ≤ (a * μS + I₂ / a) / 2 := fun a ha ↦ by
        have hpt : ∀ t ∈ S, g t ≤ (a + g t ^ 2 / a) / 2 := fun t _ ↦ by
          have hsq : 0 ≤ (g t - a) ^ 2 := sq_nonneg _
          have hmul : 2 * a * g t ≤ a ^ 2 + g t ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * a)
          have hlhs : 2 * a * g t / (2 * a) = g t := by field_simp [ha.ne']
          have hrhs : (a ^ 2 + g t ^ 2) / (2 * a) = (a + g t ^ 2 / a) / 2 := by field_simp [ha.ne']
          linarith
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ a) S :=
          integrableOn_const (hs := hvol_lt_top.ne)
        have hrhs_int : IntegrableOn (fun t ↦ (a + g t ^ 2 / a) / 2) S :=
          (hconst_int.add (hS_int2.div_const a)).div_const 2
        refine (setIntegral_mono_on hS_int hrhs_int hSm hpt).trans_eq ?_
        rw [integral_div, integral_add hconst_int (hS_int2.div_const a), setIntegral_const,
          smul_eq_mul, Measure.real_def, integral_div, mul_comm μS a]
      by_cases hI0 : I₂ = 0
      · have hle0 : ∫ t in S, g t ≤ 0 := by
          by_contra hpos; push Not at hpos
          set a : ℝ := (∫ t in S, g t) / μS
          have ha : 0 < a := div_pos hpos hμ_pos
          have h1 := h_amgm a ha
          rw [hI0, zero_div, add_zero, div_mul_cancel₀ _ hμ_pos.ne'] at h1
          linarith
        exact hle0.trans (Real.sqrt_nonneg _)
      · have hI_pos : 0 < I₂ := lt_of_le_of_ne hI₂_nn (Ne.symm hI0)
        set a : ℝ := Real.sqrt (I₂ / μS)
        have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hI_pos hμ_pos)
        have ha_sq : a ^ 2 = I₂ / μS := Real.sq_sqrt (div_nonneg hI₂_nn hμS_nn)
        have h1 := h_amgm a ha
        have heq : (a * μS + I₂ / a) / 2 = Real.sqrt (μS * I₂) := by
          have hnum : a * μS + I₂ / a = 2 * (a * μS) := by
            have hIeq : I₂ = a ^ 2 * μS := by rw [ha_sq, div_mul_cancel₀ _ hμ_pos.ne']
            rw [hIeq]; field_simp [ha.ne']; ring
          rw [hnum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          symm
          refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
          symm
          calc a * μS * (a * μS) = a ^ 2 * μS ^ 2 := by ring
            _ = (I₂ / μS) * μS ^ 2 := by rw [ha_sq]
            _ = μS * I₂ := by field_simp [hμ_pos.ne']
        exact h1.trans_eq heq
  exact hstep.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_le_Icc hμS_nn))

private lemma harper_pointwise_zeta_rpow_le {N k_w T : ℝ} (hk_w0 : 0 ≤ k_w) (hT_gt1 : 1 < T)
    {n : ℕ}
    (hmin_eq : min (Real.sqrt (T ^ harperBeta taoC1 T n)) (Real.log T) = Real.log T)
    (hβn_pos : 0 < harperBeta taoC1 T n)
    {t : ℝ}
    (hlogap : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.exp (((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T n⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log (T ^ harperBeta taoC1 T n) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T n / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T n) : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesBelow
          (⌊min (Real.sqrt (T ^ harperBeta taoC1 T n)) (Real.log T)⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
        Real.log T / Real.log (T ^ harperBeta taoC1 T n) + N)) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k_w) ≤
      Real.exp (2 * k_w / harperBeta taoC1 T n + 2 * k_w * N) *
        Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T n⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T n * Real.log T) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T n / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T n) : ℝ) : ℂ)) +
          ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) := by
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hlog_rpow : Real.log (T ^ harperBeta taoC1 T n) = harperBeta taoC1 T n * Real.log T :=
    Real.log_rpow hT_pos _
  have hratio : Real.log T / Real.log (T ^ harperBeta taoC1 T n) = 1 / harperBeta taoC1 T n := by
    rw [hlog_rpow]; field_simp [hβn_pos.ne', hlogT_pos.ne']
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hlogap (by linarith : 0 ≤ 2 * k_w)
  rw [← Real.exp_mul, hmin_eq, hlog_rpow,
    show Real.log T / (harperBeta taoC1 T n * Real.log T) = 1 / harperBeta taoC1 T n by
      field_simp [hβn_pos.ne', hlogT_pos.ne']] at hpow
  refine hpow.trans_eq ?_
  rw [← Real.exp_add]; congr 1
  simp only [hlog_rpow]
  ring

private lemma exponent_dominance_bound (N : ℝ) (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℝ, 1 ≤ k →
      2 * k * Real.exp ((93 / 5 : ℝ) * k) + 2 * k * N + k ^ 3 ≤
        A + Real.exp ((1863 / 100 : ℝ) * k) := by
  set K₀ : ℝ := max 10000 (100 * (N + 2))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set A : ℝ := 2 * K₀ * Real.exp ((93 / 5 : ℝ) * K₀) + 2 * K₀ * N + K₀ ^ 3
  refine ⟨A, by positivity, fun k hk ↦ ?_⟩
  by_cases hle : k ≤ K₀
  · have h1 : 2 * k * Real.exp ((93 / 5 : ℝ) * k) ≤ 2 * K₀ * Real.exp ((93 / 5 : ℝ) * K₀) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (by positivity)
    have h2 : 2 * k * N ≤ 2 * K₀ * N := by nlinarith
    have h3 : k ^ 3 ≤ K₀ ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
    linarith [Real.exp_pos ((1863 / 100 : ℝ) * k)]
  · push Not at hle
    have hk_10000 : (10000 : ℝ) ≤ k := (le_max_left _ _).trans hle.le
    have hk_N : 100 * (N + 2) ≤ k := (le_max_right _ _).trans hle.le
    have hterm1 : 2 * k * Real.exp ((93 / 5 : ℝ) * k) ≤
        (1 / 2 : ℝ) * Real.exp ((1863 / 100 : ℝ) * k) := by
      have hquad := Real.quadratic_le_exp_of_nonneg (x := (3 / 100 : ℝ) * k) (by positivity)
      have h4k : 4 * k ≤ Real.exp ((3 / 100 : ℝ) * k) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right h4k (Real.exp_pos ((93 / 5 : ℝ) * k)).le
      rw [← Real.exp_add, show (3 / 100 : ℝ) * k + (93 / 5 : ℝ) * k = (1863 / 100 : ℝ) * k by ring]
        at hmul
      linarith
    have hterm2 : 2 * k * N ≤ (1 / 4 : ℝ) * Real.exp ((1863 / 100 : ℝ) * k) := by
      have hquad := Real.quadratic_le_exp_of_nonneg (x := (1863 / 100 : ℝ) * k) (by positivity)
      nlinarith
    have hterm3 : k ^ 3 ≤ (1 / 4 : ℝ) * Real.exp ((1863 / 100 : ℝ) * k) := by
      have hk0 : (0 : ℝ) ≤ k := by linarith
      have hsum := Real.sum_le_exp_of_nonneg hk0 5
      have ht4 : k ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 5, k ^ i / (i.factorial : ℝ) :=
        single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hk0 i) (Nat.cast_nonneg _))
          (mem_range.mpr (by decide))
      norm_num [Nat.factorial] at ht4
      have hexp_mono : Real.exp k ≤ Real.exp ((1863 / 100 : ℝ) * k) :=
        Real.exp_le_exp.mpr (by linarith)
      nlinarith [ht4.trans hsum, pow_nonneg hk0 3]
    linarith [show 0 < A by positivity]

private lemma theorem_main_ge_one (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        zetaDyadicMoment k T ≤
          C * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨N, hN, T_log, hT_log, hlogap⟩ := proposition_logap_exp hRH
  obtain ⟨C₁, hC₁, hlem3⟩ := harper_lemma3
  obtain ⟨C₂, hC₂, hlem4⟩ := harper_lemma4
  obtain ⟨M, hM, hlem2_0⟩ := harper_lemma2_zero
  obtain ⟨C_S, hC_S, hS_mom⟩ := soundararajan_moment_d3 hRH
  obtain ⟨A, hA, hdom⟩ := exponent_dominance_bound N hN
  let C : ℝ := (C₁ + C₂ + 2 * Real.sqrt (M * C_S)) * Real.exp A
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨T_S, _, hS_bd⟩ := hS_mom (2 * k) (by linarith)
  set T₀ : ℝ := max (max T_log T_S) (Real.exp (Real.exp ((10000 * k) ^ 2)))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le (by linarith) ((le_max_left T_log T_S).trans
    (le_max_left _ _))
  refine ⟨T₀, hT₀_gt1, fun T hT ↦ ?_⟩
  have hT_log_le : T_log ≤ T := ((le_max_left T_log T_S).trans (le_max_left _ _)).trans hT
  have hT_S_le : T_S ≤ T := ((le_max_right T_log T_S).trans (le_max_left _ _)).trans hT
  have hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_gt_e, hloglog_ge, _, hlogT_exp8, _, hT_pow_ge2, hbetaI_le⟩ :=
    harper_scale_setup hk hT_ge
  have hT_gt1 : 1 < T := hT₀_gt1.trans_le hT
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_gt1 : 1 < Real.log T :=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (10 ^ 8 : ℝ)]) hlogT_exp8
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  set I : ℕ := harperIndex taoC1 taoC2 k T
  have hI1 : 1 ≤ I := one_le_harperIndex taoC1 taoC2 k T
  have hβ_le_T2 : ∀ n : ℕ, 1 ≤ n → n ≤ I → T ^ harperBeta taoC1 T n ∈ Set.Icc (2 : ℝ) (T ^ 2) :=
    fun n hn1 hnI ↦ by
      refine ⟨hT_pow_ge2 n hn1, ?_⟩
      have hβ_le2 : harperBeta taoC1 T n ≤ 2 :=
        ((harperBeta_strictMono one_lt_taoC1 hT_gt_e).monotone hnI).trans
          (hbetaI_le.trans (by norm_num))
      rw [show (T ^ 2 : ℝ) = T ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ_le2
  have hT_part :
      ∫ t in harperSetT taoC1 taoC2 taoC3 k T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
          (C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) := by
    have hβI_pos : 0 < harperBeta taoC1 T I :=
      harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hI1
    have hminI := (harper_log_sq_le_T_rpow_beta hk hT_ge hI1).2.2
    have hpt : ∀ t ∈ harperSetT taoC1 taoC2 taoC3 k T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) :=
      fun t ht ↦ harper_pointwise_zeta_rpow_le (by linarith) hT_gt1 hminI hβI_pos
        (hlogap T hT_log_le _ (hβ_le_T2 I hI1 le_rfl) t
          (harperSetT_subset_Icc taoC1 taoC2 taoC3 k T ht))
    have hcont_rhs : IntegrableOn (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
        Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
          ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re))
        (harperSetT taoC1 taoC2 taoC3 k T) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
              (t : ℂ) * Complex.I) *
            ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
              Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re)) := by
        refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp ((continuous_finsetSum _ fun p hp ↦ ?_).add
            (continuous_finsetSum _ fun p hp ↦ ?_)))))
        · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
          have hx : Continuous (fun t : ℝ ↦
              ((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) := by fun_prop
          exact (continuous_const.div (hx.const_cpow (Or.inl hp_ne))
            (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
        · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
          have hx : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ) * Complex.I) := by fun_prop
          exact continuous_const.div (hx.const_cpow (Or.inl hp_ne))
            (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))
      exact hc.continuousOn.integrableOn_Icc.mono_set (harperSetT_subset_Icc taoC1 taoC2 taoC3 k T)
    have hmono := setIntegral_mono_on
      ((integrableOn_norm_riemannZeta_rpow (by linarith) T).mono_set
        (harperSetT_subset_Icc taoC1 taoC2 taoC3 k T))
      hcont_rhs (measurableSet_harperSetT taoC1 taoC2 taoC3 k T) hpt
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hlem3 k hk T hT_ge) (Real.exp_pos _).le)
  have hSj_part :
      ∑ j ∈ Ico 1 I, ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) := by
    have hterm : ∀ j ∈ Ico 1 I,
        ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          (Real.exp (2 * k / harperBeta taoC1 T j) *
            Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
          (Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2))) := by
      intro j hj
      obtain ⟨hj1, hjI⟩ := mem_Ico.mp hj
      have hβj_pos : 0 < harperBeta taoC1 T j :=
        harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hj1
      have hminj := (harper_log_sq_le_T_rpow_beta hk hT_ge hj1).2.2
      have hpt : ∀ t ∈ harperSetS taoC1 taoC2 taoC3 k T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
            Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
              Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
                (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
                ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                  ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) :=
        fun t ht ↦ harper_pointwise_zeta_rpow_le (by linarith) hT_gt1 hminj hβj_pos
          (hlogap T hT_log_le _ (hβ_le_T2 j hj1 hjI.le) t
            (harperSetS_subset_Icc taoC1 taoC2 taoC3 k T j ht))
      have hcont_rhs : IntegrableOn (fun t : ℝ ↦
          Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
              (t : ℂ) * Complex.I) *
            ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
              Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re))
          (harperSetS taoC1 taoC2 taoC3 k T j) := by
        have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re)) := by
          refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_re.comp ((continuous_finsetSum _ fun p hp ↦ ?_).add
              (continuous_finsetSum _ fun p hp ↦ ?_)))))
          · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
            have hx : Continuous (fun t : ℝ ↦
                ((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) := by fun_prop
            exact (continuous_const.div (hx.const_cpow (Or.inl hp_ne))
              (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
          · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
            have hx : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ) * Complex.I) := by fun_prop
            exact continuous_const.div (hx.const_cpow (Or.inl hp_ne))
              (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))
        exact hc.continuousOn.integrableOn_Icc.mono_set
          (harperSetS_subset_Icc taoC1 taoC2 taoC3 k T j)
      have hmono := setIntegral_mono_on
        ((integrableOn_norm_riemannZeta_rpow (by linarith) T).mono_set
          (harperSetS_subset_Icc taoC1 taoC2 taoC3 k T j))
        hcont_rhs (measurableSet_harperSetS taoC1 taoC2 taoC3 k T j) hpt
      rw [integral_const_mul] at hmono
      refine (hmono.trans (mul_le_mul_of_nonneg_left (hlem4 k hk T hT_ge j hj)
        (Real.exp_pos _).le)).trans_eq ?_
      rw [Real.exp_add]; ring
    calc ∑ j ∈ Ico 1 I, _
        ≤ ∑ j ∈ Ico 1 I,
            (Real.exp (2 * k / harperBeta taoC1 T j) *
              Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
            (Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2))) :=
          sum_le_sum hterm
      _ = (∑ j ∈ Ico 1 I, Real.exp (2 * k / harperBeta taoC1 T j) *
            Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
            (Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2))) := by
          rw [← sum_mul]
      _ ≤ 1 * (Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2))) :=
          mul_le_mul_of_nonneg_right (harper_tail_geom_sum_le hk hT_gt_e) (by positivity)
      _ = _ := one_mul _
  have hS0_part :
      ∫ t in harperSetS taoC1 taoC2 taoC3 k T 0,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        2 * Real.sqrt (M * C_S) * k * T * (Real.log T) ^ (k ^ 2) := by
    have hcs := setIntegral_le_sqrt_measure_mul_integral_sq hT_pos.le
      (measurableSet_harperSetS taoC1 taoC2 taoC3 k T 0)
      (harperSetS_subset_Icc taoC1 taoC2 taoC3 k T 0)
      (continuous_norm_riemannZeta_rpow (by linarith : 0 ≤ k))
    have hsq_eq : (∫ t in T..(2 * T),
        (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2) =
        zetaDyadicMoment (2 * k) T := by
      rw [zetaDyadicMoment_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    rw [hsq_eq] at hcs
    have hm0 := hlem2_0 k hk T hT_ge
    have h4k := hS_bd T hT_S_le
    have hexp_cancel :
        Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1) * (Real.log T) ^ (65 * (2 * k) ^ 2) ≤
          ((Real.log T) ^ (k ^ 2)) ^ 2 := by
      set u : ℝ := Real.log (Real.log T)
      rw [show (Real.log T) ^ (65 * (2 * k) ^ 2) = Real.exp (260 * k ^ 2 * u) by
          rw [Real.rpow_def_of_pos hlogT_pos]; congr 1; ring,
        ← Real.exp_add,
        show ((Real.log T) ^ (k ^ 2)) ^ 2 = Real.exp (2 * k ^ 2 * u) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogT_pos.le, Real.rpow_def_of_pos hlogT_pos]
          congr 1; push_cast; ring]
      refine Real.exp_le_exp.mpr ?_
      rw [taoC1_def]
      have hu_ge : 10 ^ 8 * k ^ 2 ≤ u := by nlinarith
      nlinarith [sq_nonneg k, hu_ge]
    have hprod_le :
        (volume (harperSetS taoC1 taoC2 taoC3 k T 0)).toReal * zetaDyadicMoment (2 * k) T ≤
          (2 * Real.sqrt (M * C_S) * k * T * (Real.log T) ^ (k ^ 2)) ^ 2 := by
      calc (volume (harperSetS taoC1 taoC2 taoC3 k T 0)).toReal * zetaDyadicMoment (2 * k) T
          ≤ (M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1)) *
              (C_S * (2 * k) ^ 2 * T * (Real.log T) ^ (65 * (2 * k) ^ 2)) :=
            mul_le_mul hm0 h4k (zetaDyadicMoment_nonneg _ hT_pos.le) (by positivity)
        _ = 4 * (M * C_S) * k ^ 2 * T ^ 2 *
              (Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1) *
                (Real.log T) ^ (65 * (2 * k) ^ 2)) := by ring
        _ ≤ 4 * (M * C_S) * k ^ 2 * T ^ 2 * ((Real.log T) ^ (k ^ 2)) ^ 2 := by gcongr
        _ = (2 * Real.sqrt (M * C_S) * k * T * (Real.log T) ^ (k ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact hcs.trans ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity)))
  have hsplit := zetaDyadicMoment_le_harperSetT_add_sum_harperSetS taoC1 taoC2 taoC3
    (by linarith : 0 ≤ k) hT_pos.le
  have hsum_split :
      ∑ j ∈ range I, ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) =
        (∫ t in harperSetS taoC1 taoC2 taoC3 k T 0,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
        ∑ j ∈ Ico 1 I, ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
    have hrange : range I = insert 0 (Ico 1 I) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, sum_insert (by simp)]
  have hβI_gt : Real.exp (-taoC2 * k) < harperBeta taoC1 T I :=
    exp_neg_lt_harperBeta_harperIndex taoC1 taoC2 k T one_lt_taoC1 hT_gt_e
  have h2k_div_βI : 2 * k / harperBeta taoC1 T I ≤ 2 * k * Real.exp ((93 / 5 : ℝ) * k) := by
    have hinv : (harperBeta taoC1 T I)⁻¹ ≤ Real.exp ((93 / 5 : ℝ) * k) := by
      have h1 := inv_anti₀ (Real.exp_pos (-taoC2 * k)) hβI_gt.le
      rwa [← Real.exp_neg, show -(-taoC2 * k) = (93 / 5 : ℝ) * k by rw [taoC2_def]; ring] at h1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by linarith)
  have hE_le : Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N + k ^ 3) ≤
      Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((by linarith :
      2 * k / harperBeta taoC1 T I + 2 * k * N + k ^ 3 ≤
        2 * k * Real.exp ((93 / 5 : ℝ) * k) + 2 * k * N + k ^ 3).trans (hdom k hk))
  have hE2_le : Real.exp (2 * k * N + k ^ 3) ≤
      Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) := by
    have hβI_pos : 0 < harperBeta taoC1 T I :=
      harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hI1
    exact (Real.exp_le_exp.mpr (by linarith [div_pos (by linarith : 0 < 2 * k) hβI_pos])).trans
      hE_le
  have hk_le_E : k ≤ Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) := by
    have hk_le_exp : k ≤ Real.exp (k ^ 3) := by
      have h1 : k ≤ k ^ 3 := by nlinarith
      linarith [Real.add_one_le_exp (k ^ 3)]
    have h2 : Real.exp (k ^ 3) ≤ Real.exp (2 * k * N + k ^ 3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hk_le_exp.trans (h2.trans hE2_le)
  have htot1 : Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
        (C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) ≤
      C₁ * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T *
        (Real.log T) ^ (k ^ 2) := by
    have heq : Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
        (C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) =
        C₁ * Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N + k ^ 3) *
          T * (Real.log T) ^ (k ^ 2) := by
      rw [Real.exp_add (2 * k / harperBeta taoC1 T I + 2 * k * N) (k ^ 3)]; ring
    rw [heq, mul_assoc C₁ (Real.exp A)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE_le hC₁.le) hT_pos.le) (Real.rpow_nonneg hlogT_pos.le _)
  have htot2 : Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) ≤
      C₂ * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T *
        (Real.log T) ^ (k ^ 2) := by
    have heq : Real.exp (2 * k * N) * (C₂ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) =
        C₂ * Real.exp (2 * k * N + k ^ 3) * T * (Real.log T) ^ (k ^ 2) := by
      rw [Real.exp_add]; ring
    rw [heq, mul_assoc C₂ (Real.exp A)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE2_le hC₂.le) hT_pos.le) (Real.rpow_nonneg hlogT_pos.le _)
  have htot3 : 2 * Real.sqrt (M * C_S) * k * T * (Real.log T) ^ (k ^ 2) ≤
      2 * Real.sqrt (M * C_S) * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) *
        T * (Real.log T) ^ (k ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hk_le_E (by positivity : 0 ≤ 2 * Real.sqrt (M * C_S))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ T * (Real.log T) ^ (k ^ 2))
    linarith [show 2 * Real.sqrt (M * C_S) * k * T * (Real.log T) ^ (k ^ 2) =
      2 * Real.sqrt (M * C_S) * k * (T * (Real.log T) ^ (k ^ 2)) by ring,
      show 2 * Real.sqrt (M * C_S) * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) *
        T * (Real.log T) ^ (k ^ 2) =
      2 * Real.sqrt (M * C_S) * (Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k))) *
        (T * (Real.log T) ^ (k ^ 2)) by ring]
  have hsum_all : zetaDyadicMoment k T ≤
      (C₁ * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2)) +
      (C₂ * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2)) +
      (2 * Real.sqrt (M * C_S) * Real.exp A * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) *
        T * (Real.log T) ^ (k ^ 2)) := by
    linarith [hsplit, hsum_split, hT_part, hSj_part, hS0_part, htot1, htot2, htot3]
  refine hsum_all.trans_eq ?_
  dsimp [C]; ring

private lemma theorem_main_unit (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        zetaDyadicMoment k T ≤ C₀ * T * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨N, hN, T_log, hT_log, hlogap⟩ := proposition_logap_exp hRH
  obtain ⟨C₁, hC₁, hlem3⟩ := harper_lemma3_weighted
  obtain ⟨C₂, hC₂, hlem4⟩ := harper_lemma4_weighted
  obtain ⟨M, hM, hlem2_0⟩ := harper_lemma2_zero
  obtain ⟨C_S, hC_S, hS_mom⟩ := soundararajan_moment_d3 hRH
  obtain ⟨T_S2, _, hS2_bd⟩ := hS_mom 2 (by norm_num)
  let C₀ : ℝ := Real.exp (2 * Real.exp (93 / 5 : ℝ) + 2 * N + 1) * C₁ +
    Real.exp (2 * N + 1) * C₂ + Real.sqrt (M * (1 + 4 * C_S))
  refine ⟨C₀, by positivity, fun k hk0 hk1 ↦ ?_⟩
  set T₀ : ℝ := max (max T_log T_S2) (Real.exp (Real.exp ((10000 * (1 : ℝ)) ^ 2)))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le (by linarith) ((le_max_left T_log T_S2).trans
    (le_max_left _ _))
  refine ⟨T₀, hT₀_gt1, fun T hT ↦ ?_⟩
  have hT_log_le : T_log ≤ T := ((le_max_left T_log T_S2).trans (le_max_left _ _)).trans hT
  have hT_S2_le : T_S2 ≤ T := ((le_max_right T_log T_S2).trans (le_max_left _ _)).trans hT
  have hT_ge1 : Real.exp (Real.exp ((10000 * (1 : ℝ)) ^ 2)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_gt_e, _, hu_10_8, hlogT_exp8, _, hT_pow_ge2, hbetaI_le⟩ :=
    harper_scale_setup (k := 1) le_rfl hT_ge1
  have hT_gt1 : 1 < T := hT₀_gt1.trans_le hT
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_gt1 : 1 < Real.log T :=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (10 ^ 8 : ℝ)]) hlogT_exp8
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  set I : ℕ := harperIndex taoC1 taoC2 1 T
  have hI1 : 1 ≤ I := one_le_harperIndex taoC1 taoC2 1 T
  have hβ_le_T2 : ∀ n : ℕ, 1 ≤ n → n ≤ I → T ^ harperBeta taoC1 T n ∈ Set.Icc (2 : ℝ) (T ^ 2) :=
    fun n hn1 hnI ↦ by
      refine ⟨hT_pow_ge2 n hn1, ?_⟩
      have hβ_le2 : harperBeta taoC1 T n ≤ 2 :=
        ((harperBeta_strictMono one_lt_taoC1 hT_gt_e).monotone hnI).trans
          (hbetaI_le.trans (by norm_num))
      rw [show (T ^ 2 : ℝ) = T ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ_le2
  have hk3_le1 : k ^ 3 ≤ 1 := by
    have := pow_le_pow_left₀ hk0 hk1 3; simpa using this
  have hT_part :
      ∫ t in harperSetT taoC1 taoC2 taoC3 1 T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        Real.exp (2 * Real.exp (93 / 5 : ℝ) + 2 * N + 1) * C₁ * T * (Real.log T) ^ (k ^ 2) := by
    have hβI_pos : 0 < harperBeta taoC1 T I :=
      harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hI1
    have hminI := (harper_log_sq_le_T_rpow_beta (k := 1) le_rfl hT_ge1 hI1).2.2
    have hpt : ∀ t ∈ harperSetT taoC1 taoC2 taoC3 1 T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) :=
      fun t ht ↦ harper_pointwise_zeta_rpow_le hk0 hT_gt1 hminI hβI_pos
        (hlogap T hT_log_le _ (hβ_le_T2 I hI1 le_rfl) t
          (harperSetT_subset_Icc taoC1 taoC2 taoC3 1 T ht))
    have hcont_rhs : IntegrableOn (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
        Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
          ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re))
        (harperSetT taoC1 taoC2 taoC3 1 T) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T I⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
              (t : ℂ) * Complex.I) *
            ((Real.log (T ^ harperBeta taoC1 T I / (p : ℝ)) /
              Real.log (T ^ harperBeta taoC1 T I) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re)) := by
        refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp ((continuous_finsetSum _ fun p hp ↦ ?_).add
            (continuous_finsetSum _ fun p hp ↦ ?_)))))
        · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
          have hx : Continuous (fun t : ℝ ↦
              ((1 / 2 + 1 / (harperBeta taoC1 T I * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) := by fun_prop
          exact (continuous_const.div (hx.const_cpow (Or.inl hp_ne))
            (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
        · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
          have hx : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ) * Complex.I) := by fun_prop
          exact continuous_const.div (hx.const_cpow (Or.inl hp_ne))
            (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))
      exact hc.continuousOn.integrableOn_Icc.mono_set (harperSetT_subset_Icc taoC1 taoC2 taoC3 1 T)
    have hmono := setIntegral_mono_on
      ((integrableOn_norm_riemannZeta_rpow hk0 T).mono_set
        (harperSetT_subset_Icc taoC1 taoC2 taoC3 1 T))
      hcont_rhs (measurableSet_harperSetT taoC1 taoC2 taoC3 1 T) hpt
    rw [integral_const_mul] at hmono
    have hbd3 := hlem3 1 k le_rfl hk0 hk1 T hT_ge1
    have hβI_gt : Real.exp (-taoC2 * 1) < harperBeta taoC1 T I :=
      exp_neg_lt_harperBeta_harperIndex taoC1 taoC2 1 T one_lt_taoC1 hT_gt_e
    have h2k_β : 2 * k / harperBeta taoC1 T I ≤ 2 * Real.exp (93 / 5 : ℝ) := by
      have hinv : (harperBeta taoC1 T I)⁻¹ ≤ Real.exp (93 / 5 : ℝ) := by
        have h1 := inv_anti₀ (Real.exp_pos (-taoC2 * 1)) hβI_gt.le
        rwa [← Real.exp_neg, show -(-taoC2 * 1) = (93 / 5 : ℝ) by rw [taoC2_def]; ring] at h1
      rw [div_eq_mul_inv]
      calc 2 * k * (harperBeta taoC1 T I)⁻¹ ≤ 2 * 1 * Real.exp (93 / 5 : ℝ) :=
            mul_le_mul (by linarith) hinv (inv_nonneg.mpr hβI_pos.le) (by norm_num)
        _ = 2 * Real.exp (93 / 5 : ℝ) := by ring
    have hexp_bd : Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) * Real.exp (k ^ 3) ≤
        Real.exp (2 * Real.exp (93 / 5 : ℝ) + 2 * N + 1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∫ t in harperSetT taoC1 taoC2 taoC3 1 T, _
        ≤ Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) *
            (C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hbd3 (Real.exp_pos _).le)
      _ = (Real.exp (2 * k / harperBeta taoC1 T I + 2 * k * N) * Real.exp (k ^ 3)) *
            C₁ * T * (Real.log T) ^ (k ^ 2) := by ring
      _ ≤ Real.exp (2 * Real.exp (93 / 5 : ℝ) + 2 * N + 1) * C₁ * T * (Real.log T) ^ (k ^ 2) := by
          gcongr
  have hSj_part :
      ∑ j ∈ Ico 1 I, ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2) := by
    have hterm : ∀ j ∈ Ico 1 I,
        ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          (Real.exp (2 / harperBeta taoC1 T j) *
            Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
          (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) := by
      intro j hj
      obtain ⟨hj1, hjI⟩ := mem_Ico.mp hj
      have hβj_pos : 0 < harperBeta taoC1 T j :=
        harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hj1
      have hminj := (harper_log_sq_le_T_rpow_beta (k := 1) le_rfl hT_ge1 hj1).2.2
      have hpt : ∀ t ∈ harperSetS taoC1 taoC2 taoC3 1 T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
            Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
              Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
                (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
                ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                  ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) :=
        fun t ht ↦ harper_pointwise_zeta_rpow_le hk0 hT_gt1 hminj hβj_pos
          (hlogap T hT_log_le _ (hβ_le_T2 j hj1 hjI.le) t
            (harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T j ht))
      have hcont_rhs : IntegrableOn (fun t : ℝ ↦
          Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
              (t : ℂ) * Complex.I) *
            ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
              Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re))
          (harperSetS taoC1 taoC2 taoC3 1 T j) := by
        have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re)) := by
          refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_re.comp ((continuous_finsetSum _ fun p hp ↦ ?_).add
              (continuous_finsetSum _ fun p hp ↦ ?_)))))
          · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
            have hx : Continuous (fun t : ℝ ↦
                ((1 / 2 + 1 / (harperBeta taoC1 T j * Real.log T) : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) := by fun_prop
            exact (continuous_const.div (hx.const_cpow (Or.inl hp_ne))
              (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
          · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
            have hx : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ) * Complex.I) := by fun_prop
            exact continuous_const.div (hx.const_cpow (Or.inl hp_ne))
              (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))
        exact hc.continuousOn.integrableOn_Icc.mono_set
          (harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T j)
      have hmono := setIntegral_mono_on
        ((integrableOn_norm_riemannZeta_rpow hk0 T).mono_set
          (harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T j))
        hcont_rhs (measurableSet_harperSetS taoC1 taoC2 taoC3 1 T j) hpt
      rw [integral_const_mul] at hmono
      have hbd4 := hlem4 1 k le_rfl hk0 hk1 T hT_ge1 j hj
      have hexp_le : Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) * Real.exp (k ^ 3) ≤
          Real.exp (2 / harperBeta taoC1 T j) * Real.exp (2 * N + 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * k / harperBeta taoC1 T j ≤ 2 / harperBeta taoC1 T j :=
          div_le_div_of_nonneg_right (by linarith) hβj_pos.le
        nlinarith
      calc ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j, _
          ≤ Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) *
              (C₂ * Real.exp (k ^ 3) * Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
                T * (Real.log T) ^ (k ^ 2)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hbd4 (Real.exp_pos _).le)
        _ = (Real.exp (2 * k / harperBeta taoC1 T j + 2 * k * N) * Real.exp (k ^ 3)) *
              (Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
                C₂ * T * (Real.log T) ^ (k ^ 2)) := by ring
        _ ≤ (Real.exp (2 / harperBeta taoC1 T j) * Real.exp (2 * N + 1)) *
              (Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
                C₂ * T * (Real.log T) ^ (k ^ 2)) := by gcongr
        _ = (Real.exp (2 / harperBeta taoC1 T j) *
              Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
            (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) := by ring
    calc ∑ j ∈ Ico 1 I, _
        ≤ ∑ j ∈ Ico 1 I,
            (Real.exp (2 / harperBeta taoC1 T j) *
              Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
                Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
            (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) := sum_le_sum hterm
      _ = (∑ j ∈ Ico 1 I, Real.exp (2 / harperBeta taoC1 T j) *
            Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)) *
            (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) := by rw [← sum_mul]
      _ ≤ 1 * (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) :=
          mul_le_mul_of_nonneg_right (harper_tail_geom_sum_one_le hT_gt_e) (by positivity)
      _ = _ := one_mul _
  have hS0_part :
      ∫ t in harperSetS taoC1 taoC2 taoC3 1 T 0,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        Real.sqrt (M * (1 + 4 * C_S)) * T * (Real.log T) ^ (k ^ 2) := by
    have hcs := setIntegral_le_sqrt_measure_mul_integral_sq hT_pos.le
      (measurableSet_harperSetS taoC1 taoC2 taoC3 1 T 0)
      (harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T 0)
      (continuous_norm_riemannZeta_rpow hk0)
    have h4k_le :
        ∫ t in T..(2 * T), (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2 ≤
          (1 + 4 * C_S) * T * (Real.log T) ^ (260 : ℝ) := by
      have hpt : ∀ t ∈ Set.uIcc T (2 * T),
          (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2 ≤
            1 + ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (2 : ℝ)) := fun t _ ↦ by
        set z : ℝ := ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
        have hz : 0 ≤ z := norm_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz,
          show (2 * k) * ((2 : ℕ) : ℝ) = 4 * k by push_cast; ring,
          show (2 * (2 : ℝ)) = 4 by norm_num]
        by_cases hz1 : z ≤ 1
        · have h1 : z ^ (4 * k) ≤ 1 := by
            by_cases hk0' : k = 0
            · subst hk0'; simp
            · exact Real.rpow_le_one hz hz1 (by linarith)
          linarith [Real.rpow_nonneg hz 4]
        · push Not at hz1
          have h1 : z ^ (4 * k) ≤ z ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith)
          linarith
      have hint1 : IntervalIntegrable (fun t ↦
          (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2) volume T (2 * T) :=
        ((continuous_norm_riemannZeta_rpow hk0).pow 2).intervalIntegrable T (2 * T)
      have hint2 : IntervalIntegrable (fun t ↦
          1 + ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (2 : ℝ))) volume T (2 * T) :=
        (continuous_const.add (continuous_norm_riemannZeta_rpow (by norm_num))).intervalIntegrable
          T (2 * T)
      have hmono := intervalIntegral.integral_mono_on (by linarith) hint1 hint2
        (fun t ht ↦ hpt t (Set.Icc_subset_uIcc ht))
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_norm_riemannZeta_rpow (by norm_num)).intervalIntegrable T (2 * T)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one,
        show 2 * T - T = T by ring] at hmono
      have h2 := hS2_bd T hT_S2_le
      rw [zetaDyadicMoment_def, show (65 * (2 : ℝ) ^ 2 : ℝ) = 260 by norm_num,
        show C_S * (2 : ℝ) ^ 2 * T = 4 * C_S * T by ring] at h2
      have h1_le_log : 1 ≤ (Real.log T) ^ (260 : ℝ) := Real.one_le_rpow hlogT_gt1.le (by norm_num)
      have hT_le : T ≤ T * (Real.log T) ^ (260 : ℝ) := le_mul_of_one_le_right hT_pos.le h1_le_log
      linarith
    have hm0 := hlem2_0 1 le_rfl T hT_ge1
    have hexp_cancel :
        Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1) * (Real.log T) ^ (260 : ℝ) ≤
          ((Real.log T) ^ (k ^ 2)) ^ 2 := by
      set u : ℝ := Real.log (Real.log T)
      rw [show (Real.log T) ^ (260 : ℝ) = Real.exp (260 * u) by
          rw [Real.rpow_def_of_pos hlogT_pos]; congr 1; ring,
        ← Real.exp_add,
        show ((Real.log T) ^ (k ^ 2)) ^ 2 = Real.exp (2 * k ^ 2 * u) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogT_pos.le, Real.rpow_def_of_pos hlogT_pos]
          congr 1; push_cast; ring]
      refine Real.exp_le_exp.mpr ?_
      rw [taoC1_def]
      nlinarith [sq_nonneg k, hu_10_8]
    have hprod_le :
        (volume (harperSetS taoC1 taoC2 taoC3 1 T 0)).toReal *
          (∫ t in T..(2 * T),
            (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2) ≤
          (Real.sqrt (M * (1 + 4 * C_S)) * T * (Real.log T) ^ (k ^ 2)) ^ 2 := by
      have hint_nn : 0 ≤ ∫ t in T..(2 * T),
          (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      calc (volume (harperSetS taoC1 taoC2 taoC3 1 T 0)).toReal *
              (∫ t in T..(2 * T), _)
          ≤ (M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1)) *
              ((1 + 4 * C_S) * T * (Real.log T) ^ (260 : ℝ)) :=
            mul_le_mul hm0 h4k_le hint_nn (by positivity)
        _ = (M * (1 + 4 * C_S)) * T ^ 2 *
              (Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1) * (Real.log T) ^ (260 : ℝ)) := by
            ring
        _ ≤ (M * (1 + 4 * C_S)) * T ^ 2 * ((Real.log T) ^ (k ^ 2)) ^ 2 := by gcongr
        _ = (Real.sqrt (M * (1 + 4 * C_S)) * T * (Real.log T) ^ (k ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity)))
  have hsplit : zetaDyadicMoment k T ≤
      (∫ t in harperSetT taoC1 taoC2 taoC3 1 T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
        ∑ j ∈ range I, ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
    have hcov : Set.Icc T (2 * T) =
        harperSetTFull taoC1 taoC2 taoC3 1 T ∪
          ⋃ j ∈ (range I : Set ℕ), harperSetS taoC1 taoC2 taoC3 1 T j := by
      simpa only [Finset.mem_coe] using
        Icc_eq_harperSetTFull_union_biUnion_harperSetS taoC1 taoC2 taoC3 1 T
    have hint_Icc := integrableOn_norm_riemannZeta_rpow hk0 T
    have hTFull_sub := harperSetTFull_subset_harperSetT taoC1 taoC2 taoC3 1 T
    have hTFull_le :
        ∫ t in harperSetTFull taoC1 taoC2 taoC3 1 T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          ∫ t in harperSetT taoC1 taoC2 taoC3 1 T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) :=
      setIntegral_mono_set (hint_Icc.mono_set (harperSetT_subset_Icc taoC1 taoC2 taoC3 1 T))
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hTFull_sub)
    have hdisj_T : Disjoint (harperSetTFull taoC1 taoC2 taoC3 1 T)
        (⋃ j ∈ (range I : Set ℕ), harperSetS taoC1 taoC2 taoC3 1 T j) := by
      rw [Set.disjoint_iUnion_right]
      intro j; rw [Set.disjoint_iUnion_right]; intro _
      exact disjoint_harperSetTFull_harperSetS taoC1 taoC2 taoC3 1 T j
    have hmeas_biU : MeasurableSet
        (⋃ j ∈ (range I : Set ℕ), harperSetS taoC1 taoC2 taoC3 1 T j) :=
      Finset.measurableSet_biUnion (range I) fun j _ ↦
        measurableSet_harperSetS taoC1 taoC2 taoC3 1 T j
    have hbiU_sub : (⋃ j ∈ (range I : Set ℕ), harperSetS taoC1 taoC2 taoC3 1 T j) ⊆
        Set.Icc T (2 * T) :=
      Set.iUnion₂_subset fun j _ ↦ harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T j
    have hpair : (range I : Set ℕ).PairwiseDisjoint (harperSetS taoC1 taoC2 taoC3 1 T) :=
      fun _ _ _ _ hij ↦ disjoint_harperSetS taoC1 taoC2 taoC3 1 T hij
    have heq : zetaDyadicMoment k T =
        (∫ t in harperSetTFull taoC1 taoC2 taoC3 1 T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
          ∑ j ∈ range I, ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
      rw [zetaDyadicMoment_eq_setIntegral_Icc k hT_pos.le, hcov,
        setIntegral_union hdisj_T hmeas_biU
          (hint_Icc.mono_set (harperSetTFull_subset_Icc taoC1 taoC2 taoC3 1 T))
          (hint_Icc.mono_set hbiU_sub)]
      simp only [Finset.mem_coe]
      rw [integral_biUnion_finset (range I)
          (fun j _ ↦ measurableSet_harperSetS taoC1 taoC2 taoC3 1 T j) hpair
          (fun j _ ↦ hint_Icc.mono_set (harperSetS_subset_Icc taoC1 taoC2 taoC3 1 T j))]
    linarith
  have hsum_split :
      ∑ j ∈ range I, ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) =
        (∫ t in harperSetS taoC1 taoC2 taoC3 1 T 0,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
        ∑ j ∈ Ico 1 I, ∫ t in harperSetS taoC1 taoC2 taoC3 1 T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
    have hrange : range I = insert 0 (Ico 1 I) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, sum_insert (by simp)]
  have hsum_all : zetaDyadicMoment k T ≤
      (Real.exp (2 * Real.exp (93 / 5 : ℝ) + 2 * N + 1) * C₁ * T * (Real.log T) ^ (k ^ 2)) +
      (Real.exp (2 * N + 1) * C₂ * T * (Real.log T) ^ (k ^ 2)) +
      (Real.sqrt (M * (1 + 4 * C_S)) * T * (Real.log T) ^ (k ^ 2)) := by
    linarith [hsplit, hsum_split, hT_part, hSj_part, hS0_part]
  refine hsum_all.trans_eq ?_
  dsimp [C₀]; ring

/-! ### Main Theorem: Explicit Upper Bound for Moments of the Riemann Zeta Function -/

/-- **Main Theorem** (Theorem 1): assuming `RiemannHypothesis`, there exists an absolute constant
$C > 0$ such that for every fixed $k \ge 0$ and all sufficiently large $T$,
\[
  \int_T^{2T} \left|\zeta\!\left(\frac{1}{2} + i t\right)\right|^{2k}\,dt
  \le C \exp\!\left(\exp(18.63\,k)\right) T (\log T)^{k^2}.
\] -/
theorem theorem_main (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 ≤ k →
      ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        zetaDyadicMoment k T ≤
          C * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C₁, hC₁, hge1⟩ := theorem_main_ge_one hRH
  obtain ⟨C₀, hC₀, hunit⟩ := theorem_main_unit hRH
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun k hk ↦ ?_⟩
  by_cases hk1 : 1 ≤ k
  · obtain ⟨T₀, hT₀, hbd⟩ := hge1 k hk1
    refine ⟨T₀, hT₀, fun T hT ↦ (hbd T hT).trans ?_⟩
    have hT_pos : 0 < T := zero_lt_one.trans (hT₀.trans_le hT)
    have hlogT_pos : 0 < Real.log T := Real.log_pos (hT₀.trans_le hT)
    have hC : C₁ ≤ max C₀ C₁ := le_max_right _ _
    gcongr
  · push Not at hk1
    obtain ⟨T₀, hT₀, hbd⟩ := hunit k hk hk1.le
    refine ⟨T₀, hT₀, fun T hT ↦ (hbd T hT).trans ?_⟩
    have hT_pos : 0 < T := zero_lt_one.trans (hT₀.trans_le hT)
    have hlogT_pos : 0 < Real.log T := Real.log_pos (hT₀.trans_le hT)
    have h1_le_exp : 1 ≤ Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) :=
      Real.one_le_exp (Real.exp_pos _).le
    have hC : C₀ ≤ max C₀ C₁ * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) :=
      (le_max_left C₀ C₁).trans (le_mul_of_one_le_right (by positivity) h1_le_exp)
    gcongr

/-- Intended-domain non-vacuity check instantiating `theorem_main` simultaneously at
$k = 0$, $k = 1 / 2$, and $k = 1$. -/
theorem theorem_main_nonvacuous (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      (∃ T₀ > 1, zetaDyadicMoment 0 T₀ ≤ C * Real.exp (Real.exp 0) * T₀ * (Real.log T₀) ^ (0 : ℝ)) ∧
      (∃ T₁ > 1, zetaDyadicMoment (1 / 2) T₁ ≤
        C * Real.exp (Real.exp ((1863 / 200 : ℝ))) * T₁ * (Real.log T₁) ^ ((1 / 4 : ℝ))) ∧
      (∃ T₂ > 1, zetaDyadicMoment 1 T₂ ≤
        C * Real.exp (Real.exp ((1863 / 100 : ℝ))) * T₂ * (Real.log T₂) ^ (1 : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := theorem_main hRH
  obtain ⟨T₀, hT₀, h0⟩ := hmain 0 le_rfl
  obtain ⟨T₁, hT₁, h1⟩ := hmain (1 / 2) (by norm_num)
  obtain ⟨T₂, hT₂, h2⟩ := hmain 1 zero_le_one
  refine ⟨C, hC, ⟨T₀, hT₀, ?_⟩, ⟨T₁, hT₁, ?_⟩, ⟨T₂, hT₂, ?_⟩⟩
  · simpa using h0 T₀ le_rfl
  · convert h1 T₁ le_rfl using 2 <;> norm_num
  · simpa using h2 T₂ le_rfl

/-- Companion to `proposition_logap` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem proposition_logap_of_rh (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
          Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N :=
  proposition_logap hRH

/-- Companion to `proposition_logap_exp` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem proposition_logap_exp_of_rh (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N) :=
  proposition_logap_exp hRH

/-- Companion to `theorem_soundararajan_tail` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem theorem_soundararajan_tail_of_rh (hRH : RiemannHypothesis) :
    ∃ (b₁ b₂ b₃ T₀ : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ V : ℝ, 3 ≤ V →
        let L₂ := Real.log (Real.log T)
        let L₃ := Real.log L₂
        (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₁ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
        (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
        ((1 / 2 : ℝ) * L₂ * L₃ < V →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)) :=
  theorem_soundararajan_tail hRH

/-- Companion to `soundararajan_moment_bound` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem soundararajan_moment_bound_of_rh (hRH : RiemannHypothesis) {k s : ℝ}
    (hk : 1 ≤ k) (hs : 0 < s) :
    ∃ D₃ : ℝ, 0 < D₃ ∧ ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ D₃ * T * (Real.log T) ^ (k ^ 2 + s) :=
  soundararajan_moment_bound hRH hk hs

/-- Companion to `theorem_main` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem theorem_main_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 ≤ k →
      ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        zetaDyadicMoment k T ≤
          C * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2) :=
  theorem_main hRH

/-- Companion to `theorem_main_nonvacuous` proved under standard Lean axioms from explicit
`RiemannHypothesis`. -/
theorem theorem_main_nonvacuous_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      (∃ T₀ > 1, zetaDyadicMoment 0 T₀ ≤ C * Real.exp (Real.exp 0) * T₀ * (Real.log T₀) ^ (0 : ℝ)) ∧
      (∃ T₁ > 1, zetaDyadicMoment (1 / 2) T₁ ≤
        C * Real.exp (Real.exp ((1863 / 200 : ℝ))) * T₁ * (Real.log T₁) ^ ((1 / 4 : ℝ))) ∧
      (∃ T₂ > 1, zetaDyadicMoment 1 T₂ ≤
        C * Real.exp (Real.exp ((1863 / 100 : ℝ))) * T₂ * (Real.log T₂) ^ (1 : ℝ)) :=
  theorem_main_nonvacuous hRH

end Papers.arxiv_2407_20023
