module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2411_05573.ContourSetup
public import Papers.arxiv_2411_05573.JkSumAsymp
public import Papers.arxiv_2411_05573.StationaryPhaseQuarter

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Full Asymptotic Expansion of the Second Moment of `ζ` at its Local Extrema

Formalization of the end-to-end main results of Hughes–Lugmayer–Pearce-Crump (`arXiv:2411.05573`):
1. **Lemma**: full descending logarithmic asymptotic expansion of
   the complex vertical integral `intJk k T` (`intJk_asymp_of_rh` under
   `(hRH : RiemannHypothesis)` and the unconditional headline `intJk_asymp`).
2. **Theorem**: full descending logarithmic asymptotic expansion of
   `extremaSecondMomentSum T = ∑_{0 < γ ≤ T} max_{γ ≤ t ≤ γ⁺} |ζ(1/2 + i t)|²` to arbitrary order
   `N ≥ 0` (`extremaSecondMomentSum_asymp_mainAsymp_of_rh`,
   `lowerOrderTerms_secondMoment_localExtrema_of_rh` under `(hRH : RiemannHypothesis)`, and the
   unconditional headlines `extremaSecondMomentSum_asymp_mainAsymp`,
   `lowerOrderTerms_secondMoment_localExtrema`).
3. **Remark 1(1) & Conrey–Ghosh (`\eqref{CGLead}`)**: leading-order asymptotic equivalence
   `extremaSecondMomentSum T ~ ((e^2 - 5) / (4 * π)) * T * (log T)^2` as `T → ∞`
   (`extremaSecondMomentSum_asymp_conreyGhosh_of_rh` under `(hRH : RiemannHypothesis)` and the
   unconditional headline `extremaSecondMomentSum_asymp_conreyGhosh`), positivity of
   `α_{-2} = (e^2 - 5) / 2`, and the optimal-truncation root `η * log η - η = -1 / 2` in `(0, 1)`
   from Section 6.

Each RH-dependent theorem is proved conditionally as `*_of_rh` under `(hRH : RiemannHypothesis)`
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and instantiated
unconditionally as the headline theorem using `RiemannZeta.riemannHypothesis` (from the
registered megatheorem `RiemannZeta.re_eq_half_of_eq_zero` in
`PaperLib.NumberTheory.LFunctions.RiemannHypothesis`). Both `alphaCoeff_neg_two_pos` and
`existsUnique_optimal_truncation_eta` use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_05573.intJk_asymp_of_rh`, `Papers.arxiv_2411_05573.intJk_asymp`
- `Papers.arxiv_2411_05573.extremaSecondMomentSum_asymp_mainAsymp_of_rh`,
  `Papers.arxiv_2411_05573.extremaSecondMomentSum_asymp_mainAsymp`
- `Papers.arxiv_2411_05573.lowerOrderTerms_secondMoment_localExtrema_of_rh`,
  `Papers.arxiv_2411_05573.lowerOrderTerms_secondMoment_localExtrema`
- `Papers.arxiv_2411_05573.extremaSecondMomentSum_asymp_conreyGhosh_of_rh`,
  `Papers.arxiv_2411_05573.extremaSecondMomentSum_asymp_conreyGhosh`
- `Papers.arxiv_2411_05573.alphaCoeff_neg_two_pos`
- `Papers.arxiv_2411_05573.existsUnique_optimal_truncation_eta`

## Source correspondence

- `main.tex`:
  - Equation `\eqref{CGLead}` (lines 60–62) and Remark 1(1) (lines 143–145):
    `extremaSecondMomentSum_asymp_conreyGhosh_of_rh`,
    `extremaSecondMomentSum_asymp_conreyGhosh`, `alphaCoeff_neg_two_pos`.
  - Theorem `\label{thm:LowerOrderTerms}` (lines 122–141) and lines 710–735:
    `extremaSecondMomentSum_asymp_mainAsymp_of_rh`, `extremaSecondMomentSum_asymp_mainAsymp`,
    `lowerOrderTerms_secondMoment_localExtrema_of_rh`,
    `lowerOrderTerms_secondMoment_localExtrema`.
  - Lemma `\label{lem:JkAsympExpansion}` (lines 639–663): `intJk_asymp_of_rh`, `intJk_asymp`.
  - Section 6 optimal-truncation root `\eta \log \eta - \eta = -1/2` (lines 893–898):
    `existsUnique_optimal_truncation_eta`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Lemma `\label{lem:JkAsympExpansion}` on the Complex Integral `intJk` -/

private lemma rpow_three_quarters_isBigO_div_log_pow (n : ℕ) :
    (fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ))) =O[atTop]
      fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (n + 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hX := isBigO_comp_div_two_pi n
    (isLittleO_rpow_div_log_pow (by norm_num : (3 / 4 : ℝ) < 1) (n + 1)).isBigO
  refine (IsBigO.of_bound ((2 * Real.pi) ^ (3 / 4 : ℝ)) ?_).trans hX
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num, Real.div_rpow hT.le h2pi.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hT.le _),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hT.le _) (by positivity)),
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos h2pi _).ne']

private lemma isBigO_ofReal_left {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun T : ℝ ↦ (f T : ℂ)) =O[atTop] g := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with T hT
  simpa only [Complex.norm_real] using hT

private lemma isBigO_re_left {f : ℝ → ℂ} {g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun T : ℝ ↦ (f T).re) =O[atTop] g := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with T hT
  exact (Complex.abs_re_le_norm _).trans hT

/-- **Lemma**: under `RiemannHypothesis`, for every `k ≥ 1` and
every truncation order `N : ℕ`, writing `L = log (T / (2 * π))`,
`intJk k T = (T / (2 * π)) * ((2^k / (k + 2)!) * L^2 + β_{k,-1} * L + β_{k,0} +
  ∑_{n=1}^N β_{k,n} / L^n) + O_{k,N}(T / L^(N + 1))`. -/
theorem intJk_asymp_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun T : ℝ ↦
      intJk k T -
        (((T / (2 * Real.pi)) *
          ((2 : ℝ) ^ k / ((k + 2).factorial : ℝ) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            betaCoeff k (-1) * Real.log (T / (2 * Real.pi)) +
            betaCoeff k 0 +
            ∑ n ∈ Finset.Icc 1 N,
              betaCoeff k (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  have hstat : (fun T : ℝ ↦ intJk k T - (discreteJk k (T / (2 * Real.pi)) : ℂ))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
    (intJk_sub_discreteJk_isBigO hk (by norm_num : (0 : ℝ) < 1 / 4)).trans
      (rpow_three_quarters_isBigO_div_log_pow N)
  have hdisc := isBigO_ofReal_left (discreteJk_asymp_of_rh hRH hk N)
  refine (hstat.add hdisc).congr_left fun T ↦ ?_
  rw [← betaCoeff_neg_two k]
  push_cast
  ring

/-- **Lemma**: unconditional full descending logarithmic
asymptotic expansion of `intJk k T` via `RiemannZeta.riemannHypothesis`, for every `k ≥ 1` and
every truncation order `N : ℕ`, writing `L = log (T / (2 * π))`. -/
theorem intJk_asymp {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun T : ℝ ↦
      intJk k T -
        (((T / (2 * Real.pi)) *
          ((2 : ℝ) ^ k / ((k + 2).factorial : ℝ) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            betaCoeff k (-1) * Real.log (T / (2 * Real.pi)) +
            betaCoeff k 0 +
            ∑ n ∈ Finset.Icc 1 N,
              betaCoeff k (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  intJk_asymp_of_rh RiemannZeta.riemannHypothesis hk N

/-! ### Section 2: Theorem `\label{thm:LowerOrderTerms}` -/

private lemma eventually_cutoffK1_le_cutoffK2 {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      cutoffK1 N (T / (2 * Real.pi)) ≤ ⌈A * Real.log T / Real.log (Real.log T)⌉₊ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set C₁ : ℝ := max (4 * rankinConstA) ((N : ℝ) + 6) + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [le_max_right (4 * rankinConstA) ((N : ℝ) + 6)]
  have hlittle := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).bound
    (by positivity : 0 < A / (2 * C₁))
  filter_upwards [Real.tendsto_log_atTop.eventually hlittle,
    eventually_ge_atTop (max 16 (32 * Real.pi))] with T hsq hT_ge
  have hT16 : 16 ≤ T := (le_max_left _ _).trans hT_ge
  have hT32pi : 32 * Real.pi ≤ T := (le_max_right _ _).trans hT_ge
  have hX16 : 16 ≤ T / (2 * Real.pi) := by rw [le_div_iff₀ h2pi]; linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_gt1 : 1 < Real.log T := one_lt_log_of_four_le (by linarith)
  have hX_le_T : T / (2 * Real.pi) ≤ T := div_le_self hT_pos.le (by linarith [Real.pi_gt_three])
  have hllT_gt1 : 1 < Real.log (Real.log T) := one_lt_log_log_of_sixteen_le hT16
  have hllT_pos : 0 < Real.log (Real.log T) := zero_lt_one.trans hllT_gt1
  have hlogX_gt1 : 1 < Real.log (T / (2 * Real.pi)) := one_lt_log_of_four_le (by linarith)
  have hll_le : Real.log (Real.log (T / (2 * Real.pi))) ≤ Real.log (Real.log T) :=
    Real.log_le_log (zero_lt_one.trans hlogX_gt1)
      (Real.log_le_log (by positivity) hX_le_T)
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (zero_lt_one.trans hlogT_gt1).le] at hsq
  have hK1_le : (cutoffK1 N (T / (2 * Real.pi)) : ℝ) ≤ C₁ * Real.log (Real.log T) := by
    rw [cutoffK1_def]
    exact (cutoffK1Param_le_mul_log_log rankinConstA_pos.le N hX16).trans
      (mul_le_mul_of_nonneg_left hll_le hC₁_pos.le)
  have hbound_le : C₁ * Real.log (Real.log T) ≤ A * Real.log T / Real.log (Real.log T) := by
    rw [le_div_iff₀ hllT_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq hC₁_pos.le
    calc C₁ * Real.log (Real.log T) * Real.log (Real.log T)
        = C₁ * (Real.log (Real.log T)) ^ 2 := by ring
      _ ≤ C₁ * (A / (2 * C₁) * Real.log T) := hmul
      _ = (A / 2) * Real.log T := by field_simp [hC₁_pos.ne']
      _ ≤ A * Real.log T := by nlinarith
  exact Nat.cast_le.mp ((hK1_le.trans hbound_le).trans (Nat.le_ceil _))

/-- **Theorem (`\label{thm:LowerOrderTerms}`, `mainAsymp` form)**: assuming `RiemannHypothesis`,
for every fixed truncation order `N : ℕ`,
`extremaSecondMomentSum T - mainAsymp N T = O_N(T / (log (T / (2 * π))) ^ (N + 1))` as `T → ∞`. -/
theorem extremaSecondMomentSum_asymp_mainAsymp_of_rh (hRH : RiemannHypothesis) (N : ℕ) :
    (fun T : ℝ ↦ extremaSecondMomentSum T - mainAsymp N T) =O[atTop]
      fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  obtain ⟨A₀, hA₀, hcontour⟩ :=
    exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom_of_rh hRH
  set A : ℝ := max A₀ rankinConstA
  have hA_pos : 0 < A := lt_of_lt_of_le hA₀ (le_max_left _ _)
  let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
  have h1 : (fun T : ℝ ↦
      extremaSecondMomentSum T -
        2 * (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T).re)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
    (hcontour A (le_max_left _ _) (1 / 4) (by norm_num)).trans
      (rpow_three_quarters_isBigO_div_log_pow N)
  have h2 : (fun T : ℝ ↦
      2 * (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T).re -
        ∑ k ∈ Finset.Icc 1 (K₂ T),
          2 * discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi)))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
    have hstat := (isBigO_re_left (sum_intJkFrom_sub_discreteJkFrom_isBigO hA_pos
      (by norm_num : (0 : ℝ) < 1 / 4))).const_mul_left (2 : ℝ)
    refine (hstat.trans (rpow_three_quarters_isBigO_div_log_pow N)).congr_left fun T ↦ ?_
    dsimp only [K₂]
    simp only [Complex.sub_re, Complex.ofReal_re]
    rw [mul_sub, Finset.mul_sum]
  have h3 := sum_two_discreteJkFrom_asymp_of_rh hRH N (eventually_cutoffK1_le_cutoffK2 hA_pos N)
  exact ((h1.add h2).add h3).congr_left fun T ↦ by ring

/-- **Theorem (`\label{thm:LowerOrderTerms}`, `mainAsymp` form)**: unconditional expansion via
`RiemannZeta.riemannHypothesis`, for every fixed truncation order `N : ℕ`,
`extremaSecondMomentSum T - mainAsymp N T = O_N(T / (log (T / (2 * π))) ^ (N + 1))` as `T → ∞`.
-/
theorem extremaSecondMomentSum_asymp_mainAsymp (N : ℕ) :
    (fun T : ℝ ↦ extremaSecondMomentSum T - mainAsymp N T) =O[atTop]
      fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  extremaSecondMomentSum_asymp_mainAsymp_of_rh RiemannZeta.riemannHypothesis N

private lemma mainAsymp_eq_paper_formula (N : ℕ) (T : ℝ) :
    mainAsymp N T =
      ((Real.exp 2 - 5) / 2) * (T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
        alphaCoeff (-1) * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
        (T / (2 * Real.pi)) *
          ∑ n ∈ Finset.range (N + 1),
            alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n := by
  rw [mainAsymp_def, alphaCoeff_neg_two, Finset.sum_range_succ']
  simp only [Nat.cast_zero, pow_zero, div_one, Nat.cast_add, Nat.cast_one]
  have hsum :
      ∑ k ∈ Finset.range N,
          alphaCoeff ((k : ℤ) + 1) / (Real.log (T / (2 * Real.pi))) ^ (k + 1) =
        ∑ n ∈ Finset.Icc 1 N,
          alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega),
        by rw [Finset.mem_Icc] at hn; omega⟩)
      (fun k _ ↦ by push_cast; rfl)
  rw [hsum]
  ring

/-- **Theorem 1**: assuming the Riemann Hypothesis, for every fixed
integer `N ≥ 0`, writing `L = log (T / (2 * π))`, as `T → ∞` we have
`∑_{0 < γ ≤ T} max_{γ ≤ t ≤ γ⁺} |ζ(1/2 + i t)|² =
  ((e^2 - 5) / 2) * (T / (2 * π)) * L^2 + α_{-1} * (T / (2 * π)) * L +
  (T / (2 * π)) * ∑_{n=0}^N α_n / L^n + O_N(T / L^(N + 1))`. -/
theorem lowerOrderTerms_secondMoment_localExtrema_of_rh (hRH : RiemannHypothesis) (N : ℕ) :
    (fun T : ℝ ↦
      extremaSecondMomentSum T -
        (((Real.exp 2 - 5) / 2) * (T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          alphaCoeff (-1) * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
          (T / (2 * Real.pi)) *
            ∑ n ∈ Finset.range (N + 1),
              alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  (extremaSecondMomentSum_asymp_mainAsymp_of_rh hRH N).congr_left fun T ↦ by
    rw [mainAsymp_eq_paper_formula]

/-- **Theorem 1**: unconditional expansion via
`RiemannZeta.riemannHypothesis`, for every fixed integer `N ≥ 0`, writing `L = log (T / (2 * π))`:
`∑_{0 < γ ≤ T} max_{γ ≤ t ≤ γ⁺} |ζ(1/2 + i t)|² =
  ((e^2 - 5) / 2) * (T / (2 * π)) * L^2 + α_{-1} * (T / (2 * π)) * L +
  (T / (2 * π)) * ∑_{n=0}^N α_n / L^n + O_N(T / L^(N + 1))`. -/
theorem lowerOrderTerms_secondMoment_localExtrema (N : ℕ) :
    (fun T : ℝ ↦
      extremaSecondMomentSum T -
        (((Real.exp 2 - 5) / 2) * (T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          alphaCoeff (-1) * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
          (T / (2 * Real.pi)) *
            ∑ n ∈ Finset.range (N + 1),
              alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  lowerOrderTerms_secondMoment_localExtrema_of_rh RiemannZeta.riemannHypothesis N

/-! ### Section 3: Conrey–Ghosh Leading Asymptotic & Non-Vacuity Witnesses -/

/-- The leading asymptotic coefficient `α_{-2} = (e^2 - 5) / 2` is strictly positive. -/
theorem alphaCoeff_neg_two_pos : 0 < alphaCoeff (-2) := by
  rw [alphaCoeff_neg_two]
  have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (5 : ℝ) < Real.exp 2 := by
    calc (5 : ℝ) < (2.71 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

/-- **Remark 1(1) & Conrey–Ghosh (`\eqref{CGLead}`)**: under `RiemannHypothesis`,
`extremaSecondMomentSum T ~ ((e^2 - 5) / (4 * π)) * T * (log T)^2` as `T → ∞`. -/
theorem extremaSecondMomentSum_asymp_conreyGhosh_of_rh (hRH : RiemannHypothesis) :
    extremaSecondMomentSum ~[atTop]
      fun T : ℝ ↦ ((Real.exp 2 - 5) / (4 * Real.pi)) * T * (Real.log T) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have he5_pos : 0 < (Real.exp 2 - 5) / 2 := by
    have h := alphaCoeff_neg_two_pos; rwa [alphaCoeff_neg_two] at h
  have hc_pos : 0 < (Real.exp 2 - 5) / (4 * Real.pi) := by
    have : 0 < Real.exp 2 - 5 := by linarith
    positivity
  set g : ℝ → ℝ := fun T ↦ ((Real.exp 2 - 5) / (4 * Real.pi)) * T * (Real.log T) ^ 2
  set L : ℝ → ℝ := fun T ↦ Real.log (T / (2 * Real.pi))
  have hmain_O : (fun T : ℝ ↦ extremaSecondMomentSum T - mainAsymp 0 T) =O[atTop]
      fun T : ℝ ↦ T / L T := by
    simpa [L] using extremaSecondMomentSum_asymp_mainAsymp_of_rh hRH 0
  have hL_ge : ∀ᶠ T : ℝ in atTop, (1 / 2 : ℝ) * Real.log T ≤ L T := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log (2 * Real.pi)),
      eventually_gt_atTop (1 : ℝ)] with T hlog hT1
    dsimp only [L]
    rw [Real.log_div (zero_lt_one.trans hT1).ne' h2pi.ne']
    linarith
  have herr_o : (fun T : ℝ ↦ T / L T) =o[atTop] g := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hL_ge,
      Real.tendsto_log_atTop.eventually_ge_atTop
        (max 2 (2 / (ε * ((Real.exp 2 - 5) / (4 * Real.pi))))),
      eventually_gt_atTop (1 : ℝ)] with T hL_lo hlogT hT1
    have hT_pos : 0 < T := zero_lt_one.trans hT1
    have hlogT_ge2 : 2 ≤ Real.log T := (le_max_left _ _).trans hlogT
    have hL_ge1 : 1 ≤ L T := by linarith
    have hL_pos : 0 < L T := zero_lt_one.trans_le hL_ge1
    rw [Real.norm_of_nonneg (div_nonneg hT_pos.le hL_pos.le),
      Real.norm_of_nonneg (by dsimp [g]; positivity), div_le_iff₀ hL_pos]
    have h1 : 2 ≤ ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * Real.log T := by
      have hge := (le_max_right _ _).trans hlogT
      have hden : 0 < ε * ((Real.exp 2 - 5) / (4 * Real.pi)) := by positivity
      rwa [div_le_iff₀ hden, mul_comm] at hge
    have h2 : 1 ≤ ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * (Real.log T) ^ 2 * L T := by
      calc (1 : ℝ) ≤ 2 := by norm_num
        _ ≤ ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * Real.log T := h1
        _ ≤ (ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * Real.log T) * (Real.log T * L T) :=
            le_mul_of_one_le_right (by positivity) (by nlinarith)
        _ = ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * (Real.log T) ^ 2 * L T := by ring
    calc T = 1 * T := (one_mul T).symm
      _ ≤ (ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * (Real.log T) ^ 2 * L T) * T :=
          mul_le_mul_of_nonneg_right h2 hT_pos.le
      _ = ε * g T * L T := by dsimp [g]; ring
  have hrem_O : (fun T : ℝ ↦ mainAsymp 0 T - g T) =O[atTop]
      fun T : ℝ ↦ T * Real.log T := by
    set C_rem : ℝ := ((Real.exp 2 - 5) / 2) * (2 * Real.log (2 * Real.pi) +
      (Real.log (2 * Real.pi)) ^ 2) + |alphaCoeff (-1)| * (1 + Real.log (2 * Real.pi)) +
      |alphaCoeff 0|
    refine IsBigO.of_bound (C_rem / (2 * Real.pi)) ?_
    filter_upwards [eventually_ge_atTop (max (Real.exp 1) (2 * Real.pi))] with T hT
    have hTe : Real.exp 1 ≤ T := (le_max_left _ _).trans hT
    have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hTe
    have hlogT_ge1 : 1 ≤ Real.log T :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hTe)
    have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hL_eq : L T = Real.log T - Real.log (2 * Real.pi) :=
      Real.log_div hT_pos.ne' h2pi.ne'
    have hL_le : |L T| ≤ (1 + Real.log (2 * Real.pi)) * Real.log T := by
      have habs : |L T| ≤ Real.log T + Real.log (2 * Real.pi) := by
        rw [hL_eq]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog2pi_nn])
      nlinarith
    have hdiff_eq : mainAsymp 0 T - g T =
        (T / (2 * Real.pi)) *
          (((Real.exp 2 - 5) / 2) * (-2 * Real.log (2 * Real.pi) * Real.log T +
            (Real.log (2 * Real.pi)) ^ 2) +
            alphaCoeff (-1) * L T + alphaCoeff 0) := by
      rw [mainAsymp_def, alphaCoeff_neg_two]
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      dsimp only [g]
      change (T / (2 * Real.pi)) * (((Real.exp 2 - 5) / 2) * (L T) ^ 2 +
        alphaCoeff (-1) * L T + alphaCoeff 0) -
        ((Real.exp 2 - 5) / (4 * Real.pi)) * T * (Real.log T) ^ 2 = _
      rw [hL_eq]
      ring
    rw [hdiff_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
      abs_of_pos (div_pos hT_pos h2pi)]
    have h1 := abs_add_le
      (((Real.exp 2 - 5) / 2) * (-2 * Real.log (2 * Real.pi) * Real.log T +
        (Real.log (2 * Real.pi)) ^ 2) + alphaCoeff (-1) * L T) (alphaCoeff 0)
    have h2 := abs_add_le
      (((Real.exp 2 - 5) / 2) * (-2 * Real.log (2 * Real.pi) * Real.log T +
        (Real.log (2 * Real.pi)) ^ 2)) (alphaCoeff (-1) * L T)
    rw [abs_mul, abs_of_pos he5_pos, abs_mul] at h2
    have h3 : |-2 * Real.log (2 * Real.pi) * Real.log T + (Real.log (2 * Real.pi)) ^ 2| ≤
        (2 * Real.log (2 * Real.pi) + (Real.log (2 * Real.pi)) ^ 2) * Real.log T := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg hlog2pi_nn,
        abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (Real.log (2 * Real.pi))]
    have h4 : |alphaCoeff (-1)| * |L T| ≤
        (|alphaCoeff (-1)| * (1 + Real.log (2 * Real.pi))) * Real.log T := by
      nlinarith [abs_nonneg (alphaCoeff (-1))]
    have h5 : |alphaCoeff 0| ≤ |alphaCoeff 0| * Real.log T :=
      le_mul_of_one_le_right (abs_nonneg _) hlogT_ge1
    have hinner :
        |((Real.exp 2 - 5) / 2) * (-2 * Real.log (2 * Real.pi) * Real.log T +
            (Real.log (2 * Real.pi)) ^ 2) +
            alphaCoeff (-1) * L T + alphaCoeff 0| ≤ C_rem * Real.log T := by
      dsimp only [C_rem]
      nlinarith
    calc T / (2 * Real.pi) *
          |((Real.exp 2 - 5) / 2) * (-2 * Real.log (2 * Real.pi) * Real.log T +
              (Real.log (2 * Real.pi)) ^ 2) +
              alphaCoeff (-1) * L T + alphaCoeff 0|
        ≤ T / (2 * Real.pi) * (C_rem * Real.log T) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_rem / (2 * Real.pi) * (T * Real.log T) := by ring
  have hTlog_o : (fun T : ℝ ↦ T * Real.log T) =o[atTop] g := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 (1 / (ε * ((Real.exp 2 - 5) / (4 * Real.pi))))),
      eventually_gt_atTop (1 : ℝ)] with T hlogT hT1
    have hT_pos : 0 < T := zero_lt_one.trans hT1
    have hlogT_ge1 : 1 ≤ Real.log T := (le_max_left _ _).trans hlogT
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by dsimp [g]; positivity)]
    have h1 : 1 ≤ ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * Real.log T := by
      have hge := (le_max_right _ _).trans hlogT
      have hden : 0 < ε * ((Real.exp 2 - 5) / (4 * Real.pi)) := by positivity
      rwa [div_le_iff₀ hden, mul_comm] at hge
    calc T * Real.log T = 1 * (T * Real.log T) := (one_mul _).symm
      _ ≤ (ε * ((Real.exp 2 - 5) / (4 * Real.pi)) * Real.log T) * (T * Real.log T) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * g T := by dsimp [g]; ring
  have hdiff_o : (extremaSecondMomentSum - g) =o[atTop] g :=
    ((hmain_O.trans_isLittleO herr_o).add (hrem_O.trans_isLittleO hTlog_o)).congr_left
      fun T ↦ by simp only [Pi.sub_apply]; ring
  exact hdiff_o.isEquivalent

/-- **Remark 1(1) & Conrey–Ghosh (`\eqref{CGLead}`)**: unconditional leading-order asymptotic
equivalence `extremaSecondMomentSum T ~ ((e^2 - 5) / (4 * π)) * T * (log T)^2` as `T → ∞` via
`RiemannZeta.riemannHypothesis`. -/
theorem extremaSecondMomentSum_asymp_conreyGhosh :
    extremaSecondMomentSum ~[atTop]
      fun T : ℝ ↦ ((Real.exp 2 - 5) / (4 * Real.pi)) * T * (Real.log T) ^ 2 :=
  extremaSecondMomentSum_asymp_conreyGhosh_of_rh RiemannZeta.riemannHypothesis

/-- **Section 6 optimal-truncation root**: there exists a unique `η ∈ (0, 1)` such that
`η * log η - η = -1 / 2` (matching `η = 0.186...` in Section 6). -/
theorem existsUnique_optimal_truncation_eta :
    ∃! η : ℝ, η ∈ Ioo (0 : ℝ) 1 ∧ η * Real.log η - η = -(1 / 2 : ℝ) := by
  let φ : ℝ → ℝ := fun x ↦ x * Real.log x - x
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (Real.log x) x := fun x hx ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y)
        (1 * Real.log x + x * x⁻¹ - 1) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).sub (hasDerivAt_id x)
    simpa [φ, mul_inv_cancel₀ hx.1.ne'] using hd
  have he2_lt : Real.exp (-2) < 1 / 6 := by
    have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (6 : ℝ) < Real.exp 2 := by
      calc (6 : ℝ) < (2.71 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h6
  have h_left : -(1 / 2 : ℝ) ≤ φ (Real.exp (-2)) := by
    dsimp only [φ]
    rw [Real.log_exp]
    linarith
  have h_right : φ 1 ≤ -(1 / 2 : ℝ) := by
    dsimp only [φ]
    rw [Real.log_one]
    norm_num
  have hcont_Icc : ContinuousOn φ (Icc (Real.exp (-2)) 1) :=
    (continuousOn_id.mul (Real.continuousOn_log.mono fun y (hy : y ∈ Icc (Real.exp (-2)) 1) ↦
      ((Real.exp_pos (-2)).trans_le hy.1).ne')).sub continuousOn_id
  have hivt := intermediate_value_Icc' (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)).le
    hcont_Icc
  obtain ⟨η, hη_mem, hφη⟩ := hivt ⟨h_right, h_left⟩
  have hη_gt : Real.exp (-2) < η := lt_of_le_of_ne hη_mem.1 fun h ↦ by
    rw [← h] at hφη
    dsimp only [φ] at hφη
    rw [Real.log_exp] at hφη
    linarith
  have hη_lt1 : η < 1 := lt_of_le_of_ne hη_mem.2 fun h ↦ by
    rw [h] at hφη
    dsimp only [φ] at hφη
    rw [Real.log_one] at hφη
    norm_num at hφη
  have hcont_Ioo : ContinuousOn φ (Ioo (0 : ℝ) 1) :=
    (continuousOn_id.mul (Real.continuousOn_log.mono fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦
      hy.1.ne')).sub continuousOn_id
  have hanti_full : StrictAntiOn φ (Ioo (0 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont_Ioo fun x hx ↦ by
      rw [interior_Ioo] at hx
      rw [(hderiv x hx).deriv]
      exact Real.log_neg hx.1 hx.2
  refine ⟨η, ⟨⟨(Real.exp_pos (-2)).trans hη_gt, hη_lt1⟩, hφη⟩, fun y ⟨hy_oo, hφy⟩ ↦ ?_⟩
  exact hanti_full.injOn hy_oo ⟨(Real.exp_pos (-2)).trans hη_gt, hη_lt1⟩ (hφy.trans hφη.symm)

end Papers.arxiv_2411_05573
