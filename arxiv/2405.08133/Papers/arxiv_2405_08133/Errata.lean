module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 Torin Greenwood,
   Tristan Larson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.CatalanExample
public import Papers.arxiv_2405_08133.MainTheorem
public import Papers.arxiv_2405_08133.NecklaceCombinatorics

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Formal Errata and Disproofs for `arXiv:2405.08133`

Genuine-carrier disproofs and verified repairs for the five compiled mathematical errata in
`FPSAC-Logarithmic-arXiv.tex` (`arXiv:2405.08133`), all proved under standard Lean axioms.

## Main declarations

- `erratum_catalan_line69_disproof`: refutation of the intermediate expansion printed on line 69 of
  `eg:Catalan` together with the repaired expansion `log_catalanGF_expansion_isBigO`.
- `erratum_thm_logH_nonneg_taylor_forces_zero`, `erratum_thm_logH_nonneg_taylor_inconsistent`:
  proof that non-negative Taylor coefficients at `(0, 0)` on a polydisc containing `(p, q)` with
  `p, q > 0` and `H(p, q) = 0` force `H` to vanish identically on the polydisc and `H_x(p, q) = 0`.
- `erratum_necklace_printed_ratio_gt_one`, `erratum_necklace_printed_ratio_three`,
  `erratum_necklace_printed_L170_disproof`: disproof of the printed asymptotic constant in
  `eg:Necklace` (lines 168 and 170) against the verified combinatorial and analytic asymptotics.
- `erratum_lem_product_printed_two_typo`: counterexample at `ℓ = 4` (`p = 2 / 3`, `q = 3 / 4`)
  showing the `(v - 2)^2` typo on line 261 of `lem:Product` differs from `(v - q)^2`.
- `errCoeffPrintedL316`, `erratum_lem_uInt_missing_log_power`: formalization of the printed line
  316 formula missing `^ k` on the logarithm factor and its disproof at `ℓ = 3, α = 1, β = 1,
  j = 1`.

## Source correspondence

- `\label{eg:Catalan}` (`FPSAC-Logarithmic-arXiv.tex`, L69): `erratum_catalan_line69_disproof`.
- `\label{thm:logH}` (`FPSAC-Logarithmic-arXiv.tex`, L111–112):
  `erratum_thm_logH_nonneg_taylor_forces_zero`, `erratum_thm_logH_nonneg_taylor_inconsistent`.
- `\label{eg:Necklace}` (`FPSAC-Logarithmic-arXiv.tex`, L168 & L170):
  `erratum_necklace_printed_ratio_gt_one`, `erratum_necklace_printed_ratio_three`,
  `erratum_necklace_printed_L170_disproof`.
- `\label{lem:Product}` (`FPSAC-Logarithmic-arXiv.tex`, L261):
  `erratum_lem_product_printed_two_typo`.
- `\label{lem:uInt}` (`FPSAC-Logarithmic-arXiv.tex`, L316): `errCoeffPrintedL316`,
  `erratum_lem_uInt_missing_log_power`.
-/

public section

namespace Papers.arxiv_2405_08133

open Asymptotics Complex Filter Metric Set Topology
open scoped Nat

/-! ### 1. Erratum 1 (`eg:Catalan`, line 69) -/

private lemma rpow_three_halves_isBigO_norm_errata :
    (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain
      (1 / 4 : ℂ) (Real.pi / 4) 2] (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖) := by
  have ht : Tendsto (fun z : ℂ ↦ ‖1 - 4 * z‖)
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2] (1 / 4 : ℂ))
      (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - 4 * z‖) (1 / 4 : ℂ) := by fun_prop
    simpa [show (1 - 4 * (1 / 4 : ℂ)) = 0 by norm_num] using hc.mono_left nhdsWithin_le_nhds
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hz
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h0 : 1 - 4 * z = 0
  · simp [h0]
  · have h12 : ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hz.le (by norm_num)
    calc ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)
        = ‖1 - 4 * z‖ * ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]; norm_num
      _ ≤ ‖1 - 4 * z‖ * 1 := mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
      _ = ‖1 - 4 * z‖ := mul_one _

/-- **Erratum 1 (`eg:Catalan`, line 69 of `FPSAC-Logarithmic-arXiv.tex`)**: the printed
expansion `log C(z) = log 2 + √(1 - 4z) - (7 / 2)(1 - 4z) + O((1 - 4z)^{3/2})` fails (indeed, it
is not even `O(|1 - 4z|)`), while the repaired expansion
`log 2 - √(1 - 4z) + (1 / 2)(1 - 4z) + O(|1 - 4z|^{3/2})` holds. -/
theorem erratum_catalan_line69_disproof :
    ¬ ((fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) -
          (1 - 4 * z) ^ (1 / 2 : ℂ) + (7 / 2 : ℂ) * (1 - 4 * z))
        =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2]
          (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ))) ∧
      ¬ ((fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) -
          (1 - 4 * z) ^ (1 / 2 : ℂ) + (7 / 2 : ℂ) * (1 - 4 * z))
        =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2]
          (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖)) ∧
      ((fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) +
          (1 - 4 * z) ^ (1 / 2 : ℂ) - (1 / 2 : ℂ) * (1 - 4 * z))
        =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2]
          (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ))) :=
  ⟨fun hO ↦ not_isBigO_paper_line69 (hO.trans rpow_three_halves_isBigO_norm_errata),
    not_isBigO_paper_line69, log_catalanGF_expansion_isBigO (by positivity)⟩

/-! ### 2. Erratum 2 (`thm:logH`, lines 111–112) -/

/-- **Erratum 2 (`thm:logH`, lines 111–112 of `FPSAC-Logarithmic-arXiv.tex`)**: if `H` is
jointly analytic on `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`, `0 < p < R₁`, `0 < q < R₂`, every
Taylor coefficient `bivarCoeff H m n` is non-negative real, and `H p q = 0`, then `H` vanishes
identically on the polydisc and `partialX H p q = 0`. -/
theorem erratum_thm_logH_nonneg_taylor_forces_zero
    {H : ℂ → ℂ → ℂ} {p q R₁ R₂ : ℝ}
    (hH : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (hp0 : 0 < p) (hpR : p < R₁) (hq0 : 0 < q) (hqR : q < R₂)
    (hcoeff : ∀ m n : ℕ, 0 ≤ (bivarCoeff H m n).re ∧ (bivarCoeff H m n).im = 0)
    (hpq0 : H (p : ℂ) (q : ℂ) = 0) :
    (∀ x ∈ Metric.ball (0 : ℂ) R₁, ∀ y ∈ Metric.ball (0 : ℂ) R₂, H x y = 0) ∧
      partialX H (p : ℂ) (q : ℂ) = 0 := by
  have hp_mem : (p : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
    exact hpR
  have hq_mem : (q : ℂ) ∈ Metric.ball (0 : ℂ) R₂ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hqR
  have hsum := hasSum_bivarCoeff hH hp_mem hq_mem
  rw [hpq0] at hsum
  have hsum_re :
      HasSum (fun mn : ℕ × ℕ ↦ (bivarCoeff H mn.1 mn.2).re * p ^ mn.1 * q ^ mn.2) 0 := by
    have hmap := Complex.reCLM.hasSum hsum
    refine hmap.congr_fun fun mn ↦ ?_
    have him : (bivarCoeff H mn.1 mn.2).im = 0 := (hcoeff mn.1 mn.2).2
    have hceq : bivarCoeff H mn.1 mn.2 = ((bivarCoeff H mn.1 mn.2).re : ℂ) := Complex.ext rfl him
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hceq]
    norm_cast
  have hcoeff_zero : ∀ m n : ℕ, bivarCoeff H m n = 0 := by
    intro m n
    have hnn : ∀ mn : ℕ × ℕ, 0 ≤ (bivarCoeff H mn.1 mn.2).re * p ^ mn.1 * q ^ mn.2 :=
      fun mn ↦ mul_nonneg (mul_nonneg (hcoeff mn.1 mn.2).1 (pow_nonneg hp0.le _))
        (pow_nonneg hq0.le _)
    have hle : (bivarCoeff H m n).re * p ^ m * q ^ n ≤ 0 :=
      le_hasSum hsum_re (m, n) fun mn _ ↦ hnn mn
    have heq : (bivarCoeff H m n).re * p ^ m * q ^ n = 0 := le_antisymm hle (hnn (m, n))
    have hre : (bivarCoeff H m n).re = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (pow_ne_zero _ hq0.ne'))).resolve_right
        (pow_ne_zero _ hp0.ne')
    exact Complex.ext hre (hcoeff m n).2
  have hvanish : ∀ x ∈ Metric.ball (0 : ℂ) R₁, ∀ y ∈ Metric.ball (0 : ℂ) R₂, H x y = 0 := by
    intro x hx y hy
    have hxy := hasSum_bivarCoeff hH hx hy
    have h0 : HasSum (fun mn : ℕ × ℕ ↦ bivarCoeff H mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) 0 :=
      (hasSum_zero : HasSum (fun _ : ℕ × ℕ ↦ (0 : ℂ)) 0).congr_fun fun mn ↦ by
        rw [hcoeff_zero, zero_mul, zero_mul]
    exact hxy.unique h0
  refine ⟨hvanish, ?_⟩
  have hev : (fun z : ℂ ↦ H z (q : ℂ)) =ᶠ[𝓝 (p : ℂ)] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp_mem] with z hz
    exact hvanish z hz (q : ℂ) hq_mem
  rw [partialX_apply, hev.deriv_eq, deriv_const]

/-- **Erratum 2 (`thm:logH`, lines 111–112 of `FPSAC-Logarithmic-arXiv.tex`)**: non-negative
Taylor coefficients at `(0, 0)` on a polydisc containing `(p, q)` with `p, q > 0` are
incompatible with a smooth critical point `(H p q = 0 ∧ partialX H p q ≠ 0)`. -/
theorem erratum_thm_logH_nonneg_taylor_inconsistent
    {H : ℂ → ℂ → ℂ} {p q R₁ R₂ : ℝ}
    (hH : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (hp0 : 0 < p) (hpR : p < R₁) (hq0 : 0 < q) (hqR : q < R₂)
    (hcoeff : ∀ m n : ℕ, 0 ≤ (bivarCoeff H m n).re ∧ (bivarCoeff H m n).im = 0) :
    ¬ (H (p : ℂ) (q : ℂ) = 0 ∧ partialX H (p : ℂ) (q : ℂ) ≠ 0) := by
  rintro ⟨hpq0, hX⟩
  exact hX (erratum_thm_logH_nonneg_taylor_forces_zero hH hp0 hpR hq0 hqR hcoeff hpq0).2

/-! ### 3. Erratum 3 (`eg:Necklace`, lines 168 & 170) -/

/-- **Erratum 3 (`eg:Necklace`, line 168 of `FPSAC-Logarithmic-arXiv.tex`)**: for every `ℓ > 2`,
the ratio `ℓ^{5/2} (ℓ - 1)^2 / (ℓ - 2)^4` between the printed and true constants is strictly
greater than `1`. -/
theorem erratum_necklace_printed_ratio_gt_one {ℓ : ℝ} (hℓ : 2 < ℓ) :
    1 < ℓ ^ ((5 : ℝ) / 2) * (ℓ - 1) ^ 2 / (ℓ - 2) ^ 4 := by
  have h2 : 0 < ℓ - 2 := by linarith
  have hpow2 : (ℓ - 2) ^ 2 < ℓ ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hlt_rpow : ℓ ^ (2 : ℝ) < ℓ ^ ((5 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < ℓ) (by norm_num)
  have h1 : (ℓ - 2) ^ 2 < ℓ ^ ((5 : ℝ) / 2) := hpow2.trans hlt_rpow
  have h3 : (ℓ - 2) ^ 2 < (ℓ - 1) ^ 2 := by nlinarith
  have hmul : (ℓ - 2) ^ 4 < ℓ ^ ((5 : ℝ) / 2) * (ℓ - 1) ^ 2 := by
    calc (ℓ - 2) ^ 4 = (ℓ - 2) ^ 2 * (ℓ - 2) ^ 2 := by ring
      _ < ℓ ^ ((5 : ℝ) / 2) * (ℓ - 1) ^ 2 :=
        mul_lt_mul h1 h3.le (sq_pos_of_pos h2) (Real.rpow_nonneg (by linarith) _)
  exact (one_lt_div (pow_pos h2 4)).mpr hmul

/-- **Erratum 3 (`eg:Necklace`, lines 168 & 170)**: at `ℓ = 3`, the printed-to-true constant ratio
`ℓ^{5/2} (ℓ - 1)^2 / (ℓ - 2)^4` equals `36 √3`. -/
theorem erratum_necklace_printed_ratio_three :
    (3 : ℝ) ^ ((5 : ℝ) / 2) * (3 - 1) ^ 2 / (3 - 2) ^ 4 = 36 * Real.sqrt 3 := by
  have h3 : (3 : ℝ) ^ ((5 : ℝ) / 2) = 9 * Real.sqrt 3 := by
    rw [show ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_two, ← Real.sqrt_eq_rpow]
    norm_num
  rw [h3]
  ring

private lemma tendsto_rpow_three_halves_mul_pow_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ n) atTop (𝓝 0) := by
  have hs_lt : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hρ1
  have hs_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (Real.sqrt ρ) ^ n) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (Real.sqrt_nonneg ρ) hs_lt).pow 2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hρ0.le n)) ?_ hs_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_two (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsq : ((n : ℝ) * (Real.sqrt ρ) ^ n) ^ 2 = (n : ℝ) ^ 2 * ρ ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hρ0.le]
  rw [hsq]
  exact mul_le_mul_of_nonneg_right hrpow_le (pow_nonneg hρ0.le n)

private lemma necklace_three_true_asymptotic :
    (fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (3 * n) n) : ℂ)) ~[atTop]
      fun n : ℕ ↦ (((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n /
        (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have hℓ : (2 : ℝ) < 3 := by norm_num
  have hsmc := smoothMinimalCritical_necklaceDenom hℓ
  let L_true : ℕ → ℂ := fun n ↦ ((3 * n : ℕ) : ℂ) ^ (-(3 : ℂ) / 2) *
    (necklaceCritP 3 : ℂ) ^ (-((3 * n : ℕ) : ℤ)) * (necklaceCritQ 3 : ℂ) ^ (-(n : ℤ)) /
      Complex.sqrt (-2 * (Real.pi : ℂ) * (necklaceCritQ 3 : ℂ) ^ 2 *
        saddleM (necklaceDenom 1) (necklaceCritP 3) (necklaceCritQ 3) ((3 : ℝ) : ℂ))
  let L_simp : ℕ → ℂ := fun n ↦
    (((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi) : ℝ) : ℂ)
  have hr_top : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hray : ∀ᶠ n : ℕ in atTop, |((3 * n : ℕ) : ℝ) - 3 * (n : ℝ)| ≤ 0 :=
    Eventually.of_forall fun n ↦ by push_cast; simp
  have hbranch := hsmc.bivarCoeff_neg_branchLogH_isEquivalent hr_top hray
  have hconst_sq : (3 : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (4 * Real.pi / 27) =
      1 / (2 * Real.sqrt Real.pi) := by
    have hpos1 : 0 < (3 : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (4 * Real.pi / 27) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
    have hpos2 : 0 < 1 / (2 * Real.sqrt Real.pi) :=
      div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
    refine (sq_eq_sq₀ hpos1.le hpos2.le).mp ?_
    rw [div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos]),
      Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_natCast ((3 : ℝ) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (-(3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -3 by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hL_eq : ∀ n : ℕ, L_true n = L_simp n := fun n ↦ by
    have hp3 : necklaceCritP 3 = 1 / 2 := by simp [necklaceCritP_apply]; norm_num
    have hq3 : necklaceCritQ 3 = 2 := by simp [necklaceCritQ_apply]; norm_num
    have hM3 : -2 * (Real.pi : ℂ) * (necklaceCritQ 3 : ℂ) ^ 2 *
        saddleM (necklaceDenom 1) (necklaceCritP 3) (necklaceCritQ 3) ((3 : ℝ) : ℂ) =
        ((4 * Real.pi / 27 : ℝ) : ℂ) := by
      have hneg := neg_q_sq_mul_saddleM_necklaceDenom hℓ
      calc _ = 2 * (Real.pi : ℂ) * (-((necklaceCritQ 3 : ℂ) ^ 2 *
            saddleM (necklaceDenom 1) (necklaceCritP 3) (necklaceCritQ 3) ((3 : ℝ) : ℂ))) := by
            ring
        _ = 2 * (Real.pi : ℂ) * ((((3 : ℝ) : ℂ) - 1) * (((3 : ℝ) : ℂ) - 2) / ((3 : ℝ) : ℂ) ^ 3) :=
            by rw [hneg]
        _ = ((4 * Real.pi / 27 : ℝ) : ℂ) := by push_cast; ring
    have hsq3 : Complex.sqrt (-2 * (Real.pi : ℂ) * (necklaceCritQ 3 : ℂ) ^ 2 *
        saddleM (necklaceDenom 1) (necklaceCritP 3) (necklaceCritQ 3) ((3 : ℝ) : ℂ)) =
        ((Real.sqrt (4 * Real.pi / 27) : ℝ) : ℂ) := by
      rw [hM3, Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity [Real.pi_pos])),
        Complex.ofReal_re]
    have hpow4 : (necklaceCritP 3 : ℂ) ^ (-((3 * n : ℕ) : ℤ)) *
        (necklaceCritQ 3 : ℂ) ^ (-(n : ℤ)) = ((4 : ℝ) ^ n : ℂ) := by
      rw [hp3, hq3, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      push_cast
      rw [one_div, inv_pow, inv_inv, pow_mul, show (2 : ℂ) ^ 3 = 8 by norm_num, ← div_eq_mul_inv,
        ← div_pow]
      norm_num
    have hn_pow : ((3 * n : ℕ) : ℂ) ^ (-(3 : ℂ) / 2) =
        (((3 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show ((3 * n : ℕ) : ℂ) = (((3 : ℝ) * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        show (-(3 : ℂ) / 2) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    dsimp only [L_true, L_simp]
    rw [hsq3, mul_assoc _ ((necklaceCritP 3 : ℂ) ^ _), hpow4, hn_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    calc ((3 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2)) * (4 : ℝ) ^ n /
          Real.sqrt (4 * Real.pi / 27)
        = (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n *
            ((3 : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (4 * Real.pi / 27)) := by ring
      _ = (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n * (1 / (2 * Real.sqrt Real.pi)) := by
          rw [hconst_sq]
      _ = (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi) := by ring
  have hbranch' :
      (fun n : ℕ ↦ -bivarCoeff (logHIntegrand (necklaceDenom 1) 0 1) (3 * n) n) ~[atTop]
        L_simp := by
    refine (hbranch.congr_right (Eventually.of_forall hL_eq)).congr_left (Eventually.of_forall ?_)
    intro n
    dsimp only
    rw [show logHIntegrand (necklaceDenom 1) 0 1 = branchLogH (necklaceDenom 1) by
      ext x y; simp [logHIntegrand_apply], bivarCoeff_apply, bivarCoeff_apply]
    rw [show (fun x ↦ iteratedDeriv n (fun y ↦ -branchLogH (necklaceDenom 1) x y) 0) =
      -(fun x ↦ iteratedDeriv n (fun y ↦ branchLogH (necklaceDenom 1) x y) 0) from
      funext fun x ↦ iteratedDeriv_neg n (fun y ↦ branchLogH (necklaceDenom 1) x y) 0,
      iteratedDeriv_neg, neg_div]
  obtain ⟨r₁, r₂, C, hr₁, _, hr₂, hC0, htail_bd⟩ := exists_exp_bound_bivarCoeff_necklaceTail hℓ
  have hp3 : necklaceCritP 3 = 1 / 2 := by simp [necklaceCritP_apply]; norm_num
  have hq3 : necklaceCritQ 3 = 2 := by simp [necklaceCritQ_apply]; norm_num
  rw [hp3] at hr₁; rw [hq3] at hr₂
  have hr_prod : 1 / 4 < r₁ ^ 3 * r₂ := by
    have h1 : (1 / 8 : ℝ) < r₁ ^ 3 := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num]
      exact pow_lt_pow_left₀ hr₁ (by norm_num) (by norm_num)
    nlinarith
  let ρ : ℝ := (1 / 4 : ℝ) / (r₁ ^ 3 * r₂)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr hr_prod
  have htail_o : (fun n : ℕ ↦ bivarCoeff necklaceTail (3 * n) n) =o[atTop] L_simp := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let K : ℝ := C * (2 * Real.sqrt Real.pi)
    have hK0 : 0 ≤ K := by positivity [Real.pi_pos]
    have hlim : Tendsto (fun n : ℕ ↦ K * ((n : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ n)) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := K)).mul (tendsto_rpow_three_halves_mul_pow_zero hρ0 hρ1)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds hε)] with n hn hKε
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbd_n := htail_bd (3 * n) n
    have hpow_tail : r₁ ^ (-((3 * n : ℕ) : ℤ)) * r₂ ^ (-(n : ℤ)) = (4 : ℝ) ^ n * ρ ^ n := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_mul, ← mul_inv, ← mul_pow,
        ← inv_pow]
      dsimp only [ρ]
      rw [← mul_pow]
      congr 1
      field_simp [show r₁ ^ 3 * r₂ ≠ 0 by positivity]
    have hL_norm :
        ‖L_simp n‖ = (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi) := by
      dsimp only [L_simp]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    have hmul_rpow : (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [mul_assoc C, hpow_tail] at hbd_n
    calc ‖bivarCoeff necklaceTail (3 * n) n‖
        ≤ C * ((4 : ℝ) ^ n * ρ ^ n) := hbd_n
      _ = (K * ((n : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ n)) *
            ((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi)) := by
          dsimp only [K]
          have h1 : 2 * Real.sqrt Real.pi ≠ 0 :=
            (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)).ne'
          calc C * ((4 : ℝ) ^ n * ρ ^ n)
              = (C * (2 * Real.sqrt Real.pi) * (((n : ℝ) ^ ((3 : ℝ) / 2) *
                  (n : ℝ) ^ (-(3 : ℝ) / 2)) * ρ ^ n)) * (4 : ℝ) ^ n /
                  (2 * Real.sqrt Real.pi) := by rw [hmul_rpow]; field_simp [h1]
            _ = _ := by ring
      _ ≤ ε * ‖L_simp n‖ := by
          rw [hL_norm]
          exact mul_le_mul_of_nonneg_right hKε (by positivity [Real.pi_pos])
  refine (hbranch'.add_isLittleO htail_o).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.add_apply]
  rw [card_noAdjWhiteNecklace_eq_bivarCoeff (by omega) hn,
    bivarCoeff_necklaceGF_eq_neg_logH_add_tail hn hℓ]

/-- **Erratum 3 (`eg:Necklace`, line 170 of `FPSAC-Logarithmic-arXiv.tex`)**: the printed
asymptotic formula `18 n^{-3/2} 4^n √(3 / π)` for `[x^{3n} y^n] N(x, y)` fails; the true leading
constant is smaller by a factor of `36 √3`. -/
theorem erratum_necklace_printed_L170_disproof :
    ¬ ((fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (3 * n) n) : ℂ)) ~[atTop]
        fun n : ℕ ↦ ((18 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n *
          Real.sqrt (3 / Real.pi) : ℝ) : ℂ)) := by
  intro hprinted
  let L_simp : ℕ → ℂ := fun n ↦
    (((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi) : ℝ) : ℂ)
  let P_print : ℕ → ℂ := fun n ↦
    ((18 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n * Real.sqrt (3 / Real.pi) : ℝ) : ℂ)
  have heq : L_simp ~[atTop] P_print := necklace_three_true_asymptotic.symm.trans hprinted
  have hp_nz : ∀ᶠ n : ℕ in atTop, P_print n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [P_print]
    exact Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  have hlim1 : Tendsto (fun n : ℕ ↦ L_simp n / P_print n) atTop (𝓝 (1 : ℂ)) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hp_nz).mp heq
  have hconst : ∀ᶠ n : ℕ in atTop, L_simp n / P_print n = ((1 / (36 * Real.sqrt 3) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_ne : (n : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hsqrt_pi : Real.sqrt (3 / Real.pi) = Real.sqrt 3 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) Real.pi
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp only [L_simp, P_print]
    rw [← Complex.ofReal_div]
    congr 1
    rw [hsqrt_pi]
    field_simp [hnr_ne, h4_ne, hpi_ne, h3_ne]
    ring
  have hlim2 : Tendsto (fun n : ℕ ↦ L_simp n / P_print n) atTop
      (𝓝 (((1 / (36 * Real.sqrt 3) : ℝ) : ℂ))) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
  have hratio : ((1 / (36 * Real.sqrt 3) : ℝ) : ℂ) = 1 := tendsto_nhds_unique hlim2 hlim1
  have hreal : 1 / (36 * Real.sqrt 3) = 1 := Complex.ofReal_injective (by simpa using hratio)
  have h36 : 36 * Real.sqrt 3 = 1 := by
    have hne : 36 * Real.sqrt 3 ≠ 0 := by positivity
    exact ((div_eq_one_iff_eq hne).mp hreal).symm
  have h1lt3 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-! ### 4. Erratum 4 (`lem:Product`, line 261) -/

/-- **Erratum 4 (`lem:Product`, line 261 of `FPSAC-Logarithmic-arXiv.tex`)**: on the genuine
`SmoothMinimalCritical` instance `H = necklaceDenom 1` at `ℓ = 4` (`p = 2 / 3`, `q = 3 / 4`), the
true coordinate change `changeVarX` satisfies `changeVarX H p q p q = p`, whereas the printed
`(v - 2)^2` expression fails to evaluate to `p` at `(u, v) = (p, q)`. -/
theorem erratum_lem_product_printed_two_typo :
    SmoothMinimalCritical (necklaceDenom 1) (2 / 3) (3 / 4) 4 1 (7 / 4) ∧
      changeVarX (necklaceDenom 1) (2 / 3 : ℂ) (3 / 4 : ℂ) (2 / 3 : ℂ) (3 / 4 : ℂ) =
        (2 / 3 : ℂ) ∧
      (2 / 3 : ℂ) - chi1 (necklaceDenom 1) (2 / 3 : ℂ) (3 / 4 : ℂ) * ((3 / 4 : ℂ) - 3 / 4) -
          chi2 (necklaceDenom 1) (2 / 3 : ℂ) (3 / 4 : ℂ) * ((3 / 4 : ℂ) - 2) ^ 2 ≠
        (2 / 3 : ℂ) := by
  have hℓ : (2 : ℝ) < 4 := by norm_num
  have hp4 : necklaceCritP 4 = 2 / 3 := by simp [necklaceCritP_apply]; norm_num
  have hq4 : necklaceCritQ 4 = 3 / 4 := by simp [necklaceCritQ_apply]; norm_num
  have hsmc : SmoothMinimalCritical (necklaceDenom 1) (2 / 3) (3 / 4) 4 1 (7 / 4) := by
    have h := smoothMinimalCritical_necklaceDenom hℓ
    rwa [hp4, hq4, show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at h
  have hchi2 : chi2 (necklaceDenom 1) (2 / 3 : ℂ) (3 / 4 : ℂ) = -7 / 54 := by
    have h := chi2_necklaceDenom hℓ
    rw [hp4, hq4] at h
    push_cast at h
    rw [h]
    norm_num
  refine ⟨hsmc, changeVarX_self _ _ _, ?_⟩
  rw [hchi2]
  norm_num

/-! ### 5. Erratum 5 (`lem:uInt`, line 316) -/

/-- The expression printed in `\label{lem:uInt}` (line 316 of `FPSAC-Logarithmic-arXiv.tex`),
which omits the exponent `^ k` on `Complex.log (-1 / (p * partialX H p q))`. -/
noncomputable def errCoeffPrintedL316 (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    (β.choose j : ℂ) * (j.choose k : ℂ) *
      Complex.log (-1 / (p * partialX H p q)) *
      Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α

/-- Unfolding formula for `errCoeffPrintedL316`. -/
theorem errCoeffPrintedL316_def :
    errCoeffPrintedL316 = fun (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) ↦
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          Complex.log (-1 / (p * partialX H p q)) *
          Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by
  rfl

/-- Application formula for `errCoeffPrintedL316`. -/
@[simp]
theorem errCoeffPrintedL316_apply (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) :
    errCoeffPrintedL316 H p q α β j =
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          Complex.log (-1 / (p * partialX H p q)) *
          Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by
  rfl

/-- **Erratum 5 (`lem:uInt`, line 316 of `FPSAC-Logarithmic-arXiv.tex`)**: on the genuine
`SmoothMinimalCritical` instance `H = necklaceDenom 1` at `ℓ = 3` (`p = 1 / 2`, `q = 2`), omitting
the exponent `^ k` on `log(-1 / (p H_x(p, q)))` changes `errCoeff` at `α = 1, β = 1, j = 1`. -/
theorem erratum_lem_uInt_missing_log_power :
    SmoothMinimalCritical (necklaceDenom 1) (1 / 2) 2 3 1 3 ∧
      errCoeffPrintedL316 (necklaceDenom 1) (1 / 2 : ℂ) (2 : ℂ) 1 1 1 ≠
        errCoeff (necklaceDenom 1) (1 / 2 : ℂ) (2 : ℂ) 1 1 1 := by
  have hℓ : (2 : ℝ) < 3 := by norm_num
  have hp3 : necklaceCritP 3 = 1 / 2 := by simp [necklaceCritP_apply]; norm_num
  have hq3 : necklaceCritQ 3 = 2 := by simp [necklaceCritQ_apply]; norm_num
  have hsmc : SmoothMinimalCritical (necklaceDenom 1) (1 / 2) 2 3 1 3 := by
    have h := smoothMinimalCritical_necklaceDenom hℓ
    rwa [hp3, hq3, show (2 : ℝ) + 1 = 3 by norm_num] at h
  have hpartialX : partialX (necklaceDenom 1) (1 / 2 : ℂ) (2 : ℂ) = -3 := by
    rw [partialX_apply, show (fun z : ℂ ↦ necklaceDenom 1 z 2) = fun z ↦ 1 - z - 2 * z ^ 2 by
      funext z; simp [necklaceDenom_apply]]
    have hd : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z - 2 * z ^ 2) (-1 - 2 * (2 * (1 / 2 : ℂ)))
        (1 / 2 : ℂ) := by
      convert ((hasDerivAt_const (1 / 2 : ℂ) (1 : ℂ)).fun_sub
        (hasDerivAt_id' (1 / 2 : ℂ))).fun_sub ((hasDerivAt_pow 2 (1 / 2 : ℂ)).const_mul (2 : ℂ))
        using 1
      norm_num
    rw [hd.deriv]
    norm_num
  have hinv_gamma : deriv (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) 1 =
      (Real.eulerMascheroniConstant : ℂ) := by
    have hd := (Complex.hasDerivAt_Gamma_one.inv (by simp [Complex.Gamma_one])).deriv
    rw [Pi.inv_def] at hd
    simpa [Complex.Gamma_one] using hd
  have hdiff : errCoeff (necklaceDenom 1) (1 / 2 : ℂ) (2 : ℂ) 1 1 1 -
      errCoeffPrintedL316 (necklaceDenom 1) (1 / 2 : ℂ) (2 : ℂ) 1 1 1 =
      (1 - Complex.log (2 / 3 : ℂ)) * (Real.eulerMascheroniConstant : ℂ) := by
    simp only [errCoeff_apply, errCoeffPrintedL316_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.sub_zero,
      Nat.sub_self, Nat.cast_one, pow_zero, pow_one, Complex.Gamma_one, iteratedDeriv_zero,
      iteratedDeriv_one, inv_one, mul_one, one_mul, hinv_gamma, hpartialX]
    rw [show -1 / ((1 / 2 : ℂ) * -3) = (2 / 3 : ℂ) by norm_num]
    ring
  have hlog_ne : 1 - Complex.log (2 / 3 : ℂ) ≠ 0 := by
    have hlog_real : Complex.log (2 / 3 : ℂ) = ((Real.log (2 / 3) : ℝ) : ℂ) := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    intro h0
    have heq : (1 : ℝ) = Real.log (2 / 3) := Complex.ofReal_injective (by
      rw [← hlog_real]; exact sub_eq_zero.mp h0)
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  have hgamma_ne : (Real.eulerMascheroniConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  refine ⟨hsmc, fun hbad ↦ mul_ne_zero hlog_ne hgamma_ne ?_⟩
  rw [← hdiff, hbad, sub_self]

end Papers.arxiv_2405_08133
