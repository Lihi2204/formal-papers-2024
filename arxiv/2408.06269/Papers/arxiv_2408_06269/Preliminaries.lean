module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.RadialProfile
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma
public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Preliminaries, Lambert W Expansions, and Gaussian Tail Inversion

This module develops the asymptotic toolkit from Section 4.1 (`Preliminaries`) of Fahs,
Abou-Faycal, and Issa (`arXiv:2408.06269v1`), together with Lambert $W$ branch asymptotics and
Gaussian $Q / Q^{-1}$ tail identities used in `OperatingRegimes`, `LemmaAsymptotics`,
`BayesianTheorem`, and `NeymanPearsonTheorem`:

1. **Gamma and threshold Stirling asymptotics**: continuous Stirling limits for `Real.Gamma`,
   Gamma ratios `Γ((n + 1) / 2) / Γ(n / 2) ~ √(n / 2)`, Laplace prefactor convergence, and
   `etaMax` / `etaZero` tails (`\eqref{eq:fmaxtail}`, `\eqref{eq:limfmax}`).
2. **Lambert $W$ branch asymptotics**: limits of $W_0(z) / z$ at $0$, $W_{-1}(z) / \ln(-z)$ at
   $0^-$, and square-root expansions near the branch point $-e^{-1}$ from the right.
3. **Gaussian $Q$-function tails and inverse $Q^{-1}$**: definition `invGaussianQ`, exact
   inversion `gaussianQ (invGaussianQ p) = p`, sequential convergence via `invGaussianQ`, and
   Mills' ratio tails as $x \to \pm \infty$.

## Main declarations

* `Papers.«arxiv-2408.06269».tendsto_nat_div_add_one`,
  `Papers.«arxiv-2408.06269».tendsto_Gamma_div_stirling`,
  `Papers.«arxiv-2408.06269».tendsto_Gamma_half_add_one_div_Gamma_half_div_sqrt`,
  `Papers.«arxiv-2408.06269».tendsto_laplace_prefactor`,
  `Papers.«arxiv-2408.06269».tendsto_etaMax_div_sqrt`,
  `Papers.«arxiv-2408.06269».tendsto_etaMax_atTop`,
  `Papers.«arxiv-2408.06269».tendsto_etaMax_rpow`,
  `Papers.«arxiv-2408.06269».tendsto_etaZero_rpow_mul`,
  `Papers.«arxiv-2408.06269».tendsto_etaZero_nhds_zero`: Stirling and threshold asymptotics.
* `Papers.«arxiv-2408.06269».lambertWNeg_eq_lambertWLower`,
  `Papers.«arxiv-2408.06269».tendsto_lambertW_div_id_nhds_zero`,
  `Papers.«arxiv-2408.06269».tendsto_lambertWNeg_div_log_neg_nhdsLT_zero`,
  `Papers.«arxiv-2408.06269».tendsto_lambertW_add_one_div_sqrt`,
  `Papers.«arxiv-2408.06269».tendsto_neg_one_sub_lambertWNeg_div_sqrt`: Lambert $W$ asymptotics.
* `Papers.«arxiv-2408.06269».invGaussianQ`,
  `Papers.«arxiv-2408.06269».gaussianQ_invGaussianQ`,
  `Papers.«arxiv-2408.06269».invGaussianQ_pos`,
  `Papers.«arxiv-2408.06269».tendsto_of_tendsto_gaussianQ`,
  `Papers.«arxiv-2408.06269».tendsto_gaussianQ_div_mills_atTop`,
  `Papers.«arxiv-2408.06269».tendsto_one_sub_gaussianQ_div_mills_atBot`: Gaussian tail inversion
  and Mills' ratio asymptotics.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.1 (`Preliminaries`), Eq. `\eqref{eq:fmaxtail}` and Eq. `\eqref{eq:limfmax}`.
  - Section 4.2 (`\label{sec:or}`) and Section 4.3 (`\label{lem:asymptotics}`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

/-- Ratio limit `n / (n + 1) → 1` as `n → ∞`. -/
lemma tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine h1.congr fun n ↦ ?_
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-! ### Gamma and threshold Stirling asymptotics -/

/-- Continuous Stirling asymptotic: `Γ(t) / (√(2π) t^{t - 1/2} e^{-t}) → 1` as `t → ∞`. -/
theorem tendsto_Gamma_div_stirling :
    Tendsto (fun t : ℝ ↦
      Real.Gamma t / (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)))
      atTop (𝓝 1) := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (1 / (12 * t))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 / (12 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : 0 < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) := by positivity
    exact (one_lt_div hden).mpr (Real.sqrt_two_pi_mul_rpow_lt_Gamma ht) |>.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : 0 < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) := by positivity
    exact (div_lt_iff₀ hden).mpr (by
      rw [mul_comm]
      exact Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht) |>.le

/-- Stirling ratio limit `(Γ((n + 1) / 2) / Γ(n / 2)) / √(n / 2) → 1`. -/
theorem tendsto_Gamma_half_add_one_div_Gamma_half_div_sqrt :
    Tendsto (fun n : ℕ ↦
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) / Real.sqrt ((n : ℝ) / 2))
      atTop (𝓝 1) := by
  let S : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)
  have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two
  have h1 := tendsto_Gamma_div_stirling.comp
    (hhalf.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  have h2 : Tendsto (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) / 2) / S ((n : ℝ) / 2))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (tendsto_Gamma_div_stirling.comp hhalf).inv₀ one_ne_zero
  have hlog : Tendsto (fun x : ℝ ↦ x * Real.log (1 + 1 / (2 * x))) atTop (𝓝 (1 / 2)) := by
    have hlo : Tendsto (fun x : ℝ ↦ 1 / (2 * (1 + 1 / (2 * x)))) atTop (𝓝 (1 / 2)) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 / (2 * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
      have h10 : Tendsto (fun x : ℝ ↦ 1 + 1 / (2 * x)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      have h20 : Tendsto (fun x : ℝ ↦ 2 * (1 + 1 / (2 * x))) atTop (𝓝 2) := by
        simpa only [mul_one] using (tendsto_const_nhds (x := (2 : ℝ))).mul h10
      simpa only [one_div] using h20.inv₀ two_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1u : 0 < 1 + 1 / (2 * x) := by positivity
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
      rw [Real.log_inv] at hlog_inv
      have hsub : 1 / (2 * x) / (1 + 1 / (2 * x)) ≤ Real.log (1 + 1 / (2 * x)) := by
        have hid : 1 - (1 + 1 / (2 * x))⁻¹ = 1 / (2 * x) / (1 + 1 / (2 * x)) := by
          field_simp [h1u.ne']; ring
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub hx.le)
      field_simp [hx.ne', h1u.ne']; rfl
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlog_le : Real.log (1 + 1 / (2 * x)) ≤ 1 / (2 * x) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * x))]
      exact (mul_le_mul_of_nonneg_left hlog_le hx.le).trans_eq (by field_simp [hx.ne'])
  have hS : Tendsto (fun x : ℝ ↦ S (x + 1 / 2) / (S x * Real.sqrt x)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (x * Real.log (1 + 1 / (2 * x)) - 1 / 2))
        atTop (𝓝 1) := by
      have hsub0 : Tendsto (fun x : ℝ ↦ x * Real.log (1 + 1 / (2 * x)) - 1 / 2) atTop (𝓝 0) := by
        simpa only [sub_self] using hlog.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hsub0
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx1 : 0 < x + 1 / 2 := by positivity
    have hpow_x : x ^ (x - 1 / 2) * Real.sqrt x = x ^ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; ring_nf
    have hratio : (x + 1 / 2) ^ x / x ^ x = Real.exp (x * Real.log (1 + 1 / (2 * x))) := by
      rw [← Real.div_rpow hx1.le hx.le, Real.rpow_def_of_pos (div_pos hx1 hx), mul_comm]
      congr 2; field_simp [hx.ne']
    have hexp_sub : Real.exp (-(x + 1 / 2)) / Real.exp (-x) = Real.exp (-1 / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [S]
    rw [show x + 1 / 2 - 1 / 2 = x by ring, show Real.sqrt (2 * Real.pi) * (x + 1 / 2) ^ x *
        Real.exp (-(x + 1 / 2)) /
          (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x) * Real.sqrt x) =
        ((x + 1 / 2) ^ x / (x ^ (x - 1 / 2) * Real.sqrt x)) *
          (Real.exp (-(x + 1 / 2)) / Real.exp (-x)) by
        field_simp [hpi_ne, Real.exp_ne_zero _, (Real.sqrt_pos.mpr hx).ne'],
      hpow_x, hexp_sub, hratio, ← Real.exp_add]
    congr 1; ring
  have hprod := (h1.mul h2).mul (hS.comp hhalf)
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hS1 : S ((n : ℝ) / 2 + 1 / 2) ≠ 0 := by dsimp [S]; positivity
  have hS2 : S ((n : ℝ) / 2) ≠ 0 := by dsimp [S]; positivity
  dsimp only [Function.comp_def]
  rw [show ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 by ring]
  change (Real.Gamma ((n : ℝ) / 2 + 1 / 2) / S ((n : ℝ) / 2 + 1 / 2)) *
      (Real.Gamma ((n : ℝ) / 2) / S ((n : ℝ) / 2))⁻¹ *
      (S ((n : ℝ) / 2 + 1 / 2) / (S ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2))) =
    (Real.Gamma ((n : ℝ) / 2 + 1 / 2) / Real.Gamma ((n : ℝ) / 2)) / Real.sqrt ((n : ℝ) / 2)
  field_simp [hS1, hS2, (Real.Gamma_pos_of_pos hnr).ne', (Real.sqrt_pos.mpr hnr).ne']
  exact div_self (by dsimp [S]; positivity)

/-- Laplace prefactor limit:
`(((n / 2 - 1)^(n / 2)) / Γ(n / 2)) e^{-(n/2 - 1)} √(4π / (n - 2)) → 1`. -/
theorem tendsto_laplace_prefactor :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.exp (-((n : ℝ) / 2 - 1)) * Real.sqrt (4 * Real.pi / ((n : ℝ) - 2)))
      atTop (𝓝 1) := by
  have ht_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2 - 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds
  have hS_inv : Tendsto (fun n : ℕ ↦
      (Real.Gamma ((n : ℝ) / 2 - 1) /
        (Real.sqrt (2 * Real.pi) * ((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2 - 1 - 1 / 2) *
          Real.exp (-((n : ℝ) / 2 - 1))))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_Gamma_div_stirling.comp ht_lim).inv₀ one_ne_zero
  refine hS_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) / 2 - 1
  have ht : 0 < t := by dsimp [t]; linarith
  have hGn : Real.Gamma ((n : ℝ) / 2) = t * Real.Gamma t := by
    rw [show (n : ℝ) / 2 = t + 1 by dsimp [t]; ring, Real.Gamma_add_one ht.ne']
  have hpow : t ^ ((n : ℝ) / 2) = t ^ t * t := by
    rw [show (n : ℝ) / 2 = t + 1 by dsimp [t]; ring, Real.rpow_add_one ht.ne']
  have hsqrt : Real.sqrt (4 * Real.pi / ((n : ℝ) - 2)) =
      Real.sqrt (2 * Real.pi) * t ^ (-1 / 2 : ℝ) := by
    have hdiv : 4 * Real.pi / ((n : ℝ) - 2) = (2 * Real.pi) * t⁻¹ := by
      dsimp [t]; field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow t⁻¹, Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, ← neg_div]
  have htr : t ^ (t - 1 / 2) = t ^ t * t ^ (-1 / 2 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, neg_div]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hGn, hpow, hsqrt, inv_div, htr]
  field_simp [ht.ne', (Real.Gamma_pos_of_pos ht).ne', hpi, Real.exp_ne_zero _]

private theorem etaMax_div_sqrt_eq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hn : 1 ≤ n) :
    etaMax n ξ / (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt n) =
      (Real.sqrt (2 * Real.pi) * (((n : ℝ) + 1) / 2) ^ ((((n : ℝ) + 1) / 2) - 1 / 2) *
          Real.exp (-(((n : ℝ) + 1) / 2)) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        (Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ)) := by
  set u : ℝ := ((n : ℝ) + 1) / 2
  have hu : 0 < u := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow : (u * ξ ^ 2 * Real.exp (-1)) ^ u =
      u ^ u * ξ ^ ((n : ℝ) + 1) * Real.exp (-u) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), Real.mul_rpow hu.le (sq_nonneg ξ),
      ← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ.le, ← Real.exp_mul]
    rw [Nat.cast_ofNat, show (2 : ℝ) * u = (n : ℝ) + 1 by dsimp [u]; ring, neg_one_mul]
  have hxi_pow : ξ ^ ((n : ℝ) + 1) / ξ ^ n = ξ := by
    rw [Real.rpow_add_one hξ.ne', Real.rpow_natCast,
      mul_div_cancel_left₀ _ (pow_ne_zero n hξ.ne')]
  have hu_pow : u ^ u = u ^ (u - 1 / 2) * Real.sqrt u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu, sub_add_cancel]
  have hsqrt_u : 2 * Real.sqrt Real.pi * Real.sqrt u =
      Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt Real.pi * Real.sqrt u),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) + 1))]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp [u]; ring
  rw [etaMax_apply, etaZero_apply]
  change Real.exp (1 / ξ ^ 2) * (u * ξ ^ 2 * Real.exp (-1)) ^ u *
      (Real.sqrt Real.pi / (Real.Gamma u * ξ ^ n)) /
      (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt n) = _
  rw [hrpow]
  calc
    Real.exp (1 / ξ ^ 2) * (u ^ u * ξ ^ ((n : ℝ) + 1) * Real.exp (-u)) *
        (Real.sqrt Real.pi / (Real.Gamma u * ξ ^ n)) /
        (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt n)
      = (ξ ^ ((n : ℝ) + 1) / ξ ^ n) / ξ *
          (2 * Real.sqrt Real.pi * u ^ u * Real.exp (-u) / (Real.Gamma u * Real.sqrt n)) := by
        field_simp [Real.exp_ne_zero _, hξ.ne', (Real.Gamma_pos_of_pos hu).ne',
          (Real.sqrt_pos.mpr hn_pos).ne', pow_ne_zero n hξ.ne']
    _ = (2 * Real.sqrt Real.pi * Real.sqrt u) * u ^ (u - 1 / 2) * Real.exp (-u) /
          (Real.Gamma u * Real.sqrt n) := by
        rw [hxi_pow, div_self hξ.ne', one_mul, hu_pow]; ring
    _ = _ := by rw [hsqrt_u]; ring

/-- Asymptotic tail of `etaMax` (`\eqref{eq:fmaxtail}`):
`etaMax n ξ / (exp(1 / ξ²) * (ξ / 2) * √n) → 1`. -/
theorem tendsto_etaMax_div_sqrt {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦
      etaMax n ξ / (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt n)) atTop (𝓝 1) := by
  have hu_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
  have hst : Tendsto (fun n : ℕ ↦
      Real.sqrt (2 * Real.pi) * (((n : ℝ) + 1) / 2) ^ ((((n : ℝ) + 1) / 2) - 1 / 2) *
        Real.exp (-(((n : ℝ) + 1) / 2)) / Real.Gamma (((n : ℝ) + 1) / 2)) atTop (𝓝 1) := by
    simpa using (tendsto_Gamma_div_stirling.comp hu_lim).inv₀ one_ne_zero
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hinv : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hadd
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [← Real.sqrt_div (by positivity), hdiv]
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.sqrt (2 * Real.pi) * (((n : ℝ) + 1) / 2) ^ ((((n : ℝ) + 1) / 2) - 1 / 2) *
          Real.exp (-(((n : ℝ) + 1) / 2)) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        (Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one] using hst.mul hsq
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (etaMax_div_sqrt_eq n hξ hn).symm

/-- Divergence `etaMax n ξ → +∞` as `n → ∞`. -/
theorem tendsto_etaMax_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ etaMax n ξ) atTop atTop := by
  have hc : 0 < Real.exp (1 / ξ ^ 2) * (ξ / 2) := by positivity
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  refine ((tendsto_etaMax_div_sqrt hξ).pos_mul_atTop zero_lt_one hsqrt).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_mul_cancel₀ _ (by positivity)

/-- Root asymptotic `(etaMax n ξ)^(2 / (n + 1)) → 1` (`\eqref{eq:limfmax}`). -/
theorem tendsto_etaMax_rpow {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ (etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  let c : ℝ := Real.exp (1 / ξ ^ 2) * (ξ / 2)
  have hc : 0 < c := by positivity
  have hlog_q : Tendsto (fun n : ℕ ↦ Real.log (etaMax n ξ / (c * Real.sqrt n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_etaMax_div_sqrt hξ)
  have hq : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hln : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (hln.mul tendsto_nat_div_add_one).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp [hn_pos.ne'])
  have hexp_arg : Tendsto (fun n : ℕ ↦
      (2 : ℝ) / ((n : ℝ) + 1) * Real.log (etaMax n ξ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        (2 : ℝ) / ((n : ℝ) + 1) *
          (Real.log (etaMax n ξ / (c * Real.sqrt n)) + Real.log c) +
          Real.log (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (hq.mul (hlog_q.add tendsto_const_nhds)).add hlog_n
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_pos : 0 < etaMax n ξ := etaMax_pos n hξ
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hdiv : etaMax n ξ = (etaMax n ξ / (c * Real.sqrt n)) * (c * Real.sqrt n) := by
      field_simp [hc.ne', hsq_pos.ne']
    nth_rw 2 [hdiv]
    rw [Real.log_mul (div_pos hm_pos (mul_pos hc hsq_pos)).ne' (mul_pos hc hsq_pos).ne',
      Real.log_mul hc.ne' hsq_pos.ne', Real.log_sqrt hn_pos.le]
    ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hexp_arg
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (etaMax_pos n hξ), mul_comm]

/-- Scaled limit `(etaZero n ξ)^(2 / (n + 1)) * n → 2e / ξ²` (`\eqref{eq:limfmax}`). -/
theorem tendsto_etaZero_rpow_mul {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ (etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * (n : ℝ))
      atTop (𝓝 (2 * Real.exp 1 / ξ ^ 2)) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -2 / (((n : ℝ) + 1) * ξ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (sq_pos_of_pos hξ))
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  have hprod := (((tendsto_etaMax_rpow hξ).mul hexp_lim).mul tendsto_nat_div_add_one).mul
    (tendsto_const_nhds (x := 2 * Real.exp 1 / ξ ^ 2))
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  set p : ℝ := ((n : ℝ) + 1) / 2
  set q : ℝ := (2 : ℝ) / ((n : ℝ) + 1)
  have hpq : p * q = 1 := by dsimp [p, q]; field_simp
  set b : ℝ := p * ξ ^ 2 * Real.exp (-1)
  have hb : 0 < b := by dsimp [b, p]; positivity
  have hm_eq : (etaMax n ξ) ^ q =
      Real.exp (2 / (((n : ℝ) + 1) * ξ ^ 2)) * b * (etaZero n ξ) ^ q := by
    rw [etaMax_apply]
    change (Real.exp (1 / ξ ^ 2) * b ^ p * etaZero n ξ) ^ q = _
    rw [Real.mul_rpow (by positivity) (etaZero_pos n hξ).le,
      Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.exp_mul, ← Real.rpow_mul hb.le,
      hpq, Real.rpow_one]
    congr 2; dsimp [q]; field_simp [hξ.ne']
  have hzero : (etaZero n ξ) ^ q =
      (etaMax n ξ) ^ q * Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) * b⁻¹ := by
    have hexp_inv : Real.exp (2 / (((n : ℝ) + 1) * ξ ^ 2)) *
        Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) = 1 := by
      rw [← Real.exp_add, show 2 / (((n : ℝ) + 1) * ξ ^ 2) + -2 / (((n : ℝ) + 1) * ξ ^ 2) = 0 by
        ring, Real.exp_zero]
    rw [hm_eq]
    symm
    calc
      Real.exp (2 / (((n : ℝ) + 1) * ξ ^ 2)) * b * (etaZero n ξ) ^ q *
          Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) * b⁻¹
        = (Real.exp (2 / (((n : ℝ) + 1) * ξ ^ 2)) *
            Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2))) * (b * b⁻¹) * (etaZero n ξ) ^ q := by ring
      _ = (etaZero n ξ) ^ q := by rw [hexp_inv, mul_inv_cancel₀ hb.ne', one_mul, one_mul]
  have hbinv : b⁻¹ * (n : ℝ) = ((n : ℝ) / ((n : ℝ) + 1)) * (2 * Real.exp 1 / ξ ^ 2) := by
    dsimp [b, p]; rw [← one_div, Real.exp_neg]; field_simp [hξ.ne']
  rw [hzero, mul_assoc _ b⁻¹ _, hbinv]
  ring

/-- Decay `etaZero n ξ → 0` as `n → ∞`. -/
theorem tendsto_etaZero_nhds_zero {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ etaZero n ξ) atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun n : ℕ ↦ (etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine ((tendsto_etaZero_rpow_mul hξ).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_div_cancel_right₀ _ hn_pos.ne'
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (((n : ℝ) + 1) / 2)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -Real.log 2 * (((n : ℝ) + 1) / 2)) atTop atBot :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
        zero_lt_two).const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.log_pos one_lt_two))
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_div one_ne_zero two_ne_zero, Real.log_one,
      zero_sub]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ (etaZero_pos n hξ).le) ?_ hhalf
  filter_upwards [hrpow0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn
  calc
    etaZero n ξ = ((etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_mul (etaZero_pos n hξ).le,
        show ((2 : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2) = 1 by field_simp, Real.rpow_one]
    _ ≤ (1 / 2 : ℝ) ^ (((n : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (etaZero_pos n hξ).le _) hn (by positivity)

/-! ### Lambert W branch asymptotics -/

/-- Definitional bridge equating `Real.lambertWNeg` (`LambertWBranches`) and `Real.lambertWLower`
(`LambertLower`). -/
theorem lambertWNeg_eq_lambertWLower : Real.lambertWNeg = Real.lambertWLower := by
  funext x; rw [Real.lambertWNeg_def, Real.lambertWLower_def]

/-- Principal branch ratio `W₀(z) / z → 1` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_lambertW_div_id_nhds_zero :
    Tendsto (fun z : ℝ ↦ Real.lambertW z / z) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt Real.lambertW 0 :=
    Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1)])
  have hcont0 : Tendsto (fun z : ℝ ↦ -Real.lambertW z) (𝓝 0) (𝓝 0) := by
    simpa only [Real.lambertW_zero, neg_zero] using hcont.tendsto.neg
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-Real.lambertW z)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      ((Real.continuous_exp.tendsto 0).comp hcont0).mono_left nhdsWithin_le_nhds
  refine hexp.congr' ?_
  have hmem : Ioi (-Real.exp (-1)) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr (Real.exp_pos (-1))))
  filter_upwards [hmem, self_mem_nhdsWithin] with z hz hzne
  have hmul := Real.lambertW_mul_exp (le_of_lt hz)
  rw [Real.exp_neg, eq_div_iff hzne]
  calc
    (Real.exp (Real.lambertW z))⁻¹ * z
        = (Real.exp (Real.lambertW z))⁻¹ * (Real.lambertW z * Real.exp (Real.lambertW z)) := by
      rw [hmul]
    _ = Real.lambertW z := by field_simp [Real.exp_ne_zero _]

/-- Lower branch logarithmic asymptotic `W₋₁(z) / ln(-z) → 1` as `z → 0⁻`. -/
theorem tendsto_lambertWNeg_div_log_neg_nhdsLT_zero :
    Tendsto (fun z : ℝ ↦ Real.lambertWNeg z / Real.log (-z)) (𝓝[<] 0) (𝓝 1) := by
  rw [lambertWNeg_eq_lambertWLower]
  exact Real.tendsto_lambertWLower_div_log_neg_nhdsLT_zero

private lemma tendsto_branch_div_sqrt_of_tendsto {f : ℝ → ℝ} {c : ℝ} (hc : c ^ 2 = 1)
    (hf_lim : Tendsto f (𝓝[>] (-Real.exp (-1))) (𝓝 (-1)))
    (hf_pos : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)), 0 < c * (f z + 1))
    (hf_eq : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)), f z * Real.exp (f z) = z) :
    Tendsto (fun z : ℝ ↦
      c * (f z + 1) / Real.sqrt (2 * (Real.exp 1 * z + 1)))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
  have hu_lim : Tendsto (fun z : ℝ ↦ c * (f z + 1)) (𝓝[>] (-Real.exp (-1))) (𝓝 0) := by
    simpa only [neg_add_cancel, mul_zero] using
      (tendsto_const_nhds (x := c)).mul (hf_lim.add (tendsto_const_nhds (x := (1 : ℝ))))
  have hcu_lim : Tendsto (fun z : ℝ ↦ c * (c * (f z + 1)))
      (𝓝[>] (-Real.exp (-1))) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul hu_lim
  have hexp_lim : Tendsto (fun z : ℝ ↦ Real.exp (c * (c * (f z + 1))))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hcu_lim
  have hmax_arg : Tendsto (fun z : ℝ ↦ max 1 (Real.exp (c * (c * (f z + 1)))))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hexp_lim
  have hmax_lim : Tendsto (fun z : ℝ ↦ Real.sqrt (max 1 (Real.exp (c * (c * (f z + 1))))))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hmax_arg
  have hlo : Tendsto (fun z : ℝ ↦ (Real.sqrt (max 1 (Real.exp (c * (c * (f z + 1))))))⁻¹)
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [inv_one] using hmax_lim.inv₀ one_ne_zero
  have hmin_arg : Tendsto (fun z : ℝ ↦ min 1 (Real.exp (c * (c * (f z + 1)))))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hexp_lim
  have hmin_lim : Tendsto (fun z : ℝ ↦ Real.sqrt (min 1 (Real.exp (c * (c * (f z + 1))))))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hmin_arg
  have hhi : Tendsto (fun z : ℝ ↦ (Real.sqrt (min 1 (Real.exp (c * (c * (f z + 1))))))⁻¹)
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
    simpa only [inv_one] using hmin_lim.inv₀ one_ne_zero
  have hbounds : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)),
      (Real.sqrt (max 1 (Real.exp (c * (c * (f z + 1))))))⁻¹ ≤
        c * (f z + 1) / Real.sqrt (2 * (Real.exp 1 * z + 1)) ∧
      c * (f z + 1) / Real.sqrt (2 * (Real.exp 1 * z + 1)) ≤
        (Real.sqrt (min 1 (Real.exp (c * (c * (f z + 1))))))⁻¹ := by
    filter_upwards [hf_pos, hf_eq] with z hupos hfz
    set u : ℝ := c * (f z + 1)
    have hcu : c * u = f z + 1 := by dsimp [u]; rw [← mul_assoc, ← sq, hc, one_mul]
    have hfz_eq : f z = c * u - 1 := by linarith
    have hez : Real.exp 1 * z + 1 = (c * u - 1) * Real.exp (c * u) + 1 := by
      rw [← hfz, hfz_eq]
      have hexp_add : Real.exp 1 * Real.exp (c * u - 1) = Real.exp (c * u) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (c * u - 1) * hexp_add
    have hint : ∫ s in (0 : ℝ)..u, s * Real.exp (c * s) = (c * u - 1) * Real.exp (c * u) + 1 := by
      let F : ℝ → ℝ := fun s ↦ (c * s - 1) * Real.exp (c * s) + 1
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt F (s * Real.exp (c * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * t - 1) c s := by
          simpa using ((hasDerivAt_id s).const_mul c).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
        refine ((h1.mul h2).add_const 1).congr_deriv ?_
        linear_combination s * Real.exp (c * s) * hc
      have hcont : Continuous (fun s : ℝ ↦ s * Real.exp (c * s)) :=
        continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 u)
    have hs_int : ∫ s in (0 : ℝ)..u, s = u ^ 2 / 2 := by simp
    have hcont_f : Continuous (fun s : ℝ ↦ s * Real.exp (c * s)) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hmin_le :
        ∀ s ∈ Icc (0 : ℝ) u, min 1 (Real.exp (c * u)) ≤ Real.exp (c * s) := fun s hs ↦ by
      rcases le_total 0 c with hc0 | hc0
      · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hc0 hs.1))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 hc0))
    have hle_max :
        ∀ s ∈ Icc (0 : ℝ) u, Real.exp (c * s) ≤ max 1 (Real.exp (c * u)) := fun s hs ↦ by
      rcases le_total 0 c with hc0 | hc0
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc0)).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc0 hs.1)).trans
          (le_max_left _ _)
    have hlow : min 1 (Real.exp (c * u)) * (u ^ 2 / 2) ≤ (c * u - 1) * Real.exp (c * u) + 1 := by
      rw [← hint, ← hs_int, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hupos.le
        ((continuous_id.const_mul _).intervalIntegrable 0 u) (hcont_f.intervalIntegrable 0 u)
        fun s hs ↦ by
          rw [mul_comm (min 1 (Real.exp (c * u))) s]
          exact mul_le_mul_of_nonneg_left (hmin_le s hs) hs.1
    have hupp : (c * u - 1) * Real.exp (c * u) + 1 ≤ max 1 (Real.exp (c * u)) * (u ^ 2 / 2) := by
      rw [← hint, ← hs_int, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hupos.le
        (hcont_f.intervalIntegrable 0 u) ((continuous_id.const_mul _).intervalIntegrable 0 u)
        fun s hs ↦ by
          rw [mul_comm (max 1 (Real.exp (c * u))) s]
          exact mul_le_mul_of_nonneg_left (hle_max s hs) hs.1
    have hmin_pos : 0 < min 1 (Real.exp (c * u)) := lt_min zero_lt_one (Real.exp_pos _)
    have hmax_pos : 0 < max 1 (Real.exp (c * u)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsq_lo : Real.sqrt (min 1 (Real.exp (c * u))) * u ≤
        Real.sqrt (2 * (Real.exp 1 * z + 1)) := by
      calc
        Real.sqrt (min 1 (Real.exp (c * u))) * u
            = Real.sqrt (min 1 (Real.exp (c * u)) * u ^ 2) := by
          rw [Real.sqrt_mul hmin_pos.le, Real.sqrt_sq hupos.le]
        _ ≤ Real.sqrt (2 * (Real.exp 1 * z + 1)) :=
          Real.sqrt_le_sqrt (by rw [hez]; linarith)
    have hsq_hi : Real.sqrt (2 * (Real.exp 1 * z + 1)) ≤
        Real.sqrt (max 1 (Real.exp (c * u))) * u := by
      calc
        Real.sqrt (2 * (Real.exp 1 * z + 1))
            ≤ Real.sqrt (max 1 (Real.exp (c * u)) * u ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hez]; linarith)
        _ = Real.sqrt (max 1 (Real.exp (c * u))) * u := by
          rw [Real.sqrt_mul hmax_pos.le, Real.sqrt_sq hupos.le]
    have hrad_pos : 0 < Real.sqrt (2 * (Real.exp 1 * z + 1)) :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hmin_pos) hupos) hsq_lo
    have hsm_pos : 0 < Real.sqrt (min 1 (Real.exp (c * u))) := Real.sqrt_pos.mpr hmin_pos
    have hsM_pos : 0 < Real.sqrt (max 1 (Real.exp (c * u))) := Real.sqrt_pos.mpr hmax_pos
    exact ⟨(le_div_iff₀ hrad_pos).mpr ((inv_mul_le_iff₀ hsM_pos).mpr hsq_hi),
      (div_le_iff₀ hrad_pos).mpr ((le_inv_mul_iff₀ hsm_pos).mpr hsq_lo)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Branch-point expansion `(W₀(z) + 1) / √(2(ez + 1)) → 1` as `z → (-e⁻¹)⁺`. -/
theorem tendsto_lambertW_add_one_div_sqrt :
    Tendsto (fun z : ℝ ↦ (Real.lambertW z + 1) / Real.sqrt (2 * (Real.exp 1 * z + 1)))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
  have hlim : Tendsto Real.lambertW (𝓝[>] (-Real.exp (-1))) (𝓝 (-1)) := by
    have hc := (Real.continuousOn_lambertW (-Real.exp (-1)) self_mem_Ici).mono Ioi_subset_Ici_self
    simpa [Real.lambertW_neg_exp_neg_one] using hc.tendsto
  have hpos : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)), 0 < (1 : ℝ) * (Real.lambertW z + 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz; linarith [Real.lambertW_neg_one_lt hz]
  have heq : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)), Real.lambertW z * Real.exp (Real.lambertW z) = z := by
    filter_upwards [self_mem_nhdsWithin] with z hz; exact Real.lambertW_mul_exp hz.le
  simpa using tendsto_branch_div_sqrt_of_tendsto (one_pow 2) hlim hpos heq

/-- Branch-point expansion `(-1 - W₋₁(z)) / √(2(ez + 1)) → 1` as `z → (-e⁻¹)⁺`. -/
theorem tendsto_neg_one_sub_lambertWNeg_div_sqrt :
    Tendsto (fun z : ℝ ↦ (-1 - Real.lambertWNeg z) / Real.sqrt (2 * (Real.exp 1 * z + 1)))
      (𝓝[>] (-Real.exp (-1))) (𝓝 1) := by
  have hIoo : Ioo (-Real.exp (-1)) 0 ∈ 𝓝[>] (-Real.exp (-1)) :=
    Ioo_mem_nhdsGT (neg_lt_zero.mpr (Real.exp_pos (-1)))
  have hlim : Tendsto Real.lambertWNeg (𝓝[>] (-Real.exp (-1))) (𝓝 (-1)) := by
    have hc := (Real.continuousOn_lambertWNeg (-Real.exp (-1))
      ⟨le_rfl, neg_lt_zero.mpr (Real.exp_pos (-1))⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo Ioo_subset_Ico_self))
    simpa [Real.lambertWNeg_neg_exp_neg_one] using hc
  have hpos : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)), 0 < (-1 : ℝ) * (Real.lambertWNeg z + 1) := by
    filter_upwards [hIoo] with z hz; linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  have heq : ∀ᶠ z in 𝓝[>] (-Real.exp (-1)),
      Real.lambertWNeg z * Real.exp (Real.lambertWNeg z) = z := by
    filter_upwards [hIoo] with z hz; exact Real.lambertWNeg_mul_exp hz.1.le hz.2
  refine (tendsto_branch_div_sqrt_of_tendsto (neg_one_sq : (-1 : ℝ) ^ 2 = 1) hlim hpos heq).congr
    fun z ↦ by ring_nf

/-! ### Gaussian Q-function tails and inverse Q⁻¹ -/

/-- Inverse Gaussian upper-tail function `Q⁻¹(p) = -quantile(N(0, 1), p)`. -/
def invGaussianQ (p : ℝ) : ℝ :=
  -(ProbabilityTheory.gaussianReal 0 1).quantile p

/-- Unfolding lemma for `invGaussianQ`. -/
theorem invGaussianQ_def (p : ℝ) :
    invGaussianQ p = -(ProbabilityTheory.gaussianReal 0 1).quantile p := by rfl

/-- Exact right-inverse property `Q(Q⁻¹(p)) = p` for `p ∈ (0, 1)`. -/
@[simp]
theorem gaussianQ_invGaussianQ {p : ℝ} (hp : p ∈ Ioo 0 1) : gaussianQ (invGaussianQ p) = p := by
  rw [invGaussianQ_def]
  exact ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal hp

/-- Positivity `0 < Q⁻¹(p)` for `p ∈ (0, 1 / 2)`. -/
theorem invGaussianQ_pos {p : ℝ} (hp : p ∈ Ioo 0 (1 / 2)) : 0 < invGaussianQ p := by
  rw [invGaussianQ_def]
  exact neg_pos.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero hp)

/-- Sequential convergence `u n → Q⁻¹(p)` from `Q(u n) → p` for `p ∈ (0, 1)`. -/
theorem tendsto_of_tendsto_gaussianQ {u : ℕ → ℝ} {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hu : Tendsto (fun n ↦ gaussianQ (u n)) atTop (𝓝 p)) :
    Tendsto u atTop (𝓝 (invGaussianQ p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set x₀ : ℝ := invGaussianQ p
  have hlt : gaussianQ (x₀ + ε) < p := by
    rw [← gaussianQ_invGaussianQ hp]; exact ProbabilityTheory.strictAnti_gaussianQ (by linarith)
  have hgt : p < gaussianQ (x₀ - ε) := by
    rw [← gaussianQ_invGaussianQ hp]; exact ProbabilityTheory.strictAnti_gaussianQ (by linarith)
  filter_upwards [hu.eventually (Ioi_mem_nhds hlt), hu.eventually (Iio_mem_nhds hgt)] with
      n hn_gt hn_lt
  have h1 : u n < x₀ + ε := ProbabilityTheory.strictAnti_gaussianQ.lt_iff_gt.mp hn_gt
  have h2 : x₀ - ε < u n := ProbabilityTheory.strictAnti_gaussianQ.lt_iff_gt.mp hn_lt
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Mills' ratio asymptotic `Q(x) / ((2π)^{-1/2} e^{-x²/2} / x) → 1` as `x → +∞`. -/
theorem tendsto_gaussianQ_div_mills_atTop :
    Tendsto (fun x : ℝ ↦
      gaussianQ x / ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x))
      atTop (𝓝 1) := by
  refine ProbabilityTheory.tendsto_mul_millsRatio_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsp : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
  field_simp [hx.ne', hsp, Real.exp_ne_zero _]

/-- Mills' ratio asymptotic `(1 - Q(x)) / (-(2π)^{-1/2} e^{-x²/2} / x) → 1` as `x → -∞`. -/
theorem tendsto_one_sub_gaussianQ_div_mills_atBot :
    Tendsto (fun x : ℝ ↦
      (1 - gaussianQ x) / (-(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x))
      atBot (𝓝 1) := by
  refine (tendsto_gaussianQ_div_mills_atTop.comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  rw [← ProbabilityTheory.gaussianQ_neg x, neg_sq]
  ring

end Papers.arxiv_2408_06269
