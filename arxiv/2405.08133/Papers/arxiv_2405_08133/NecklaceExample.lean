module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.MainTheorem
public import Papers.arxiv_2405_08133.NecklaceCombinatorics

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotics for the No-Adjacent-White Necklace Example (`eg:Necklace`)

Completes Example `eg:Necklace` of `arXiv:2405.08133` under standard Lean axioms by combining
`SmoothMinimalCritical.bivarCoeff_neg_branchLogH_isEquivalent` with the combinatorial generating
function decomposition and exponential tail bound from `NecklaceCombinatorics`.

## Main declarations

- `bivarCoeff_necklaceGF_isEquivalent`: general `ℓ > 2` bivariate asymptotic for
  `[x^{r_k} y^{s_k}] N(x, y)` along any bounded-deviation ray `|r_k - ℓ s_k| ≤ B`.
- `necklaceAsymptotic`, `necklaceAsymptotic_eq_pow`, `bivarCoeff_necklaceGF_ray_isEquivalent`,
  `card_noAdjWhiteNecklace_isEquivalent`: exact closed-form asymptotic along `(m * n, n)` for
  integer `m > 2`.
- `necklaceAsymptotic_three`, `card_noAdjWhiteNecklace_three_isEquivalent`: specialization to
  `ℓ = 3`, giving `n^{-3/2} 4^n / (2 √π)`.
- `necklacePrintedL168`, `necklacePrintedL168_eq_ratio_mul`, `necklacePrintedL168_three`,
  `not_isEquivalent_necklacePrintedL168`, `not_isEquivalent_necklacePrintedL170`: exact algebraic
  comparison and refutation of the misprinted constants in the source display equations.

## Source correspondence

- `\label{eg:Necklace}` (`FPSAC-Logarithmic-arXiv.tex`, L162–172): general ray asymptotic, closed
  form along `(ℓ n, n)`, and `ℓ = 3` specialization.

## Formalization Notes

- In `FPSAC-Logarithmic-arXiv.tex` (L168 and L170), the printed closed-form displays differ from
  the true asymptotic by the factor `ℓ^{5/2} (ℓ - 1)^2 / (ℓ - 2)^4` (which equals `36 √3` at
  `ℓ = 3`), arising from an algebraic transcription slip when simplifying `-(q₁² M)` and
  `p₁^{-ℓ n} q₁^{-n}`. The true formula `necklaceAsymptotic` yields `n^{-3/2} 4^n / (2 √π)` at
  `ℓ = 3`, matching the paper's numerical estimate `6.199 × 10^{41}` (`0.167%` error at `n = 75`).
  Both the repaired asymptotics and counterexample refutations of the printed displays are proved
  below (`not_isEquivalent_necklacePrintedL168`, `not_isEquivalent_necklacePrintedL170`).
-/

public section

namespace Papers.arxiv_2405_08133

open Asymptotics Complex Filter Topology

/-! ### General `ℓ > 2` ray asymptotic for `bivarCoeff necklaceGF` -/

private lemma bivarCoeff_neg_eq (f : ℂ → ℂ → ℂ) (r s : ℕ) :
    -bivarCoeff f r s = bivarCoeff (fun x y ↦ -f x y) r s := by
  have h1 : ∀ x : ℂ, iteratedDeriv s (fun y ↦ -f x y) 0 =
      -(iteratedDeriv s (fun y ↦ f x y) 0) := fun x ↦ by simp
  have h2 : iteratedDeriv r (fun x ↦ -(iteratedDeriv s (fun y ↦ f x y) 0)) 0 =
      -(iteratedDeriv r (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0) 0) := by simp
  rw [bivarCoeff_apply, bivarCoeff_apply]
  simp_rw [h1]
  rw [h2, neg_div]

private lemma logHIntegrand_zero_one_eq (H : ℂ → ℂ → ℂ) :
    logHIntegrand H 0 1 = branchLogH H := by
  funext x y
  simp [logHIntegrand_apply]

private lemma sqrt_necklaceDenom_const_eq {ℓ : ℝ} (hℓ : 2 < ℓ) :
    Complex.sqrt (2 * (Real.pi : ℂ) * ((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) / (ℓ : ℂ) ^ 3) =
      (Real.sqrt (2 * Real.pi * (ℓ - 1) * (ℓ - 2) / ℓ ^ 3) : ℂ) := by
  have ha : 0 ≤ 2 * Real.pi * (ℓ - 1) * (ℓ - 2) / ℓ ^ 3 := by
    have h1 : 0 < ℓ - 1 := by linarith
    have h2 : 0 < ℓ - 2 := by linarith
    have h0 : 0 < ℓ := by linarith
    positivity
  have hcast : 2 * (Real.pi : ℂ) * ((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) / (ℓ : ℂ) ^ 3 =
      ((2 * Real.pi * (ℓ - 1) * (ℓ - 2) / ℓ ^ 3 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.sqrt_of_nonneg (zero_le_real.mpr ha), Complex.ofReal_re]

/-- General `ℓ > 2` bivariate asymptotic for `[x^{r_k} y^{s_k}] N(x, y)` along any
bounded-deviation ray `|r_k - ℓ s_k| ≤ B` (`\label{eg:Necklace}`, L162–167). -/
theorem bivarCoeff_necklaceGF_isEquivalent {ℓ B : ℝ} (hℓ : 2 < ℓ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hray : ∀ᶠ k in atTop, |(r k : ℝ) - ℓ * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff necklaceGF (r k) (s k)) ~[atTop]
      fun k ↦ (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        (necklaceCritP ℓ : ℂ) ^ (-(r k : ℤ)) * (necklaceCritQ ℓ : ℂ) ^ (-(s k : ℤ)) /
          Complex.sqrt (2 * (Real.pi : ℂ) * ((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) / (ℓ : ℂ) ^ 3) := by
  set p₁ := necklaceCritP ℓ
  set q₁ := necklaceCritQ ℓ
  set D : ℂ := Complex.sqrt (2 * (Real.pi : ℂ) * ((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) / (ℓ : ℂ) ^ 3)
  set M : ℕ → ℂ := fun k ↦ (r k : ℂ) ^ (-(3 : ℂ) / 2) * (p₁ : ℂ) ^ (-(r k : ℤ)) *
    (q₁ : ℂ) ^ (-(s k : ℤ)) / D
  have hsmc := smoothMinimalCritical_necklaceDenom hℓ
  have hmain : (fun k ↦ bivarCoeff (fun x y ↦ -branchLogH (necklaceDenom 1) x y) (r k) (s k))
      ~[atTop] M := by
    have h1 := hsmc.bivarCoeff_neg_branchLogH_isEquivalent hr hray
    refine h1.congr_right (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [M, D]
    congr 2
    have hM := neg_q_sq_mul_saddleM_necklaceDenom hℓ
    calc -2 * (Real.pi : ℂ) * (q₁ : ℂ) ^ 2 *
            saddleM (necklaceDenom 1) p₁ q₁ (ℓ : ℂ)
        = 2 * (Real.pi : ℂ) * (-((q₁ : ℂ) ^ 2 *
            saddleM (necklaceDenom 1) p₁ q₁ (ℓ : ℂ))) := by ring
      _ = 2 * (Real.pi : ℂ) * ((((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2)) / (ℓ : ℂ) ^ 3) := by rw [hM]
      _ = 2 * (Real.pi : ℂ) * ((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) / (ℓ : ℂ) ^ 3 := by ring
  have htail_o : (fun k ↦ bivarCoeff necklaceTail (r k) (s k)) =o[atTop] M := by
    obtain ⟨r₁, r₂, C, hr₁_gt, _, hr₂_gt, hC0, hbound⟩ :=
      exists_exp_bound_bivarCoeff_necklaceTail hℓ
    have hp_pos : 0 < p₁ := hsmc.p_pos
    have hq_pos : 0 < q₁ := hsmc.q_pos
    have hr₁_pos : 0 < r₁ := hp_pos.trans hr₁_gt
    have hr₂_pos : 0 < r₂ := hq_pos.trans hr₂_gt
    have hD_pos : 0 < ‖D‖ := by
      have harg_pos : 0 < 2 * Real.pi * (ℓ - 1) * (ℓ - 2) / ℓ ^ 3 := by
        have h1 : 0 < ℓ - 1 := by linarith
        have h2 : 0 < ℓ - 2 := by linarith
        have h0 : 0 < ℓ := by linarith
        positivity
      rw [show D = (Real.sqrt (2 * Real.pi * (ℓ - 1) * (ℓ - 2) / ℓ ^ 3) : ℂ) from
        sqrt_necklaceDenom_const_eq hℓ, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_pos.mpr harg_pos
    let ρ : ℝ := p₁ / r₁
    have hρ_nn : 0 ≤ ρ := div_nonneg hp_pos.le hr₁_pos.le
    have hρ_lt : ρ < 1 := (div_lt_one hr₁_pos).mpr hr₁_gt
    have hlim : Tendsto (fun k : ℕ ↦ (C * ‖D‖) * ((r k : ℝ) ^ 2 * ρ ^ (r k))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ_nn hρ_lt).comp hr).const_mul (C * ‖D‖)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev_r : ∀ᶠ k in atTop, 1 ≤ r k := hr.eventually (Filter.eventually_ge_atTop 1)
    have hev_lim : ∀ᶠ k in atTop, (C * ‖D‖) * ((r k : ℝ) ^ 2 * ρ ^ (r k)) < c :=
      hlim.eventually (gt_mem_nhds hc)
    filter_upwards [hev_r, hev_lim] with k hrk hlt
    have hrk_pos : (0 : ℝ) < (r k : ℝ) := Nat.cast_pos.mpr hrk
    have hrk_ge1 : (1 : ℝ) ≤ (r k : ℝ) := Nat.one_le_cast.mpr hrk
    have hnorm_M : ‖M k‖ = (r k : ℝ) ^ (-(3 : ℝ) / 2) * p₁ ^ (-(r k : ℤ)) *
        q₁ ^ (-(s k : ℤ)) / ‖D‖ := by
      dsimp only [M]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_zpow, Complex.norm_zpow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp_pos.le,
        Real.norm_of_nonneg hq_pos.le]
      congr 3
      rw [show (-(3 : ℂ) / 2) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hrk_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hrk_pos.le _)]
    have hpow_q : (q₁ / r₂) ^ (s k) ≤ 1 :=
      pow_le_one₀ (div_nonneg hq_pos.le hr₂_pos.le) ((div_le_one hr₂_pos).mpr hr₂_gt.le)
    have hrpow_le : (r k : ℝ) ^ ((3 : ℝ) / 2) ≤ (r k : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (r k : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hrk_ge1 (by norm_num)
    have hfactor : (r k : ℝ) ^ (-(3 : ℝ) / 2) * (r k : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hrk_pos]; norm_num
    have hratio : r₁ ^ (-(r k : ℤ)) * r₂ ^ (-(s k : ℤ)) =
        (p₁ ^ (-(r k : ℤ)) * q₁ ^ (-(s k : ℤ))) * (ρ ^ (r k) * (q₁ / r₂) ^ (s k)) := by
      dsimp only [ρ]
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
        zpow_natCast, div_pow, div_pow]
      field_simp [pow_ne_zero (r k) hp_pos.ne', pow_ne_zero (s k) hq_pos.ne',
        pow_ne_zero (r k) hr₁_pos.ne', pow_ne_zero (s k) hr₂_pos.ne']
    have hM_nn : 0 ≤ ‖M k‖ := norm_nonneg _
    have hstep1 : ‖bivarCoeff necklaceTail (r k) (s k)‖ ≤
        (C * ‖D‖) * ((r k : ℝ) ^ 2 * ρ ^ (r k)) * ‖M k‖ := by
      calc ‖bivarCoeff necklaceTail (r k) (s k)‖
          ≤ C * r₁ ^ (-(r k : ℤ)) * r₂ ^ (-(s k : ℤ)) := hbound (r k) (s k)
        _ = C * (p₁ ^ (-(r k : ℤ)) * q₁ ^ (-(s k : ℤ))) *
              (ρ ^ (r k) * (q₁ / r₂) ^ (s k)) := by rw [mul_assoc, hratio]; ring
        _ ≤ C * (p₁ ^ (-(r k : ℤ)) * q₁ ^ (-(s k : ℤ))) * (ρ ^ (r k) * 1) := by
            gcongr
        _ = (C * ‖D‖) * ((r k : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ (r k)) * ‖M k‖ := by
            rw [mul_one, hnorm_M]
            have hDne : ‖D‖ ≠ 0 := hD_pos.ne'
            have : (C * ‖D‖) * ((r k : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ (r k)) *
                ((r k : ℝ) ^ (-(3 : ℝ) / 2) * p₁ ^ (-(r k : ℤ)) * q₁ ^ (-(s k : ℤ)) / ‖D‖) =
                C * (p₁ ^ (-(r k : ℤ)) * q₁ ^ (-(s k : ℤ))) * ρ ^ (r k) *
                  ((r k : ℝ) ^ (-(3 : ℝ) / 2) * (r k : ℝ) ^ ((3 : ℝ) / 2)) := by
              field_simp [hDne]
            rw [this, hfactor, mul_one]
        _ ≤ (C * ‖D‖) * ((r k : ℝ) ^ 2 * ρ ^ (r k)) * ‖M k‖ := by
            gcongr
    exact hstep1.trans (mul_le_mul_of_nonneg_right hlt.le hM_nn)
  have hsum : (fun k ↦ bivarCoeff (fun x y ↦ -branchLogH (necklaceDenom 1) x y) (r k) (s k) +
      bivarCoeff necklaceTail (r k) (s k)) ~[atTop] M := hmain.add_isLittleO htail_o
  have hs_ge1 : ∀ᶠ k in atTop, 1 ≤ s k := by
    have hr_big : ∀ᶠ k in atTop, Nat.ceil (max B 0 + ℓ) ≤ r k :=
      hr.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hr_big, hray] with k hrk hk
    have h1 : B + ℓ ≤ (r k : ℝ) := by
      have hceil : max B 0 + ℓ ≤ (Nat.ceil (max B 0 + ℓ) : ℝ) := Nat.le_ceil _
      have hrk' : (Nat.ceil (max B 0 + ℓ) : ℝ) ≤ (r k : ℝ) := Nat.cast_le.mpr hrk
      linarith [le_max_left B 0]
    have h2 : (r k : ℝ) - ℓ * (s k : ℝ) ≤ B := (abs_le.mp hk).2
    have h3 : ℓ ≤ ℓ * (s k : ℝ) := by linarith
    have hs_pos : (0 : ℝ) < (s k : ℝ) := by nlinarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hs_pos)
  refine hsum.congr_left ?_
  filter_upwards [hs_ge1] with k hk
  rw [bivarCoeff_necklaceGF_eq_neg_logH_add_tail hk hℓ, logHIntegrand_zero_one_eq,
    bivarCoeff_neg_eq]

/-! ### Closed-form asymptotic along `(m * n, n)` (`m > 2`) and `ℓ = 3` specialization -/

/-- Repaired closed-form bivariate necklace asymptotic along `(ℓ n, n)` for `ℓ > 2`
(`\label{eg:Necklace}`, L168 repaired). -/
noncomputable def necklaceAsymptotic (ℓ : ℝ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
    ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) - 1) / 2) /
      (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2)) : ℝ) : ℂ)

theorem necklaceAsymptotic_def :
    necklaceAsymptotic = fun (ℓ : ℝ) (n : ℕ) ↦
      (((n : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
        ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) - 1) / 2) /
          (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2)) : ℝ) : ℂ) := by rfl

@[simp]
theorem necklaceAsymptotic_apply (ℓ : ℝ) (n : ℕ) :
    necklaceAsymptotic ℓ n =
      (((n : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
        ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) - 1) / 2) /
          (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2)) : ℝ) : ℂ) := by rfl

/-- Equivalent `n`-th power form of `necklaceAsymptotic ℓ n` for `ℓ > 2`. -/
theorem necklaceAsymptotic_eq_pow {ℓ : ℝ} (hℓ : 2 < ℓ) (n : ℕ) :
    necklaceAsymptotic ℓ n =
      (((n : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt (2 * Real.pi * (ℓ - 1) * (ℓ - 2)) *
        (((ℓ - 1) ^ (ℓ - 1) / (ℓ - 2) ^ (ℓ - 2)) ^ n) : ℝ) : ℂ) := by
  have h1 : 0 < ℓ - 1 := by linarith
  have h2 : 0 < ℓ - 2 := by linarith
  rw [necklaceAsymptotic_apply]
  congr 1
  have ha : (ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) - 1) / 2) =
      ((ℓ - 1) ^ (ℓ - 1)) ^ n / Real.sqrt (ℓ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_sub h1]
    congr 1; ring
  have hb : (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2) =
      ((ℓ - 2) ^ (ℓ - 2)) ^ n * Real.sqrt (ℓ - 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
    congr 1; ring
  have hsq : Real.sqrt (2 * Real.pi * (ℓ - 1) * (ℓ - 2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (ℓ - 1) * Real.sqrt (ℓ - 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [ha, hb, hsq, div_pow]
  have hs1 : Real.sqrt (ℓ - 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (ℓ - 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hb0 : ((ℓ - 2) ^ (ℓ - 2)) ^ n ≠ 0 := pow_ne_zero n (Real.rpow_pos_of_pos h2 _).ne'
  field_simp [hs1, hs2, hsp, hb0]

/-- Closed-form asymptotic for `[x^{m n} y^n] N(x, y)` for every integer `m > 2`. -/
theorem bivarCoeff_necklaceGF_ray_isEquivalent {m : ℕ} (hm : 2 < m) :
    (fun n : ℕ ↦ bivarCoeff necklaceGF (m * n) n) ~[atTop]
      fun n : ℕ ↦ necklaceAsymptotic (m : ℝ) n := by
  have hmR : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr : Tendsto (fun n : ℕ ↦ m * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by nlinarith⟩
  have hray : ∀ᶠ n in atTop, |((m * n : ℕ) : ℝ) - (m : ℝ) * (n : ℝ)| ≤ 0 :=
    Filter.Eventually.of_forall fun n ↦ by push_cast; simp
  refine (bivarCoeff_necklaceGF_isEquivalent hmR hr hray).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [necklaceAsymptotic_eq_pow hmR n, sqrt_necklaceDenom_const_eq hmR]
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcpow : ((m * n : ℕ) : ℂ) ^ (-(3 : ℂ) / 2) =
      (((m : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (-(3 : ℂ) / 2) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg (m * n)),
      Nat.cast_mul, Real.mul_rpow hm0.le hn0.le]
  have hpq : (necklaceCritP (m : ℝ) : ℂ) ^ (-((m * n : ℕ) : ℤ)) *
      (necklaceCritQ (m : ℝ) : ℂ) ^ (-(n : ℤ)) =
      (((((m : ℝ) - 1) ^ ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ ((m : ℝ) - 2)) ^ n : ℝ) : ℂ) := by
    have h1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    have h2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul]
    congr 1
    rw [necklaceCritP_apply, necklaceCritQ_apply, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, ← inv_pow, inv_div, inv_div, pow_mul, ← mul_pow, ← h1_cast, ← h2_cast,
      Real.rpow_natCast, Real.rpow_natCast, h1_cast, h2_cast]
    congr 1
    rw [div_pow,
      show ((m : ℝ) - 1) ^ m = ((m : ℝ) - 1) ^ (m - 1) * ((m : ℝ) - 1) by
        rw [← pow_succ, show m - 1 + 1 = m by omega],
      show ((m : ℝ) - 2) ^ m = ((m : ℝ) - 2) ^ (m - 2) * ((m : ℝ) - 2) ^ 2 by
        rw [← pow_add, show m - 2 + 2 = m by omega]]
    field_simp [hm1.ne', hm2.ne', pow_ne_zero (m - 2) hm2.ne']
  have hsq : Real.sqrt (2 * Real.pi * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (m : ℝ) ^ 3) =
      Real.sqrt (2 * Real.pi * ((m : ℝ) - 1) * ((m : ℝ) - 2)) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm0.le]
    congr 1; norm_num
  rw [hcpow, mul_assoc, hpq, ← Complex.ofReal_mul, ← Complex.ofReal_div, hsq]
  congr 1
  have hm_cancel : (m : ℝ) ^ (-(3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hm0]; norm_num
  rw [div_div_eq_mul_div,
    show (m : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) *
        (((m : ℝ) - 1) ^ ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ ((m : ℝ) - 2)) ^ n *
        (m : ℝ) ^ ((3 : ℝ) / 2) =
      ((m : ℝ) ^ (-(3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2)) *
        ((n : ℝ) ^ (-(3 : ℝ) / 2) *
          (((m : ℝ) - 1) ^ ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ ((m : ℝ) - 2)) ^ n) by ring,
    hm_cancel, one_mul, mul_div_right_comm]

/-- Combinatorial asymptotic for the number of no-adjacent-white necklaces with `m n` total beads
and `n` white beads (`m > 2`, L168 repaired). -/
theorem card_noAdjWhiteNecklace_isEquivalent {m : ℕ} (hm : 2 < m) :
    (fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (m * n) n) : ℂ)) ~[atTop]
      fun n : ℕ ↦ necklaceAsymptotic (m : ℝ) n := by
  refine (bivarCoeff_necklaceGF_ray_isEquivalent hm).congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (card_noAdjWhiteNecklace_eq_bivarCoeff (by nlinarith) hn).symm

/-- Exact evaluation of `necklaceAsymptotic` at `ℓ = 3`:
`n^{-3/2} 4^n / (2 √π)` (`\label{eg:Necklace}`, L170 repaired). -/
theorem necklaceAsymptotic_three (n : ℕ) :
    necklaceAsymptotic 3 n =
      (((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  rw [necklaceAsymptotic_eq_pow (by norm_num : (2 : ℝ) < 3) n]
  congr 1
  have hbase : ((3 : ℝ) - 1) ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 2) ^ ((3 : ℝ) - 2) = 4 := by
    norm_num
  have hsq : Real.sqrt (2 * Real.pi * ((3 : ℝ) - 1) * ((3 : ℝ) - 2)) = 2 * Real.sqrt Real.pi := by
    rw [show 2 * Real.pi * ((3 : ℝ) - 1) * ((3 : ℝ) - 2) = (2 : ℝ) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hbase, hsq]; ring

/-- Specialization `ℓ = 3` of `card_noAdjWhiteNecklace_isEquivalent`: the number of
no-adjacent-white necklaces with `3 n` beads and `n` white beads is asymptotic to
`n^{-3/2} 4^n / (2 √π)` (`\label{eg:Necklace}`, L170 repaired). -/
theorem card_noAdjWhiteNecklace_three_isEquivalent :
    (fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (3 * n) n) : ℂ)) ~[atTop]
      fun n : ℕ ↦ (((n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n /
        (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  refine (card_noAdjWhiteNecklace_isEquivalent (m := 3) (by norm_num)).congr_right
    (Filter.Eventually.of_forall fun n ↦ ?_)
  simpa using necklaceAsymptotic_three n

/-! ### Printed source formulas (`L168` and `L170`), exact ratio, and refutation -/

/-- Literal closed-form display printed in `FPSAC-Logarithmic-arXiv.tex`, L168. -/
noncomputable def necklacePrintedL168 (ℓ : ℝ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ (-(3 : ℝ) / 2) * ℓ ^ ((5 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
    ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) + 3) / 2) /
      (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 9) / 2)) : ℝ) : ℂ)

theorem necklacePrintedL168_def :
    necklacePrintedL168 = fun (ℓ : ℝ) (n : ℕ) ↦
      (((n : ℝ) ^ (-(3 : ℝ) / 2) * ℓ ^ ((5 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
        ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) + 3) / 2) /
          (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 9) / 2)) : ℝ) : ℂ) := by rfl

@[simp]
theorem necklacePrintedL168_apply (ℓ : ℝ) (n : ℕ) :
    necklacePrintedL168 ℓ n =
      (((n : ℝ) ^ (-(3 : ℝ) / 2) * ℓ ^ ((5 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
        ((ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) + 3) / 2) /
          (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 9) / 2)) : ℝ) : ℂ) := by rfl

/-- Exact discrepancy between the printed L168 display and the true asymptotic:
`necklacePrintedL168 ℓ n = (ℓ^{5/2} (ℓ - 1)^2 / (ℓ - 2)^4) * necklaceAsymptotic ℓ n`. -/
theorem necklacePrintedL168_eq_ratio_mul {ℓ : ℝ} (hℓ : 2 < ℓ) (n : ℕ) :
    necklacePrintedL168 ℓ n =
      ((ℓ ^ ((5 : ℝ) / 2) * (ℓ - 1) ^ 2 / (ℓ - 2) ^ 4 : ℝ) : ℂ) * necklaceAsymptotic ℓ n := by
  have h1 : 0 < ℓ - 1 := by linarith
  have h2 : 0 < ℓ - 2 := by linarith
  rw [necklacePrintedL168_apply, necklaceAsymptotic_apply, ← Complex.ofReal_mul]
  congr 1
  have ha : (ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) + 3) / 2) =
      (ℓ - 1) ^ ((2 * ℓ * (n : ℝ) - 2 * (n : ℝ) - 1) / 2) * (ℓ - 1) ^ 2 := by
    rw [← Real.rpow_natCast (ℓ - 1) 2, ← Real.rpow_add h1]; congr 1; ring
  have hb : (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 9) / 2) =
      (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2) * (ℓ - 2) ^ 4 := by
    rw [← Real.rpow_natCast (ℓ - 2) 4, ← Real.rpow_add h2]; congr 1; ring
  rw [ha, hb]
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hb0 : (ℓ - 2) ^ ((2 * ℓ * (n : ℝ) - 4 * (n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h2 _).ne'
  field_simp [hsp, hb0, h2.ne']

/-- Exact specialization of `necklacePrintedL168` at `ℓ = 3`, reproducing the literal display
`18 n^{-3/2} 4^n √(3 / π)` in `FPSAC-Logarithmic-arXiv.tex`, L170. -/
theorem necklacePrintedL168_three (n : ℕ) :
    necklacePrintedL168 3 n =
      ((18 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n * Real.sqrt (3 / Real.pi) : ℝ) : ℂ) := by
  rw [necklacePrintedL168_eq_ratio_mul (by norm_num : (2 : ℝ) < 3) n, necklaceAsymptotic_three n,
    ← Complex.ofReal_mul]
  congr 1
  have h3 : (3 : ℝ) ^ ((5 : ℝ) / 2) = 9 * Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, show (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [h3, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hspi]
  ring

/-- Counterexample refutation of the printed L168 display for every integer `m > 2`: the constant
factor `m^{5/2} (m - 1)^2 / (m - 2)^4` strictly exceeds `1`. -/
theorem not_isEquivalent_necklacePrintedL168 {m : ℕ} (hm : 2 < m) :
    ¬ ((fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (m * n) n) : ℂ)) ~[atTop]
        fun n : ℕ ↦ necklacePrintedL168 (m : ℝ) n) := by
  intro hprinted
  have hmR : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set cR : ℝ := (m : ℝ) ^ ((5 : ℝ) / 2) * ((m : ℝ) - 1) ^ 2 / ((m : ℝ) - 2) ^ 4
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hc_gt : 1 < cR := by
    dsimp only [cR]
    rw [one_lt_div (pow_pos hm2 4)]
    have hsqrt_gt : 1 < (m : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_lt_rpow (by linarith) (by norm_num)
    have hsplit : (m : ℝ) ^ ((5 : ℝ) / 2) = (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm0]; congr 1; norm_num
    rw [hsplit]
    have hsq1 : ((m : ℝ) - 2) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
    have hsq2 : ((m : ℝ) - 2) ^ 2 < ((m : ℝ) - 1) ^ 2 := by nlinarith
    have hprod : ((m : ℝ) - 2) ^ 4 < (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 := by
      have : ((m : ℝ) - 2) ^ 4 = ((m : ℝ) - 2) ^ 2 * ((m : ℝ) - 2) ^ 2 := by ring
      rw [this]
      exact mul_lt_mul'' hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    nlinarith [mul_pos (sq_pos_of_pos hm0) (sq_pos_of_pos hm1)]
  have hc_ne : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have heq : (fun n : ℕ ↦ necklaceAsymptotic (m : ℝ) n) ~[atTop]
      fun n : ℕ ↦ (cR : ℂ) * necklaceAsymptotic (m : ℝ) n :=
    ((card_noAdjWhiteNecklace_isEquivalent hm).symm.trans hprinted).congr_right
      (Filter.Eventually.of_forall fun n ↦ necklacePrintedL168_eq_ratio_mul hmR n)
  have hne : ∀ᶠ n in atTop, (cR : ℂ) * necklaceAsymptotic (m : ℝ) n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [necklaceAsymptotic_eq_pow hmR n]
    refine mul_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact mul_ne_zero
      (div_ne_zero (Real.rpow_pos_of_pos hn0 _).ne' (Real.sqrt_pos.mpr (by positivity)).ne')
      (pow_ne_zero n (div_ne_zero (Real.rpow_pos_of_pos hm1 _).ne'
        (Real.rpow_pos_of_pos hm2 _).ne'))
  have hlim : Tendsto (fun n : ℕ ↦ necklaceAsymptotic (m : ℝ) n /
      ((cR : ℂ) * necklaceAsymptotic (m : ℝ) n)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hconst : Tendsto (fun _ : ℕ ↦ (cR : ℂ)⁻¹) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [hne] with n hn
    have hna : necklaceAsymptotic (m : ℝ) n ≠ 0 := right_ne_zero_of_mul hn
    rw [mul_comm (cR : ℂ), div_mul_eq_div_div, div_self hna, one_div]
  have hinv_eq : (cR : ℂ)⁻¹ = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  have hc_eq : cR = 1 := by
    have : (cR : ℂ) = 1 := by simpa using congrArg Inv.inv hinv_eq
    exact Complex.ofReal_injective this
  linarith

/-- Counterexample refutation of the printed L170 display at `ℓ = 3`. -/
theorem not_isEquivalent_necklacePrintedL170 :
    ¬ ((fun n : ℕ ↦ (Fintype.card (NoAdjWhiteNecklace (3 * n) n) : ℂ)) ~[atTop]
        fun n : ℕ ↦ ((18 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ n *
          Real.sqrt (3 / Real.pi) : ℝ) : ℂ)) := by
  intro h
  refine not_isEquivalent_necklacePrintedL168 (m := 3) (by norm_num) ?_
  refine h.congr_right (Filter.Eventually.of_forall fun n ↦ ?_)
  simpa using (necklacePrintedL168_three n).symm

end Papers.arxiv_2405_08133
