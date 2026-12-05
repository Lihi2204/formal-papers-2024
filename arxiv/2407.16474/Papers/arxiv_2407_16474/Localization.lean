module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_16474.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Localization Theorem for Generalized Szász–Mirakjan–Durrmeyer Operators

Formalization of Section 4 ("Localization result") from Abel, Acu, Heilmann, and Raşa,
*Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
(`arXiv:2407.16474v1`), establishing exponential decay `S_{n,j} f x = O(e^{-cn})` whenever
`f ∈ E` vanishes in a neighborhood of `x ≥ 0`.

## Main declarations

* Logarithmic inequalities:
  `Papers.arxiv_2407_16474.log_lt_sub_one_sub_half_sq`,
  `Papers.arxiv_2407_16474.log_lt_sub_one_sub_half_sq_mul`.
* Hardy Poisson tail estimate:
  `Papers.arxiv_2407_16474.hardyPoissonTail`,
  `Papers.arxiv_2407_16474.hardyPoissonTail_def`,
  `Papers.arxiv_2407_16474.hardyPoissonTail_zero_right`,
  `Papers.arxiv_2407_16474.hardyPoissonTail_nonneg`,
  `Papers.arxiv_2407_16474.hardyPoissonTail_le_of_le`,
  `Papers.arxiv_2407_16474.hardy_poisson_tail_of_le_one`,
  `Papers.arxiv_2407_16474.hardy_poisson_tail`,
  `Papers.arxiv_2407_16474.not_hardy_poisson_tail_two`.
* Szász basis tail estimate:
  `Papers.arxiv_2407_16474.szasz_tail_mul_pow_isBigO_exp`.
* Exponential localization theorem:
  `Papers.arxiv_2407_16474.szaszOp_localization_isBigO_exp`.

## Source correspondence

* `main.tex` (`arXiv:2407.16474v1`), Section 4:
  - `\label{lemma-log-estimate}`: `log_lt_sub_one_sub_half_sq`,
    `log_lt_sub_one_sub_half_sq_mul`.
  - `\label{lemma-Hardy}`: `hardyPoissonTail`, `hardy_poisson_tail_of_le_one`,
    `hardy_poisson_tail`, `not_hardy_poisson_tail_two`.
  - `\label{lemma-estimate-szasz-tail}`: `szasz_tail_mul_pow_isBigO_exp`.
  - `\label{theorem-localization}`: `szaszOp_localization_isBigO_exp`.

## Formalization Notes

* In `\label{lemma-Hardy}`, the source states the exponential decay rate `c = δ ^ 2 / 3` for
  arbitrary `δ > 0`. This rate holds for `0 < δ ≤ 1` (`hardy_poisson_tail_of_le_one`), whereas
  for `δ > 1` the rate `c = δ ^ 2 / 3` can fail: `not_hardy_poisson_tail_two` constructs a
  refutation at `δ = 2` (where `2 ^ 2 / 3 = 4 / 3`) via `x = n` and `k = 3 * n + 1`. The
  existential statement (`∃ c > 0, ...`) remains true for every `δ > 0` by monotonicity in `δ`
  (`hardy_poisson_tail`).
* In the proof of `\label{lemma-estimate-szasz-tail}`, the source selects
  `b < 12 / (12 - β ^ 2)` (assuming `β ^ 2 < 12`) and writes `O(e^{-(γ^2/3)nxb})` without
  rescaling `δ = γ / (x * b)` in Hardy's lemma. The proof here reduces WLOG to `β' = min β 1`
  and chooses `b > 1` close enough to `1` so that `δ = min (γ / (2 * x)) 1 ≤ 1` and
  `(b - 1) * x < (δ ^ 2 / 3) * x * b` hold unconditionally for all `x, β > 0`.
* In the proof of `\label{theorem-localization}`, the `x = 0, j ≤ 0` change of variables drops
  the factor `(n / (n - A)) ^ (-j + 1)`, the `T₁` bound writes `k! / (k + j)! * (n * x) ^ j ≤
  (n * x) ^ j` without accounting for `j < 0`, and the `V_{n,k}` bound divides by `A` without
  excluding `A = 0`. Here we replace `A` by `max A 1` (`MemExpGrowthClass.mono`), treat `x = 0`
  via direct exponential splitting, and reindex `T₁` by `m = k + j` for all `j : ℤ`.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open Asymptotics Filter MeasureTheory Set
open scoped Nat Topology

section LogEstimates

/-- First logarithmic inequality: `Real.log t < t - 1 - 1 / 2 * (1 - t) ^ 2` for `0 < t < 1`. -/
theorem log_lt_sub_one_sub_half_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log t < t - 1 - 1 / 2 * (1 - t) ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ u - 1 - 1 / 2 * (1 - u) ^ 2 - Real.log u
  have hcont : ContinuousOn g (Set.Icc t 1) :=
    (((continuous_id.sub continuous_const).sub
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn).sub
      (Real.continuousOn_log.mono fun u hu ↦ (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne')
  have hderiv : ∀ u ∈ interior (Set.Icc t 1),
      HasDerivWithinAt g (-(u - 1) ^ 2 / u) (interior (Set.Icc t 1)) u := by
    intro u hu; rw [interior_Icc] at hu
    have hu0 : u ≠ 0 := (lt_trans ht0 hu.1).ne'
    have h1 : HasDerivAt (fun v : ℝ ↦ v - 1) 1 u := (hasDerivAt_id' u).sub_const 1
    have hsub : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    refine ((h1.fun_sub ((hsub.fun_pow 2).const_mul (1 / 2))).fun_sub
      (Real.hasDerivAt_log hu0)).hasDerivWithinAt.congr_deriv ?_
    field_simp [hu0]; ring
  have hneg : ∀ u ∈ interior (Set.Icc t 1), -(u - 1) ^ 2 / u < 0 := by
    intro u hu; rw [interior_Icc] at hu
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.2.ne))) (lt_trans ht0 hu.1)
  have hlt := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t 1) hcont hderiv hneg)
    (Set.left_mem_Icc.mpr ht1.le) (Set.right_mem_Icc.mpr ht1.le) ht1
  have hg1 : g 1 = 0 := by simp [g]
  dsimp only [g] at hlt; linarith

/-- Second logarithmic inequality:
`Real.log t < t - 1 - 1 / 2 * (t - 1) ^ 2 * (2 - t)` for `1 < t` (in particular `1 < t < 2`). -/
theorem log_lt_sub_one_sub_half_sq_mul {t : ℝ} (ht1 : 1 < t) :
    Real.log t < t - 1 - 1 / 2 * (t - 1) ^ 2 * (2 - t) := by
  let h : ℝ → ℝ := fun u ↦ u - 1 - 1 / 2 * (u - 1) ^ 2 * (2 - u) - Real.log u
  have hcont : ContinuousOn h (Set.Icc 1 t) :=
    (((continuous_id.sub continuous_const).sub
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
        (continuous_const.sub continuous_id))).continuousOn).sub
      (Real.continuousOn_log.mono fun u hu ↦
        (by linarith [(Set.mem_Icc.mp hu).1] : (0 : ℝ) < u).ne')
  have hderiv : ∀ u ∈ interior (Set.Icc 1 t),
      HasDerivWithinAt h ((u - 1) ^ 2 * (3 * u - 2) / (2 * u)) (interior (Set.Icc 1 t)) u := by
    intro u hu; rw [interior_Icc] at hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : (0 : ℝ) < u).ne'
    have h1 : HasDerivAt (fun v : ℝ ↦ v - 1) 1 u := (hasDerivAt_id' u).sub_const 1
    have h2a := (((hasDerivAt_id' u).sub_const 1).fun_pow 2).const_mul (1 / 2)
    have h2b : HasDerivAt (fun v : ℝ ↦ 2 - v) (-1) u :=
      ((hasDerivAt_const u (2 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    refine ((h1.fun_sub (h2a.fun_mul h2b)).fun_sub
      (Real.hasDerivAt_log hu0)).hasDerivWithinAt.congr_deriv ?_
    field_simp [hu0]; ring
  have hpos : ∀ u ∈ interior (Set.Icc 1 t), 0 < (u - 1) ^ 2 * (3 * u - 2) / (2 * u) := by
    intro u hu; rw [interior_Icc] at hu
    have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu.1.ne')
    have h3u : 0 < 3 * u - 2 := by linarith [hu.1]
    have h2u : 0 < 2 * u := by linarith [hu.1]
    positivity
  have hlt := (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 t) hcont hderiv hpos)
    (Set.left_mem_Icc.mpr ht1.le) (Set.right_mem_Icc.mpr ht1.le) ht1
  have hh1 : h 1 = 0 := by simp [h]
  dsimp only [h] at hlt; linarith

end LogEstimates

section HardyPoissonTail

/-- Hardy's Poisson tail sum around `⌊x⌋`:
`e^{-x} ∑_{k ≥ 0, |k - ⌊x⌋| > δ x} x^k / k!`. -/
noncomputable def hardyPoissonTail (δ x : ℝ) : ℝ :=
  Real.exp (-x) * ∑' k : ℕ, if δ * x < |((k : ℝ) - ⌊x⌋)| then x ^ k / (k ! : ℝ) else 0

/-- Unfolding identity for `hardyPoissonTail`. -/
lemma hardyPoissonTail_def (δ x : ℝ) :
    hardyPoissonTail δ x =
      Real.exp (-x) * ∑' k : ℕ, if δ * x < |((k : ℝ) - ⌊x⌋)| then x ^ k / (k ! : ℝ) else 0 :=
  rfl

/-- Evaluation of `hardyPoissonTail` at `x = 0`. -/
@[simp, grind =]
lemma hardyPoissonTail_zero_right (δ : ℝ) : hardyPoissonTail δ 0 = 0 := by
  rw [hardyPoissonTail_def]
  have hzero : ∀ k : ℕ, (if δ * 0 < |((k : ℝ) - ⌊(0 : ℝ)⌋)| then (0 : ℝ) ^ k / (k ! : ℝ) else 0) =
      0 := fun k ↦ by cases k <;> simp
  simp_rw [hzero]; simp

/-- Nonnegativity of `hardyPoissonTail δ x` for `x ≥ 0`. -/
lemma hardyPoissonTail_nonneg (δ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hardyPoissonTail δ x := by
  rw [hardyPoissonTail_def]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦ ?_)
  split_ifs
  · positivity
  · exact le_rfl

private lemma summable_ite_pow_div_factorial (P : ℕ → Prop) [DecidablePred P] (x : ℝ)
    (hx : 0 ≤ x) : Summable fun k : ℕ ↦ if P k then x ^ k / (k ! : ℝ) else 0 := by
  refine .of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (Real.summable_pow_div_factorial x)
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · positivity

/-- Antitonicity of `hardyPoissonTail δ x` in `δ` for `x ≥ 0`. -/
lemma hardyPoissonTail_le_of_le {δ₁ δ₂ x : ℝ} (hδ : δ₁ ≤ δ₂) (hx : 0 ≤ x) :
    hardyPoissonTail δ₂ x ≤ hardyPoissonTail δ₁ x := by
  rw [hardyPoissonTail_def, hardyPoissonTail_def]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (summable_ite_pow_div_factorial _ x hx).tsum_le_tsum (fun k ↦ ?_)
    (summable_ite_pow_div_factorial _ x hx)
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ hx) h2) h1
  · positivity
  · exact le_rfl

private lemma log_one_add_ge_two_thirds_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 / 3 * u ≤ Real.log (1 + u) := by
  have hconc := _root_.strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr zero_lt_two)
    (by linarith : 0 ≤ 1 - u) hu0 (by linarith : (1 - u) + u = 1)
  simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, zero_add] at hconc
  rw [show (1 - u) + u * 2 = 1 + u by ring] at hconc
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    2 / 3 * u ≤ Real.log 2 * u := by gcongr
    _ = u * Real.log 2 := mul_comm _ _
    _ ≤ Real.log (1 + u) := hconc

private lemma one_add_mul_log_sub_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let phi1 : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u - u ^ 2 / 3
  have hcont : ContinuousOn phi1 (Set.Icc 0 1) :=
    (((continuous_const.add continuous_id).continuousOn.mul
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
        (by linarith [(Set.mem_Icc.mp hu).1] : (0 : ℝ) < 1 + u).ne')).sub
      continuous_id.continuousOn).sub ((continuous_pow 2).div_const 3).continuousOn
  have hderiv : ∀ u ∈ interior (Set.Icc 0 1),
      HasDerivWithinAt phi1 (Real.log (1 + u) - 2 / 3 * u) (interior (Set.Icc 0 1)) u := by
    intro u hu; rw [interior_Icc] at hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := (hasDerivAt_id' u).const_add 1
    refine (((hlin.fun_mul (hlin.log h1u.ne')).fun_sub (hasDerivAt_id' u)).fun_sub
      ((hasDerivAt_pow 2 u).div_const 3)).hasDerivWithinAt.congr_deriv ?_
    field_simp [h1u.ne']; ring
  have hnonneg : ∀ u ∈ interior (Set.Icc 0 1), 0 ≤ Real.log (1 + u) - 2 / 3 * u := fun u hu ↦ by
    rw [interior_Icc] at hu; exact sub_nonneg.mpr (log_one_add_ge_two_thirds_mul hu.1.le hu.2.le)
  have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg)
    (Set.left_mem_Icc.mpr zero_le_one) ⟨hδ0, hδ1⟩ hδ0
  dsimp only [phi1] at hle; norm_num [Real.log_one] at hle; linarith

private lemma one_sub_mul_log_add_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let phi2 : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
  have hcont : ContinuousOn phi2 (Set.Icc 0 δ) :=
    (((continuous_const.sub continuous_id).continuousOn.mul
      (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
        (by linarith [(Set.mem_Icc.mp hu).2] : (0 : ℝ) < 1 - u).ne')).add
      continuous_id.continuousOn).sub ((continuous_pow 2).div_const 2).continuousOn
  have hderiv : ∀ u ∈ interior (Set.Icc 0 δ),
      HasDerivWithinAt phi2 (-Real.log (1 - u) - u) (interior (Set.Icc 0 δ)) u := by
    intro u hu; rw [interior_Icc] at hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    refine (((hlin.fun_mul (hlin.log h1u.ne')).fun_add (hasDerivAt_id' u)).fun_sub
      ((hasDerivAt_pow 2 u).div_const 2)).hasDerivWithinAt.congr_deriv ?_
    field_simp [h1u.ne']; ring
  have hnonneg : ∀ u ∈ interior (Set.Icc 0 δ), 0 ≤ -Real.log (1 - u) - u := fun u hu ↦ by
    rw [interior_Icc] at hu; linarith [Real.log_le_sub_one_of_pos (by linarith [hu.2] : 0 < 1 - u)]
  have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ) hcont hderiv hnonneg)
    (Set.left_mem_Icc.mpr hδ0) (Set.right_mem_Icc.mpr hδ0) hδ0
  dsimp only [phi2] at hle; norm_num [Real.log_one] at hle; linarith

private lemma hasSum_poisson_exp (x t : ℝ) :
    HasSum (fun k : ℕ ↦ (x ^ k / (k ! : ℝ)) * Real.exp (t * k)) (Real.exp (x * Real.exp t)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (x * Real.exp t)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine hexp.congr_fun fun k ↦ ?_
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma hardyPoissonTail_upper_le {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    Real.exp (-x) * (∑' k : ℕ, if (1 + δ) * x - 1 < (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤
      2 * Real.exp (-(δ ^ 2 / 3) * x) := by
  set t : ℝ := Real.log (1 + δ)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hmgf := hasSum_poisson_exp x t
  set C : ℝ := Real.exp t * Real.exp (-t * (1 + δ) * x)
  have hterm_le : ∀ k : ℕ,
      (if (1 + δ) * x - 1 < (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤
        C * ((x ^ k / (k ! : ℝ)) * Real.exp (t * k)) := by
    intro k; split_ifs with hk
    · have h1 := Real.one_le_exp (mul_nonneg ht_pos.le (sub_nonneg.mpr hk.le))
      rw [show Real.exp (t * ((k : ℝ) - ((1 + δ) * x - 1))) = C * Real.exp (t * k) by
        dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring] at h1
      calc
        x ^ k / (k ! : ℝ) = (x ^ k / (k ! : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (x ^ k / (k ! : ℝ)) * (C * Real.exp (t * k)) := by gcongr
        _ = C * ((x ^ k / (k ! : ℝ)) * Real.exp (t * k)) := by ring
    · positivity
  have htsum_le :
      (∑' k : ℕ, if (1 + δ) * x - 1 < (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤
        C * Real.exp (x * Real.exp t) :=
    ((summable_ite_pow_div_factorial _ x hx.le).tsum_le_tsum hterm_le
      (hmgf.summable.mul_left C)).trans_eq (by rw [tsum_mul_left, hmgf.tsum_eq])
  have het : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hcoeff : (1 + δ) - 1 - t * (1 + δ) ≤ -(δ ^ 2 / 3) := by
    linarith [one_add_mul_log_sub_ge hδ0.le hδ1]
  have hprod : Real.exp (-x) * (C * Real.exp (x * Real.exp t)) =
      (1 + δ) * Real.exp (((1 + δ) - 1 - t * (1 + δ)) * x) := by
    dsimp only [C]; rw [het]
    have hexp_comb : Real.exp (-x) * (Real.exp (-t * (1 + δ) * x) * Real.exp (x * (1 + δ))) =
        Real.exp (((1 + δ) - 1 - t * (1 + δ)) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-x) * ((1 + δ) * Real.exp (-t * (1 + δ) * x) * Real.exp (x * (1 + δ))) =
      (1 + δ) * (Real.exp (-x) * (Real.exp (-t * (1 + δ) * x) * Real.exp (x * (1 + δ)))) by ring,
      hexp_comb]
  calc
    Real.exp (-x) * (∑' k : ℕ, if (1 + δ) * x - 1 < (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤
        Real.exp (-x) * (C * Real.exp (x * Real.exp t)) := by gcongr
    _ = (1 + δ) * Real.exp (((1 + δ) - 1 - t * (1 + δ)) * x) := hprod
    _ ≤ 2 * Real.exp (-(δ ^ 2 / 3) * x) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoeff hx.le))
        (Real.exp_pos _).le (by norm_num)

private lemma hardyPoissonTail_lower_le {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    Real.exp (-x) * (∑' k : ℕ, if (k : ℝ) < (1 - δ) * x then x ^ k / (k ! : ℝ) else 0) ≤
      Real.exp (-(δ ^ 2 / 3) * x) := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · have hzero : ∀ k : ℕ, (if (k : ℝ) < (1 - 1) * x then x ^ k / (k ! : ℝ) else 0) = 0 :=
      fun k ↦ by simp
    simp_rw [hzero]; simp only [tsum_zero, mul_zero]; exact (Real.exp_pos _).le
  · set t : ℝ := -Real.log (1 - δ)
    have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have hmgf := hasSum_poisson_exp x (-t)
    set C : ℝ := Real.exp (t * (1 - δ) * x)
    have hterm_le : ∀ k : ℕ,
        (if (k : ℝ) < (1 - δ) * x then x ^ k / (k ! : ℝ) else 0) ≤
          C * ((x ^ k / (k ! : ℝ)) * Real.exp ((-t) * k)) := by
      intro k; split_ifs with hk
      · have h1 := Real.one_le_exp (mul_nonneg ht_pos.le (sub_nonneg.mpr hk.le))
        rw [show Real.exp (t * ((1 - δ) * x - (k : ℝ))) = C * Real.exp ((-t) * k) by
          dsimp only [C]; rw [← Real.exp_add]; congr 1; ring] at h1
        exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq
          (by ring)
      · positivity
    have htsum_le :
        (∑' k : ℕ, if (k : ℝ) < (1 - δ) * x then x ^ k / (k ! : ℝ) else 0) ≤
          C * Real.exp (x * Real.exp (-t)) :=
      ((summable_ite_pow_div_factorial _ x hx.le).tsum_le_tsum hterm_le
        (hmgf.summable.mul_left C)).trans_eq (by rw [tsum_mul_left, hmgf.tsum_eq])
    have het : Real.exp (-t) = 1 - δ := by
      simp only [t, neg_neg]; exact Real.exp_log (by linarith)
    have hcoeff : Real.exp (-t) - 1 + t * (1 - δ) ≤ -(δ ^ 2 / 3) := by
      rw [het]; have h2 := one_sub_mul_log_add_ge hδ0.le hδ_lt
      have h3 : δ ^ 2 / 3 ≤ δ ^ 2 / 2 := by nlinarith
      dsimp only [t]; linarith
    have hprod : Real.exp (-x) * (C * Real.exp (x * Real.exp (-t))) =
        Real.exp ((Real.exp (-t) - 1 + t * (1 - δ)) * x) := by
      dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-x) * (∑' k : ℕ, if (k : ℝ) < (1 - δ) * x then x ^ k / (k ! : ℝ) else 0) ≤
          Real.exp (-x) * (C * Real.exp (x * Real.exp (-t))) := by gcongr
      _ = Real.exp ((Real.exp (-t) - 1 + t * (1 - δ)) * x) := hprod
      _ ≤ Real.exp (-(δ ^ 2 / 3) * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoeff hx.le)

/-- Hardy's Poisson tail estimate for `0 < δ ≤ 1` with explicit exponent `δ ^ 2 / 3`:
`hardyPoissonTail δ x = O(exp (-(δ ^ 2 / 3) * x))` as `x → ∞`. -/
theorem hardy_poisson_tail_of_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (fun x : ℝ ↦ hardyPoissonTail δ x) =O[atTop] fun x : ℝ ↦ Real.exp (-(δ ^ 2 / 3) * x) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨3, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (hardyPoissonTail_nonneg δ hx.le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum_hi := summable_ite_pow_div_factorial (fun k : ℕ ↦ (1 + δ) * x - 1 < (k : ℝ)) x hx.le
  have hsum_lo := summable_ite_pow_div_factorial (fun k : ℕ ↦ (k : ℝ) < (1 - δ) * x) x hx.le
  have hsplit : hardyPoissonTail δ x ≤
      Real.exp (-x) * (∑' k : ℕ, if (1 + δ) * x - 1 < (k : ℝ) then x ^ k / (k ! : ℝ) else 0) +
      Real.exp (-x) * (∑' k : ℕ, if (k : ℝ) < (1 - δ) * x then x ^ k / (k ! : ℝ) else 0) := by
    rw [hardyPoissonTail_def, ← mul_add, ← hsum_hi.tsum_add hsum_lo]
    refine mul_le_mul_of_nonneg_left ((summable_ite_pow_div_factorial _ x hx.le).tsum_le_tsum
      (fun k ↦ ?_) (hsum_hi.add hsum_lo)) (Real.exp_pos _).le
    by_cases hk : δ * x < |((k : ℝ) - ⌊x⌋)|
    · simp only [hk, ↓reduceIte]
      rcases lt_abs.mp hk with hgt | hlt
      · simp only [show (1 + δ) * x - 1 < (k : ℝ) by linarith [Int.sub_one_lt_floor x], ↓reduceIte]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · simp only [show (k : ℝ) < (1 - δ) * x by linarith [Int.floor_le x], ↓reduceIte]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    · simp only [hk, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  linarith [hardyPoissonTail_upper_le hδ0 hδ1 hx, hardyPoissonTail_lower_le hδ0 hδ1 hx]

/-- Hardy's Poisson tail estimate for every `δ > 0`: there exists `c > 0` such that
`hardyPoissonTail δ x = O(exp (-c * x))` as `x → ∞`. -/
theorem hardy_poisson_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, (fun x : ℝ ↦ hardyPoissonTail δ x) =O[atTop] fun x : ℝ ↦ Real.exp (-c * x) := by
  let δ' : ℝ := min δ 1
  refine ⟨δ' ^ 2 / 3, by positivity, ?_⟩
  have hbase := hardy_poisson_tail_of_le_one (lt_min hδ zero_lt_one) (min_le_right δ 1)
  rw [Asymptotics.isBigO_iff] at hbase ⊢; obtain ⟨C, hC⟩ := hbase; refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x hxC hx0
  rw [Real.norm_of_nonneg (hardyPoissonTail_nonneg δ hx0)]
  rw [Real.norm_of_nonneg (hardyPoissonTail_nonneg δ' hx0)] at hxC
  exact (hardyPoissonTail_le_of_le (min_le_left δ 1) hx0).trans hxC

private lemma factorial_three_mul_succ_lt (N : ℕ) (hN : 1 ≤ N) :
    ((3 * N + 1)! : ℝ) <
      (33 * 6 * Real.exp 1) * (N : ℝ) * (27 : ℝ) ^ N * (N : ℝ) ^ (3 * N + 1) * Real.exp 1 /
        Real.exp ((3 * N + 1 : ℕ) : ℝ) := by
  let m : ℕ := 3 * N + 1
  have hm1 : 1 ≤ m := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1_R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm1_R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hst := Real.factorial_lt_stirling_robbins hm1
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hsqrt_le : Real.sqrt (2 * Real.pi * (m : ℝ)) ≤ 33 * (N : ℝ) := by
    have hsq : Real.sqrt (2 * Real.pi * (m : ℝ)) ≤ 2 * Real.pi * (m : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hm_le : (m : ℝ) ≤ 4 * (N : ℝ) := by dsimp only [m]; push_cast; linarith
    nlinarith [Real.pi_pos]
  have hm_pow_le : ((m : ℝ) / Real.exp 1) ^ m ≤
      (3 * (N : ℝ)) ^ m * (2 * Real.exp 1) / Real.exp (m : ℝ) := by
    have h1 : (1 + 1 / (3 * (N : ℝ))) ^ (3 * N) ≤ Real.exp 1 := by
      have hle := Real.add_one_le_exp (1 / (3 * (N : ℝ)))
      calc
        (1 + 1 / (3 * (N : ℝ))) ^ (3 * N) ≤ (Real.exp (1 / (3 * (N : ℝ)))) ^ (3 * N) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = Real.exp ((3 * N : ℕ) * (1 / (3 * (N : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by congr 1; push_cast; field_simp [hN_pos.ne']
    have h2 : 1 + 1 / (3 * (N : ℝ)) ≤ 2 := by
      have hle1 : (1 : ℝ) / (3 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hm_eq : (m : ℝ) = (3 * (N : ℝ)) * (1 + 1 / (3 * (N : ℝ))) := by
      dsimp only [m]; push_cast; field_simp [hN_pos.ne']
    have hpow_m : (m : ℝ) ^ m ≤ (3 * (N : ℝ)) ^ m * (2 * Real.exp 1) := by
      calc
        (m : ℝ) ^ m = (3 * (N : ℝ)) ^ m * (1 + 1 / (3 * (N : ℝ))) ^ m := by rw [hm_eq, mul_pow]
        _ = (3 * (N : ℝ)) ^ m *
            ((1 + 1 / (3 * (N : ℝ))) ^ (3 * N) * (1 + 1 / (3 * (N : ℝ)))) := by
          dsimp only [m]; rw [pow_succ (1 + 1 / (3 * (N : ℝ))) (3 * N)]
        _ ≤ (3 * (N : ℝ)) ^ m * (Real.exp 1 * 2) := by gcongr
        _ = (3 * (N : ℝ)) ^ m * (2 * Real.exp 1) := by ring
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    exact div_le_div_of_nonneg_right hpow_m (Real.exp_pos _).le
  have hexp_12_le : Real.exp (1 / (12 * (m : ℝ))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hfac_lt := hst.trans_le (mul_le_mul
    (mul_le_mul hsqrt_le hm_pow_le (by positivity) (by positivity))
    hexp_12_le (by positivity) (by positivity))
  have h3pow : (3 * (N : ℝ)) ^ m = 3 * 27 ^ N * (N : ℝ) ^ m := by
    have h3m : (3 : ℝ) ^ m = 3 * 27 ^ N := by
      dsimp only [m]; rw [pow_succ, pow_mul]; norm_num; ring
    rw [mul_pow, h3m]
  have hden_eq : (33 * (N : ℝ)) * ((3 * (N : ℝ)) ^ m * (2 * Real.exp 1) / Real.exp (m : ℝ)) *
      Real.exp 1 = (33 * 6 * Real.exp 1) * (N : ℝ) * (27 : ℝ) ^ N * (N : ℝ) ^ m * Real.exp 1 /
        Real.exp (m : ℝ) := by rw [h3pow]; ring
  rwa [hden_eq] at hfac_lt

/-- Counterexample showing the `c = δ ^ 2 / 3` rate in Hardy's lemma fails for `δ = 2`:
`hardyPoissonTail 2 x` is not `O(exp (-(2 ^ 2 / 3) * x))` as `x → ∞`. -/
theorem not_hardy_poisson_tail_two :
    ¬ ((fun x : ℝ ↦ hardyPoissonTail 2 x) =O[atTop]
      fun x : ℝ ↦ Real.exp (-(2 ^ 2 / 3) * x)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO; obtain ⟨C, hC⟩ := hO
  rw [eventually_atTop] at hC; obtain ⟨X₀, hX₀⟩ := hC
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10 : (27 : ℝ) ^ 3 < Real.exp 10 := by
    have hpow : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := by gcongr
    have he10 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (27 : ℝ) ^ 3 < (2.7 : ℝ) ^ 10 by norm_num]
  have hr_gt : (27 : ℝ) < Real.exp (10 / 3) := by
    have h3 : (Real.exp (10 / 3)) ^ 3 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 3 ≠ 0)).mp
      (by linarith)
  let r : ℝ := Real.exp (10 / 3) / 27
  let ε : ℝ := r - 1
  have hr1 : 1 < r := (one_lt_div (by norm_num : (0 : ℝ) < 27)).mpr hr_gt
  have hε : 0 < ε := sub_pos.mpr hr1
  let c₀ : ℝ := 1 / (33 * 6 * Real.exp 1)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max X₀ 2) (2 * max C 0 / (c₀ * ε ^ 2) + 1))
  have hNX : X₀ ≤ (N : ℝ) := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN.le
  have hN2 : 2 ≤ N := by exact_mod_cast (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN.le
  have hN1 : 1 ≤ N := by omega
  have hNC : 2 * max C 0 / (c₀ * ε ^ 2) + 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hbound := hX₀ (N : ℝ) hNX
  rw [Real.norm_of_nonneg (hardyPoissonTail_nonneg 2 (Nat.cast_nonneg N)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  let m : ℕ := 3 * N + 1
  have hcond : (2 : ℝ) * (N : ℝ) < |((m : ℝ) - ⌊(N : ℝ)⌋)| := by
    rw [Int.floor_natCast, Int.cast_natCast]
    have hm_sub : (m : ℝ) - (N : ℝ) = 2 * (N : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    rw [hm_sub, abs_of_nonneg (by positivity)]; linarith
  have hterm_le : Real.exp (-(N : ℝ)) * ((N : ℝ) ^ m / (m ! : ℝ)) ≤ hardyPoissonTail 2 N := by
    rw [hardyPoissonTail_def]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hsum := summable_ite_pow_div_factorial
      (fun k : ℕ ↦ (2 : ℝ) * (N : ℝ) < |((k : ℝ) - ⌊(N : ℝ)⌋)|) (N : ℝ) (Nat.cast_nonneg N)
    simpa only [hcond, ↓reduceIte] using hsum.le_tsum m fun k _ ↦ by split_ifs <;> positivity
  have hC_ge : Real.exp (4 / 3 * (N : ℝ)) * (Real.exp (-(N : ℝ)) * ((N : ℝ) ^ m / (m ! : ℝ))) ≤
      C := by
    have hexp1 : Real.exp (4 / 3 * (N : ℝ)) * Real.exp (-(2 ^ 2 / 3) * (N : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    exact (mul_le_mul_of_nonneg_left (hterm_le.trans hbound) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, hexp1, mul_one])
  have hN_pos : (0 : ℝ) < N := by positivity
  have hfac_lt := factorial_three_mul_succ_lt N hN1
  have hlower : c₀ * (r ^ N / (N : ℝ)) <
      Real.exp (4 / 3 * (N : ℝ)) * (Real.exp (-(N : ℝ)) * ((N : ℝ) ^ m / (m ! : ℝ))) := by
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_diff : Real.exp (4 / 3 * (N : ℝ)) * Real.exp (-(N : ℝ)) = Real.exp ((N : ℝ) / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show Real.exp (4 / 3 * (N : ℝ)) * (Real.exp (-(N : ℝ)) * ((N : ℝ) ^ m / (m ! : ℝ))) =
      Real.exp ((N : ℝ) / 3) * (N : ℝ) ^ m / (m ! : ℝ) by rw [← mul_assoc, hexp_diff]; ring]
    have hrN : r ^ N = Real.exp (10 / 3 * (N : ℝ)) / (27 : ℝ) ^ N := by
      dsimp only [r]; rw [div_pow, ← Real.exp_nat_mul]; ring_nf
    have hexp_m : Real.exp (m : ℝ) = Real.exp (3 * (N : ℝ) + 1) := by
      dsimp only [m]; push_cast; ring_nf
    have hexp_sum : Real.exp ((N : ℝ) / 3) * Real.exp (3 * (N : ℝ) + 1) =
        Real.exp (10 / 3 * (N : ℝ)) * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hRHS_eq : c₀ * (r ^ N / (N : ℝ)) = Real.exp ((N : ℝ) / 3) * (N : ℝ) ^ m /
        ((33 * 6 * Real.exp 1) * (N : ℝ) * (27 : ℝ) ^ N * (N : ℝ) ^ m * Real.exp 1 /
          Real.exp (m : ℝ)) := by
      dsimp only [c₀]; rw [hrN, hexp_m]
      have hNm_ne : (N : ℝ) ^ m ≠ 0 := pow_ne_zero _ hN_pos.ne'
      have h27_ne : (27 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
      have he1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
      have hexp_ne : Real.exp (3 * (N : ℝ) + 1) ≠ 0 := (Real.exp_pos _).ne'
      calc
        1 / (33 * 6 * Real.exp 1) * (Real.exp (10 / 3 * (N : ℝ)) / (27 : ℝ) ^ N / (N : ℝ)) =
            (Real.exp (10 / 3 * (N : ℝ)) * Real.exp 1) * Real.exp (3 * (N : ℝ) + 1) /
              ((33 * 6 * Real.exp 1) * (N : ℝ) * (27 : ℝ) ^ N * Real.exp 1 *
                Real.exp (3 * (N : ℝ) + 1)) := by field_simp [hN_pos.ne', h27_ne, he1_ne, hexp_ne]
        _ = (Real.exp ((N : ℝ) / 3) * Real.exp (3 * (N : ℝ) + 1)) * Real.exp (3 * (N : ℝ) + 1) /
              ((33 * 6 * Real.exp 1) * (N : ℝ) * (27 : ℝ) ^ N * Real.exp 1 *
                Real.exp (3 * (N : ℝ) + 1)) := by rw [← hexp_sum]
        _ = _ := by field_simp [hN_pos.ne', hNm_ne, h27_ne, he1_ne, hexp_ne]
    rw [hRHS_eq]; exact div_lt_div_of_pos_left (by positivity) hfac_pos hfac_lt
  have hr_binom : (N : ℝ) * ((N : ℝ) - 1) / 2 * ε ^ 2 ≤ r ^ N := by
    rw [show r = ε + 1 by dsimp only [ε]; ring, add_pow]
    have hsingle := Finset.single_le_sum (f := fun k ↦ ε ^ k * (1 : ℝ) ^ (N - k) * (N.choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN2))
    have hchoose : (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self N).two_dvd (by norm_num)]
      push_cast [hN1]; ring
    rw [one_pow, mul_one, hchoose] at hsingle; linarith
  have hr_div : ((N : ℝ) - 1) / 2 * ε ^ 2 ≤ r ^ N / (N : ℝ) :=
    (le_div_iff₀ hN_pos).mpr (by linarith)
  have h1 : 2 * max C 0 / (c₀ * ε ^ 2) < (N : ℝ) - 1 := by linarith
  have h2 := (div_lt_iff₀ (by positivity : 0 < c₀ * ε ^ 2)).mp h1
  have hle : c₀ * (((N : ℝ) - 1) / 2 * ε ^ 2) ≤ c₀ * (r ^ N / (N : ℝ)) := by gcongr
  linarith [le_max_left C 0]

end HardyPoissonTail

section SzaszTail

private lemma szasz_tail_index_shift {x γ δ B : ℝ} {n k : ℕ} (hx : 0 < x) (hγ : 0 < γ)
    (hn_pos : 0 < (n : ℝ)) (hn_inv : 1 / γ < (n : ℝ)) (hB1 : 1 < B) (hB2 : B ≤ 2)
    (hB_sub_γ : B - 1 ≤ γ / (2 * x)) (hδ_le : δ ≤ γ / (2 * x))
    (hk : 2 * γ < |((k : ℝ) / n - x)|) :
    δ * ((n : ℝ) * x * B) < |((k : ℝ) - ⌊(n : ℝ) * x * B⌋)| := by
  have h1_lt : 1 < γ * (n : ℝ) := (div_lt_iff₀' hγ).mp hn_inv
  have hk2 : 2 * γ * (n : ℝ) < |((k : ℝ) - (n : ℝ) * x)| := by
    have heq : |(k : ℝ) / (n : ℝ) - x| = |((k : ℝ) - (n : ℝ) * x)| / (n : ℝ) := by
      rw [show (k : ℝ) / (n : ℝ) - x = ((k : ℝ) - (n : ℝ) * x) / (n : ℝ) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos]
    rwa [heq, lt_div_iff₀ hn_pos] at hk
  have hfloor_ub : (⌊(n : ℝ) * x * B⌋ : ℝ) - (n : ℝ) * x ≤ γ / 2 * (n : ℝ) := by
    have hfl := Int.floor_le ((n : ℝ) * x * B)
    have hmul := mul_le_mul_of_nonneg_left hB_sub_γ (by positivity : 0 ≤ (n : ℝ) * x)
    rw [show (n : ℝ) * x * (γ / (2 * x)) = γ / 2 * (n : ℝ) by field_simp [hx.ne']] at hmul
    linarith
  have hfloor_lb : -(γ * (n : ℝ)) < (⌊(n : ℝ) * x * B⌋ : ℝ) - (n : ℝ) * x := by
    have hfl := Int.sub_one_lt_floor ((n : ℝ) * x * B)
    have hnn : 0 ≤ (n : ℝ) * x * (B - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hB1.le)
    linarith
  have hfloor_abs : |((⌊(n : ℝ) * x * B⌋ : ℝ) - (n : ℝ) * x)| < γ * (n : ℝ) :=
    abs_lt.mpr ⟨hfloor_lb, by linarith⟩
  have htri : |((k : ℝ) - (n : ℝ) * x)| ≤
      |((k : ℝ) - ⌊(n : ℝ) * x * B⌋)| + |((⌊(n : ℝ) * x * B⌋ : ℝ) - (n : ℝ) * x)| := by
    rw [show (k : ℝ) - (n : ℝ) * x =
      ((k : ℝ) - ⌊(n : ℝ) * x * B⌋) + ((⌊(n : ℝ) * x * B⌋ : ℝ) - (n : ℝ) * x) by ring]
    exact abs_add_le _ _
  have hγn : γ * (n : ℝ) < |((k : ℝ) - ⌊(n : ℝ) * x * B⌋)| := by linarith
  have hδn : δ * ((n : ℝ) * x * B) ≤ γ * (n : ℝ) :=
    ((mul_le_mul hδ_le (mul_le_mul_of_nonneg_left hB2 (by positivity))
      (by positivity) (by positivity)).trans_eq (by field_simp [hx.ne']))
  exact lt_of_le_of_lt hδn hγn

/-- Exponential decay of weighted Szász tails: for `0 < b n → 1`, `x > 0`, and `β > 0`, there
exists `c > 0` such that `∑_{k ≥ 0, |k / n - x| > β} s_{n,k}(x) b_n^k = O(e^{-cn})`. -/
theorem szasz_tail_mul_pow_isBigO_exp {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_tendsto : Tendsto b atTop (𝓝 1)) {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    ∃ c > 0,
      (fun n : ℕ ↦
        ∑' k : ℕ, if β < |((k : ℝ) / n - x)| then szaszBasis n k x * (b n) ^ k else 0)
        =O[atTop] fun n : ℕ ↦ Real.exp (-c * n) := by
  let β' : ℝ := min β 1
  have hβ'0 : 0 < β' := lt_min hβ zero_lt_one
  let γ : ℝ := β' / 2
  have hγ : 0 < γ := by positivity
  let δ : ℝ := min (γ / (2 * x)) 1
  have hδ0 : 0 < δ := lt_min (by positivity) zero_lt_one
  let B : ℝ := 1 + min (1 / 2) (min (γ / (2 * x)) (δ ^ 2 / 6))
  have hB1 : 1 < B := lt_add_of_pos_right 1 (lt_min (by norm_num) (lt_min (by positivity)
    (by positivity)))
  have hB2 : B ≤ 2 := by linarith [min_le_left (1 / 2) (min (γ / (2 * x)) (δ ^ 2 / 6))]
  have hB_sub_γ : B - 1 ≤ γ / (2 * x) := by
    linarith [(min_le_right (1 / 2) _).trans (min_le_left (γ / (2 * x)) (δ ^ 2 / 6))]
  have hB_sub_δ : B - 1 ≤ δ ^ 2 / 6 := by
    linarith [(min_le_right (1 / 2) _).trans (min_le_right (γ / (2 * x)) (δ ^ 2 / 6))]
  let c : ℝ := (δ ^ 2 / 3) * x * B - (B - 1) * x
  have hc : 0 < c := by
    have hB_mul : δ ^ 2 / 3 < (δ ^ 2 / 3) * B := lt_mul_of_one_lt_right (by positivity) hB1
    rw [show c = x * ((δ ^ 2 / 3) * B - (B - 1)) by dsimp only [c]; ring]
    exact mul_pos hx (by linarith)
  refine ⟨c, hc, ?_⟩
  have hhardy := (hardy_poisson_tail_of_le_one hδ0 (min_le_right _ 1)).comp_tendsto
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hx).atTop_mul_const (by linarith : 0 < B))
  rw [Asymptotics.isBigO_iff] at hhardy ⊢; obtain ⟨C, hC⟩ := hhardy
  refine ⟨C, ?_⟩
  filter_upwards [hC, hb_tendsto.eventually_lt_const hB1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / γ)] with n hnC hbn hn1 hn_inv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum_full : Summable fun k : ℕ ↦ szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k := by
    rw [show (fun k : ℕ ↦ szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k) =
        fun k : ℕ ↦ Real.exp (-(n : ℝ) * x) * (((n : ℝ) * x * b n) ^ k / (k ! : ℝ)) from
      funext fun k ↦ by rw [szaszBasis_natCast, mul_pow]; ring]
    exact (Real.summable_pow_div_factorial _).mul_left _
  have hsum_lhs : Summable fun k : ℕ ↦
      if β < |((k : ℝ) / n - x)| then szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k else 0 := by
    refine .of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_full <;>
      · split_ifs
        · first | exact mul_nonneg (szaszBasis_nonneg hn_pos.le k hx.le)
                    (pow_nonneg (hb_pos n).le k)
                | exact le_rfl
        · first | exact le_rfl
                | exact mul_nonneg (szaszBasis_nonneg hn_pos.le k hx.le)
                    (pow_nonneg (hb_pos n).le k)
  have hsum_hardy := summable_ite_pow_div_factorial
    (fun k : ℕ ↦ δ * ((n : ℝ) * x * B) < |((k : ℝ) - ⌊(n : ℝ) * x * B⌋)|)
    ((n : ℝ) * x * B) (by positivity)
  have hterm_le : ∀ k : ℕ,
      (if β < |((k : ℝ) / n - x)| then szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k else 0) ≤
        Real.exp ((B - 1) * x * (n : ℝ)) * (Real.exp (-((n : ℝ) * x * B)) *
          (if δ * ((n : ℝ) * x * B) < |((k : ℝ) - ⌊(n : ℝ) * x * B⌋)| then
            ((n : ℝ) * x * B) ^ k / (k ! : ℝ) else 0)) := by
    intro k; split_ifs with hk hk_h
    · rw [szaszBasis_natCast]
      have hb_pow : (b n) ^ k ≤ B ^ k := pow_le_pow_left₀ (hb_pos n).le hbn.le k
      have hexp_eq : Real.exp (-(n : ℝ) * x) =
          Real.exp ((B - 1) * x * (n : ℝ)) * Real.exp (-((n : ℝ) * x * B)) := by
        rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left hb_pow (by positivity)).trans_eq
        (by rw [hexp_eq, mul_pow, mul_pow]; ring)
    · exfalso
      exact hk_h (szasz_tail_index_shift hx hγ hn_pos hn_inv hB1 hB2 hB_sub_γ (min_le_left _ 1)
        (lt_of_le_of_lt (by linarith [min_le_left β 1, show 2 * γ = β' by dsimp only [γ]; ring])
          hk))
    · positivity
    · positivity
  have hsum_le :
      (∑' k : ℕ, if β < |((k : ℝ) / n - x)| then szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k else 0) ≤
        Real.exp ((B - 1) * x * (n : ℝ)) * hardyPoissonTail δ ((n : ℝ) * x * B) := by
    have hmaj := (hsum_hardy.mul_left (Real.exp (-((n : ℝ) * x * B)))).mul_left
      (Real.exp ((B - 1) * x * (n : ℝ)))
    have hle := hsum_lhs.tsum_le_tsum hterm_le hmaj
    rw [tsum_mul_left, tsum_mul_left, ← hardyPoissonTail_def] at hle; exact hle
  have hnonneg : 0 ≤ ∑' k : ℕ,
      if β < |((k : ℝ) / n - x)| then szaszBasis (n : ℝ) (k : ℤ) x * (b n) ^ k else 0 :=
    tsum_nonneg fun k ↦ by
      split_ifs
      · exact mul_nonneg (szaszBasis_nonneg hn_pos.le k hx.le) (pow_nonneg (hb_pos n).le k)
      · exact le_rfl
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  change ‖hardyPoissonTail δ ((n : ℝ) * x * B)‖ ≤
    C * ‖Real.exp (-(δ ^ 2 / 3) * ((n : ℝ) * x * B))‖ at hnC
  rw [Real.norm_of_nonneg (hardyPoissonTail_nonneg δ (by positivity)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hnC
  have hexp_c : Real.exp ((B - 1) * x * (n : ℝ)) * Real.exp (-(δ ^ 2 / 3) * ((n : ℝ) * x * B)) =
      Real.exp (-c * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left hnC (Real.exp_pos _).le)).trans_eq
    (by rw [mul_left_comm, hexp_c, mul_comm C])

end SzaszTail

section LocalizationTheorem

private lemma summable_ite_szaszOp_term {n A : ℝ} (hAn : A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (x : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    Summable fun k : ℕ ↦
      if P k then
        szaszBasis n (k + j) x * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n k t * f t)
      else 0 := by
  refine (summable_szaszOp hAn j hf x).norm.of_norm_bounded fun k ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

private lemma shift_add_int_eq (g : ℕ → ℝ) (j : ℤ) :
    (j ≤ 0 → ∀ m : ℕ, (if ((m + (-j).toNat : ℕ) : ℤ) + j < 0 then 0 else
      g (((m + (-j).toNat : ℕ) : ℤ) + j).toNat) = g m) ∧
    (0 ≤ j → ∀ k : ℕ, (if (k : ℤ) + j < 0 then 0 else g ((k : ℤ) + j).toNat) =
      g (k + j.toNat)) := by
  refine ⟨fun hj0 m ↦ ?_, fun hj0 k ↦ ?_⟩
  · have h1 : ¬ (((m + (-j).toNat : ℕ) : ℤ) + j < 0) := by omega
    have h2 : (((m + (-j).toNat : ℕ) : ℤ) + j).toNat = m := by omega
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ ((k : ℤ) + j < 0) := by omega
    have h2 : ((k : ℤ) + j).toNat = k + j.toNat := by omega
    simp only [h1, h2, ↓reduceIte]

private lemma summable_shift_add_int {g : ℕ → ℝ} (hg : Summable g) (j : ℤ) :
    Summable fun k : ℕ ↦ if (k : ℤ) + j < 0 then 0 else g ((k : ℤ) + j).toNat := by
  by_cases hj0 : j ≤ 0
  · rw [← summable_nat_add_iff (-j).toNat]
    rwa [funext ((shift_add_int_eq g j).1 hj0)]
  · rw [funext ((shift_add_int_eq g j).2 (le_of_not_ge hj0))]
    exact (summable_nat_add_iff j.toNat).mpr hg

private lemma tsum_shift_add_int_le {g : ℕ → ℝ} (hg_nn : ∀ m, 0 ≤ g m) (hg : Summable g)
    (j : ℤ) :
    (∑' k : ℕ, if (k : ℤ) + j < 0 then 0 else g ((k : ℤ) + j).toNat) ≤ ∑' m : ℕ, g m := by
  by_cases hj0 : j ≤ 0
  · let s : ℕ := (-j).toNat
    have hzero : ∀ k < s, (if (k : ℤ) + j < 0 then 0 else g ((k : ℤ) + j).toNat) = 0 := fun k hk ↦
      by simp only [show (k : ℤ) + j < 0 by omega, ↓reduceIte]
    have hshift := ((summable_shift_add_int hg j).sum_add_tsum_nat_add s).symm.trans (by
      rw [Finset.sum_eq_zero (fun k hk ↦ hzero k (Finset.mem_range.mp hk)), zero_add])
    rw [hshift, funext ((shift_add_int_eq g j).1 hj0)]
  · rw [funext ((shift_add_int_eq g j).2 (le_of_not_ge hj0))]
    have hsplit := hg.sum_add_tsum_nat_add j.toNat
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range j.toNat, g i := Finset.sum_nonneg fun i _ ↦ hg_nn i
    linarith

private lemma abs_integral_szaszBasis_mul_le' {n A K : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    {f : ℝ → ℝ} (hf : MemExpGrowthClass A f)
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t)) (m : ℕ) :
    |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤ K * (n / (n - A)) ^ (m + 1) := by
  have hn_pos : 0 < n := lt_of_le_of_lt hA hAn
  have hnorm : |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤
      ∫ t in Set.Ioi (0 : ℝ), K * (szaszBasis n (m : ℤ) t * Real.exp (A * t)) := by
    calc
      |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| =
          ‖∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖szaszBasis n (m : ℤ) t * f t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), K * (szaszBasis n (m : ℤ) t * Real.exp (A * t)) := by
          refine setIntegral_mono_on
            (integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hf).norm
            ((integrableOn_szaszBasis_mul_exp hAn m).const_mul K) measurableSet_Ioi
            fun t ht ↦ ?_
          have hsb := szaszBasis_nonneg hn_pos.le m (Ioi_subset_Ici_self ht)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb]
          exact (mul_le_mul_of_nonneg_left (hbound t (Ioi_subset_Ici_self ht)) hsb).trans_eq
            (by ring)
  rw [integral_const_mul, integral_szaszBasis_mul_exp hAn m] at hnorm
  rw [abs_mul, abs_of_pos hn_pos]
  calc
    n * |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤
        n * (K * ((n / (n - A)) ^ m / (n - A))) := by gcongr
    _ = K * (n / (n - A)) ^ (m + 1) := by rw [pow_succ]; ring

private lemma szaszOp_localization_zero {f : ℝ → ℝ} {A : ℝ} (hf : MemExpGrowthClass A f) (j : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hvan : ∀ t ∈ Set.Ioo (0 - δ) (0 + δ) ∩ Set.Ici 0, f t = 0) :
    ∃ c > 0, (fun n : ℕ ↦ szaszOp n j f 0) =O[atTop] fun n : ℕ ↦ Real.exp (-c * n) := by
  by_cases hj : 1 ≤ j
  · refine ⟨1, zero_lt_one, ?_⟩
    have h0 : f 0 = 0 := hvan 0 ⟨⟨by linarith, by linarith⟩, Set.self_mem_Ici⟩
    rw [show (fun n : ℕ ↦ szaszOp n j f 0) = 0 from funext fun n ↦ by
      rw [szaszOp_zero_of_one_le (n : ℝ) hj f, h0, Pi.zero_apply]]
    exact Asymptotics.isBigO_zero _ _
  · have hj0 : j ≤ 0 := by omega
    obtain ⟨K, hK, hbound⟩ := hf.exists_bound
    let r : ℕ := (-j).toNat
    have hr : -j = (r : ℤ) := by omega
    have hpow_o : (fun n : ℕ ↦ (n : ℝ) ^ (r + 1)) =O[atTop]
        fun n : ℕ ↦ Real.exp ((δ / 2) * (n : ℝ)) :=
      (_root_.isLittleO_pow_exp_pos_mul_atTop (r + 1)
        (by positivity : 0 < δ / 2)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isBigO_iff] at hpow_o; obtain ⟨C, hC⟩ := hpow_o
    refine ⟨δ / 2, by positivity, ?_⟩; rw [Asymptotics.isBigO_iff]
    refine ⟨K * Real.exp ((A + 1) * δ) * C, ?_⟩
    filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually_gt_atTop (A + 1)] with n hnC hnA1
    have hAn : A < (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith [hf.nonneg]
    rw [szaszOp_zero_of_nonpos (n : ℝ) hj0 f, hr]
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ K * (n : ℝ) ^ r * Real.exp (-((n : ℝ) - A - 1) * δ) *
          szaszBasis 1 (r : ℤ) t) (Set.Ioi 0) :=
      (integrableOn_szaszBasis_mul_pow zero_lt_one r 0).congr_fun
        (fun t _ ↦ by simp only [pow_zero, mul_one]) measurableSet_Ioi |>.const_mul _
    have hmono : |∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (r : ℤ) t * f t| ≤
        ∫ t in Set.Ioi (0 : ℝ), K * (n : ℝ) ^ r * Real.exp (-((n : ℝ) - A - 1) * δ) *
          szaszBasis 1 (r : ℤ) t := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn (r : ℤ) hf).norm
          hdom_int measurableSet_Ioi fun t ht ↦ ?_)
      have ht0 : 0 < t := ht
      by_cases htδ : t < δ
      · rw [hvan t ⟨⟨by linarith, by linarith⟩, ht0.le⟩, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hK.le (pow_nonneg hn_pos.le r))
          (Real.exp_pos _).le) (szaszBasis_nonneg zero_le_one r ht0.le)
      · have hδt : δ ≤ t := not_lt.mp htδ
        have hsb_nn := szaszBasis_nonneg hn_pos.le (r : ℤ) ht0.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb_nn]
        have hexp_t : Real.exp (-((n : ℝ) - A - 1) * t) ≤
            Real.exp (-((n : ℝ) - A - 1) * δ) :=
          Real.exp_le_exp.mpr (by nlinarith [show 0 < (n : ℝ) - A - 1 by linarith])
        have hexp : Real.exp (-(n : ℝ) * t) * Real.exp (A * t) =
            Real.exp (-((n : ℝ) - A - 1) * t) * Real.exp (-1 * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have heq : szaszBasis (n : ℝ) (r : ℤ) t * (K * Real.exp (A * t)) =
            K * (n : ℝ) ^ r * Real.exp (-((n : ℝ) - A - 1) * t) * szaszBasis 1 (r : ℤ) t := by
          rw [szaszBasis_natCast, szaszBasis_natCast, one_mul, mul_pow]
          rw [show (n : ℝ) ^ r * t ^ r / (r ! : ℝ) * Real.exp (-(n : ℝ) * t) *
            (K * Real.exp (A * t)) = K * (n : ℝ) ^ r *
            (Real.exp (-(n : ℝ) * t) * Real.exp (A * t)) * (t ^ r / (r ! : ℝ)) by ring, hexp]
          ring
        refine (mul_le_mul_of_nonneg_left (hbound t ht0.le) hsb_nn).trans ?_
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t (by positivity))
          (szaszBasis_nonneg zero_le_one r ht0.le)
    have hint1 : ∫ t in Set.Ioi (0 : ℝ), szaszBasis 1 (r : ℤ) t = 1 := by
      have h := integral_szaszBasis_mul_pow zero_lt_one r 0
      simp only [pow_zero, mul_one, add_zero, one_pow] at h
      rwa [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))] at h
    rw [integral_const_mul, hint1, mul_one] at hmono
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos, Real.norm_of_nonneg (Real.exp_pos _).le]
    change ‖(n : ℝ) ^ (r + 1)‖ ≤ C * ‖Real.exp ((δ / 2) * (n : ℝ))‖ at hnC
    rw [Real.norm_of_nonneg (pow_nonneg hn_pos.le (r + 1)),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hnC
    have hexp_split : Real.exp (-((n : ℝ) - A - 1) * δ) =
        Real.exp ((A + 1) * δ) * Real.exp (-δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp ((δ / 2) * (n : ℝ)) * Real.exp (-δ * (n : ℝ)) =
        Real.exp (-(δ / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      (n : ℝ) * |∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (r : ℤ) t * f t| ≤
          (n : ℝ) * (K * (n : ℝ) ^ r * Real.exp (-((n : ℝ) - A - 1) * δ)) := by gcongr
      _ = K * Real.exp ((A + 1) * δ) * ((n : ℝ) ^ (r + 1) * Real.exp (-δ * (n : ℝ))) := by
        rw [hexp_split, pow_succ']; ring
      _ ≤ K * Real.exp ((A + 1) * δ) *
          ((C * Real.exp ((δ / 2) * (n : ℝ))) * Real.exp (-δ * (n : ℝ))) := by gcongr
      _ = K * Real.exp ((A + 1) * δ) * C * Real.exp (-(δ / 2) * (n : ℝ)) := by
        rw [mul_assoc (C : ℝ), hexp_half]; ring

private lemma szaszOp_T1_term_major {f : ℝ → ℝ} {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hf : MemExpGrowthClass A f) (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t))
    (j : ℤ) {x β : ℝ} (hx : 0 < x) {n : ℕ} (hn_pos : 0 < (n : ℝ)) (hAn : A < (n : ℝ))
    (hAn2 : 2 * A < (n : ℝ)) (hb_pos : 0 < Real.exp (A / ((n : ℝ) - A)))
    (hj_div : (j.natAbs : ℝ) / (n : ℝ) < β / 2) (k : ℕ) :
    (if β < |((k : ℝ) / n - x)| then
      szaszBasis (n : ℝ) (k + j) x *
        |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| else 0) ≤
    2 * K * Real.exp (j.natAbs : ℝ) *
      (if (k : ℤ) + j < 0 then 0 else
        if β / 2 < |((((k : ℤ) + j).toNat : ℝ)) / n - x| then
          szaszBasis (n : ℝ) (((k : ℤ) + j).toNat : ℤ) x *
            (Real.exp (A / ((n : ℝ) - A))) ^ (k + j).toNat else 0) := by
  have hnA_pos : 0 < (n : ℝ) - A := sub_pos.mpr hAn
  have hAn_le1 : A / ((n : ℝ) - A) ≤ 1 := (div_le_one hnA_pos).mpr (by linarith)
  have hratio_le2 : (n : ℝ) / ((n : ℝ) - A) ≤ 2 := (div_le_iff₀ hnA_pos).mpr (by linarith)
  have hratio_exp : (n : ℝ) / ((n : ℝ) - A) ≤ Real.exp (A / ((n : ℝ) - A)) := by
    rw [show (n : ℝ) / ((n : ℝ) - A) = 1 + A / ((n : ℝ) - A) by field_simp [hnA_pos.ne']; ring]
    linarith [Real.add_one_le_exp (A / ((n : ℝ) - A))]
  by_cases hkj : (k : ℤ) + j < 0
  · simp only [hkj, ↓reduceIte, mul_zero]; split_ifs
    · rw [szaszBasis_of_neg _ hkj, zero_mul]
    · exact le_rfl
  · have hkj0 : 0 ≤ (k : ℤ) + j := not_lt.mp hkj
    set m : ℕ := ((k : ℤ) + j).toNat
    have hm_eq : (m : ℤ) = (k : ℤ) + j := Int.toNat_of_nonneg hkj0
    simp only [hkj, ↓reduceIte]
    by_cases hkβ : β < |((k : ℝ) / n - x)|
    · have hmβ : β / 2 < |((m : ℝ) / n - x)| := by
        have hmR : (m : ℝ) = (k : ℝ) + (j : ℝ) := by exact_mod_cast hm_eq
        have hjabs : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        have htri : |((k : ℝ) / n - x)| ≤ |((m : ℝ) / n - x)| + (j.natAbs : ℝ) / n := by
          rw [show (k : ℝ) / n - x = ((m : ℝ) / n - x) - (j : ℝ) / n by rw [hmR]; ring, ← hjabs]
          exact (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos hn_pos])
        linarith
      simp only [hkβ, hmβ, ↓reduceIte]
      have hint := abs_integral_szaszBasis_mul_le' hA.le hAn hf hbound k
      have hpow_le : ((n : ℝ) / ((n : ℝ) - A)) ^ (k + 1) ≤
          2 * Real.exp ((k : ℝ) * (A / ((n : ℝ) - A))) := by
        rw [pow_succ']
        calc
          ((n : ℝ) / ((n : ℝ) - A)) * ((n : ℝ) / ((n : ℝ) - A)) ^ k ≤
              2 * (Real.exp (A / ((n : ℝ) - A))) ^ k :=
            mul_le_mul hratio_le2 (pow_le_pow_left₀ (div_nonneg hn_pos.le hnA_pos.le) hratio_exp k)
              (pow_nonneg (div_nonneg hn_pos.le hnA_pos.le) k) (by norm_num)
          _ = 2 * Real.exp ((k : ℝ) * (A / ((n : ℝ) - A))) := by rw [← Real.exp_nat_mul]
      have hexp_j : Real.exp (-((j : ℝ) * (A / ((n : ℝ) - A)))) ≤ Real.exp (j.natAbs : ℝ) := by
        apply Real.exp_le_exp.mpr
        have h2 : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        have hj_le : -(j : ℝ) ≤ (j.natAbs : ℝ) := by linarith [neg_le_abs (j : ℝ)]
        calc
          -((j : ℝ) * (A / ((n : ℝ) - A))) = (-(j : ℝ)) * (A / ((n : ℝ) - A)) := by ring
          _ ≤ (j.natAbs : ℝ) * 1 := by gcongr
          _ = (j.natAbs : ℝ) := mul_one _
      have hexp_km : Real.exp ((k : ℝ) * (A / ((n : ℝ) - A))) =
          Real.exp (-((j : ℝ) * (A / ((n : ℝ) - A)))) * (Real.exp (A / ((n : ℝ) - A))) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        have hmR : (m : ℝ) = (k : ℝ) + (j : ℝ) := by exact_mod_cast hm_eq
        rw [hmR]; ring
      rw [show szaszBasis (n : ℝ) (k + j) x = szaszBasis (n : ℝ) (m : ℤ) x by rw [hm_eq]]
      calc
        szaszBasis (n : ℝ) (m : ℤ) x *
            |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| ≤
            szaszBasis (n : ℝ) (m : ℤ) x * (K * ((n : ℝ) / ((n : ℝ) - A)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hint (szaszBasis_nonneg hn_pos.le _ hx.le)
        _ ≤ szaszBasis (n : ℝ) (m : ℤ) x *
            (K * (2 * Real.exp ((k : ℝ) * (A / ((n : ℝ) - A))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hK.le)
            (szaszBasis_nonneg hn_pos.le _ hx.le)
        _ = 2 * K * Real.exp (-((j : ℝ) * (A / ((n : ℝ) - A)))) *
            (szaszBasis (n : ℝ) (m : ℤ) x * (Real.exp (A / ((n : ℝ) - A))) ^ m) := by
          rw [hexp_km]; ring
        _ ≤ 2 * K * Real.exp (j.natAbs : ℝ) *
            (szaszBasis (n : ℝ) (m : ℤ) x * (Real.exp (A / ((n : ℝ) - A))) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_j (by positivity))
            (mul_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le) (pow_nonneg hb_pos.le m))
    · simp only [hkβ, ↓reduceIte]; refine mul_nonneg (by positivity) ?_; split_ifs
      · exact mul_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le) (pow_nonneg hb_pos.le m)
      · exact le_rfl

private lemma szaszOp_T1_isBigO_exp {f : ℝ → ℝ} {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hf : MemExpGrowthClass A f) (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t))
    (j : ℤ) {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    ∃ c > 0,
      (fun n : ℕ ↦
        ∑' k : ℕ, if β < |((k : ℝ) / n - x)| then
          szaszBasis (n : ℝ) (k + j) x *
            (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0)
        =O[atTop] fun n : ℕ ↦ Real.exp (-c * n) := by
  let b : ℕ → ℝ := fun n ↦ Real.exp (A / max (n - A) 1)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ Real.exp_pos _
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ A / max ((n : ℝ) - A) 1) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n ↦ le_max_left ((n : ℝ) - A) 1)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [b, Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hdiv
  obtain ⟨c, hc, htail⟩ := szasz_tail_mul_pow_isBigO_exp hb_pos hb_tendsto hx (half_pos hβ)
  refine ⟨c, hc, ?_⟩
  rw [Asymptotics.isBigO_iff] at htail ⊢; obtain ⟨C, hC⟩ := htail
  refine ⟨2 * K * Real.exp (j.natAbs : ℝ) * C, ?_⟩
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * A),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + A), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * (j.natAbs : ℝ) / β)]
    with n hnC hnA hn_sub1_n hn_pos1 hnj_n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos1
  have hAn : A < (n : ℝ) := by linarith
  have hb_eq : b n = Real.exp (A / ((n : ℝ) - A)) := by
    simp only [b, max_eq_left (by linarith : 1 ≤ (n : ℝ) - A)]
  have hsum_tail := summable_ite_szaszOp_term hAn j hf x (fun k ↦ β < |((k : ℝ) / n - x)|)
  have hsum_abs : Summable fun k : ℕ ↦
      if β < |((k : ℝ) / n - x)| then
        szaszBasis (n : ℝ) (k + j) x *
          |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| else 0 := by
    refine .of_norm_bounded (summable_szaszOp hAn j hf x).norm fun k ↦ ?_
    split_ifs
    · simp only [Real.norm_eq_abs, abs_mul, abs_abs, le_refl]
    · simp only [norm_zero]; exact norm_nonneg _
  let g : ℕ → ℝ := fun m ↦
    if β / 2 < |((m : ℝ) / n - x)| then szaszBasis (n : ℝ) (m : ℤ) x * (b n) ^ m else 0
  have hsum_rhs : Summable g := by
    have hfull : Summable fun m : ℕ ↦ szaszBasis (n : ℝ) (m : ℤ) x * (b n) ^ m := by
      rw [show (fun m : ℕ ↦ szaszBasis (n : ℝ) (m : ℤ) x * (b n) ^ m) =
          fun m : ℕ ↦ Real.exp (-(n : ℝ) * x) * (((n : ℝ) * x * b n) ^ m / (m ! : ℝ)) from
        funext fun m ↦ by rw [szaszBasis_natCast, mul_pow]; ring]
      exact (Real.summable_pow_div_factorial _).mul_left _
    refine .of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hfull <;>
      · dsimp only [g]; split_ifs
        · first | exact mul_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le)
                    (pow_nonneg (hb_pos n).le m)
                | exact le_rfl
        · first | exact le_rfl
                | exact mul_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le)
                    (pow_nonneg (hb_pos n).le m)
  have hj_div : (j.natAbs : ℝ) / (n : ℝ) < β / 2 := by
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hβ).mp hnj_n]
  have hnorm_sum : ‖∑' k : ℕ, if β < |((k : ℝ) / n - x)| then
        szaszBasis (n : ℝ) (k + j) x *
          (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0‖ ≤
      ∑' k : ℕ, if β < |((k : ℝ) / n - x)| then
        szaszBasis (n : ℝ) (k + j) x *
          |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| else 0 := by
    refine (norm_tsum_le_tsum_norm hsum_tail.norm).trans (hsum_tail.norm.tsum_le_tsum (fun k ↦ ?_)
      hsum_abs)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le)]
    · simp
  have hterm_major : ∀ k : ℕ,
      (if β < |((k : ℝ) / n - x)| then
        szaszBasis (n : ℝ) (k + j) x *
          |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| else 0) ≤
      2 * K * Real.exp (j.natAbs : ℝ) *
        (if (k : ℤ) + j < 0 then 0 else g ((k : ℤ) + j).toNat) := fun k ↦ by
    simpa only [g, hb_eq] using szaszOp_T1_term_major hA hK hf hbound j hx hn_pos hAn hnA
      (hb_eq ▸ hb_pos n) hj_div k
  have hg_nn' : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (szaszBasis_nonneg hn_pos.le _ hx.le) (pow_nonneg (hb_pos n).le m)
    · exact le_rfl
  have hle_tail :
      ∑' k : ℕ, (if β < |((k : ℝ) / n - x)| then
        szaszBasis (n : ℝ) (k + j) x *
          |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| else 0) ≤
        2 * K * Real.exp (j.natAbs : ℝ) * ∑' m : ℕ, g m := by
    have h1 := hsum_abs.tsum_le_tsum hterm_major ((summable_shift_add_int hsum_rhs j).mul_left _)
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (tsum_shift_add_int_le hg_nn' hsum_rhs j)
      (by positivity))
  change ‖∑' m : ℕ, g m‖ ≤ C * ‖Real.exp (-c * (n : ℝ))‖ at hnC
  rw [Real.norm_of_nonneg (tsum_nonneg hg_nn'), Real.norm_of_nonneg (Real.exp_pos _).le] at hnC
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖∑' k : ℕ, if β < |((k : ℝ) / n - x)| then
          szaszBasis (n : ℝ) (k + j) x *
            (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0‖ ≤
        2 * K * Real.exp (j.natAbs : ℝ) * ∑' m : ℕ, g m := hnorm_sum.trans hle_tail
    _ ≤ 2 * K * Real.exp (j.natAbs : ℝ) * (C * Real.exp (-c * (n : ℝ))) := by gcongr
    _ = 2 * K * Real.exp (j.natAbs : ℝ) * C * Real.exp (-c * (n : ℝ)) := by ring

private lemma hasDerivAt_pow_mul_exp_neg (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ k * Real.exp (-a * v))
      (((k : ℝ) - a * u) * u ^ (k - 1) * Real.exp (-a * u)) u := by
  have hpow := hasDerivAt_pow k u
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-a * v)) (Real.exp (-a * u) * (-a)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (-a)).exp
  refine (hpow.fun_mul hexp).congr_deriv ?_
  have hk_eq : k = (k - 1) + 1 := by omega
  calc
    (k : ℝ) * u ^ (k - 1) * Real.exp (-a * u) + u ^ k * (Real.exp (-a * u) * -a) =
        (k : ℝ) * u ^ (k - 1) * Real.exp (-a * u) -
          a * (u ^ ((k - 1) + 1) * Real.exp (-a * u)) := by rw [← hk_eq]; ring
    _ = ((k : ℝ) - a * u) * u ^ (k - 1) * Real.exp (-a * u) := by rw [pow_succ]; ring

private lemma pow_mul_exp_neg_monoOn {a : ℝ} {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 < b)
    (hkb : a * b ≤ (k : ℝ)) :
    ∀ t ∈ Set.Ioc 0 b, t ^ k * Real.exp (-a * t) ≤ b ^ k * Real.exp (-a * b) := by
  have hnonneg : ∀ u ∈ interior (Set.Icc 0 b),
      0 ≤ ((k : ℝ) - a * u) * u ^ (k - 1) * Real.exp (-a * u) := by
    intro u hu; rw [interior_Icc] at hu
    have h1 : 0 ≤ (k : ℝ) - a * u := by
      rcases le_or_gt a 0 with ha | ha
      · have : a * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hu.1.le; linarith
      · nlinarith [hu.2]
    exact mul_nonneg (mul_nonneg h1 (pow_nonneg hu.1.le _)) (Real.exp_pos _).le
  intro t ht
  exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) (by fun_prop)
    (fun u _ ↦ (hasDerivAt_pow_mul_exp_neg a hk u).hasDerivWithinAt) hnonneg)
    ⟨ht.1.le, ht.2⟩ (Set.right_mem_Icc.mpr hb.le) ht.2

private lemma pow_mul_exp_neg_antiOn {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) {b : ℝ}
    (hb : 0 < b) (hkb : (k : ℝ) ≤ a * b) :
    ∀ t ∈ Set.Ici b, t ^ k * Real.exp (-a * t) ≤ b ^ k * Real.exp (-a * b) := by
  have hnonpos : ∀ u ∈ interior (Set.Ici b),
      ((k : ℝ) - a * u) * u ^ (k - 1) * Real.exp (-a * u) ≤ 0 := by
    intro u hu; rw [interior_Ici] at hu
    have hbu : b < u := hu
    have hu_pos : 0 < u := lt_trans hb hbu
    have h1 : (k : ℝ) - a * u ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg hu_pos.le _)) (Real.exp_pos _).le
  intro t ht
  exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici b) (by fun_prop)
    (fun u _ ↦ (hasDerivAt_pow_mul_exp_neg a hk u).hasDerivWithinAt) hnonpos)
    Set.self_mem_Ici ht ht

private lemma stirling_exp_ratio_le {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) {x δ y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hmin : x / 2 ≤ (k : ℝ) / n)
    (hbound : (k : ℝ) * (Real.log (y / ((k : ℝ) / n)) - (y / ((k : ℝ) / n) - 1)) ≤ -δ * n) :
    (n : ℝ) / (k ! : ℝ) * ((n : ℝ) * y) ^ k * Real.exp (-(n : ℝ) * y) ≤
      (1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * Real.exp (-δ * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hexp_ge1 : 1 ≤ Real.exp (1 / (12 * (k : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hfac_gt : Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k < (k ! : ℝ) := by
    calc
      Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≤
          Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ) + 1)) := by
          simpa using mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
      _ < (k ! : ℝ) := Real.stirling_robbins_lt_factorial hk1
  have hsqrt_lb :
      Real.sqrt (Real.pi * x) * Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hk_lb : (n : ℝ) * x / 2 ≤ (k : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hmin; linarith
    nlinarith [Real.pi_pos]
  have hdiv_le : (n : ℝ) / (k ! : ℝ) ≤
      (1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k := by
    have hfac_lb := (mul_le_mul_of_nonneg_right hsqrt_lb (pow_nonneg (by positivity) k)).trans
      hfac_gt.le
    rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have hne1 : Real.sqrt (Real.pi * x) ≠ 0 := (by positivity : 0 < Real.sqrt (Real.pi * x)).ne'
    have hne2 : Real.sqrt (n : ℝ) ≠ 0 := (by positivity : 0 < Real.sqrt (n : ℝ)).ne'
    have hne3 : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero k (Real.exp_pos 1).ne'
    have hne4 : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      _ = ((1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * ((Real.exp 1) ^ k / (k : ℝ) ^ k)) *
            (Real.sqrt (Real.pi * x) * Real.sqrt (n : ℝ) * ((k : ℝ) ^ k / (Real.exp 1) ^ k)) := by
          field_simp [hne1, hne2, hne3, hne4]
      _ ≤ ((1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * ((Real.exp 1) ^ k / (k : ℝ) ^ k)) *
            (k ! : ℝ) := by gcongr; rw [← div_pow]; exact hfac_lb
  have hexp_eq : (Real.exp 1 / (k : ℝ)) ^ k * ((n : ℝ) * y) ^ k * Real.exp (-(n : ℝ) * y) =
      Real.exp ((k : ℝ) * (Real.log (y / ((k : ℝ) / n)) - (y / ((k : ℝ) / n) - 1))) := by
    have hpow_log : (y / ((k : ℝ) / (n : ℝ))) ^ k =
        Real.exp ((k : ℝ) * Real.log (y / ((k : ℝ) / (n : ℝ)))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hexp_k : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hmul_div : (Real.exp 1 / (k : ℝ)) ^ k * ((n : ℝ) * y) ^ k =
        (Real.exp 1) ^ k * (y / ((k : ℝ) / (n : ℝ))) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hk_pos.ne', hn_pos.ne']
    have hk_arg : (k : ℝ) + ((k : ℝ) * Real.log (y / ((k : ℝ) / (n : ℝ))) + -(n : ℝ) * y) =
        (k : ℝ) * (Real.log (y / ((k : ℝ) / (n : ℝ))) - (y / ((k : ℝ) / (n : ℝ)) - 1)) := by
      field_simp [hk_pos.ne', hn_pos.ne']; ring
    rw [hmul_div, hexp_k, hpow_log, mul_assoc, ← Real.exp_add, ← Real.exp_add, hk_arg]
  calc
    (n : ℝ) / (k ! : ℝ) * ((n : ℝ) * y) ^ k * Real.exp (-(n : ℝ) * y) ≤
        ((1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k) *
          ((n : ℝ) * y) ^ k * Real.exp (-(n : ℝ) * y) := by gcongr
    _ = (1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) *
          Real.exp ((k : ℝ) * (Real.log (y / ((k : ℝ) / n)) - (y / ((k : ℝ) / n) - 1))) := by
        rw [← hexp_eq]; ring
    _ ≤ (1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * Real.exp (-δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (by positivity)

private lemma log_ratio_bound_left {n k : ℕ} (hn1 : 1 ≤ n) {x δ : ℝ} (hδ : 0 < δ)
    (hδ4 : δ ≤ x / 4) (hθ : |((k : ℝ) / n - x)| ≤ δ / 2) :
    (k : ℝ) * (Real.log ((x - δ) / ((k : ℝ) / n)) - ((x - δ) / ((k : ℝ) / n) - 1)) ≤
      -(δ ^ 2 / (4 * (2 * x + δ))) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx : 0 < x := by linarith
  have hθ_lb : -(δ / 2) ≤ (k : ℝ) / n - x := (abs_le.mp hθ).1
  have hθ_ub : (k : ℝ) / n - x ≤ δ / 2 := (abs_le.mp hθ).2
  set q : ℝ := (k : ℝ) / n
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hxmδ : 0 < x - δ := by linarith
  let u : ℝ := (x - δ) / q
  have hlg : Real.log u - (u - 1) ≤ -(1 / 2) * (1 - u) ^ 2 := by
    linarith [log_lt_sub_one_sub_half_sq (by positivity : 0 < u)
      ((div_lt_one hq_pos).mpr (by dsimp only [u, q]; linarith))]
  have h1u : 1 - u = (δ + (q - x)) / q := by dsimp only [u]; field_simp [hq_pos.ne']; ring
  have hk_eq : (k : ℝ) = (n : ℝ) * q := by dsimp only [q]; field_simp [hn_pos.ne']
  have hrew : (k : ℝ) * (-(1 / 2) * (1 - u) ^ 2) =
      -(n : ℝ) * ((δ + (q - x)) ^ 2 / (2 * q)) := by
    rw [hk_eq, h1u]; field_simp [hq_pos.ne']
  have hfrac : δ ^ 2 / (4 * (2 * x + δ)) ≤ (δ + (q - x)) ^ 2 / (2 * q) := by
    have hsq : (δ / 2) ^ 2 ≤ (δ + (q - x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [q]; linarith) 2
    have hdiv := div_le_div₀ (by positivity) hsq (by positivity : 0 < 2 * q)
      (by dsimp only [q]; linarith : 2 * q ≤ 2 * (x + δ / 2))
    have heq : (δ / 2) ^ 2 / (2 * (x + δ / 2)) = δ ^ 2 / (4 * (2 * x + δ)) := by
      have h2xδ : 2 * x + δ ≠ 0 := by positivity
      field_simp [h2xδ]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac hn_pos.le
  calc
    (k : ℝ) * (Real.log u - (u - 1)) ≤ (k : ℝ) * (-(1 / 2) * (1 - u) ^ 2) := by gcongr
    _ = -(n : ℝ) * ((δ + (q - x)) ^ 2 / (2 * q)) := hrew
    _ ≤ -(δ ^ 2 / (4 * (2 * x + δ))) * (n : ℝ) := by linarith

private lemma log_ratio_bound_right {n k : ℕ} (hn1 : 1 ≤ n) {x δ : ℝ} (hδ : 0 < δ)
    (hδ4 : δ ≤ x / 4) (hθ : |((k : ℝ) / n - x)| ≤ δ / 2) :
    (k : ℝ) * (Real.log ((x + δ) / ((k : ℝ) / n)) - ((x + δ) / ((k : ℝ) / n) - 1)) ≤
      -(δ ^ 2 * (x - 2 * δ) / (2 * (2 * x + δ) ^ 2)) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx : 0 < x := by linarith
  have hθ_lb : -(δ / 2) ≤ (k : ℝ) / n - x := (abs_le.mp hθ).1
  have hθ_ub : (k : ℝ) / n - x ≤ δ / 2 := (abs_le.mp hθ).2
  set q : ℝ := (k : ℝ) / n
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  let u : ℝ := (x + δ) / q
  have hu1 : 1 < u := (one_lt_div hq_pos).mpr (by dsimp only [q]; linarith)
  have hlg : Real.log u - (u - 1) ≤ -(1 / 2) * (u - 1) ^ 2 * (2 - u) := by
    linarith [log_lt_sub_one_sub_half_sq_mul hu1]
  have hu1_eq : u - 1 = (δ - (q - x)) / q := by dsimp only [u]; field_simp [hq_pos.ne']; ring
  have hu2_eq : 2 - u = (x + 2 * (q - x) - δ) / q := by
    dsimp only [u]; field_simp [hq_pos.ne']; ring
  have hk_eq : (k : ℝ) = (n : ℝ) * q := by dsimp only [q]; field_simp [hn_pos.ne']
  have hrew : (k : ℝ) * (-(1 / 2) * (u - 1) ^ 2 * (2 - u)) =
      -(n : ℝ) * ((δ - (q - x)) ^ 2 * (x + 2 * (q - x) - δ) / (2 * q ^ 2)) := by
    rw [hk_eq, hu1_eq, hu2_eq]; field_simp [hq_pos.ne']
  have hx2δ : 0 < x - 2 * δ := by linarith
  have hfrac : δ ^ 2 * (x - 2 * δ) / (2 * (2 * x + δ) ^ 2) ≤
      (δ - (q - x)) ^ 2 * (x + 2 * (q - x) - δ) / (2 * q ^ 2) := by
    have hsq : (δ / 2) ^ 2 ≤ (δ - (q - x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [q]; linarith) 2
    have hnum2 : x - 2 * δ ≤ x + 2 * (q - x) - δ := by dsimp only [q]; linarith
    have hnum_le := mul_le_mul hsq hnum2 hx2δ.le (by positivity)
    have hden_le : 2 * q ^ 2 ≤ 2 * (x + δ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le (by dsimp only [q]; linarith) 2)
        (by norm_num)
    have hdiv := div_le_div₀ (mul_nonneg (sq_nonneg _) (by linarith)) hnum_le
      (by positivity : 0 < 2 * q ^ 2) hden_le
    have heq : (δ / 2) ^ 2 * (x - 2 * δ) / (2 * (x + δ / 2) ^ 2) =
        δ ^ 2 * (x - 2 * δ) / (2 * (2 * x + δ) ^ 2) := by
      have h2xδ : 2 * x + δ ≠ 0 := by positivity
      field_simp [h2xδ]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac hn_pos.le
  calc
    (k : ℝ) * (Real.log u - (u - 1)) ≤ (k : ℝ) * (-(1 / 2) * (u - 1) ^ 2 * (2 - u)) := by gcongr
    _ = -(n : ℝ) * ((δ - (q - x)) ^ 2 * (x + 2 * (q - x) - δ) / (2 * q ^ 2)) := hrew
    _ ≤ -(δ ^ 2 * (x - 2 * δ) / (2 * (2 * x + δ) ^ 2)) * (n : ℝ) := by linarith

private lemma abs_integral_szaszBasis_mul_vanishing_le {f : ℝ → ℝ} {A K : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hf : MemExpGrowthClass A f)
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t))
    {x δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ x / 4)
    (hvan : ∀ t ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Ici 0, f t = 0)
    {n k : ℕ} (hnA : 2 * A < (n : ℝ)) (hk1 : 1 ≤ k) (hn_v : 4 * A * (x + δ) / δ ≤ (n : ℝ))
    (hθ : |((k : ℝ) / n - x)| ≤ δ / 2) :
    |(n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| ≤
      K * (x - δ) * Real.exp (A * (x - δ)) *
          ((n : ℝ) / (k ! : ℝ) * ((n : ℝ) * (x - δ)) ^ k * Real.exp (-(n : ℝ) * (x - δ))) +
        (K / A) * Real.exp (2 * A * (x + δ)) *
          ((n : ℝ) / (k ! : ℝ) * ((n : ℝ) * (x + δ)) ^ k * Real.exp (-(n : ℝ) * (x + δ))) := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have hAn : A < (n : ℝ) := by linarith
  have h2An : 0 < (n : ℝ) - 2 * A := sub_pos.mpr hnA
  have hxmδ : 0 < x - δ := by linarith
  have hxpδ : 0 < x + δ := by linarith
  have hθ_lb : -(δ / 2) ≤ (k : ℝ) / n - x := (abs_le.mp hθ).1
  have hθ_ub : (k : ℝ) / n - x ≤ δ / 2 := (abs_le.mp hθ).2
  have hk_u : ((n : ℝ) - A) * (x - δ) ≤ (k : ℝ) := by
    have := (le_div_iff₀ hn_pos).mp (by linarith : x - δ / 2 ≤ (k : ℝ) / n); nlinarith
  have hk_v : (k : ℝ) ≤ ((n : ℝ) - 2 * A) * (x + δ) := by
    have h1 := (div_le_iff₀ hn_pos).mp (by linarith : (k : ℝ) / n ≤ x + δ / 2)
    have h4A := (div_le_iff₀ hδ).mp hn_v
    nlinarith
  let C₁ : ℝ := K * ((n : ℝ) ^ k / (k ! : ℝ)) * (x - δ) ^ k * Real.exp (-((n : ℝ) - A) * (x - δ))
  let C₂ : ℝ :=
    K * ((n : ℝ) ^ k / (k ! : ℝ)) * (x + δ) ^ k * Real.exp (-((n : ℝ) - 2 * A) * (x + δ))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hB_int1 : IntegrableOn ((Set.Ioc 0 (x - δ)).indicator (fun _ ↦ C₁)) (Set.Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have hB_int2 : IntegrableOn (fun t : ℝ ↦ C₂ * Real.exp (-A * t)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_szaszBasis_mul_pow hA 0 0).const_mul C₂)
      (fun t _ ↦ by simp only [szaszBasis_natCast, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, mul_one]) measurableSet_Ioi
  have hf_int := integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn (k : ℤ) hf
  have hmono_int : |∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| ≤
      ∫ t in Set.Ioi (0 : ℝ),
        ((Set.Ioc 0 (x - δ)).indicator (fun _ ↦ C₁) t + C₂ * Real.exp (-A * t)) := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hf_int.norm (hB_int1.add hB_int2) measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    rcases le_or_gt t (x - δ) with ht_lo | ht_mid
    · have hmem : t ∈ Set.Ioc 0 (x - δ) := ⟨ht0, ht_lo⟩
      have hsb_nn := szaszBasis_nonneg hn_pos.le (k : ℤ) ht0.le
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb_nn]
      have hmon := pow_mul_exp_neg_monoOn hk1 hxmδ hk_u t hmem
      have hexp : Real.exp (-(n : ℝ) * t) * Real.exp (A * t) =
          Real.exp (-((n : ℝ) - A) * t) := by rw [← Real.exp_add]; congr 1; ring
      have heq : szaszBasis (n : ℝ) (k : ℤ) t * (K * Real.exp (A * t)) =
          K * ((n : ℝ) ^ k / (k ! : ℝ)) * (t ^ k * Real.exp (-((n : ℝ) - A) * t)) := by
        rw [szaszBasis_natCast, mul_pow, show (n : ℝ) ^ k * t ^ k / (k ! : ℝ) *
          Real.exp (-(n : ℝ) * t) * (K * Real.exp (A * t)) = K * ((n : ℝ) ^ k / (k ! : ℝ)) *
          (t ^ k * (Real.exp (-(n : ℝ) * t) * Real.exp (A * t))) by ring, hexp]
      have hmul := mul_le_mul_of_nonneg_left hmon
        (by positivity : 0 ≤ K * ((n : ℝ) ^ k / (k ! : ℝ)))
      have hle1 : szaszBasis (n : ℝ) (k : ℤ) t * |f t| ≤ C₁ :=
        (mul_le_mul_of_nonneg_left (hbound t ht0.le) hsb_nn).trans
          (heq.symm ▸ hmul.trans_eq (by dsimp only [C₁]; ring))
      exact hle1.trans (le_add_of_nonneg_right (by positivity))
    · by_cases ht_hi : t < x + δ
      · rw [hvan t ⟨⟨ht_mid, ht_hi⟩, ht0.le⟩, mul_zero, norm_zero]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC₁_nn) t) (by positivity)
      · have hsb_nn := szaszBasis_nonneg hn_pos.le (k : ℤ) ht0.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb_nn]
        have hanti := pow_mul_exp_neg_antiOn h2An hk1 hxpδ hk_v t (not_lt.mp ht_hi)
        have hexp : Real.exp (-(n : ℝ) * t) * Real.exp (A * t) =
            Real.exp (-((n : ℝ) - 2 * A) * t) * Real.exp (-A * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have heq : szaszBasis (n : ℝ) (k : ℤ) t * (K * Real.exp (A * t)) =
            K * ((n : ℝ) ^ k / (k ! : ℝ)) * (t ^ k * Real.exp (-((n : ℝ) - 2 * A) * t)) *
              Real.exp (-A * t) := by
          rw [szaszBasis_natCast, mul_pow, show (n : ℝ) ^ k * t ^ k / (k ! : ℝ) *
            Real.exp (-(n : ℝ) * t) * (K * Real.exp (A * t)) = K * ((n : ℝ) ^ k / (k ! : ℝ)) *
            (t ^ k * (Real.exp (-(n : ℝ) * t) * Real.exp (A * t))) by ring, hexp]; ring
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hanti (by positivity : 0 ≤ K * ((n : ℝ) ^ k / (k ! : ℝ))))
          (Real.exp_pos (-A * t)).le
        have hle2 : szaszBasis (n : ℝ) (k : ℤ) t * |f t| ≤ C₂ * Real.exp (-A * t) :=
          (mul_le_mul_of_nonneg_left (hbound t ht0.le) hsb_nn).trans
            (heq.symm ▸ hmul.trans_eq (by dsimp only [C₂]; ring))
        exact hle2.trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ hC₁_nn) t))
  have hint_B1 : ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc 0 (x - δ)).indicator (fun _ ↦ C₁) t =
      (x - δ) * C₁ := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le hxmδ.le, sub_zero, smul_eq_mul]
  have hint_B2 : ∫ t in Set.Ioi (0 : ℝ), C₂ * Real.exp (-A * t) = C₂ / A := by
    have h := integral_szaszBasis_mul_pow hA 0 0
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      szaszBasis_natCast, one_div] at h
    rw [integral_const_mul, show ∫ t in Set.Ioi (0 : ℝ), Real.exp (-A * t) = 1 / A by simpa using h,
      mul_one_div]
  rw [integral_add hB_int1 hB_int2, hint_B1, hint_B2] at hmono_int
  have hrew1 : (n : ℝ) * ((x - δ) * C₁) =
      K * (x - δ) * Real.exp (A * (x - δ)) *
        ((n : ℝ) / (k ! : ℝ) * ((n : ℝ) * (x - δ)) ^ k * Real.exp (-(n : ℝ) * (x - δ))) := by
    dsimp only [C₁]
    rw [show Real.exp (-((n : ℝ) - A) * (x - δ)) =
      Real.exp (A * (x - δ)) * Real.exp (-(n : ℝ) * (x - δ)) by
      rw [← Real.exp_add]; congr 1; ring, mul_pow]; ring
  have hrew2 : (n : ℝ) * (C₂ / A) =
      (K / A) * Real.exp (2 * A * (x + δ)) *
        ((n : ℝ) / (k ! : ℝ) * ((n : ℝ) * (x + δ)) ^ k * Real.exp (-(n : ℝ) * (x + δ))) := by
    dsimp only [C₂]
    rw [show Real.exp (-((n : ℝ) - 2 * A) * (x + δ)) =
      Real.exp (2 * A * (x + δ)) * Real.exp (-(n : ℝ) * (x + δ)) by
      rw [← Real.exp_add]; congr 1; ring, mul_pow]; ring
  rw [abs_mul, abs_of_pos hn_pos]
  exact ((mul_le_mul_of_nonneg_left hmono_int hn_pos.le).trans_eq
    (mul_add (n : ℝ) ((x - δ) * C₁) (C₂ / A))).trans_eq (by rw [hrew1, hrew2])

private lemma szaszOp_T2_isBigO_exp {f : ℝ → ℝ} {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hf : MemExpGrowthClass A f) (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t))
    (j : ℤ) {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ4 : δ ≤ x / 4)
    (hvan : ∀ t ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Ici 0, f t = 0) :
    ∃ c > 0,
      (fun n : ℕ ↦
        ∑' k : ℕ, if |((k : ℝ) / n - x)| ≤ δ / 2 then
          szaszBasis (n : ℝ) (k + j) x *
            (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0)
        =O[atTop] fun n : ℕ ↦ Real.exp (-c * n) := by
  let c₁ : ℝ := δ ^ 2 / (4 * (2 * x + δ))
  let c₂ : ℝ := δ ^ 2 * (x - 2 * δ) / (2 * (2 * x + δ) ^ 2)
  have hxmδ : 0 < x - δ := by linarith
  have hx2δ : 0 < x - 2 * δ := by linarith
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := div_pos (mul_pos (sq_pos_of_pos hδ) hx2δ) (by positivity)
  let c_raw : ℝ := min c₁ c₂
  have hc_raw : 0 < c_raw := lt_min hc₁ hc₂
  let M₀ : ℝ :=
    (K * (x - δ) * Real.exp (A * (x - δ)) + (K / A) * Real.exp (2 * A * (x + δ))) *
      (1 / Real.sqrt (Real.pi * x))
  have hM₀ : 0 ≤ M₀ := by positivity
  have hrpow_o : (fun n : ℕ ↦ Real.exp (-c_raw * (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ Real.exp (-(c_raw / 2) * (n : ℝ)) :=
    (_root_.isLittleO_exp_mul_rpow_of_lt (1 / 2)
      (by linarith : -c_raw < -(c_raw / 2))).isBigO.comp_tendsto tendsto_natCast_atTop_atTop
  rw [Asymptotics.isBigO_iff] at hrpow_o
  obtain ⟨C, hC⟩ := hrpow_o
  refine ⟨c_raw / 2, by positivity, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨M₀ * C, ?_⟩
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * A),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / x),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * A * (x + δ) / δ), eventually_ge_atTop 1]
    with n hnC hnA hn_x_n hn_v_n hn1_n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1_n
  have hAn : A < (n : ℝ) := by linarith
  have hxpδ : 0 < x + δ := by linarith
  have hsum_T2 := summable_ite_szaszOp_term hAn j hf x (fun k ↦ |((k : ℝ) / n - x)| ≤ δ / 2)
  have hterm_bound : ∀ k : ℕ, |((k : ℝ) / n - x)| ≤ δ / 2 →
      |(n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| ≤
        M₀ * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ)) := by
    intro k hk_in
    have hθ_lb : -(δ / 2) ≤ (k : ℝ) / n - x := (abs_le.mp hk_in).1
    have hmin_x : x / 2 ≤ (k : ℝ) / n := by linarith
    have hk_ge1_R : 1 ≤ (k : ℝ) := by
      have h1 : x / 2 * (n : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hn_pos).mp hmin_x
      have h2 : 2 / x * x ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_right hn_x_n hx.le
      rw [div_mul_cancel₀ _ hx.ne'] at h2; linarith
    have hk1 : 1 ≤ k := by exact_mod_cast hk_ge1_R
    have hint := abs_integral_szaszBasis_mul_vanishing_le hA hK hf hbound hδ hδ4 hvan hnA hk1
      hn_v_n hk_in
    have hlog1 := (log_ratio_bound_left hn1_n hδ hδ4 hk_in).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hn_pos.le)
    have hlog2 := (log_ratio_bound_right hn1_n hδ hδ4 hk_in).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hn_pos.le)
    have hst1 := stirling_exp_ratio_le hn1_n hk1 hx hxmδ hmin_x hlog1
    have hst2 := stirling_exp_ratio_le hn1_n hk1 hx hxpδ hmin_x hlog2
    have hC1_nn : 0 ≤ K * (x - δ) * Real.exp (A * (x - δ)) := by positivity
    have hC2_nn : 0 ≤ (K / A) * Real.exp (2 * A * (x + δ)) := by positivity
    calc
      |(n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t| ≤
          K * (x - δ) * Real.exp (A * (x - δ)) *
            ((1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ))) +
          (K / A) * Real.exp (2 * A * (x + δ)) *
            ((1 / Real.sqrt (Real.pi * x)) * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ))) :=
        hint.trans (add_le_add (mul_le_mul_of_nonneg_left hst1 hC1_nn)
          (mul_le_mul_of_nonneg_left hst2 hC2_nn))
      _ = M₀ * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ)) := by dsimp only [M₀]; ring
  have hbasis_eq : (fun k : ℕ ↦ szaszBasis (n : ℝ) (k + j) x) =
      fun k : ℕ ↦ if (k : ℤ) + j < 0 then 0 else
        szaszBasis (n : ℝ) (((k : ℤ) + j).toNat : ℤ) x := by
    ext k; split_ifs with hkj
    · exact szaszBasis_of_neg _ hkj _
    · congr 1; omega
  have hsum_basis : Summable fun k : ℕ ↦ szaszBasis (n : ℝ) (k + j) x := by
    rw [hbasis_eq]; exact summable_shift_add_int (hasSum_szaszBasis (n : ℝ) x).summable j
  have htsum_basis_le : (∑' k : ℕ, szaszBasis (n : ℝ) (k + j) x) ≤ 1 := by
    rw [hbasis_eq]
    have hle := tsum_shift_add_int_le (fun m ↦ szaszBasis_nonneg hn_pos.le m hx.le)
      (hasSum_szaszBasis (n : ℝ) x).summable j
    rwa [tsum_szaszBasis] at hle
  have hnorm_le : ‖∑' k : ℕ, if |((k : ℝ) / n - x)| ≤ δ / 2 then
        szaszBasis (n : ℝ) (k + j) x *
          (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0‖ ≤
      M₀ * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ)) := by
    have hmaj : ∀ k : ℕ,
        ‖if |((k : ℝ) / n - x)| ≤ δ / 2 then
          szaszBasis (n : ℝ) (k + j) x *
            (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis (n : ℝ) (k : ℤ) t * f t) else 0‖ ≤
          (M₀ * Real.sqrt (n : ℝ) * Real.exp (-c_raw * (n : ℝ))) *
            szaszBasis (n : ℝ) (k + j) x := fun k ↦ by
      split_ifs with hk
      · have hsb := szaszBasis_nonneg hn_pos.le ((k : ℤ) + j) hx.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb]
        exact (mul_le_mul_of_nonneg_left (hterm_bound k hk) hsb).trans_eq (mul_comm _ _)
      · rw [norm_zero]; exact mul_nonneg (by positivity) (szaszBasis_nonneg hn_pos.le _ hx.le)
    have hsum1 := (norm_tsum_le_tsum_norm hsum_T2.norm).trans
      (hsum_T2.norm.tsum_le_tsum hmaj (hsum_basis.mul_left _))
    rw [tsum_mul_left] at hsum1
    exact hsum1.trans ((mul_le_mul_of_nonneg_left htsum_basis_le (by positivity)).trans_eq
      (mul_one _))
  change ‖Real.exp (-c_raw * (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)‖ ≤
    C * ‖Real.exp (-(c_raw / 2) * (n : ℝ))‖ at hnC
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hnC
  rw [Real.sqrt_eq_rpow] at hnorm_le; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ((hnorm_le.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hnC hM₀)).trans_eq
    (by ring)

/-- Exponential localization theorem: if `f ∈ E`, `0 ≤ x`, `0 < δ`, and `f` vanishes on
`(x - δ, x + δ) ∩ [0, ∞)`, then there exists `c > 0` such that `(S_{n,j} f)(x) = O(e^{-cn})` as
`n → ∞`. -/
theorem szaszOp_localization_isBigO_exp {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) (j : ℤ)
    {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ)
    (hvan : ∀ t ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Ici 0, f t = 0) :
    ∃ c > 0, (fun n : ℕ ↦ szaszOp n j f x) =O[atTop] fun n : ℕ ↦ Real.exp (-c * n) := by
  obtain ⟨A₀, _, hfA₀⟩ := hf
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact szaszOp_localization_zero hfA₀ j hδ hvan
  · let A : ℝ := max A₀ 1
    have hA : 0 < A := by positivity
    have hfA : MemExpGrowthClass A f := hfA₀.mono (le_max_left A₀ 1)
    obtain ⟨K, hK, hbound⟩ := hfA.exists_bound
    let δ' : ℝ := min δ (x / 4)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    have hvan' : ∀ t ∈ Set.Ioo (x - δ') (x + δ') ∩ Set.Ici 0, f t = 0 := fun t ht ↦
      hvan t ⟨⟨by linarith [min_le_left δ (x / 4), ht.1.1],
        by linarith [min_le_left δ (x / 4), ht.1.2]⟩, ht.2⟩
    let β : ℝ := δ' / 2
    obtain ⟨c₁, hc₁, hT₁⟩ := szaszOp_T1_isBigO_exp hA hK hfA hbound j hx_pos (by positivity : 0 < β)
    obtain ⟨c₂, hc₂, hT₂⟩ := szaszOp_T2_isBigO_exp hA hK hfA hbound j hx_pos hδ'
      (min_le_right _ _) hvan'
    have hT₀ : (fun n : ℕ ↦ f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis (n : ℝ) k x)
        =O[atTop] fun n : ℕ ↦ Real.exp (-(x / 2) * (n : ℝ)) := by
      have hterm : ∀ k ∈ Finset.range j.toNat,
          (fun n : ℕ ↦ szaszBasis (n : ℝ) (k : ℤ) x) =O[atTop]
            fun n : ℕ ↦ Real.exp (-(x / 2) * (n : ℝ)) := fun k _ ↦ by
        have hpow_o := ((_root_.isLittleO_exp_mul_rpow_of_lt (k : ℝ)
          (by linarith : -x < -(x / 2))).isBigO.comp_tendsto
          tendsto_natCast_atTop_atTop).const_mul_left (x ^ k / (k ! : ℝ))
        refine hpow_o.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
        change (x ^ k / (k ! : ℝ)) * (Real.exp (-x * (n : ℝ)) * (n : ℝ) ^ (k : ℝ)) =
          szaszBasis (n : ℝ) (k : ℤ) x
        rw [szaszBasis_natCast, mul_pow, Real.rpow_natCast,
          show -(n : ℝ) * x = -x * (n : ℝ) by ring]; ring
      have hsum_o : (fun n : ℕ ↦ ∑ k ∈ Finset.range j.toNat, szaszBasis (n : ℝ) (k : ℤ) x)
          =O[atTop] fun n : ℕ ↦ Real.exp (-(x / 2) * (n : ℝ)) := by
        simpa only [Finset.sum_fn] using Asymptotics.IsBigO.sum hterm
      exact hsum_o.const_mul_left (f 0)
    let c : ℝ := min (x / 2) (min c₁ c₂)
    refine ⟨c, lt_min (by positivity) (lt_min hc₁ hc₂), ?_⟩
    have hexp_le : ∀ {d : ℝ}, c ≤ d →
        (fun n : ℕ ↦ Real.exp (-d * (n : ℝ))) =O[atTop] fun n : ℕ ↦ Real.exp (-c * (n : ℝ)) :=
      fun hcd ↦ Asymptotics.isBigO_of_le atTop fun n ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcd) (Nat.cast_nonneg n))
    have hcomb := (hT₀.trans (hexp_le (min_le_left _ _))).add
      ((hT₁.trans (hexp_le ((min_le_right _ _).trans (min_le_left _ _)))).add
        (hT₂.trans (hexp_le ((min_le_right _ _).trans (min_le_right _ _)))))
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hnAn
    have hsum_T1 := summable_ite_szaszOp_term hnAn j hfA x (fun k ↦ β < |((k : ℝ) / n - x)|)
    have hsum_T2 := summable_ite_szaszOp_term hnAn j hfA x (fun k ↦ |((k : ℝ) / n - x)| ≤ β)
    rw [szaszOp_def, ← hsum_T1.tsum_add hsum_T2]; congr 1
    refine (tsum_congr fun k ↦ ?_).symm
    by_cases hk : β < |((k : ℝ) / n - x)|
    · simp only [hk, not_le.mpr hk, ↓reduceIte, add_zero]
    · simp only [hk, le_of_not_gt hk, ↓reduceIte, zero_add]

end LocalizationTheorem

end Papers.arxiv_2407_16474
