module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeAnticoncentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_04391.DensityReducing

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2405_04391.GreedyBallDichotomy

/-!
# Main Quasipolynomial Density Theorem, Corollary, and Qualitative Criterion (`arXiv:2405.04391v1`)

This module formalizes Section 1.2 (`lines 137–153`), Section 3.3 (`lines 307–312`), and the
qualitative bounded-ball density-reduction criterion of Section 4.2 (`line 368`) of Thomas Karam,
*On small densities defined without pseudorandomness* (`arXiv:2405.04391v1`), under standard Lean
axioms:

1. **Main quasipolynomial density bound (`main_result`, `main_result_atTop`)**: Combining the
   fixed-`ε` greedy separation-or-ball bound (`cubeDensity_le_eps_of_sep_and_k_ge`) with an
   explicit scale parameter `ε = exp (log k * (-a / log log k))`, any family of `ZMod p`-linear
   forms whose pairwise differences have coordinate support at least `2 * max_t L*(S, E_t) - 1`
   cuts out a subset of `S ^ n` (`2 ≤ |S|`) of density at most `C * k ^ (-a / log log k)` for
   `k ≥ 3` (and `≤ k ^ (-a / log log k)` eventually as `k → ∞`).
2. **Bounded-cardinality specialization (`corollary_main_result`,
   `corollary_main_result_atTop`)**: When every target set has size at most `r` (`1 ≤ r ≤ p - 1`),
   pairwise support separation `2 * ((r - 1) / (|S| - 1)) + 1` suffices via the Cauchy–Davenport
   upper bound on `Finset.transSumsetThreshold`.
3. **Qualitative density-reducing criterion (`isDensityReducing_of_bounded_ball_card`)**: Any
   family of finitely supported linear forms `(φ i, E i)` with `E i ≠ Finset.univ` such that
   every radius-`(2 * p - 2)` support ball contains at most `M` indices is density-reducing on
   every `S` with `2 ≤ |S|`.
4. **Non-vacuity witness (`main_result_witness_zmod_five`)**: Concrete witness on `ZMod 5` with
   `S = {0, 1}`, `E _ = {1, 2}`, `k = 3`, `n = 6` satisfying every hypothesis of `main_result`
   and `corollary_main_result` with `0 < cubeDensity < 1`.

## Main declarations

* `Papers.arxiv_2405_04391.main_result`, `Papers.arxiv_2405_04391.main_result_atTop`:
  Theorem `\ref{Main result}` (`lines 137–141`, `307–312`).
* `Papers.arxiv_2405_04391.corollary_main_result`,
  `Papers.arxiv_2405_04391.corollary_main_result_atTop`:
  Corollary `\ref{Corollary of main result}` (`lines 148–153`).
* `Papers.arxiv_2405_04391.isDensityReducing_of_bounded_ball_card`: qualitative Section 4.2
  (`line 368`) sufficiency criterion for `IsDensityReducing`.
* `Papers.arxiv_2405_04391.main_result_witness_zmod_five`: non-degenerate witness on `ZMod 5`.

## Source correspondence

* Section 1.2, Theorem `\ref{Main result}` (`lines 137–141`) and Section 3.3 (`lines 307–312`) ↔
  `main_result`, `main_result_atTop`.
* Section 1.2, Corollary `\ref{Corollary of main result}` (`lines 148–153`) ↔
  `corollary_main_result`, `corollary_main_result_atTop`.
* Section 4.2 (`line 368`) ↔ `isDensityReducing_of_bounded_ball_card`.

## Formalization Notes

* In Theorem `\ref{Main result}` (`lines 137–141` of `arXiv:2405.04391v1`), the pairwise support
  distance hypothesis is stated using the unshifted threshold `L(S, E_t)`, which is repaired here
  to the translation-invariant threshold `Finset.transSumsetThreshold S (E t)` (`L*(S, E_t)`),
  matching `Papers/arxiv_2405_04391/SunflowerBalls.lean`.
* For the non-asymptotic universal bounds (`main_result`, `corollary_main_result`), `3 ≤ k`
  avoids non-positive values of `Real.log (Real.log k)` at `k ≤ 2`.
* In Section 4.2 (`line 368`), merely forbidding containment in finitely many balls of radius
  `2 * p - 1` (or even of every radius `r : ℕ`) fails even for injective families whose individual
  balls are all finite (refuted by `not_isDensityReducing_of_no_finite_ball_cover` in
  `Papers/arxiv_2405_04391/Errata.lean`), so `isDensityReducing_of_bounded_ball_card` requires a
  uniform finite bound `∃ M, B.card ≤ M` on radius-`(2 * p - 2)` index balls (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2405_04391

open LinearMap
open scoped BigOperators

/-! ### Main Theorem (`\ref{Main result}`) and Corollary (`\ref{Corollary of main result}`) -/

section MainTheorem

private lemma log_div_eps_pos {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1) :
    0 < Real.log ((p : ℝ) / ε) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hlt2 : ε < 2 := hε1.trans_lt (div_lt_self two_pos (by linarith [Real.exp_one_gt_two]))
  exact Real.log_pos ((one_lt_div hε0).mpr (hlt2.trans_le hp2))

private lemma nat_factorial_le_pow_self : ∀ m : ℕ, m.factorial ≤ m ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ ((nat_factorial_le_pow_self m).trans
      (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma main_result_scale_bounds {a x : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 2)
    (hx_exp : Real.exp 1 ≤ x) (hsqrt : 2 * Real.exp 1 / a ≤ Real.sqrt x) :
    let y : ℝ := Real.log x
    let ε : ℝ := Real.exp (x * (-a / y))
    let L : ℝ := Real.log (2 / ε)
    1 ≤ y ∧ Real.exp 1 ≤ a * x / y ∧ 0 < ε ∧ ε ≤ 2 / Real.exp 1 ∧
      Real.log ε = -(a * x / y) ∧ Real.exp 1 ≤ L ∧ 1 ≤ Real.log L ∧
      L * Real.log L ≤ 2 * a * x := by
  intro y ε L
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp
  have hy_ge : 1 ≤ y := by
    simpa [y, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_exp
  have hy_pos : 0 < y := by linarith
  have hy_le_sqrt : y ≤ 2 * Real.sqrt x := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)).trans (by linarith)
    calc
      y = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.sqrt x := by linarith
  have haxy_ge : Real.exp 1 ≤ a * x / y := by
    have h1 : 2 * Real.exp 1 ≤ a * Real.sqrt x :=
      (div_le_iff₀ ha).mp hsqrt |>.trans_eq (by ring)
    have h2 : a * (Real.sqrt x / 2) ≤ a * x / y := by
      have hsr : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hdiv_le : Real.sqrt x / (2 * Real.sqrt x) ≤ Real.sqrt x / y := by gcongr
      calc
        a * (Real.sqrt x / 2) = a * Real.sqrt x * (Real.sqrt x / (2 * Real.sqrt x)) := by
            field_simp [hsr]
        _ ≤ a * Real.sqrt x * (Real.sqrt x / y) := by
            exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = a * x / y := by
            rw [mul_div_assoc', mul_assoc, Real.mul_self_sqrt hx_pos.le]
    linarith
  have hε0 : 0 < ε := Real.exp_pos _
  have hlogε : Real.log ε = -(a * x / y) := by dsimp [ε]; rw [Real.log_exp]; ring
  have hε1 : ε ≤ 2 / Real.exp 1 := by
    have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
    have hneg : Real.log ε ≤ -1 := by linarith
    have h1 : ε ≤ (Real.exp 1)⁻¹ := by
      rw [← Real.exp_log hε0, ← Real.exp_neg]; exact Real.exp_le_exp.mpr hneg
    calc
      ε ≤ 1 / Real.exp 1 := by simpa [one_div] using h1
      _ ≤ 2 / Real.exp 1 := div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos 1).le
  have hL_eq : L = Real.log 2 + a * x / y := by
    dsimp [L]; rw [Real.log_div two_ne_zero hε0.ne', hlogε]; ring
  have hL_ge : Real.exp 1 ≤ L := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
  have hlogL_ge : 1 ≤ Real.log L := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_ge
  have hL_le_x : L ≤ 2 * a * x / y := by
    have hlog2 : Real.log 2 ≤ Real.exp 1 := by
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      linarith [Real.exp_one_gt_two]
    calc
      L = Real.log 2 + a * x / y := hL_eq
      _ ≤ a * x / y + a * x / y := by linarith
      _ = 2 * a * x / y := by ring
  have hlogL_le : Real.log L ≤ y := by
    have hLx : L ≤ x := by
      calc
        L ≤ 2 * a * x / y := hL_le_x
        _ = (2 * a / y) * x := by ring
        _ ≤ 1 * x := by
            have h2a : 2 * a / y ≤ 1 := (div_le_one hy_pos).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right h2a hx_pos.le
        _ = x := one_mul x
    exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hL_ge) hLx
  have hLlogL_le : L * Real.log L ≤ 2 * a * x := by
    have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
    calc
      L * Real.log L ≤ (2 * a * x / y) * y :=
          mul_le_mul hL_le_x hlogL_le (by linarith) (by positivity)
      _ = 2 * a * x := div_mul_cancel₀ _ hy_pos.ne'
  exact ⟨hy_ge, haxy_ge, hε0, hε1, hlogε, hL_ge, hlogL_ge, hLlogL_le⟩

private lemma main_result_prod_le_k {p k : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hk : 3 ≤ k) {a ε L : ℝ}
    (ha_eq : a = 1 / (2 * ((((p : ℝ) + 1) * Real.log (p : ℝ) +
      5 * (p : ℝ) ^ 4 * Real.log (p : ℝ) +
      5 * (p : ℝ) ^ 4 * Real.log (5 * (p : ℝ) ^ 4) +
      6 * (p : ℝ) ^ 4 * Real.log ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log (p : ℝ) +
        (Finset.minNonzeroCubeProb p S)⁻¹ + 2)) + 11 * (p : ℝ) ^ 4)))
    (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1)
    (hL_eq : L = Real.log (2 / ε)) (hL_ge : Real.exp 1 ≤ L) (hlogL_ge : 1 ≤ Real.log L)
    (hLlogL : L * Real.log L ≤ 2 * a * Real.log (k : ℝ)) :
    let u : ℕ := Nat.ceil ((p : ℝ) * L)
    let r : ℕ := Nat.floor (5 * (p : ℝ) ^ 4 * L)
    (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) *
      ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2) ^ (r + 1) ≤ (k : ℝ) := by
  intro u r
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  let β : ℝ := Finset.minNonzeroCubeProb p S
  have hβ_pos : 0 < β := Finset.minNonzeroCubeProb_pos hS
  let B : ℝ := β⁻¹ * Real.log (p : ℝ) + β⁻¹ + 2
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hB_ge : 3 ≤ B := by
    have hβ_inv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ_pos).mpr (Finset.minNonzeroCubeProb_le_one p S)
    dsimp [B]
    nlinarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog5p4_pos : 0 < Real.log (5 * (p : ℝ) ^ 4) := Real.log_pos (by linarith)
  let C₁ : ℝ := ((p : ℝ) + 1) * Real.log (p : ℝ) + 5 * (p : ℝ) ^ 4 * Real.log (p : ℝ) +
    5 * (p : ℝ) ^ 4 * Real.log (5 * (p : ℝ) ^ 4) + 6 * (p : ℝ) ^ 4 * Real.log B
  let C₂ : ℝ := 11 * (p : ℝ) ^ 4
  let C_pS : ℝ := C₁ + C₂
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hCpS_pos : 0 < C_pS := by
    have hC₂_ge : 1 ≤ C₂ := by dsimp [C₂]; linarith
    dsimp [C_pS]; linarith
  have hL1 : 1 ≤ L := (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1).trans hL_ge
  have hu_le : (u : ℝ) ≤ ((p : ℝ) + 1) * L := by
    have hlt : (u : ℝ) < (p : ℝ) * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr_le : (r : ℝ) ≤ 5 * (p : ℝ) ^ 4 * L := Nat.floor_le (by positivity)
  have hp4L : 1 ≤ (p : ℝ) ^ 4 * L := one_le_mul_of_one_le_of_one_le hp4 hL1
  have hr_ge : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 6 * (p : ℝ) ^ 4 * L := by
    push_cast; linarith
  have hlog_fac : Real.log (r.factorial : ℝ) ≤
      5 * (p : ℝ) ^ 4 * L * (Real.log (5 * (p : ℝ) ^ 4) + Real.log L) := by
    have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
      exact_mod_cast nat_factorial_le_pow_self r
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hlog_r_le : Real.log (r : ℝ) ≤ Real.log (5 * (p : ℝ) ^ 4) + Real.log L := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log hr_pos hr_le
    calc
      Real.log (r.factorial : ℝ) ≤ Real.log ((r : ℝ) ^ r) := Real.log_le_log hfac_pos hfac_le
      _ = (r : ℝ) * Real.log (r : ℝ) := Real.log_pow _ _
      _ ≤ 5 * (p : ℝ) ^ 4 * L * (Real.log (5 * (p : ℝ) ^ 4) + Real.log L) :=
          mul_le_mul hr_le hlog_r_le (Real.log_nonneg (by exact_mod_cast hr_ge)) (by positivity)
  have hlogpε_pos : 0 < Real.log ((p : ℝ) / ε) := log_div_eps_pos hε0 hε1
  have hbase_pos : 0 < β⁻¹ * Real.log ((p : ℝ) / ε) + 2 := by positivity
  have hlog_base : Real.log (β⁻¹ * Real.log ((p : ℝ) / ε) + 2) ≤ Real.log B + Real.log L := by
    have hL_split : L = Real.log 2 - Real.log ε := by
      rw [hL_eq, Real.log_div two_ne_zero hε0.ne']
    have hlogp_ε : Real.log ((p : ℝ) / ε) ≤ Real.log (p : ℝ) + L := by
      rw [Real.log_div hp_pos.ne' hε0.ne']
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have h1 : β⁻¹ * Real.log ((p : ℝ) / ε) + 2 ≤ (β⁻¹ * Real.log (p : ℝ) + 2) + β⁻¹ * L := by
      have hmul := mul_le_mul_of_nonneg_left hlogp_ε (inv_nonneg.mpr hβ_pos.le)
      linarith
    have h2 : β⁻¹ * Real.log (p : ℝ) + 2 ≤ (β⁻¹ * Real.log (p : ℝ) + 2) * L :=
      le_mul_of_one_le_right (by positivity) hL1
    have hbase_le : β⁻¹ * Real.log ((p : ℝ) / ε) + 2 ≤ B * L := by
      calc
        β⁻¹ * Real.log ((p : ℝ) / ε) + 2
            ≤ (β⁻¹ * Real.log (p : ℝ) + 2) + β⁻¹ * L := h1
        _ ≤ (β⁻¹ * Real.log (p : ℝ) + 2) * L + β⁻¹ * L := by linarith
        _ = B * L := by dsimp [B]; ring
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hbase_pos hbase_le
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hprod_pos : 0 < (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) *
      (β⁻¹ * Real.log ((p : ℝ) / ε) + 2) ^ (r + 1) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine (Real.log_le_log_iff hprod_pos hk_pos).mp ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hfac_pos.ne',
    Real.log_mul (pow_pos hp_pos _).ne' (pow_pos hp_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  have hterm1 : ((u : ℕ) : ℝ) * Real.log (p : ℝ) ≤ ((p : ℝ) + 1) * Real.log (p : ℝ) * L :=
    (mul_le_mul_of_nonneg_right hu_le hlogp_pos.le).trans_eq (by ring)
  have hterm2 : ((r : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 5 * (p : ℝ) ^ 4 * Real.log (p : ℝ) * L :=
    (mul_le_mul_of_nonneg_right hr_le hlogp_pos.le).trans_eq (by ring)
  have hterm4 : ((r + 1 : ℕ) : ℝ) * Real.log (β⁻¹ * Real.log ((p : ℝ) / ε) + 2) ≤
      6 * (p : ℝ) ^ 4 * L * (Real.log B + Real.log L) :=
    mul_le_mul hr1_le hlog_base
      (Real.log_nonneg (by linarith [mul_nonneg (inv_nonneg.mpr hβ_pos.le) hlogpε_pos.le]))
      (by positivity)
  have hsum_le : ((u : ℕ) : ℝ) * Real.log (p : ℝ) + ((r : ℕ) : ℝ) * Real.log (p : ℝ) +
      Real.log (r.factorial : ℝ) +
      ((r + 1 : ℕ) : ℝ) * Real.log (β⁻¹ * Real.log ((p : ℝ) / ε) + 2) ≤
      C₁ * L + C₂ * (L * Real.log L) :=
    (add_le_add (add_le_add (add_le_add hterm1 hterm2) hlog_fac) hterm4).trans_eq
      (by dsimp [C₁, C₂]; ring)
  have hC₁_L : C₁ * L ≤ C₁ * (L * Real.log L) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hlogL_ge) hC₁_pos.le
  have hden_eq : C_pS = ((((p : ℝ) + 1) * Real.log (p : ℝ) +
      5 * (p : ℝ) ^ 4 * Real.log (p : ℝ) +
      5 * (p : ℝ) ^ 4 * Real.log (5 * (p : ℝ) ^ 4) +
      6 * (p : ℝ) ^ 4 * Real.log ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log (p : ℝ) +
        (Finset.minNonzeroCubeProb p S)⁻¹ + 2)) + 11 * (p : ℝ) ^ 4) := rfl
  calc
    ((u : ℕ) : ℝ) * Real.log (p : ℝ) + ((r : ℕ) : ℝ) * Real.log (p : ℝ) +
        Real.log (r.factorial : ℝ) +
        ((r + 1 : ℕ) : ℝ) * Real.log (β⁻¹ * Real.log ((p : ℝ) / ε) + 2)
        ≤ C₁ * L + C₂ * (L * Real.log L) := hsum_le
    _ ≤ C₁ * (L * Real.log L) + C₂ * (L * Real.log L) := by linarith
    _ = C_pS * (L * Real.log L) := by dsimp [C_pS]; ring
    _ ≤ C_pS * (2 * a * Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left hLlogL hCpS_pos.le
    _ = Real.log (k : ℝ) := by
        rw [ha_eq, ← hden_eq]
        field_simp [hCpS_pos.ne']

private lemma exists_main_result_threshold {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) :
    ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℕ, 3 ≤ K₀ ∧
      ∀ (k : ℕ), K₀ ≤ k → ∀ (n : ℕ) (E : Fin k → Finset (ZMod p)),
        (∀ t, E t ≠ Finset.univ) →
        ∀ (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ i j, i ≠ j →
          2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
            (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  let β : ℝ := Finset.minNonzeroCubeProb p S
  have hβ_pos : 0 < β := Finset.minNonzeroCubeProb_pos hS
  let B : ℝ := β⁻¹ * Real.log (p : ℝ) + β⁻¹ + 2
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hB_ge : 3 ≤ B := by
    have hβ_inv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ_pos).mpr (Finset.minNonzeroCubeProb_le_one p S)
    dsimp [B]
    nlinarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog5p4_pos : 0 < Real.log (5 * (p : ℝ) ^ 4) := Real.log_pos (by linarith)
  let C₁ : ℝ := ((p : ℝ) + 1) * Real.log (p : ℝ) + 5 * (p : ℝ) ^ 4 * Real.log (p : ℝ) +
    5 * (p : ℝ) ^ 4 * Real.log (5 * (p : ℝ) ^ 4) + 6 * (p : ℝ) ^ 4 * Real.log B
  let C₂ : ℝ := 11 * (p : ℝ) ^ 4
  let C_pS : ℝ := C₁ + C₂
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC_ge : 1 ≤ C_pS := by
    have hC₂_ge : 1 ≤ C₂ := by dsimp [C₂]; linarith
    dsimp [C_pS]; linarith
  let a : ℝ := 1 / (2 * C_pS)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let K₀ : ℕ := max 3 (max (Nat.ceil (Real.exp (Real.exp 1)))
    (Nat.ceil (Real.exp ((2 * Real.exp 1 / a) ^ 2))))
  refine ⟨a, ha_pos, K₀, le_max_left 3 _, fun k hk n E hE φ hsep ↦ ?_⟩
  have hk3 : 3 ≤ k := (le_max_left 3 _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let x : ℝ := Real.log (k : ℝ)
  have hx_exp : Real.exp 1 ≤ x := by
    have h1 : Real.exp (Real.exp 1) ≤ (k : ℝ) := by
      have hceil : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) :=
        Nat.le_ceil _
      have hK : Nat.ceil (Real.exp (Real.exp 1)) ≤ k :=
        (le_max_left _ _).trans ((le_max_right 3 _).trans hk)
      exact hceil.trans (by exact_mod_cast hK)
    simpa [x, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hsqrt : 2 * Real.exp 1 / a ≤ Real.sqrt x := by
    have h1 : Real.exp ((2 * Real.exp 1 / a) ^ 2) ≤ (k : ℝ) := by
      have hceil : Real.exp ((2 * Real.exp 1 / a) ^ 2) ≤
          (Nat.ceil (Real.exp ((2 * Real.exp 1 / a) ^ 2)) : ℝ) := Nat.le_ceil _
      have hK : Nat.ceil (Real.exp ((2 * Real.exp 1 / a) ^ 2)) ≤ k :=
        (le_max_right _ _).trans ((le_max_right 3 _).trans hk)
      exact hceil.trans (by exact_mod_cast hK)
    have h2 : (2 * Real.exp 1 / a) ^ 2 ≤ x := by
      simpa [x, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp 1 / a)] using Real.sqrt_le_sqrt h2
  obtain ⟨_, _, hε0, hε1, _, hL_ge, hlogL_ge, hLlogL⟩ :=
    main_result_scale_bounds ha_pos ha_le hx_exp hsqrt
  have hrpow_eq : (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) =
      Real.exp (x * (-a / Real.log x)) := Real.rpow_def_of_pos hk_pos _
  rw [hrpow_eq]
  refine cubeDensity_le_eps_of_sep_and_k_ge hS hE hε0 hε1 rfl rfl ?_ hsep
  exact main_result_prod_le_k hS hk3 rfl hε0 hε1 rfl hL_ge hlogL_ge hLlogL

/-- Quasipolynomial cube-density upper bound under pairwise support separation via
`Finset.transSumsetThreshold`: for prime `p` and `S ⊆ ZMod p` with `2 ≤ S.card`, there exist
`a > 0` and `C > 0` depending only on `p` and `S` such that for all `k ≥ 3`, all `n`, all strict
subsets `E : Fin k → Finset (ZMod p)`, and all linear forms
`φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` with pairwise support distance at least
`2 * max_t L*(S, E_t) - 1`, the cube density is at most `C * k ^ (-a / log log k)`. -/
theorem main_result {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} (hS : 2 ≤ S.card) :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 3 ≤ k →
      ∀ (n : ℕ) (E : Fin k → Finset (ZMod p)),
        (∀ t, E t ≠ Finset.univ) →
        ∀ (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ i j, i ≠ j →
          2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
            (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  obtain ⟨a, ha, K₀, hK₀3, hK₀⟩ := exists_main_result_threshold hS
  have hlog3_gt : 1 < Real.log (3 : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hloglog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3_gt
  let C : ℝ := (K₀ : ℝ) ^ (a / Real.log (Real.log (3 : ℝ)))
  have hK₀_ge1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₀)
  have hC_ge1 : 1 ≤ C := Real.one_le_rpow hK₀_ge1 (div_nonneg ha.le hloglog3_pos.le)
  refine ⟨a, ha, C, lt_of_lt_of_le zero_lt_one hC_ge1, fun k hk n E hE φ hsep ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hk_big : K₀ ≤ k
  · calc
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i)
          ≤ 1 * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
            simpa using hK₀ k hk_big n E hE φ hsep
      _ ≤ C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hk_pos.le _)
  · have hk_lt : k ≤ K₀ := (Nat.lt_of_not_ge hk_big).le
    have hlogk_ge : Real.log (3 : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hloglogk_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
      Real.log_le_log (by linarith) hlogk_ge
    have hpow_le_C : (k : ℝ) ^ (a / Real.log (Real.log (k : ℝ))) ≤ C := by
      calc
        (k : ℝ) ^ (a / Real.log (Real.log (k : ℝ)))
            ≤ (k : ℝ) ^ (a / Real.log (Real.log (3 : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k))
                (div_le_div_of_nonneg_left ha.le hloglog3_pos hloglogk_ge)
        _ ≤ (K₀ : ℝ) ^ (a / Real.log (Real.log (3 : ℝ))) :=
              Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hk_lt)
                (div_nonneg ha.le hloglog3_pos.le)
    have hprod_one : (k : ℝ) ^ (a / Real.log (Real.log (k : ℝ))) *
        (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) = 1 := by
      rw [← Real.rpow_add hk_pos, show a / Real.log (Real.log (k : ℝ)) +
        -a / Real.log (Real.log (k : ℝ)) = 0 by ring, Real.rpow_zero]
    calc
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ 1 := Finset.cubeDensity_le_one S _
      _ = (k : ℝ) ^ (a / Real.log (Real.log (k : ℝ))) *
          (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := hprod_one.symm
      _ ≤ C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_le_C (Real.rpow_nonneg hk_pos.le _)

/-- Asymptotic `Filter.atTop` form of `main_result`: there exists `a = a(p, S) > 0` such that
eventually as `k → ∞`, for all `n`, all strict subsets `E : Fin k → Finset (ZMod p)`, and all
linear forms `φ` satisfying the pairwise support-distance bound, the cube density is at most
`k ^ (-a / log log k)`. -/
theorem main_result_atTop {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} (hS : 2 ≤ S.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (n : ℕ) (E : Fin k → Finset (ZMod p)),
        (∀ t, E t ≠ Finset.univ) →
        ∀ (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ i j, i ≠ j →
          2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
            (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  obtain ⟨a, ha, K₀, _, hK₀⟩ := exists_main_result_threshold hS
  exact ⟨a, ha, Filter.eventually_atTop.mpr ⟨K₀, hK₀⟩⟩

private lemma transSumsetThreshold_sup_le_of_card_le {p k r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hr1 : 1 ≤ r) {E : Fin k → Finset (ZMod p)}
    (hE : ∀ t, E t ≠ Finset.univ ∧ (E t).card ≤ r) :
    (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) ≤ (r - 1) / (S.card - 1) + 1 := by
  classical
  refine Finset.sup_le fun t _ ↦ ?_
  by_cases hEne : (E t).Nonempty
  · have hle : Finset.transSumsetThreshold S (E t) ≤ ((E t).card - 1) / (S.card - 1) + 1 := by
      simpa [hEne] using Finset.transSumsetThreshold_le S (E t)
    have hcard_pred : (E t).card - 1 ≤ r - 1 :=
      Nat.sub_le_sub_right ((hE t).2.trans_eq (Nat.sub_add_cancel hr1).symm) 1
    exact hle.trans (Nat.add_le_add_right (Nat.div_le_div_right hcard_pred) 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEne, Finset.transSumsetThreshold_empty]
    exact Nat.zero_le _

/-- Quasipolynomial cube-density bound for bounded-cardinality target sets: for prime `p`,
`S ⊆ ZMod p` with `2 ≤ S.card`, and `1 ≤ r ≤ p - 1`, there exist `a > 0` and `C > 0` such that
for all `k ≥ 3`, all `n`, all strict subsets `E t` of size at most `r`, and all linear forms `φ`
with pairwise support distance at least `2 * ((r - 1) / (S.card - 1)) + 1`, the cube density of
`∀ i, φ i x ∈ E i` on `S ^ n` is at most `C * k ^ (-a / log log k)`. -/
theorem corollary_main_result {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 3 ≤ k →
      ∀ (n : ℕ) (E : Fin k → Finset (ZMod p)),
        (∀ t, E t ≠ Finset.univ ∧ (E t).card ≤ r) →
        ∀ (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ i j, i ≠ j → 2 * ((r - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  obtain ⟨a, ha, C, hC, hmain⟩ := main_result hS
  refine ⟨a, ha, C, hC, fun k hk n E hE φ hsep ↦ ?_⟩
  have hE_univ : ∀ t, E t ≠ Finset.univ := fun t heq ↦ by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hp_lt : (E t).card < p := (hE t).2.trans_lt (by omega)
    have hcard_univ : (E t).card = p := by rw [heq, Finset.card_univ, ZMod.card]
    omega
  have hL_le := transSumsetThreshold_sup_le_of_card_le (S := S) hr1 hE
  refine hmain k hk n E hE_univ φ (fun i j hij ↦ ?_)
  have hsep_le : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
      2 * ((r - 1) / (S.card - 1)) + 1 := by
    have h2 : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) ≤
        2 * ((r - 1) / (S.card - 1) + 1) := Nat.mul_le_mul_left 2 hL_le
    omega
  exact hsep_le.trans (hsep i j hij)

/-- Asymptotic `Filter.atTop` companion to `corollary_main_result`: for prime `p`, `S ⊆ ZMod p`
with `2 ≤ S.card`, and `1 ≤ r ≤ p - 1`, there exists `a > 0` such that eventually as `k → ∞`, for
all `n`, all strict subsets `E t` of size at most `r`, and all linear forms `φ` with pairwise
support distance at least `2 * ((r - 1) / (S.card - 1)) + 1`, the cube density of
`∀ i, φ i x ∈ E i` on `S ^ n` is at most `k ^ (-a / log log k)`. -/
theorem corollary_main_result_atTop {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (n : ℕ) (E : Fin k → Finset (ZMod p)),
        (∀ t, E t ≠ Finset.univ ∧ (E t).card ≤ r) →
        ∀ (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ i j, i ≠ j → 2 * ((r - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  obtain ⟨a, ha, hmain⟩ := main_result_atTop hS
  refine ⟨a, ha, hmain.mono fun k hk n E hE φ hsep ↦ ?_⟩
  have hE_univ : ∀ t, E t ≠ Finset.univ := fun t heq ↦ by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hp_lt : (E t).card < p := (hE t).2.trans_lt (by omega)
    have hcard_univ : (E t).card = p := by rw [heq, Finset.card_univ, ZMod.card]
    omega
  have hL_le := transSumsetThreshold_sup_le_of_card_le (S := S) hr1 hE
  refine hk n E hE_univ φ (fun i j hij ↦ ?_)
  have hsep_le : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
      2 * ((r - 1) / (S.card - 1)) + 1 := by
    have h2 : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) ≤
        2 * ((r - 1) / (S.card - 1) + 1) := Nat.mul_le_mul_left 2 hL_le
    omega
  exact hsep_le.trans (hsep i j hij)

end MainTheorem

/-! ### Qualitative Density-Reducing Criterion via Radius-`(2p - 2)` Balls (`Section 4.2`) -/

section QualitativeCriterion

private lemma exists_rpow_log_log_le {a C ε : ℝ} (ha : 0 < a) (hC : 0 < C) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → C * (m : ℝ) ^ (-a / Real.log (Real.log (m : ℝ))) ≤ ε := by
  let t : ℝ := max 0 (2 * Real.log (C / ε) / a)
  let B : ℝ := max (Real.exp 1) (t ^ 2)
  refine ⟨max 3 (Nat.ceil (Real.exp B)), le_max_left 3 _, fun m hm ↦ ?_⟩
  have hm3 : 3 ≤ m := (le_max_left 3 _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let x : ℝ := Real.log (m : ℝ)
  have hx_ge_B : B ≤ x := by
    have hexpB_le : Real.exp B ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hm)
    simpa [x, Real.log_exp] using Real.log_le_log (Real.exp_pos B) hexpB_le
  have hx_exp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx_ge_B
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp
  have hlogx_ge : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_exp
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_le : Real.log x ≤ 2 * Real.sqrt x := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hls : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)).trans (by linarith)
    calc
      Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.sqrt x := by linarith
  have hsqrt_ge : t ≤ Real.sqrt x := by
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht2 : t ^ 2 ≤ x := (le_max_right _ _).trans hx_ge_B
    exact (Real.sqrt_sq ht0).symm.trans_le (Real.sqrt_le_sqrt ht2)
  have hdiv_ge : Real.sqrt x / 2 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    calc
      Real.sqrt x / 2 * Real.log x ≤ Real.sqrt x / 2 * (2 * Real.sqrt x) := by gcongr
      _ = Real.sqrt x * Real.sqrt x := by ring
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hlogCε_le : Real.log (C / ε) ≤ a * (x / Real.log x) := by
    have ht_ge : 2 * Real.log (C / ε) / a ≤ Real.sqrt x := (le_max_right _ _).trans hsqrt_ge
    have h1 : Real.log (C / ε) ≤ a * (Real.sqrt x / 2) := by
      have h2 : 2 * Real.log (C / ε) ≤ a * Real.sqrt x :=
        (div_le_iff₀ ha).mp ht_ge |>.trans_eq (by ring)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hdiv_ge ha.le)
  have hexp_le : (m : ℝ) ^ (-a / Real.log (Real.log (m : ℝ))) ≤ ε / C := by
    rw [Real.rpow_def_of_pos hm_pos]
    have harg : Real.log (m : ℝ) * (-a / Real.log (Real.log (m : ℝ))) ≤ Real.log (ε / C) := by
      rw [show Real.log (m : ℝ) * (-a / Real.log (Real.log (m : ℝ))) = -(a * (x / Real.log x)) by
        dsimp [x]; ring]
      rw [show Real.log (ε / C) = -Real.log (C / ε) by rw [← Real.log_inv, inv_div]]
      linarith
    calc
      Real.exp (Real.log (m : ℝ) * (-a / Real.log (Real.log (m : ℝ))))
          ≤ Real.exp (Real.log (ε / C)) := Real.exp_le_exp.mpr harg
      _ = ε / C := Real.exp_log (div_pos hε hC)
  calc
    C * (m : ℝ) ^ (-a / Real.log (Real.log (m : ℝ))) ≤ C * (ε / C) :=
      mul_le_mul_of_nonneg_left hexp_le hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma zmodSupport_card_finsuppFormProj {p N : ℕ} {a : ℕ →₀ ZMod p}
    (ha : ∀ c ∈ a.support, c < N) :
    (finsuppFormProj N a).zmodSupport.card = a.support.card := by
  classical
  have himg : (finsuppFormProj N a).zmodSupport.image Fin.val = a.support := by
    ext c
    simp only [Finset.mem_image, mem_zmodSupport_iff, finsuppFormProj_single,
      Finsupp.mem_support_iff]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk,
      fun hc ↦ ⟨⟨c, ha c (Finsupp.mem_support_iff.mpr hc)⟩, hc, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]

/-- Section 4.2 (`line 368`) qualitative sufficiency criterion from `main_result`: if `p` is
prime, `2 ≤ S.card`, `∀ i, E i ≠ Finset.univ`, and there is a uniform finite bound `M` on the
cardinality of every finite index subset `B : Finset ι` whose forms lie inside a single support
ball of radius `2 * p - 2`, then `(φ, E)` is density-reducing on `S`. -/
theorem isDensityReducing_of_bounded_ball_card {p : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (hE : ∀ i, E i ≠ Finset.univ)
    (hball : ∃ M : ℕ, ∀ (ψ : ℕ →₀ ZMod p) (B : Finset ι),
      (∀ i ∈ B, (φ i - ψ).support.card ≤ 2 * p - 2) → B.card ≤ M) :
    IsDensityReducing S φ E := by
  classical
  obtain ⟨M₀, hM₀⟩ := hball
  let M : ℕ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M₀)
  rw [isDensityReducing_iff_forall_pos]
  intro ε hε
  obtain ⟨a, ha, C, hC, hmain⟩ := main_result hS
  obtain ⟨m₀, hm₀3, hm₀_eps⟩ := exists_rpow_log_log_le ha hC hε
  refine ⟨m₀ * M, fun I' hI' ↦ ?_⟩
  let 𝒞 : Finset (Finset ι) := I'.powerset.filter fun J ↦
    (J : Set ι).Pairwise fun i j ↦ 2 * p - 1 ≤ (φ j - φ i).support.card
  have h_empty : (∅ : Finset ι) ∈ 𝒞 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset I'), by simp⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := 𝒞.exists_max_image Finset.card ⟨∅, h_empty⟩
  have hJI' : J ⊆ I' := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_sep : (J : Set ι).Pairwise fun i j ↦ 2 * p - 1 ≤ (φ j - φ i).support.card :=
    (Finset.mem_filter.mp hJ_mem).2
  have hcov : I' ⊆ J.biUnion fun j ↦ I'.filter fun i ↦ (φ i - φ j).support.card ≤ 2 * p - 2 := by
    intro i hiI'
    by_cases hiJ : i ∈ J
    · exact Finset.mem_biUnion.mpr ⟨i, hiJ, Finset.mem_filter.mpr ⟨hiI', by simp⟩⟩
    · by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hnot
      have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h_ins_sep : ((insert i J : Finset ι) : Set ι).Pairwise
          fun u v ↦ 2 * p - 1 ≤ (φ v - φ u).support.card := by
        rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hJ_sep, fun j hj _ ↦ ?_⟩
        have hlt : 2 * p - 1 ≤ (φ i - φ j).support.card := by
          have := hnot j hj hiI'; omega
        have hsymm : (φ j - φ i).support.card = (φ i - φ j).support.card := by
          rw [show φ j - φ i = -(φ i - φ j) by abel, Finsupp.support_neg]
        exact ⟨hsymm ▸ hlt, hlt⟩
      have h_ins_mem : insert i J ∈ 𝒞 := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiI', hJI'⟩), h_ins_sep⟩
      have hle := hJ_max (insert i J) h_ins_mem
      rw [Finset.card_insert_of_notMem hiJ] at hle
      omega
  have hI'_le : I'.card ≤ J.card * M := by
    calc
      I'.card ≤ (J.biUnion fun j ↦ I'.filter fun i ↦ (φ i - φ j).support.card ≤ 2 * p - 2).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ j ∈ J, (I'.filter fun i ↦ (φ i - φ j).support.card ≤ 2 * p - 2).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, M := Finset.sum_le_sum fun j _ ↦
        (hM₀ (φ j) _ fun i hi ↦ (Finset.mem_filter.mp hi).2).trans (le_max_right 1 M₀)
      _ = J.card * M := by rw [Finset.sum_const, smul_eq_mul]
  have hm₀J : m₀ ≤ J.card := Nat.le_of_mul_le_mul_right (hI'.trans hI'_le) hM_pos
  let N : ℕ := finsuppSupportBound φ J
  let e : J ≃ Fin J.card := J.equivFin
  let E_J : Fin J.card → Finset (ZMod p) := fun t ↦ E (e.symm t).1
  let φ_J : Fin J.card → (Fin N → ZMod p) →ₗ[ZMod p] ZMod p :=
    fun t ↦ finsuppFormProj N (φ (e.symm t).1)
  have hsup_le : (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E_J t)) ≤ p := by
    refine Finset.sup_le fun t _ ↦ ?_
    exact (Finset.transSumsetThreshold_le_card S (E_J t)).trans
      ((Finset.card_le_univ (E_J t)).trans_eq (ZMod.card p))
  have hsep_J : ∀ t₁ t₂ : Fin J.card, t₁ ≠ t₂ →
      2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E_J t)) - 1 ≤
        (φ_J t₂ - φ_J t₁).zmodSupport.card := by
    intro t₁ t₂ hne
    have hij : (e.symm t₁).1 ≠ (e.symm t₂).1 := fun h ↦
      hne (e.symm.injective (Subtype.ext h))
    have hdist : 2 * p - 1 ≤ (φ (e.symm t₂).1 - φ (e.symm t₁).1).support.card :=
      hJ_sep (e.symm t₁).2 (e.symm t₂).2 hij
    have hlt : ∀ c ∈ (φ (e.symm t₂).1 - φ (e.symm t₁).1).support, c < N := fun c hc ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_sub hc) with hc2 | hc1
      · exact (finsuppSupportBound_le_iff φ J N).mp le_rfl (e.symm t₂).1 (e.symm t₂).2 c hc2
      · exact (finsuppSupportBound_le_iff φ J N).mp le_rfl (e.symm t₁).1 (e.symm t₁).2 c hc1
    have hcard_eq : (φ_J t₂ - φ_J t₁).zmodSupport.card =
        (φ (e.symm t₂).1 - φ (e.symm t₁).1).support.card := by
      rw [show φ_J t₂ - φ_J t₁ = finsuppFormProj N (φ (e.symm t₂).1 - φ (e.symm t₁).1) from
        (map_sub (finsuppFormProj (p := p) N) (φ (e.symm t₂).1) (φ (e.symm t₁).1)).symm]
      exact zmodSupport_card_finsuppFormProj hlt
    rw [hcard_eq]
    have h2 : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E_J t)) - 1 ≤
        2 * p - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hsup_le) 1
    exact h2.trans hdist
  have hdens_eq : satisfyingSetDensity S φ E J =
      Finset.cubeDensity S (fun x ↦ ∀ t : Fin J.card, φ_J t x ∈ E_J t) := by
    rw [satisfyingSetDensity_def]
    refine Finset.cubeDensity_congr fun x _ ↦ ⟨fun hx t ↦ hx (e.symm t).1 (e.symm t).2, ?_⟩
    intro hx i hi
    simpa [φ_J, E_J] using hx (e ⟨i, hi⟩)
  calc
    satisfyingSetDensity S φ E I' ≤ satisfyingSetDensity S φ E J :=
      satisfyingSetDensity_mono_subset hJI'
    _ = Finset.cubeDensity S (fun x ↦ ∀ t : Fin J.card, φ_J t x ∈ E_J t) := hdens_eq
    _ ≤ C * (J.card : ℝ) ^ (-a / Real.log (Real.log (J.card : ℝ))) :=
      hmain J.card (hm₀3.trans hm₀J) N E_J (fun t ↦ hE (e.symm t).1) φ_J hsep_J
    _ ≤ ε := hm₀_eps J.card hm₀J

end QualitativeCriterion

/-! ### Non-Vacuity Witness on `ZMod 5` -/

section Witnesses

local instance instFactPrimeFiveMain : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-degenerate witness on `ZMod 5` (`S = {0, 1}`, `k = 3`, `n = 6`, `r = 2`, `E _ = {1, 2}`):
jointly satisfies every hypothesis of `main_result`, `corollary_main_result`, and
`corollary_main_result_atTop` with `transSumsetThreshold S {1, 2} = 2` and non-trivial cube
density strictly between `0` and `1`. -/
theorem main_result_witness_zmod_five :
    let S : Finset (ZMod 5) := {0, 1}
    let E : Fin 3 → Finset (ZMod 5) := fun _ ↦ {1, 2}
    let φ : Fin 3 → (Fin 6 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      fun i ↦ LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 6 ↦ ZMod 5) ⟨2 * i.1, by omega⟩ +
        LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 6 ↦ ZMod 5) ⟨2 * i.1 + 1, by omega⟩
    2 ≤ S.card ∧ (3 : ℕ) ≤ 3 ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 5 - 1 ∧
      (∀ t, E t ≠ Finset.univ ∧ (E t).card ≤ 2) ∧
      Finset.transSumsetThreshold S {1, 2} = 2 ∧
      (∀ i j, i ≠ j →
        2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
          (φ j - φ i).zmodSupport.card) ∧
      (∀ i j, i ≠ j → 2 * ((2 - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) ∧
      0 < Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ∧
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) < 1 := by
  intro S E φ
  have hS : 2 ≤ S.card := by decide
  have hE : ∀ t, E t ≠ Finset.univ ∧ (E t).card ≤ 2 := fun _ ↦ ⟨by decide, by decide⟩
  have hL : Finset.transSumsetThreshold S {1, 2} = 2 :=
    Finset.transSumsetThreshold_witness_zmod_five
  have hcard_sub : ∀ i j : Fin 3, i ≠ j → 4 ≤ (φ j - φ i).zmodSupport.card := fun i j hij ↦ by
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    let f : Fin 4 → Fin 6
      | 0 => ⟨2 * j.1, by omega⟩
      | 1 => ⟨2 * j.1 + 1, by omega⟩
      | 2 => ⟨2 * i.1, by omega⟩
      | 3 => ⟨2 * i.1 + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at hab <;> first | rfl | omega
    have hf_mem : ∀ t : Fin 4, f t ∈ (φ j - φ i).zmodSupport := fun t ↦ by
      rw [mem_zmodSupport_iff, LinearMap.sub_apply]
      fin_cases t <;>
        · simp only [f, φ, LinearMap.add_apply, LinearMap.proj_apply, Pi.single_apply, Fin.ext_iff]
          split_ifs <;> first | omega | simp
    calc
      4 = (Finset.univ : Finset (Fin 4)).card := (Finset.card_fin 4).symm
      _ ≤ (φ j - φ i).zmodSupport.card :=
          Finset.card_le_card_of_injOn f (fun t _ ↦ hf_mem t) (fun a _ b _ h ↦ hf_inj h)
  have hsep_main : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
        (φ j - φ i).zmodSupport.card := fun i j hij ↦ by
    have hsup : (Finset.univ.sup fun t : Fin 3 ↦ Finset.transSumsetThreshold S (E t)) = 2 := by
      refine le_antisymm (Finset.sup_le fun _ _ ↦ hL.le) ?_
      have h0 : Finset.transSumsetThreshold S (E 0) ≤
          Finset.univ.sup fun t : Fin 3 ↦ Finset.transSumsetThreshold S (E t) :=
        Finset.le_sup (f := fun t : Fin 3 ↦ Finset.transSumsetThreshold S (E t))
          (Finset.mem_univ 0)
      change Finset.transSumsetThreshold S {1, 2} ≤ _ at h0
      rwa [hL] at h0
    rw [hsup]
    exact (by omega : 2 * 2 - 1 ≤ 4).trans (hcard_sub i j hij)
  have hsep_cor : ∀ i j, i ≠ j →
      2 * ((2 - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card := fun i j hij ↦ by
    have hS2 : S.card = 2 := by decide
    rw [hS2]
    exact (by omega : 2 * ((2 - 1) / (2 - 1)) + 1 ≤ 4).trans (hcard_sub i j hij)
  have hSne : S.Nonempty := ⟨0, by decide⟩
  have hdens_pos : 0 < Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) := by
    refine lt_of_le_of_ne (Finset.cubeDensity_nonneg S _) (Ne.symm ?_)
    rw [ne_eq, Finset.cubeDensity_eq_zero_iff]
    push Not
    refine ⟨fun _ ↦ 1, Fintype.mem_piFinset.mpr fun _ ↦ by simp [S], fun i ↦ ?_⟩
    have hval : φ i (fun _ ↦ 1) = (1 : ZMod 5) + 1 := by simp [φ]
    rw [hval]
    decide
  have hdens_lt : Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) < 1 := by
    refine lt_of_le_of_ne (Finset.cubeDensity_le_one S _) ?_
    rw [ne_eq, Finset.cubeDensity_eq_one_iff hSne]
    push Not
    refine ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp [S], ?_⟩
    refine ⟨0, ?_⟩
    rw [map_zero]
    decide
  exact ⟨hS, le_rfl, by omega, by omega, hE, hL, hsep_main, hsep_cor, hdens_pos, hdens_lt⟩

end Witnesses

end Papers.arxiv_2405_04391
