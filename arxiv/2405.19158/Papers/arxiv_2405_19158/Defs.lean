module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "On reverse
   Markov-Nikol'skii inequalities for polynomials with restricted zeros", arXiv:2405.19158,
   https://arxiv.org/abs/2405.19158, DOI: https://doi.org/10.1016/j.jat.2024.106097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs
public import PaperLib.Analysis.Polynomial.RestrictedZeros.HalfDisk
public import PaperLib.Analysis.Polynomial.RestrictedZeros.TuranConstants

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Constants, Superlevel Distribution, and Layer-Cake API (`arXiv:2405.19158v1`)

Foundational constants, degree-order asymptotics, and superlevel distribution APIs for M. A.
Komarov's reverse Markov–Nikol'skii inequalities on `Polynomial.unitIntervalZeroClass` ($\Pi_n$)
and `Polynomial.upperHalfDiskZeroClass` ($\Pi_n(D^+)$):

- `Papers.«arxiv-2405.19158».nikolskiiConst`: the exponent constant
  $c_q = 2^{-1/q}(1 - q^{-1})^{1/q}$ for $1 < q \le \infty$ (`main.tex` line 132).
- `Papers.«arxiv-2405.19158».secondDerivConst`: the second-derivative reverse Markov–Nikol'skii
  constant $C_{p,q}(n) = c_q\, n^{1/q}\, \{A_\infty(n)\}^{1 - 1/q}\, \{A_p(n - 1)\}$ (`main.tex`
  line 153), together with the specialization $C_{1,\infty}(n) = A_\infty(n)$ (line 157) and the
  two-sided asymptotic $C_{p,q}(n) = \Theta\bigl((\sqrt{n})^{2 - 1/p + 1/q}\bigr)$ as
  $n \to \infty$ (line 154).
- Algebraic relations $70 e = 4 / (27 A^2) < 1 / (6 A^2)$ linking the Govorov–Lapenko constant
  $70 e$ to `Polynomial.komarovHalfDiskConst` ($A = 2 / (3\sqrt{210 e})$) (`main.tex` line 205).
- `Papers.«arxiv-2405.19158».superlevelSet` and `Papers.«arxiv-2405.19158».superlevelMeasure`:
  the scaled superlevel set $E(\delta) = \{x \in [-1, 1] : n|Q(x)| > \delta\}$ and its Lebesgue
  measure $h(\delta) = m(E(\delta))$, together with support truncation at
  $T = n\|Q\|_{L^\infty[-1,1]}$ and the layer-cake integral identities (`main.tex` lines 225–232).

## Main declarations

- `Papers.«arxiv-2405.19158».nikolskiiConst`, `Papers.«arxiv-2405.19158».nikolskiiConst_def`,
  `Papers.«arxiv-2405.19158».nikolskiiConst_top`,
  `Papers.«arxiv-2405.19158».nikolskiiConst_ofReal`,
  `Papers.«arxiv-2405.19158».nikolskiiConst_pos`,
  `Papers.«arxiv-2405.19158».nikolskiiConst_rpow_eq`.
- `Papers.«arxiv-2405.19158».secondDerivConst`, `Papers.«arxiv-2405.19158».secondDerivConst_def`,
  `Papers.«arxiv-2405.19158».secondDerivConst_top_right`,
  `Papers.«arxiv-2405.19158».secondDerivConst_one_top`,
  `Papers.«arxiv-2405.19158».secondDerivConst_pos`,
  `Papers.«arxiv-2405.19158».isTheta_secondDerivConst`.
- `Papers.«arxiv-2405.19158».seventy_exp_eq_four_div_twentySeven_komarovHalfDiskConst_sq`,
  `Papers.«arxiv-2405.19158».seventy_exp_lt_one_div_six_komarovHalfDiskConst_sq`.
- `Papers.«arxiv-2405.19158».superlevelSet`, `Papers.«arxiv-2405.19158».superlevelMeasure`,
  `Papers.«arxiv-2405.19158».superlevelMeasure_eq_zero_of_ge`,
  `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_eq_layercake`,
  `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_eq_intervalIntegral`,
  `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_le_two_add`.

## Source correspondence

- `main.tex` (`arXiv:2405.19158v1`):
  - Line 132 ($c_q := 2^{-1/q}(1 - q^{-1})^{1/q}$): `Papers.«arxiv-2405.19158».nikolskiiConst`.
  - Lines 153–157 ($C_{p,q}(n)$, $C_{p,q}(n) \asymp (\sqrt{n})^{2 - 1/p + 1/q}$, and
    $C_{1,\infty}(n) = A_\infty(n)$): `Papers.«arxiv-2405.19158».secondDerivConst`,
    `Papers.«arxiv-2405.19158».isTheta_secondDerivConst`,
    `Papers.«arxiv-2405.19158».secondDerivConst_one_top`.
  - Line 205 ($K = 70 e = 4 / (27 A^2) < 1 / (6 A^2)$):
    `Papers.«arxiv-2405.19158».seventy_exp_eq_four_div_twentySeven_komarovHalfDiskConst_sq`,
    `Papers.«arxiv-2405.19158».seventy_exp_lt_one_div_six_komarovHalfDiskConst_sq`.
  - Lines 225–232 ($E(\delta)$, $h(\delta) = m(E(\delta))$, support truncation at
    $T = n\|Q\|_\infty$, and layer-cake splitting): `Papers.«arxiv-2405.19158».superlevelSet`,
    `Papers.«arxiv-2405.19158».superlevelMeasure`,
    `Papers.«arxiv-2405.19158».superlevelMeasure_eq_zero_of_ge`,
    `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_eq_layercake`,
    `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_eq_intervalIntegral`,
    `Papers.«arxiv-2405.19158».integral_scaled_norm_rpow_le_two_add`.
-/

public section

namespace Papers.arxiv_2405_19158

open Polynomial MeasureTheory Asymptotics Filter Real Set
open scoped Polynomial ENNReal Topology

/-! ### Exponent and Second-Derivative Constants -/

/-- The Nikol'skii-type exponent constant $c_q := 2^{-1/q}(1 - q^{-1})^{1/q}$ for
$q \in (1, \infty]$ (`0⁻¹ = 0` gives $c_\infty = 1$ at $q = \infty$). -/
noncomputable def nikolskiiConst (q : ℝ≥0∞) : ℝ :=
  (2 : ℝ) ^ (-q.toReal⁻¹) * (1 - q.toReal⁻¹) ^ q.toReal⁻¹

/-- Unfolding equation for `nikolskiiConst`. -/
theorem nikolskiiConst_def (q : ℝ≥0∞) :
    nikolskiiConst q = (2 : ℝ) ^ (-q.toReal⁻¹) * (1 - q.toReal⁻¹) ^ q.toReal⁻¹ := by
  rfl

@[simp]
theorem nikolskiiConst_top : nikolskiiConst ⊤ = 1 := by
  simp [nikolskiiConst_def]

/-- Evaluation of `nikolskiiConst` at a finite nonnegative real exponent $q \ge 0$. -/
theorem nikolskiiConst_ofReal {q : ℝ} (hq : 0 ≤ q) :
    nikolskiiConst (ENNReal.ofReal q) = (2 : ℝ) ^ (-q⁻¹) * (1 - q⁻¹) ^ q⁻¹ := by
  simp [nikolskiiConst_def, ENNReal.toReal_ofReal hq]

/-- For every $q \in (1, \infty]$, $0 \le q^{-1} < 1$ (where $\infty^{-1} = 0$). -/
theorem inv_toReal_nonneg_and_lt_one {q : ℝ≥0∞} (hq : 1 < q) :
    0 ≤ q.toReal⁻¹ ∧ q.toReal⁻¹ < 1 := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp
  · have hq1 : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ hq1⟩

/-- Strict positivity of $c_q$ for all $1 < q \le \infty$. -/
theorem nikolskiiConst_pos {q : ℝ≥0∞} (hq : 1 < q) : 0 < nikolskiiConst q := by
  obtain ⟨_, hlt⟩ := inv_toReal_nonneg_and_lt_one hq
  rw [nikolskiiConst_def]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)

/-- For finite $q > 1$, raising $c_q$ to the $q$-th power recovers $2^{-1}(1 - q^{-1})$. -/
theorem nikolskiiConst_rpow_eq {q : ℝ} (hq : 1 < q) :
    (nikolskiiConst (ENNReal.ofReal q)) ^ q = 2⁻¹ * (1 - q⁻¹) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1q : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  rw [nikolskiiConst_ofReal hq0.le,
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h1q.le _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul h1q.le,
    neg_mul, inv_mul_cancel₀ hq0.ne', Real.rpow_one, Real.rpow_neg zero_le_two, Real.rpow_one]

/-- The second-derivative reverse Markov–Nikol'skii constant
$C_{p,q}(n) := c_q\, n^{1/q}\, \{A_\infty(n)\}^{1 - 1/q}\, \{A_p(n - 1)\}$. -/
noncomputable def secondDerivConst (p q : ℝ≥0∞) (n : ℕ) : ℝ :=
  nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
    (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) * tyryginConst p (n - 1)

/-- Unfolding equation for `secondDerivConst`. -/
theorem secondDerivConst_def (p q : ℝ≥0∞) (n : ℕ) :
    secondDerivConst p q n =
      nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
        (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) * tyryginConst p (n - 1) := by
  rfl

@[simp]
theorem secondDerivConst_top_right (p : ℝ≥0∞) (n : ℕ) :
    secondDerivConst p ⊤ n = babenkoPichugovConst n * tyryginConst p (n - 1) := by
  simp [secondDerivConst_def]

/-- Specialization $C_{1,\infty}(n) = A_\infty(n)$ for $n \ge 2$. -/
theorem secondDerivConst_one_top {n : ℕ} (hn : 2 ≤ n) :
    secondDerivConst 1 ⊤ n = babenkoPichugovConst n := by
  rw [secondDerivConst_top_right, tyryginConst_one (by omega), mul_one]

/-- Strict positivity of $C_{p,q}(n)$ for $1 \le p \le \infty$, $1 < q \le \infty$, and $n \ge 2$.
-/
theorem secondDerivConst_pos {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    0 < secondDerivConst p q n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [secondDerivConst_def]
  exact mul_pos
    (mul_pos (mul_pos (nikolskiiConst_pos hq) (Real.rpow_pos_of_pos hn_pos _))
      (Real.rpow_pos_of_pos (babenkoPichugovConst_pos hn1) _))
    (tyryginConst_pos hp (by omega))

private lemma isTheta_pred_rpow (α : ℝ) :
    (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) ^ α) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  let C : ℝ := max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α))
  refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound C ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num; omega
    have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hle_n : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hnm1_pos α),
      abs_of_pos (Real.rpow_pos_of_pos hn_pos α)]
    rcases le_or_gt 0 α with hα | hα
    · calc
        ((n - 1 : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow hnm1_pos.le hle_n hα
        _ = 1 * (n : ℝ) ^ α := (one_mul _).symm
        _ ≤ C * (n : ℝ) ^ α := by
          gcongr
          exact le_max_of_le_left (Real.one_le_rpow one_le_two hα)
    · calc
        ((n - 1 : ℕ) : ℝ) ^ α ≤ ((n : ℝ) / 2) ^ α :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hα.le
        _ = (2 : ℝ) ^ (-α) * (n : ℝ) ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        _ ≤ C * (n : ℝ) ^ α := by
          gcongr
          exact le_max_right _ _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num; omega
    have hle_two : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hle_n : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos α),
      abs_of_pos (Real.rpow_pos_of_pos hnm1_pos α)]
    rcases le_or_gt 0 α with hα | hα
    · calc
        (n : ℝ) ^ α ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow hn_pos.le hle_two hα
        _ = (2 : ℝ) ^ α * ((n - 1 : ℕ) : ℝ) ^ α := Real.mul_rpow zero_le_two hnm1_pos.le
        _ ≤ C * ((n - 1 : ℕ) : ℝ) ^ α := by
          gcongr
          exact le_max_left _ _
    · calc
        (n : ℝ) ^ α ≤ ((n - 1 : ℕ) : ℝ) ^ α := Real.rpow_le_rpow_of_nonpos hnm1_pos hle_n hα.le
        _ = 1 * ((n - 1 : ℕ) : ℝ) ^ α := (one_mul _).symm
        _ ≤ C * ((n - 1 : ℕ) : ℝ) ^ α := by
          gcongr
          exact le_max_of_le_right (Real.one_le_rpow one_le_two (by linarith))

/-- Two-sided degree-order asymptotic $C_{p,q}(n) = \Theta\bigl((\sqrt{n})^{2 - 1/p + 1/q}\bigr)$
as $n \to \infty$ for all $1 \le p \le \infty$ and $1 < q \le \infty$. -/
theorem isTheta_secondDerivConst {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 < q) :
    (fun n : ℕ ↦ secondDerivConst p q n) =Θ[atTop]
      (fun n : ℕ ↦ (√(n : ℝ)) ^ (2 - p.toReal⁻¹ + q.toReal⁻¹)) := by
  obtain ⟨_, hq_lt⟩ := inv_toReal_nonneg_and_lt_one hq
  have h1q_pos : 0 < 1 - q.toReal⁻¹ := sub_pos.mpr hq_lt
  have hsqrt_pow : ∀ n : ℕ, (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2) =
      (√(n : ℝ)) ^ (1 - q.toReal⁻¹) := fun n ↦ by
    rw [Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div]
  have hA_theta :
      (fun n : ℕ ↦ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
          (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹)) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 + q.toReal⁻¹) / 2)) := by
    let c_low : ℝ := nikolskiiConst q * ((√(2 * Real.exp 1))⁻¹) ^ (1 - q.toReal⁻¹)
    let c_high : ℝ := nikolskiiConst q * ((√2)⁻¹) ^ (1 - q.toReal⁻¹)
    have hc_low_pos : 0 < c_low :=
      mul_pos (nikolskiiConst_pos hq) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨IsBigO.of_bound c_high ?_, IsBigO.of_bound c_low⁻¹ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hA_nn : 0 ≤ babenkoPichugovConst n := (babenkoPichugovConst_pos hn).le
      have hA_up : (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) ≤
          ((√2)⁻¹) ^ (1 - q.toReal⁻¹) * (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2) := by
        calc
          (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹)
              ≤ (√(n : ℝ) / √2) ^ (1 - q.toReal⁻¹) :=
                Real.rpow_le_rpow hA_nn (babenkoPichugovConst_le_sqrt_div_sqrt_two n) h1q_pos.le
          _ = ((√2)⁻¹) ^ (1 - q.toReal⁻¹) * (√(n : ℝ)) ^ (1 - q.toReal⁻¹) := by
                rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
          _ = ((√2)⁻¹) ^ (1 - q.toReal⁻¹) * (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2) := by
                rw [hsqrt_pow]
      have hlhs_nn : 0 ≤ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
          (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) :=
        mul_nonneg (mul_nonneg (nikolskiiConst_pos hq).le (Real.rpow_nonneg hn_pos.le _))
          (Real.rpow_nonneg hA_nn _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      calc
        nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹)
            ≤ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
                (((√2)⁻¹) ^ (1 - q.toReal⁻¹) * (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2)) := by
              gcongr
              exact mul_nonneg (nikolskiiConst_pos hq).le (Real.rpow_nonneg hn_pos.le _)
        _ = c_high * ((n : ℝ) ^ q.toReal⁻¹ * (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2)) := by
              dsimp [c_high]; ring
        _ = c_high * (n : ℝ) ^ ((1 + q.toReal⁻¹) / 2) := by
              rw [← Real.rpow_add hn_pos]
              congr 2; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hA_low : ((√(2 * Real.exp 1))⁻¹) ^ (1 - q.toReal⁻¹) *
          (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2) ≤ (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) := by
        calc
          ((√(2 * Real.exp 1))⁻¹) ^ (1 - q.toReal⁻¹) * (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2)
              = (√(n : ℝ) / √(2 * Real.exp 1)) ^ (1 - q.toReal⁻¹) := by
                rw [hsqrt_pow, div_eq_inv_mul,
                  Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
          _ ≤ (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) :=
                Real.rpow_le_rpow (by positivity)
                  (sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst hn).le h1q_pos.le
      have hlhs_nn : 0 ≤ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
          (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) :=
        mul_nonneg (mul_nonneg (nikolskiiConst_pos hq).le (Real.rpow_nonneg hn_pos.le _))
          (Real.rpow_nonneg (babenkoPichugovConst_pos hn).le _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
        abs_of_nonneg hlhs_nn, le_inv_mul_iff₀ hc_low_pos]
      calc
        c_low * (n : ℝ) ^ ((1 + q.toReal⁻¹) / 2)
            = nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
                (((√(2 * Real.exp 1))⁻¹) ^ (1 - q.toReal⁻¹) *
                  (n : ℝ) ^ ((1 - q.toReal⁻¹) / 2)) := by
              dsimp [c_low]
              rw [show (1 + q.toReal⁻¹) / 2 = q.toReal⁻¹ + (1 - q.toReal⁻¹) / 2 by ring,
                Real.rpow_add hn_pos]
              ring
        _ ≤ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
              (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) := by
            gcongr
            exact mul_nonneg (nikolskiiConst_pos hq).le (Real.rpow_nonneg hn_pos.le _)
  have hsub_tendsto : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hB_theta : (fun n : ℕ ↦ tyryginConst p (n - 1)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 - p.toReal⁻¹) / 2)) :=
    ((isTheta_tyryginConst hp).comp_tendsto hsub_tendsto).trans
      (isTheta_pred_rpow ((1 - p.toReal⁻¹) / 2))
  have hprod := hA_theta.mul hB_theta
  have heq_rhs : (fun n : ℕ ↦ (n : ℝ) ^ ((1 + q.toReal⁻¹) / 2) *
      (n : ℝ) ^ ((1 - p.toReal⁻¹) / 2)) =ᶠ[atTop]
      (fun n : ℕ ↦ (√(n : ℝ)) ^ (2 - p.toReal⁻¹ + q.toReal⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have heq_lhs : (fun n : ℕ ↦ nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ *
      (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) * tyryginConst p (n - 1)) =ᶠ[atTop]
      (fun n : ℕ ↦ secondDerivConst p q n) :=
    Eventually.of_forall fun n ↦ (secondDerivConst_def p q n).symm
  exact ⟨hprod.1.congr' heq_lhs heq_rhs, hprod.2.congr' heq_rhs heq_lhs⟩

/-! ### Komarov Half-Disk Constant Algebraic Identities -/

/-- Exact identity $70 e = \frac{4}{27 A^2}$ where $A = \frac{2}{3\sqrt{210 e}}$ is
`Polynomial.komarovHalfDiskConst`. -/
theorem seventy_exp_eq_four_div_twentySeven_komarovHalfDiskConst_sq :
    70 * Real.exp 1 = 4 / (27 * komarovHalfDiskConst ^ 2) := by
  have hexp : 0 < 210 * Real.exp 1 := by positivity
  rw [komarovHalfDiskConst_def, div_pow, mul_pow, Real.sq_sqrt hexp.le]
  field_simp [hexp.ne']
  ring

/-- Strict inequality $70 e < \frac{1}{6 A^2}$ where $A$ is `Polynomial.komarovHalfDiskConst`. -/
theorem seventy_exp_lt_one_div_six_komarovHalfDiskConst_sq :
    70 * Real.exp 1 < 1 / (6 * komarovHalfDiskConst ^ 2) := by
  have hA2_pos : 0 < komarovHalfDiskConst ^ 2 := sq_pos_of_pos komarovHalfDiskConst_pos
  rw [seventy_exp_eq_four_div_twentySeven_komarovHalfDiskConst_sq,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### Scaled Superlevel Set $E(\delta)$, Distribution $h(\delta)$, and Layer-Cake API -/

/-- The scaled superlevel set $E(\delta) = \{x \in [-1, 1] : n \|Q(x)\| > \delta\}$ on $[-1, 1]$.
-/
def superlevelSet (n : ℕ) (Q : ℂ[X]) (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 | δ < (n : ℝ) * ‖Q.eval (x : ℂ)‖}

/-- Unfolding equation for `superlevelSet`. -/
theorem superlevelSet_def (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    superlevelSet n Q δ = {x ∈ Set.Icc (-1 : ℝ) 1 | δ < (n : ℝ) * ‖Q.eval (x : ℂ)‖} := by
  rfl

@[simp, grind =]
theorem mem_superlevelSet {n : ℕ} {Q : ℂ[X]} {δ x : ℝ} :
    x ∈ superlevelSet n Q δ ↔ x ∈ Set.Icc (-1 : ℝ) 1 ∧ δ < (n : ℝ) * ‖Q.eval (x : ℂ)‖ := by
  rfl

/-- `superlevelSet n Q δ` is Borel measurable in $\mathbb{R}$. -/
theorem measurableSet_superlevelSet (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    MeasurableSet (superlevelSet n Q δ) := by
  have hcont : Continuous (fun x : ℝ ↦ (n : ℝ) * ‖Q.eval (x : ℂ)‖) :=
    continuous_const.mul (continuous_norm.comp (Q.continuous.comp Complex.continuous_ofReal))
  exact measurableSet_Icc.inter (isOpen_lt continuous_const hcont).measurableSet

/-- The Lebesgue distribution function $h(\delta) := m(E(\delta))$ of `superlevelSet n Q δ`. -/
noncomputable def superlevelMeasure (n : ℕ) (Q : ℂ[X]) (δ : ℝ) : ℝ :=
  volume.real (superlevelSet n Q δ)

/-- Unfolding equation for `superlevelMeasure`. -/
theorem superlevelMeasure_def (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    superlevelMeasure n Q δ = volume.real (superlevelSet n Q δ) := by
  rfl

/-- Nonnegativity $0 \le h(\delta)$ of `superlevelMeasure`. -/
theorem superlevelMeasure_nonneg (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    0 ≤ superlevelMeasure n Q δ :=
  measureReal_nonneg

/-- Uniform upper bound $h(\delta) \le 2$ from $E(\delta) \subseteq [-1, 1]$. -/
theorem superlevelMeasure_le_two (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    superlevelMeasure n Q δ ≤ 2 := by
  rw [superlevelMeasure_def]
  have hsub : superlevelSet n Q δ ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ hx.1
  have hfin : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  calc
    volume.real (superlevelSet n Q δ) ≤ volume.real (Set.Icc (-1 : ℝ) 1) :=
      measureReal_mono hsub hfin
    _ = 2 := by simp [Measure.real, Real.volume_Icc]; norm_num

/-- `superlevelMeasure n Q` is antitone in the threshold $\delta$. -/
theorem antitone_superlevelMeasure (n : ℕ) (Q : ℂ[X]) :
    Antitone (superlevelMeasure n Q) := by
  intro δ₁ δ₂ hδ
  rw [superlevelMeasure_def, superlevelMeasure_def]
  have hsub : superlevelSet n Q δ₂ ⊆ superlevelSet n Q δ₁ := fun x hx ↦
    ⟨hx.1, lt_of_le_of_lt hδ hx.2⟩
  have hfin : volume (superlevelSet n Q δ₁) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ hx ↦ hx.1)
  exact measureReal_mono hsub hfin

/-- Conversion between `volume (superlevelSet n Q δ)` and
`ENNReal.ofReal (superlevelMeasure n Q δ)`. -/
theorem volume_superlevelSet_eq_ofReal (n : ℕ) (Q : ℂ[X]) (δ : ℝ) :
    volume (superlevelSet n Q δ) = ENNReal.ofReal (superlevelMeasure n Q δ) := by
  have hfin : volume (superlevelSet n Q δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ hx ↦ hx.1)
  rw [superlevelMeasure_def, Measure.real, ENNReal.ofReal_toReal hfin]

/-- For $\delta \ge T := n\|Q\|_{L^\infty[-1, 1]}$, the superlevel set $E(\delta)$ is empty. -/
theorem superlevelSet_eq_empty_of_ge (n : ℕ) (Q : ℂ[X]) {δ : ℝ}
    (hδ : (n : ℝ) * lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ δ) :
    superlevelSet n Q δ = ∅ := by
  ext x
  simp only [mem_superlevelSet, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hx
  have hcont : ContinuousOn (fun y : ℝ ↦ Q.eval (y : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (Q.continuous.comp Complex.continuous_ofReal).continuousOn
  have hle := norm_le_lpNorm_restrict_Icc_top (by norm_num : (-1 : ℝ) < 1) hcont hx
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)).trans hδ

/-- For $\delta \ge T := n\|Q\|_{L^\infty[-1, 1]}$, $h(\delta) = m(E(\delta)) = 0$. -/
theorem superlevelMeasure_eq_zero_of_ge (n : ℕ) (Q : ℂ[X]) {δ : ℝ}
    (hδ : (n : ℝ) * lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ δ) :
    superlevelMeasure n Q δ = 0 := by
  rw [superlevelMeasure_def, superlevelSet_eq_empty_of_ge n Q hδ, measureReal_empty]

private lemma integrableOn_rpow_mul_superlevelMeasure (n : ℕ) (Q : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ) (Set.Ioi 0) := by
  set T : ℝ := (n : ℝ) *
    lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg n) lpNorm_nonneg
  have hmeas_h : Measurable (superlevelMeasure n Q) :=
    (antitone_superlevelMeasure n Q).measurable
  have hmeas_fn : AEStronglyMeasurable (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ)
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const (q - 1)).mul hmeas_h).aestronglyMeasurable
  rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
  · refine (integrable_zero ℝ ℝ (volume.restrict (Set.Ioi 0))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
    have h0 : superlevelMeasure n Q δ = 0 :=
      superlevelMeasure_eq_zero_of_ge n Q (by linarith [hδ.out])
    simp [h0]
  · have hdom_Ioc : IntegrableOn (fun δ : ℝ ↦ 2 * δ ^ (q - 1)) (Set.Ioc 0 T) := by
      have hint : IntervalIntegrable (fun δ : ℝ ↦ δ ^ (q - 1)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hint).const_mul 2
    have hdom_Ioi : IntegrableOn
        (Set.indicator (Set.Ioc 0 T) (fun δ : ℝ ↦ 2 * δ ^ (q - 1))) (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        Set.Ioc_inter_Ioi, le_refl] using hdom_Ioc
    refine hdom_Ioi.mono' hmeas_fn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
    have hδ0 : 0 < δ := hδ
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hδ0.le _) (superlevelMeasure_nonneg n Q δ))]
    by_cases hδT : δ ≤ T
    · have hmem : δ ∈ Set.Ioc 0 T := ⟨hδ0, hδT⟩
      rw [Set.indicator_of_mem hmem, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (superlevelMeasure_le_two n Q δ)
        (Real.rpow_nonneg hδ0.le _)
    · push Not at hδT
      have hnot : δ ∉ Set.Ioc 0 T := fun h ↦ hδT.not_ge h.2
      rw [Set.indicator_of_notMem hnot,
        superlevelMeasure_eq_zero_of_ge n Q hδT.le, mul_zero]

/-- Layer-cake representation on $(0, \infty)$ for $\int_{-1}^1 (n\|Q(x)\|)^q\,dx$ ($q > 0$). -/
theorem integral_scaled_norm_rpow_eq_layercake (n : ℕ) (Q : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ((n : ℝ) * ‖Q.eval (x : ℂ)‖) ^ q =
      q * ∫ δ in Set.Ioi (0 : ℝ), δ ^ (q - 1) * superlevelMeasure n Q δ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let f : ℝ → ℝ := fun x ↦ (n : ℝ) * ‖Q.eval (x : ℂ)‖
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_norm.comp (Q.continuous.comp Complex.continuous_ofReal))
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
  have hfq_cont : Continuous (fun x : ℝ ↦ f x ^ q) :=
    hf_cont.rpow_const fun _ ↦ Or.inr hq.le
  have hfq_int : Integrable (fun x : ℝ ↦ f x ^ q) μ :=
    hfq_cont.integrableOn_Icc
  have hlhs_ofReal : ENNReal.ofReal (∫ x, f x ^ q ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfq_int (Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hf_nn x) q)
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ)
    (Eventually.of_forall hf_nn) hf_cont.measurable.aemeasurable hq
  have hmeas_eq : ∀ δ : ℝ, μ {x : ℝ | δ < f x} = ENNReal.ofReal (superlevelMeasure n Q δ) := by
    intro δ
    have hopen : MeasurableSet {x : ℝ | δ < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    rw [Measure.restrict_apply hopen, ← volume_superlevelSet_eq_ofReal]
    congr 1
    ext x
    simp [superlevelSet, f, and_comm]
  have hint_rhs := integrableOn_rpow_mul_superlevelMeasure n Q hq
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
    exact mul_nonneg (Real.rpow_nonneg hδ.out.le _) (superlevelMeasure_nonneg n Q δ)
  have hrhs_ofReal :
      ENNReal.ofReal (∫ δ in Set.Ioi (0 : ℝ), δ ^ (q - 1) * superlevelMeasure n Q δ) =
        ∫⁻ δ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (δ ^ (q - 1) * superlevelMeasure n Q δ) :=
    ofReal_integral_eq_lintegral_ofReal hint_rhs hrhs_nn
  have hlin_congr :
      ∫⁻ δ in Set.Ioi (0 : ℝ), μ {x : ℝ | δ < f x} * ENNReal.ofReal (δ ^ (q - 1)) =
        ∫⁻ δ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (δ ^ (q - 1) * superlevelMeasure n Q δ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
    rw [hmeas_eq δ, ← ENNReal.ofReal_mul (superlevelMeasure_nonneg n Q δ), mul_comm]
  have h_eq_ofReal :
      ENNReal.ofReal (∫ x, f x ^ q ∂μ) =
        ENNReal.ofReal (q * ∫ δ in Set.Ioi (0 : ℝ), δ ^ (q - 1) * superlevelMeasure n Q δ) := by
    rw [hlhs_ofReal, hlc, hlin_congr, ← hrhs_ofReal, ← ENNReal.ofReal_mul hq.le]
  have hlhs_nn : 0 ≤ ∫ x, f x ^ q ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) q
  have hrhs_val_nn : 0 ≤ q * ∫ δ in Set.Ioi (0 : ℝ), δ ^ (q - 1) * superlevelMeasure n Q δ :=
    mul_nonneg hq.le (setIntegral_nonneg measurableSet_Ioi fun δ hδ ↦
      mul_nonneg (Real.rpow_nonneg hδ.out.le _) (superlevelMeasure_nonneg n Q δ))
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_val_nn).mp h_eq_ofReal

/-- Truncated layer-cake representation on $[0, T]$ with $T := n\|Q\|_{L^\infty[-1, 1]}$ ($q > 0$).
-/
theorem integral_scaled_norm_rpow_eq_intervalIntegral (n : ℕ) (Q : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    let T : ℝ := (n : ℝ) *
      lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
    ∫ x in Set.Icc (-1 : ℝ) 1, ((n : ℝ) * ‖Q.eval (x : ℂ)‖) ^ q =
      q * ∫ δ in (0 : ℝ)..T, δ ^ (q - 1) * superlevelMeasure n Q δ := by
  intro T
  have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg n) lpNorm_nonneg
  rw [integral_scaled_norm_rpow_eq_layercake n Q hq, intervalIntegral.integral_of_le hT_nn]
  congr 1
  have hint := integrableOn_rpow_mul_superlevelMeasure n Q hq
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT_nn).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ) (Set.Ioc 0 T) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ) (Set.Ioi T) :=
    hint.mono_set fun δ hδ ↦ lt_of_le_of_lt hT_nn hδ.out
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hzero : ∫ δ in Set.Ioi T, δ ^ (q - 1) * superlevelMeasure n Q δ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun δ hδ ↦ ?_
    rw [superlevelMeasure_eq_zero_of_ge n Q hδ.out.le, mul_zero]
  rw [hzero, add_zero]

/-- Unit-threshold layer-cake split: for $q \ge 1$ and $1 \le T := n\|Q\|_{L^\infty[-1, 1]}$,
$\int_{-1}^1 (n\|Q(x)\|)^q\,dx \le 2 + q \int_1^T \delta^{q - 1} h(\delta)\,d\delta$. -/
theorem integral_scaled_norm_rpow_le_two_add (n : ℕ) (Q : ℂ[X]) {q : ℝ} (hq : 1 ≤ q)
    (hT : 1 ≤ (n : ℝ) *
      lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    let T : ℝ := (n : ℝ) *
      lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
    ∫ x in Set.Icc (-1 : ℝ) 1, ((n : ℝ) * ‖Q.eval (x : ℂ)‖) ^ q ≤
      2 + q * ∫ δ in (1 : ℝ)..T, δ ^ (q - 1) * superlevelMeasure n Q δ := by
  intro T
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hint := integrableOn_rpow_mul_superlevelMeasure n Q hq0
  have hint_01 : IntervalIntegrable (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint.mono_set Set.Ioc_subset_Ioi_self)
  have hint_1T : IntervalIntegrable (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ)
      volume 1 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hint.mono_set fun δ hδ ↦ lt_trans zero_lt_one hδ.1)
  have h01_le : q * ∫ δ in (0 : ℝ)..1, δ ^ (q - 1) * superlevelMeasure n Q δ ≤ 2 := by
    have hdom : IntervalIntegrable (fun δ : ℝ ↦ 2 * δ ^ (q - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)).const_mul 2
    have hmono : ∫ δ in (0 : ℝ)..1, δ ^ (q - 1) * superlevelMeasure n Q δ ≤
        ∫ δ in (0 : ℝ)..1, 2 * δ ^ (q - 1) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_01 hdom fun δ hδ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (superlevelMeasure_le_two n Q δ)
        (Real.rpow_nonneg hδ.1 _)
    have heval : ∫ δ in (0 : ℝ)..1, 2 * δ ^ (q - 1) = 2 / q := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < q - 1))]
      simp [hq0.ne']
      ring
    calc
      q * ∫ δ in (0 : ℝ)..1, δ ^ (q - 1) * superlevelMeasure n Q δ
          ≤ q * (2 / q) := by gcongr; linarith
      _ = 2 := mul_div_cancel₀ 2 hq0.ne'
  rw [integral_scaled_norm_rpow_eq_intervalIntegral n Q hq0,
    ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1T, mul_add]
  linarith

end Papers.arxiv_2405_19158
