module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09287.ConcatenatedRSRM
public import Papers.arxiv_2408_09287.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# RS–RM Concatenation vs. Binary Shadow Codes and the $\delta \to 1/2$ Asymptotic Regime

This module formalizes Section 6 and Appendix A of Amir Tasbihi and Frank R. Kschischang,
*"On Binary Shadow Codes"* (`arXiv:2408.09287v1`).

## Main declarations

1. **Section 6 (RS–RM concatenation vs. shadow codes, Eqs. (27)–(29))**:
   - `rsRate_le_inv_add_one_of_dim_le`: Eq. (27), $R_{\mathrm{RS}} \le \frac{1}{m + 1}$.
   - `shadowDegOneRelDistLB`, `shadowDegOneRelDistLB_eq_half_sub`,
     `shadowDegOneRelDistLB_four_pow`, `shadowDegOneApprox_eq`: Eqs. (28a)–(28c).
   - `shadowRelDistApprox_le_concatRelDistLB`, `shadowRelDistApprox_lt_concatRelDistLB`:
     comparison of Eq. (29) against Eq. (26).
2. **Appendix A (The $\delta \to 1/2$ asymptotic regime, Eq. (30))**:
   - `tendsto_shadowDegOne_loss_of_lt_half`, `tendsto_shadowDegOne_loss_half`,
     `tendsto_shadowDegOneRelDistLB_of_lt_half`, `tendsto_shadowDegOneRelDistLB_half`,
     `isBigO_shadowDegOneRelDistLB_sub_half`: asymptotic limits for degree-$\le 1$ shadow
     codes ($\delta_{\mathrm{sh}}(n, n^{1/2-\epsilon}) = 1/2 + O(n^{-\epsilon})$).
   - `rm1_relDist_eq_half`, `finrank_reedMullerCode_two_eq`, `tendsto_dgRelDist_half`: exact
     relative distance $1/2$ of $\mathrm{RM}(1, m)$, exact dimension
     $1 + \binom{m}{1} + \binom{m}{2}$ of $\mathrm{RM}(2, m)$, and $DG(2t+2, d) \to 1/2$ for
     increasing $d(t)$.
   - `concatRelDistParam`, `concatRelDistFormula`, `concatRelDistFormula_eq_param`,
     `concatRelDist_two_pow_eq_param`, `concatRelDist_two_pow_eq_formula`: exact bridges from
     `concatRSRMCode` at $N = 2^m$ to Eq. (30).
   - `tendsto_concatRelDistFormula_of_lt_half`, `tendsto_concatRelDistFormula_half_sqrt`,
     `tendsto_concatRelDistFormula_half`, `not_tendsto_concatRelDistFormula_half_zero`:
     asymptotic limits of Eq. (30), including the distinction at $a = 1/2$ between
     $k = n^{1/2}\log_2\sqrt{n}$ (limit $0$) and literal $k = n^{1/2}\log_2 n$ (limit $-1/2$).
   - `concatDimForEps`, `concatRelDistFormula_concatDimForEps`, `concatDimForEps_div_eq`,
     `le_concatDimForEps_div`, `le_concatDimForEps_div_rpow`: the
     $\Omega(\epsilon n^{-1/2}\log_2 n)$ and $\Omega(n^{-(1/2+\alpha)}\log_2 n)$ rate scalings.

## Source correspondence
- Section 6 (`main.tex` lines 576–619, Eqs. (27)–(29)) and Appendix A (`main.tex` lines 664–768,
  Eq. (30)), `arXiv:2408.09287v1`. For the $a = 1/2$ substitution note in Appendix A, see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2408_09287

/-! ### 1. Section 6: RS–RM Concatenation vs. Degree-$\le 1$ Shadow Codes (Eqs. (27)–(29)) -/

/-- **Section 6, Eq. (27)**: when $N = 2^m$ and $K(m + 1) \le 2^m$,
$R_{\mathrm{RS}} = K / 2^m \le \frac{1}{m + 1}$. -/
theorem rsRate_le_inv_add_one_of_dim_le {K m : ℕ} (hk : K * (m + 1) ≤ 2 ^ m) :
    rsRate (2 ^ m) K ≤ 1 / ((m : ℝ) + 1) := by
  rw [rsRate_def, Nat.cast_pow, Nat.cast_ofNat]
  have hk_real : (K : ℝ) * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Lower bound $\underline{\delta}_{\mathrm{sh}}(n, k) =
\frac{n - k + 1}{2n} - \frac{\sqrt{n + k - 1}}{2n}(k - 2)$ on the relative minimum Hamming
distance of an $(n, k)$ binary shadow code of degree at most $1$ (Section 6, Eq. (28a)). -/
def shadowDegOneRelDistLB (n k : ℝ) : ℝ :=
  (n - k + 1) / (2 * n) - Real.sqrt (n + k - 1) / (2 * n) * (k - 2)

theorem shadowDegOneRelDistLB_def (n k : ℝ) :
    shadowDegOneRelDistLB n k =
      (n - k + 1) / (2 * n) - Real.sqrt (n + k - 1) / (2 * n) * (k - 2) := by rfl

/-- Algebraic rearrangement of `shadowDegOneRelDistLB` (Appendix A, line 672): for $n \ne 0$,
$\underline{\delta}_{\mathrm{sh}}(n, k) =
\frac{1}{2} - \frac{k - 1 + (k - 2)\sqrt{n + k - 1}}{2n}$. -/
theorem shadowDegOneRelDistLB_eq_half_sub {n k : ℝ} (hn : n ≠ 0) :
    shadowDegOneRelDistLB n k =
      1 / 2 - (k - 1 + (k - 2) * Real.sqrt (n + k - 1)) / (2 * n) := by
  unfold shadowDegOneRelDistLB; field_simp; ring

/-- **Section 6, Eq. (28a)**: at block length $n = 4^m$ and dimension $k = R \cdot 4^m$,
$\underline{\delta}_{\mathrm{sh}}(4^m, R \cdot 4^m) =
\frac{1 - R + 4^{-m}}{2} - \frac{2^m \sqrt{1 + R - 4^{-m}}}{2}(R - 2^{-2m + 1})$. -/
theorem shadowDegOneRelDistLB_four_pow (m : ℕ) (R : ℝ) :
    shadowDegOneRelDistLB ((4 : ℝ) ^ m) (R * (4 : ℝ) ^ m) =
      (1 - R + (4 : ℝ) ^ (-(m : ℤ))) / 2 -
        (2 : ℝ) ^ m * Real.sqrt (1 + R - (4 : ℝ) ^ (-(m : ℤ))) / 2 *
          (R - (2 : ℝ) ^ (-2 * (m : ℤ) + 1)) := by
  unfold shadowDegOneRelDistLB
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h4_eq_sq : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    calc (4 : ℝ) ^ m = ((2 : ℝ) ^ 2) ^ m := by norm_num
      _ = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have h4_zpow : (4 : ℝ) ^ (-(m : ℤ)) = ((4 : ℝ) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have h2_zpow : (2 : ℝ) ^ (-2 * (m : ℤ) + 1) = 2 * ((4 : ℝ) ^ m)⁻¹ := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm _ (2 : ℝ), zpow_mul,
      show (2 : ℝ) ^ (-2 : ℤ) = (4 : ℝ)⁻¹ by norm_num, zpow_natCast, inv_pow]
  have hrad : (4 : ℝ) ^ m + R * (4 : ℝ) ^ m - 1 =
      ((2 : ℝ) ^ m) ^ 2 * (1 + R - ((4 : ℝ) ^ m)⁻¹) := by rw [← h4_eq_sq]; field_simp
  have hsqrt : Real.sqrt ((4 : ℝ) ^ m + R * (4 : ℝ) ^ m - 1) =
      (2 : ℝ) ^ m * Real.sqrt (1 + R - ((4 : ℝ) ^ m)⁻¹) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2_pos.le]
  rw [hsqrt, h4_zpow, h2_zpow]; field_simp [h4_ne]

/-- **Section 6, Eqs. (28b)–(28c)**: substituting $R = R_{\mathrm{RS}} \frac{m + 1}{2^m}$ into
$\frac{1}{2} - \frac{2^m}{2}(R - 2^{-2m + 1})$ yields
$\frac{1 - R_{\mathrm{RS}}(m + 1) + 2^{-m + 1}}{2}$. -/
theorem shadowDegOneApprox_eq (m : ℕ) (R_RS : ℝ) :
    1 / 2 - (2 : ℝ) ^ m / 2 *
        (R_RS * (((m : ℝ) + 1) / (2 : ℝ) ^ m) - (2 : ℝ) ^ (-2 * (m : ℤ) + 1)) =
      (1 - R_RS * ((m : ℝ) + 1) + (2 : ℝ) ^ (-(m : ℤ) + 1)) / 2 := by
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * (m : ℤ) + 1) = (2 : ℝ) ^ (-(m : ℤ) + 1) := by
    rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]; congr 1; omega
  calc
    1 / 2 - (2 : ℝ) ^ m / 2 *
        (R_RS * (((m : ℝ) + 1) / (2 : ℝ) ^ m) - (2 : ℝ) ^ (-2 * (m : ℤ) + 1))
      = (1 - R_RS * ((m : ℝ) + 1) * ((2 : ℝ) ^ m / (2 : ℝ) ^ m) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * (m : ℤ) + 1)) / 2 := by ring
    _ = (1 - R_RS * ((m : ℝ) + 1) + (2 : ℝ) ^ (-(m : ℤ) + 1)) / 2 := by
      rw [div_self h2_ne, mul_one, hpow]

/-- **Section 6, comparison of Eq. (29) and Eq. (26)**: for $R_{\mathrm{RS}} \ge 0$,
$\frac{1 - R_{\mathrm{RS}}(m + 1)}{2} \le \frac{1 - R_{\mathrm{RS}}}{2}$. -/
theorem shadowRelDistApprox_le_concatRelDistLB {R_RS : ℝ} (hR : 0 ≤ R_RS) (m : ℕ) :
    (1 - R_RS * ((m : ℝ) + 1)) / 2 ≤ (1 - R_RS) / 2 := by
  have : 0 ≤ R_RS * (m : ℝ) := mul_nonneg hR (Nat.cast_nonneg m); linarith

/-- Strict comparison between Eq. (29) and Eq. (26) whenever $R_{\mathrm{RS}} > 0$ and
$1 \le m$. -/
theorem shadowRelDistApprox_lt_concatRelDistLB {R_RS : ℝ} (hR : 0 < R_RS) {m : ℕ} (hm : 1 ≤ m) :
    (1 - R_RS * ((m : ℝ) + 1)) / 2 < (1 - R_RS) / 2 := by
  have : 0 < R_RS * (m : ℝ) := mul_pos hR (Nat.cast_pos.mpr (by omega)); linarith

/-! ### 2. Appendix A: Asymptotic Limits for Shadow Codes, RM, and DG Codes -/

private lemma tendsto_rpow_of_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun n : ℝ ↦ n ^ p) atTop (nhds 0) := by
  have h : (fun n : ℝ ↦ n ^ p) = (fun n : ℝ ↦ n ^ (-(-p))) := by ext n; rw [neg_neg]
  rw [h]; exact tendsto_rpow_neg_atTop (by linarith)

private lemma shadowDegOne_loss_eventuallyEq (a : ℝ) :
    (fun n : ℝ ↦ (n ^ a - 1 + (n ^ a - 2) * Real.sqrt (n + n ^ a - 1)) / (2 * n)) =ᶠ[atTop]
      fun n : ℝ ↦
        (n ^ (a - 1) - n ^ (-1 : ℝ) +
          (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) *
            Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ))) / 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have hn_ne : n ≠ 0 := hn.ne'
  have hsqrt_eq : Real.sqrt n = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have ha1 : n ^ (a - 1) * n = n ^ a := by rw [← Real.rpow_add_one hn_ne, sub_add_cancel]
  have hm1 : n ^ (-1 : ℝ) * n = 1 := by
    rw [← Real.rpow_add_one hn_ne, neg_add_cancel, Real.rpow_zero]
  have ha_half : n ^ (a - 1 / 2) * Real.sqrt n = n ^ a := by
    rw [hsqrt_eq, ← Real.rpow_add hn, sub_add_cancel]
  have hm_half : n ^ (-1 / 2 : ℝ) * Real.sqrt n = 1 := by
    rw [hsqrt_eq, ← Real.rpow_add hn]; norm_num
  have hrad : n + n ^ a - 1 = n * (1 + n ^ (a - 1) - n ^ (-1 : ℝ)) := by
    calc n + n ^ a - 1 = n + n ^ (a - 1) * n - n ^ (-1 : ℝ) * n := by rw [ha1, hm1]
      _ = n * (1 + n ^ (a - 1) - n ^ (-1 : ℝ)) := by ring
  have hsqrt_mul : Real.sqrt (n + n ^ a - 1) =
      Real.sqrt n * Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ)) := by
    rw [hrad, Real.sqrt_mul hn.le]
  have hnum2 : n ^ a - 2 = (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) * Real.sqrt n := by
    calc n ^ a - 2 = n ^ (a - 1 / 2) * Real.sqrt n - 2 * (n ^ (-1 / 2 : ℝ) * Real.sqrt n) := by
          rw [ha_half, hm_half, mul_one]
      _ = (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) * Real.sqrt n := by ring
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  calc
    (n ^ a - 1 + (n ^ a - 2) * Real.sqrt (n + n ^ a - 1)) / (2 * n)
      = (n ^ (a - 1) * n - n ^ (-1 : ℝ) * n +
          (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) * (Real.sqrt n * Real.sqrt n) *
            Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ))) / (2 * n) := by
        rw [ha1, hm1, hnum2, hsqrt_mul]; ring
    _ = (n ^ (a - 1) - n ^ (-1 : ℝ) +
          (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) *
            Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ))) * n / (2 * n) := by rw [hsq]; ring
    _ = (n ^ (a - 1) - n ^ (-1 : ℝ) +
          (n ^ (a - 1 / 2) - 2 * n ^ (-1 / 2 : ℝ)) *
            Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ))) / 2 := by rw [mul_div_mul_right _ 2 hn_ne]

private lemma tendsto_shadowDegOne_loss_of_tendsto {a L : ℝ} (ha1 : a < 1)
    (h3 : Tendsto (fun n : ℝ ↦ n ^ (a - 1 / 2)) atTop (nhds L)) :
    Tendsto (fun n : ℝ ↦ (n ^ a - 1 + (n ^ a - 2) * Real.sqrt (n + n ^ a - 1)) / (2 * n))
      atTop (nhds (L / 2)) := by
  rw [tendsto_congr' (shadowDegOne_loss_eventuallyEq a)]
  have h1 : Tendsto (fun n : ℝ ↦ n ^ (a - 1)) atTop (nhds 0) := tendsto_rpow_of_neg (by linarith)
  have h2 : Tendsto (fun n : ℝ ↦ n ^ (-1 : ℝ)) atTop (nhds 0) := tendsto_rpow_of_neg (by norm_num)
  have h4 : Tendsto (fun n : ℝ ↦ n ^ (-1 / 2 : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_of_neg (by norm_num)
  have hinner : Tendsto (fun n : ℝ ↦ 1 + n ^ (a - 1) - n ^ (-1 : ℝ)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2
  have hrad : Tendsto (fun n : ℝ ↦ Real.sqrt (1 + n ^ (a - 1) - n ^ (-1 : ℝ))) atTop (nhds 1) := by
    simpa using hinner.sqrt
  simpa using (((h1.sub h2).add ((h3.sub (h4.const_mul 2)).mul hrad)).div_const 2)

/-- **Appendix A, line 682**: for $a < 1/2$,
$\lim_{n \to \infty} \frac{n^a - 1 + (n^a - 2)\sqrt{n + n^a - 1}}{2n} = 0$. -/
theorem tendsto_shadowDegOne_loss_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun n : ℝ ↦ (n ^ a - 1 + (n ^ a - 2) * Real.sqrt (n + n ^ a - 1)) / (2 * n))
      atTop (nhds 0) := by
  simpa using tendsto_shadowDegOne_loss_of_tendsto (by linarith)
    (tendsto_rpow_of_neg (p := a - 1 / 2) (by linarith))

/-- **Appendix A, line 683**: at $a = 1/2$,
$\lim_{n \to \infty} \frac{n^{1/2} - 1 + (n^{1/2} - 2)\sqrt{n + n^{1/2} - 1}}{2n} = \frac{1}{2}$. -/
theorem tendsto_shadowDegOne_loss_half :
    Tendsto
      (fun n : ℝ ↦
        (n ^ (1 / 2 : ℝ) - 1 +
          (n ^ (1 / 2 : ℝ) - 2) * Real.sqrt (n + n ^ (1 / 2 : ℝ) - 1)) / (2 * n))
      atTop (nhds (1 / 2)) :=
  tendsto_shadowDegOne_loss_of_tendsto (by norm_num) (by simp [sub_self])

/-- **Appendix A, line 689**: for $a < 1/2$,
$\lim_{n \to \infty} \underline{\delta}_{\mathrm{sh}}(n, n^a) = \frac{1}{2}$. -/
theorem tendsto_shadowDegOneRelDistLB_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ a)) atTop (nhds (1 / 2)) := by
  have heq : (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ a)) =ᶠ[atTop]
      fun n : ℝ ↦
        1 / 2 - (n ^ a - 1 + (n ^ a - 2) * Real.sqrt (n + n ^ a - 1)) / (2 * n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact shadowDegOneRelDistLB_eq_half_sub hn.ne'
  rw [tendsto_congr' heq]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_shadowDegOne_loss_of_lt_half ha)

/-- **Appendix A, line 690**: at $a = 1/2$,
$\lim_{n \to \infty} \underline{\delta}_{\mathrm{sh}}(n, n^{1/2}) = 0$. -/
theorem tendsto_shadowDegOneRelDistLB_half :
    Tendsto (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ (1 / 2 : ℝ))) atTop (nhds 0) := by
  have heq : (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ (1 / 2 : ℝ))) =ᶠ[atTop]
      fun n : ℝ ↦
        1 / 2 -
          (n ^ (1 / 2 : ℝ) - 1 +
            (n ^ (1 / 2 : ℝ) - 2) * Real.sqrt (n + n ^ (1 / 2 : ℝ) - 1)) / (2 * n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact shadowDegOneRelDistLB_eq_half_sub hn.ne'
  rw [tendsto_congr' heq]
  convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_shadowDegOne_loss_half using 2
  norm_num

/-- **Appendix A, lines 696–699**: for $\epsilon \in (0, 1/2)$,
$\underline{\delta}_{\mathrm{sh}}(n, n^{1/2 - \epsilon}) - \frac{1}{2} = \mathcal{O}(n^{-\epsilon})$
as $n \to \infty$. -/
theorem isBigO_shadowDegOneRelDistLB_sub_half {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ (1 / 2 - ε)) - 1 / 2) =O[atTop]
      fun n : ℝ ↦ n ^ (-ε) := by
  have hev_loss : (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ (1 / 2 - ε)) - 1 / 2) =ᶠ[atTop]
      fun n : ℝ ↦
        -((n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ) +
          (n ^ (-ε) - 2 * n ^ (-1 / 2 : ℝ)) *
            Real.sqrt (1 + n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ))) / 2) := by
    have hev1 : (fun n : ℝ ↦ shadowDegOneRelDistLB n (n ^ (1 / 2 - ε)) - 1 / 2) =ᶠ[atTop]
        fun n : ℝ ↦
          -((n ^ (1 / 2 - ε) - 1 + (n ^ (1 / 2 - ε) - 2) *
            Real.sqrt (n + n ^ (1 / 2 - ε) - 1)) / (2 * n)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      rw [shadowDegOneRelDistLB_eq_half_sub hn.ne']
      ring
    refine hev1.trans ?_
    filter_upwards [shadowDegOne_loss_eventuallyEq (1 / 2 - ε)] with n hn
    rw [hn]
    have hexp : (1 / 2 - ε) - 1 / 2 = -ε := by ring
    rw [hexp]
  have h1 : Tendsto (fun n : ℝ ↦ n ^ ((1 / 2 - ε) - 1 + ε)) atTop (nhds 0) :=
    tendsto_rpow_of_neg (by linarith)
  have h2 : Tendsto (fun n : ℝ ↦ n ^ (-1 + ε)) atTop (nhds 0) :=
    tendsto_rpow_of_neg (by linarith)
  have h3 : Tendsto (fun n : ℝ ↦ n ^ (-1 / 2 + ε)) atTop (nhds 0) :=
    tendsto_rpow_of_neg (by linarith)
  have h4 : Tendsto (fun n : ℝ ↦ Real.sqrt (1 + n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ)))
      atTop (nhds 1) := by
    have h4a : Tendsto (fun n : ℝ ↦ n ^ ((1 / 2 - ε) - 1)) atTop (nhds 0) :=
      tendsto_rpow_of_neg (by linarith)
    have h4b : Tendsto (fun n : ℝ ↦ n ^ (-1 : ℝ)) atTop (nhds 0) :=
      tendsto_rpow_of_neg (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h4a).sub h4b |>.sqrt
  refine IsBigO.of_bound 4 ?_
  have hev_bound : ∀ᶠ n : ℝ in atTop,
      1 < n ∧
        |n ^ ((1 / 2 - ε) - 1 + ε)| ≤ 1 ∧
        |n ^ (-1 + ε)| ≤ 1 ∧
        |n ^ (-1 / 2 + ε)| ≤ 1 ∧
        Real.sqrt (1 + n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ)) ≤ 2 := by
    refine ((eventually_gt_atTop (1 : ℝ)).and
      (((h1.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and
        (h2.eventually (Metric.ball_mem_nhds 0 zero_lt_one))).and
        ((h3.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and
          (h4.eventually (Metric.ball_mem_nhds 1 zero_lt_one))))) |>.mono fun n hn ↦ ?_
    rcases hn with ⟨hn1, ⟨⟨h1b, h2b⟩, ⟨h3b, h4b⟩⟩⟩
    change dist _ _ < 1 at h1b h2b h3b h4b
    rw [Real.dist_eq, sub_zero] at h1b h2b h3b
    rw [Real.dist_eq] at h4b
    refine ⟨hn1, h1b.le, h2b.le, h3b.le, ?_⟩
    linarith [abs_lt.mp h4b]
  filter_upwards [hev_loss, hev_bound] with n hloss ⟨hn1, hb1, hb2, hb3, hb4⟩
  have hn0 : 0 < n := by linarith
  have hne_pos : 0 < n ^ (-ε) := Real.rpow_pos_of_pos hn0 (-ε)
  have hr1 : n ^ ((1 / 2 - ε) - 1) = n ^ ((1 / 2 - ε) - 1 + ε) * n ^ (-ε) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hr2 : n ^ (-1 : ℝ) = n ^ (-1 + ε) * n ^ (-ε) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hr3 : n ^ (-1 / 2 : ℝ) = n ^ (-1 / 2 + ε) * n ^ (-ε) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ)) :=
    Real.sqrt_nonneg _
  rw [hloss, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_of_pos hne_pos]
  set r := Real.sqrt (1 + n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ))
  have hrewrite : (n ^ ((1 / 2 - ε) - 1) - n ^ (-1 : ℝ) +
      (n ^ (-ε) - 2 * n ^ (-1 / 2 : ℝ)) * r) / 2 =
      ((n ^ ((1 / 2 - ε) - 1 + ε) - n ^ (-1 + ε) +
        (1 - 2 * n ^ (-1 / 2 + ε)) * r) / 2) * n ^ (-ε) := by
    rw [hr1, hr2, hr3]; ring
  rw [hrewrite, abs_mul, abs_of_pos hne_pos]
  refine mul_le_mul_of_nonneg_right ?_ hne_pos.le
  have htri : |((n ^ ((1 / 2 - ε) - 1 + ε) - n ^ (-1 + ε) +
      (1 - 2 * n ^ (-1 / 2 + ε)) * r) / 2)| ≤
      (|n ^ ((1 / 2 - ε) - 1 + ε)| + |n ^ (-1 + ε)| +
        (1 + 2 * |n ^ (-1 / 2 + ε)|) * r) / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc |n ^ ((1 / 2 - ε) - 1 + ε) - n ^ (-1 + ε) + (1 - 2 * n ^ (-1 / 2 + ε)) * r|
        ≤ |n ^ ((1 / 2 - ε) - 1 + ε) - n ^ (-1 + ε)| + |(1 - 2 * n ^ (-1 / 2 + ε)) * r| :=
          abs_add_le _ _
      _ ≤ (|n ^ ((1 / 2 - ε) - 1 + ε)| + |n ^ (-1 + ε)|) +
            |(1 - 2 * n ^ (-1 / 2 + ε))| * |r| := by
          gcongr
          · exact abs_sub _ _
          · rw [abs_mul]
      _ ≤ (|n ^ ((1 / 2 - ε) - 1 + ε)| + |n ^ (-1 + ε)|) +
            (1 + 2 * |n ^ (-1 / 2 + ε)|) * r := by
          rw [abs_of_nonneg hsqrt_nn]
          gcongr
          calc |1 - 2 * n ^ (-1 / 2 + ε)| ≤ |(1 : ℝ)| + |2 * n ^ (-1 / 2 + ε)| := abs_sub _ _
            _ = 1 + 2 * |n ^ (-1 / 2 + ε)| := by
                rw [abs_one, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hpoly : (|n ^ ((1 / 2 - ε) - 1 + ε)| + |n ^ (-1 + ε)| +
      (1 + 2 * |n ^ (-1 / 2 + ε)|) * r) / 2 ≤ 4 := by
    nlinarith
  linarith

/-- **Appendix A, lines 701–703**: the first-order binary Reed–Muller code $\mathrm{RM}(1, m)$
($1 \le m$) of block length $n = 2^m$ and dimension $m + 1$ has relative minimum distance
$\frac{d_{\min}(\mathrm{RM}(1, m))}{2^m} = \frac{1}{2}$. -/
theorem rm1_relDist_eq_half {m : ℕ} (hm : 1 ≤ m) :
    (Set.hammingMinDist
        (TauCeti.reedMullerCode (ZMod 2) 1 m : Set ((Fin m → ZMod 2) → ZMod 2)) : ℝ) /
        ((2 ^ m : ℕ) : ℝ) = 1 / 2 ∧
      Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 1 m) = m + 1 := by
  refine ⟨?_, finrank_reedMullerCode_one m⟩
  have hmin : Set.hammingMinDist
      (TauCeti.reedMullerCode (ZMod 2) 1 m : Set ((Fin m → ZMod 2) → ZMod 2)) =
        2 ^ (m - 1) := by
    simpa using TauCeti.hammingMinDist_reedMullerCode_zmod_two (r := 1) hm
  rw [hmin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hpow]
  have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp

private def rm2Exp (m : ℕ) : Unit ⊕ Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2} → (Fin m → ℕ)
  | Sum.inl () => 0
  | Sum.inr (Sum.inl j) => fun k ↦ if k = j then 1 else 0
  | Sum.inr (Sum.inr p) => fun k ↦ if k = p.1.1 ∨ k = p.1.2 then 1 else 0

private lemma rm2Exp_sum {m : ℕ} (s : Unit ⊕ Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2}) :
    ∑ k : Fin m, rm2Exp m s k ≤ 2 := by
  rcases s with ⟨⟩ | j | ⟨⟨a, b⟩, hab⟩
  · simp [rm2Exp]
  · simp only [rm2Exp]
    rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · simp only [rm2Exp]
    have hsum : (∑ k : Fin m, (if k = a ∨ k = b then 1 else 0)) = 2 := by
      have heq : (Finset.univ.filter fun k : Fin m ↦ k = a ∨ k = b) =
          ({a, b} : Finset (Fin m)) := by
        ext k; simp
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, heq,
        Finset.card_pair hab.ne]
    omega

/-- **Appendix A, lines 708–711**: the second-order binary Reed–Muller code
$\mathrm{RM}(2, m)$ of length $2^m$ has dimension $1 + \binom{m}{1} + \binom{m}{2}$. -/
theorem finrank_reedMullerCode_two_eq (m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 m) =
      1 + m.choose 1 + m.choose 2 := by
  classical
  rw [TauCeti.finrank_reedMullerCode, ZMod.card, ← TauCeti.reducedExponentsLE_def]
  set I := Unit ⊕ Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2}
  have hbij : Finset.card (TauCeti.reducedExponentsLE 2 2 m) = Fintype.card I := by
    rw [← Fintype.card_coe (TauCeti.reducedExponentsLE 2 2 m)]
    refine Eq.symm (Fintype.card_of_bijective (f := fun s : I ↦
      (⟨rm2Exp m s, TauCeti.mem_reducedExponentsLE_iff.mpr
        ⟨fun k ↦ by
          rcases s with ⟨⟩ | j | p
          · simp [rm2Exp]
          · simp only [rm2Exp]; split_ifs <;> omega
          · simp only [rm2Exp]; split_ifs <;> omega,
         by exact_mod_cast rm2Exp_sum s⟩⟩ :
        {i // i ∈ TauCeti.reducedExponentsLE 2 2 m})) ⟨?_, ?_⟩)
    · intro s₁ s₂ h
      have hval : rm2Exp m s₁ = rm2Exp m s₂ := congrArg Subtype.val h
      have hcard : (Finset.univ.filter fun k : Fin m ↦ rm2Exp m s₁ k = 1).card =
          (Finset.univ.filter fun k : Fin m ↦ rm2Exp m s₂ k = 1).card := by rw [hval]
      have hsupp : ∀ s : I, (Finset.univ.filter fun k : Fin m ↦ rm2Exp m s k = 1).card =
          match s with | Sum.inl () => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2 :=
        fun s ↦ by
        rcases s with ⟨⟩ | j | ⟨⟨a, b⟩, hab⟩
        · simp [rm2Exp]
        · have heq : (Finset.univ.filter fun k : Fin m ↦ rm2Exp m (Sum.inr (Sum.inl j)) k = 1) =
              {j} := by ext k; simp [rm2Exp]
          rw [heq, Finset.card_singleton]
        · have heq : (Finset.univ.filter fun k : Fin m ↦
              rm2Exp m (Sum.inr (Sum.inr ⟨(a, b), hab⟩)) k = 1) = {a, b} := by
            ext k
            rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            simp only [Finset.mem_univ, true_and, rm2Exp]
            by_cases h : k = a ∨ k = b <;> simp [h]
          rw [heq, Finset.card_pair hab.ne]
      rw [hsupp s₁, hsupp s₂] at hcard
      rcases s₁ with ⟨⟩ | j₁ | ⟨⟨a₁, b₁⟩, h₁⟩ <;> rcases s₂ with ⟨⟩ | j₂ | ⟨⟨a₂, b₂⟩, h₂⟩ <;>
        simp only at hcard
      · rfl
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · have hj := congrFun hval j₁
        simp only [rm2Exp, ↓reduceIte] at hj
        have : j₁ = j₂ := by by_contra hne; simp [hne] at hj
        subst this; rfl
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · have heq_pair : ({a₁, b₁} : Finset (Fin m)) = {a₂, b₂} := by
          ext k
          have hk := congrFun hval k
          simp only [rm2Exp] at hk
          constructor
          · intro hm₁; rcases Finset.mem_insert.mp hm₁ with rfl | hm₁'
            · simp only [true_or, ↓reduceIte] at hk
              by_cases hc : k = a₂ ∨ k = b₂
              · rcases hc with rfl | rfl <;> simp
              · simp [hc] at hk
            · rw [Finset.mem_singleton] at hm₁'; subst hm₁'
              simp only [or_true, ↓reduceIte] at hk
              by_cases hc : k = a₂ ∨ k = b₂
              · rcases hc with rfl | rfl <;> simp
              · simp [hc] at hk
          · intro hm₂; rcases Finset.mem_insert.mp hm₂ with rfl | hm₂'
            · simp only [true_or, ↓reduceIte] at hk
              by_cases hc : k = a₁ ∨ k = b₁
              · rcases hc with rfl | rfl <;> simp
              · simp [hc] at hk
            · rw [Finset.mem_singleton] at hm₂'; subst hm₂'
              simp only [or_true, ↓reduceIte] at hk
              by_cases hc : k = a₁ ∨ k = b₁
              · rcases hc with rfl | rfl <;> simp
              · simp [hc] at hk
        have ha₁_min : a₁ ∈ ({a₂, b₂} : Finset (Fin m)) := heq_pair ▸ Finset.mem_insert_self a₁ _
        have ha₂_min : a₂ ∈ ({a₁, b₁} : Finset (Fin m)) :=
          heq_pair.symm ▸ Finset.mem_insert_self a₂ _
        have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset (Fin m)) :=
          heq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        have ha_eq : a₁ = a₂ := by
          rcases Finset.mem_insert.mp ha₁_min with h | h
          · exact h
          · rw [Finset.mem_singleton] at h
            rcases Finset.mem_insert.mp ha₂_min with h' | h'
            · exact h'.symm
            · rw [Finset.mem_singleton] at h'
              exact False.elim (lt_asymm h₁ (h ▸ h' ▸ h₂))
        subst ha_eq
        have hb_eq : b₁ = b₂ := by
          rcases Finset.mem_insert.mp hb₁_mem with h | h
          · exact absurd h h₁.ne'
          · exact Finset.mem_singleton.mp h
        subst hb_eq; rfl
    · rintro ⟨i, hi⟩
      obtain ⟨hlt, hsum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp hi
      have h01 : ∀ k : Fin m, i k = 0 ∨ i k = 1 := fun k ↦ by have := hlt k; omega
      set S := Finset.univ.filter fun k : Fin m ↦ i k = 1
      have hsum_nat : ∑ k : Fin m, i k ≤ 2 := by
        exact_mod_cast
          (by simpa only [Nat.cast_sum] using hsum : ((∑ k : Fin m, i k : ℕ) : ℤ) ≤ 2)
      have hsum_eq : ∑ k : Fin m, i k = S.card := by
        calc ∑ k : Fin m, i k = ∑ k : Fin m, (if i k = 1 then 1 else 0) :=
              Finset.sum_congr rfl fun k _ ↦ by rcases h01 k with h | h <;> simp [h]
          _ = S.card := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hS_le : S.card ≤ 2 := by omega
      rcases Nat.le_succ_iff.mp hS_le with hS_le1 | hS2
      · rcases Nat.le_succ_iff.mp hS_le1 with hS0 | hS1
        · have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
          refine ⟨Sum.inl (), Subtype.ext (funext fun k ↦ ?_)⟩
          have hk0 : i k = 0 := by
            rcases h01 k with h | h
            · exact h
            · exact False.elim (Finset.notMem_empty k (hS_emp ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h⟩))
          simp [rm2Exp, hk0]
        · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1
          refine ⟨Sum.inr (Sum.inl j), Subtype.ext (funext fun k ↦ ?_)⟩
          simp only [rm2Exp]
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte]
            have hk_mem : k ∈ S := hj ▸ Finset.mem_singleton_self k
            exact ((Finset.mem_filter.mp hk_mem).2).symm
          · rw [ite_eq_right hkj]
            rcases h01 k with h | h
            · exact h.symm
            · have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hj, Finset.mem_singleton] at hk_mem
              exact False.elim (hkj hk_mem)
      · obtain ⟨a, b, hab_ne, hSab⟩ := Finset.card_eq_two.mp hS2
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · refine ⟨Sum.inr (Sum.inr ⟨(a, b), hab⟩), Subtype.ext (funext fun k ↦ ?_)⟩
          simp only [rm2Exp]
          split_ifs with hmem
          · have hkS : k ∈ S := hSab ▸ (by rcases hmem with rfl | rfl <;> simp)
            exact (Finset.mem_filter.mp hkS).2.symm
          · rcases h01 k with h | h
            · exact h.symm
            · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hkS
              exact False.elim (hmem hkS)
        · refine ⟨Sum.inr (Sum.inr ⟨(b, a), hba⟩), Subtype.ext (funext fun k ↦ ?_)⟩
          simp only [rm2Exp]
          split_ifs with hmem
          · have hkS : k ∈ S := hSab ▸ (by rcases hmem with rfl | rfl <;> simp)
            exact (Finset.mem_filter.mp hkS).2.symm
          · rcases h01 k with h | h
            · exact h.symm
            · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hkS
              exact False.elim (hmem (Or.symm hkS))
  have hcard_pairs : Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
    have hbij_p : Fintype.card {p : Fin m × Fin m // p.1 < p.2} =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      rw [← Fintype.card_coe (Finset.powersetCard 2 (Finset.univ : Finset (Fin m)))]
      refine Fintype.card_of_bijective (f := fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
        (⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair p.2.ne⟩⟩ :
          {s // s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m))}))
        ⟨fun p₁ p₂ h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
      · have hs : ({p₁.1.1, p₁.1.2} : Finset (Fin m)) = {p₂.1.1, p₂.1.2} := congrArg Subtype.val h
        have ha1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin m)) :=
          hs ▸ Finset.mem_insert_self _ _
        have ha2 : p₂.1.1 ∈ ({p₁.1.1, p₁.1.2} : Finset (Fin m)) :=
          hs.symm ▸ Finset.mem_insert_self _ _
        have hb1 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin m)) :=
          hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have ha : p₁.1.1 = p₂.1.1 := by
          rcases Finset.mem_insert.mp ha1 with h' | h'
          · exact h'
          · rw [Finset.mem_singleton] at h'
            rcases Finset.mem_insert.mp ha2 with h'' | h''
            · exact h''.symm
            · rw [Finset.mem_singleton] at h''; exact absurd (p₁.2) (by omega)
        have hb : p₁.1.2 = p₂.1.2 := by
          rcases Finset.mem_insert.mp hb1 with h' | h'
          · exact absurd (ha ▸ h') p₁.2.ne'
          · exact Finset.mem_singleton.mp h'
        exact Subtype.ext (Prod.ext ha hb)
      · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · exact ⟨⟨(a, b), hab⟩, Subtype.ext rfl⟩
        · exact ⟨⟨(b, a), hba⟩, Subtype.ext (Finset.pair_comm b a)⟩
    rw [hbij_p, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hbij]
  simp only [I, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hcard_pairs,
    Nat.choose_one_right, add_assoc]

/-- **Appendix A, lines 704–708**: for any sequence $d : \mathbb{N} \to \mathbb{N}$ with
$d(t) \le t + 1$ and $d(t) \to \infty$ as $t \to \infty$, the relative distance
$\delta_{DG}(t, d(t)) = \frac{\mathrm{d}_{\min}(DG(2t+2, d(t)))}{\mathrm{len}(DG(2t+2, d(t)))}$
converges to $\frac{1}{2}$. -/
theorem tendsto_dgRelDist_half {d : ℕ → ℕ} (hd_le : ∀ᶠ t in atTop, d t ≤ t + 1)
    (hd_top : Tendsto d atTop atTop) :
    Tendsto (fun t : ℕ ↦ (dgMinDist t (d t) : ℝ) / (dgLength t : ℝ)) atTop (nhds (1 / 2)) := by
  have hev : (fun t : ℕ ↦ (dgMinDist t (d t) : ℝ) / (dgLength t : ℝ)) =ᶠ[atTop]
      fun t : ℕ ↦ 1 / 2 - 1 / (2 : ℝ) ^ (d t + 1) := by
    filter_upwards [hd_le] with t ht
    exact dgMinDist_div_dgLength t (d t) (by omega)
  rw [tendsto_congr' hev]
  have hd_succ : Tendsto (fun t : ℕ ↦ d t + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      (tendsto_atTop_atTop.mp hd_top b).imp fun _ ht _ h ↦ le_trans (ht _ h) (Nat.le_succ _)
  have hpow : Tendsto (fun t : ℕ ↦ ((2 : ℝ) ^ (d t + 1))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp <|
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hd_succ
  simpa [one_div] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hpow

/-! ### 3. Appendix A: Equation (30) and Concatenated RS–RM Asymptotics -/

/-- Relative distance formula $\delta_{\mathrm{con}}(m, K) = \frac{1}{2} - \frac{K - 1}{2^{m+1}}$
(Appendix A, line 722). -/
def concatRelDistParam (m K : ℝ) : ℝ := 1 / 2 - (K - 1) / (2 : ℝ) ^ (m + 1)

theorem concatRelDistParam_def (m K : ℝ) :
    concatRelDistParam m K = 1 / 2 - (K - 1) / (2 : ℝ) ^ (m + 1) := by rfl

/-- Relative distance formula
$\delta_{\mathrm{con}}(n, k) = \frac{1}{2} - \frac{k - \log_2\sqrt{n} - 1}{\sqrt{n}(\log_2 n + 2)}$
(Appendix A, Eq. (30)). -/
def concatRelDistFormula (n k : ℝ) : ℝ :=
  1 / 2 - (k - Real.logb 2 (Real.sqrt n) - 1) / (Real.sqrt n * (Real.logb 2 n + 2))

theorem concatRelDistFormula_def (n k : ℝ) :
    concatRelDistFormula n k =
      1 / 2 - (k - Real.logb 2 (Real.sqrt n) - 1) / (Real.sqrt n * (Real.logb 2 n + 2)) := by rfl

/-- **Appendix A, Eq. (30)**: for $n = 2^{2m}$ ($m + 1 \ne 0$, in particular
$m \ge 0$) and $k = K(m + 1)$, `concatRelDistFormula n k = concatRelDistParam m K`. -/
theorem concatRelDistFormula_eq_param {m K : ℝ} (hm : m + 1 ≠ 0) :
    concatRelDistFormula ((2 : ℝ) ^ (2 * m)) (K * (m + 1)) = concatRelDistParam m K := by
  unfold concatRelDistFormula concatRelDistParam
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  have hsq : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_comm (2 : ℝ) m, Real.rpow_mul (by norm_num), Real.rpow_two]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by rw [hsq, Real.sqrt_sq h2m_pos.le]
  have hlog_sqrt : Real.logb 2 (Real.sqrt ((2 : ℝ) ^ (2 * m))) = m := by
    rw [hsqrt, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_n : Real.logb 2 ((2 : ℝ) ^ (2 * m)) = 2 * m :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have hpow_succ : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := Real.rpow_add_one (by norm_num) m
  rw [hlog_sqrt, hsqrt, hlog_n, hpow_succ]; congr 1
  have hnum : K * (m + 1) - m - 1 = (K - 1) * (m + 1) := by ring
  have hden : (2 : ℝ) ^ m * (2 * m + 2) = ((2 : ℝ) ^ m * 2) * (m + 1) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hm]

/-- **Exact bridge from `concatRSRMCode` to `concatRelDistParam` (Appendix A, lines 716–723)**:
for $N = 2^m$ over $F = \mathbb{F}_{2^{m+1}}$ ($|F| = 2^{m+1}$), $1 \le K \le 2^m$, $1 \le m$, and
injective evaluation points $\alpha : \mathrm{Fin}\,(2^m) \to F$, the actual relative minimum
distance `concatRelDist Θ α K` of `concatRSRMCode Θ α K` equals `concatRelDistParam m K`. -/
theorem concatRelDist_two_pow_eq_param {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {m : ℕ} (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin (2 ^ m) → F}
    (hα : Function.Injective α) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ 2 ^ m) (hm : 1 ≤ m) :
    concatRelDist Θ α K = concatRelDistParam m K := by
  let _ : Fintype F := Fintype.ofEquiv _ Θ.toEquiv
  have hcardF : Fintype.card F = 2 ^ (m + 1) := by
    rw [Fintype.card_congr Θ.toEquiv.symm, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hltF : 2 ^ m - K + 1 < Fintype.card F - 1 := by
    rw [hcardF, pow_succ']
    have hpow_ge : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  rw [concatRelDist_def, hammingMinDist_concatRSRMCode_eq Θ hα hK1 hKN hm hltF,
    concatRelDistParam_def]
  have hpow_eq : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hpow_succ : (2 : ℝ) ^ ((m : ℝ) + 1) = 2 * (2 : ℝ) ^ m := by
    rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast]; ring
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hKN, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, hpow_succ]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2m1_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  calc
    (((2 : ℝ) ^ m - (K : ℝ) + 1) * (2 : ℝ) ^ (m - 1)) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m)
      = ((2 : ℝ) ^ m - (K : ℝ) + 1) * (2 : ℝ) ^ (m - 1) /
          ((2 : ℝ) ^ m * (2 * (2 : ℝ) ^ (m - 1))) := by rw [← hpow_eq]
    _ = ((2 : ℝ) ^ m - ((K : ℝ) - 1)) / (2 * (2 : ℝ) ^ m) := by
        field_simp [h2m_ne, h2m1_ne]; ring
    _ = 1 / 2 - ((K : ℝ) - 1) / (2 * (2 : ℝ) ^ m) := by field_simp [h2m_ne]

/-- **Exact bridge from `concatRSRMCode` to Eq. (30)**: under the hypotheses of
`concatRelDist_two_pow_eq_param`, with $n = 2^{2m}$ and $k = K(m + 1)$,
`concatRelDist Θ α K = concatRelDistFormula ((2 : ℝ) ^ (2 * (m : ℝ))) ((K : ℝ) * ((m : ℝ) + 1))`. -/
theorem concatRelDist_two_pow_eq_formula {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {m : ℕ} (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin (2 ^ m) → F}
    (hα : Function.Injective α) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ 2 ^ m) (hm : 1 ≤ m) :
    concatRelDist Θ α K =
      concatRelDistFormula ((2 : ℝ) ^ (2 * (m : ℝ))) ((K : ℝ) * ((m : ℝ) + 1)) := by
  rw [concatRelDist_two_pow_eq_param Θ hα hK1 hKN hm, concatRelDistFormula_eq_param (by positivity)]

private lemma tendsto_inv_logb_two_atTop :
    Tendsto (fun n : ℝ ↦ (Real.logb 2 n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_logb_atTop (by norm_num))

private lemma concatRelDist_loss_eventuallyEq (a c : ℝ) :
    (fun n : ℝ ↦
      (c * n ^ a * Real.logb 2 n - Real.logb 2 (Real.sqrt n) - 1) /
        (Real.sqrt n * (Real.logb 2 n + 2))) =ᶠ[atTop]
      fun n : ℝ ↦
        (c * n ^ (a - 1 / 2) - 1 / 2 * n ^ (-1 / 2 : ℝ) -
          n ^ (-1 / 2 : ℝ) * (Real.logb 2 n)⁻¹) /
          (1 + 2 * (Real.logb 2 n)⁻¹) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn1
  have hn : 0 < n := by linarith
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsqrt_eq : Real.sqrt n = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hlog_ne : Real.logb 2 n ≠ 0 := (Real.logb_pos (by norm_num) hn1).ne'
  have hlog_sqrt : Real.logb 2 (Real.sqrt n) = 1 / 2 * Real.logb 2 n := by
    rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hn]
  have ha_half : n ^ (a - 1 / 2) * Real.sqrt n = n ^ a := by
    rw [hsqrt_eq, ← Real.rpow_add hn, sub_add_cancel]
  have hm_half : n ^ (-1 / 2 : ℝ) * Real.sqrt n = 1 := by
    rw [hsqrt_eq, ← Real.rpow_add hn]; norm_num
  have hnum : c * n ^ a * Real.logb 2 n - Real.logb 2 (Real.sqrt n) - 1 =
      (c * n ^ (a - 1 / 2) - 1 / 2 * n ^ (-1 / 2 : ℝ) -
        n ^ (-1 / 2 : ℝ) * (Real.logb 2 n)⁻¹) * (Real.sqrt n * Real.logb 2 n) := by
    rw [hlog_sqrt]
    calc
      c * n ^ a * Real.logb 2 n - 1 / 2 * Real.logb 2 n - 1
        = c * (n ^ (a - 1 / 2) * Real.sqrt n) * Real.logb 2 n -
            1 / 2 * (n ^ (-1 / 2 : ℝ) * Real.sqrt n) * Real.logb 2 n -
            (n ^ (-1 / 2 : ℝ) * Real.sqrt n) * ((Real.logb 2 n)⁻¹ * Real.logb 2 n) := by
          rw [ha_half, hm_half, inv_mul_cancel₀ hlog_ne]; ring
      _ = (c * n ^ (a - 1 / 2) - 1 / 2 * n ^ (-1 / 2 : ℝ) -
            n ^ (-1 / 2 : ℝ) * (Real.logb 2 n)⁻¹) * (Real.sqrt n * Real.logb 2 n) := by ring
  have hden : Real.sqrt n * (Real.logb 2 n + 2) =
      (1 + 2 * (Real.logb 2 n)⁻¹) * (Real.sqrt n * Real.logb 2 n) := by
    calc
      Real.sqrt n * (Real.logb 2 n + 2)
        = Real.sqrt n * (Real.logb 2 n + 2 * ((Real.logb 2 n)⁻¹ * Real.logb 2 n)) := by
          rw [inv_mul_cancel₀ hlog_ne, mul_one]
      _ = (1 + 2 * (Real.logb 2 n)⁻¹) * (Real.sqrt n * Real.logb 2 n) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hsqrt_ne hlog_ne)]

private lemma tendsto_concatRelDist_loss_of_tendsto {a c L : ℝ}
    (h1 : Tendsto (fun n : ℝ ↦ n ^ (a - 1 / 2)) atTop (nhds L)) :
    Tendsto
      (fun n : ℝ ↦
        (c * n ^ a * Real.logb 2 n - Real.logb 2 (Real.sqrt n) - 1) /
          (Real.sqrt n * (Real.logb 2 n + 2)))
      atTop (nhds (c * L)) := by
  rw [tendsto_congr' (concatRelDist_loss_eventuallyEq a c)]
  have h2 : Tendsto (fun n : ℝ ↦ n ^ (-1 / 2 : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_of_neg (by norm_num)
  have h3 := tendsto_inv_logb_two_atTop
  have hnum := ((h1.const_mul c).sub (h2.const_mul (1 / 2))).sub (h2.mul h3)
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (h3.const_mul 2)
  convert hnum.div hden (by norm_num) using 2
  ring

/-- **Appendix A, line 733**: for $a < 1/2$,
$\lim_{n \to \infty} \delta_{\mathrm{con}}(n, n^a \log_2 n) = \frac{1}{2}$. -/
theorem tendsto_concatRelDistFormula_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun n : ℝ ↦ concatRelDistFormula n (n ^ a * Real.logb 2 n))
      atTop (nhds (1 / 2)) := by
  unfold concatRelDistFormula
  have hloss := tendsto_concatRelDist_loss_of_tendsto (c := 1)
    (tendsto_rpow_of_neg (p := a - 1 / 2) (by linarith))
  simp only [one_mul, mul_zero] at hloss
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hloss

/-- **Appendix A, lines 729–735 ($a = 1/2$,
$k = n^{1/2}\log_2\sqrt{n} = \frac{1}{2}n^{1/2}\log_2 n$, corresponding to $K = \sqrt{n} = 2^m$)**:
$\lim_{n \to \infty} \delta_{\mathrm{con}}(n, n^{1/2} \log_2\sqrt{n}) = 0$. -/
theorem tendsto_concatRelDistFormula_half_sqrt :
    Tendsto (fun n : ℝ ↦ concatRelDistFormula n (n ^ (1 / 2 : ℝ) * Real.logb 2 (Real.sqrt n)))
      atTop (nhds 0) := by
  have heq :
      (fun n : ℝ ↦ concatRelDistFormula n (n ^ (1 / 2 : ℝ) * Real.logb 2 (Real.sqrt n))) =ᶠ[atTop]
      fun n : ℝ ↦ concatRelDistFormula n ((1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) * Real.logb 2 n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    unfold concatRelDistFormula
    have hlog : Real.logb 2 (Real.sqrt n) = 1 / 2 * Real.logb 2 n := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hn]
    congr 2; rw [hlog]; ring
  rw [tendsto_congr' heq]
  unfold concatRelDistFormula
  have hloss := tendsto_concatRelDist_loss_of_tendsto (a := 1 / 2) (c := 1 / 2) (L := 1)
    (by simp [sub_self])
  convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hloss using 2
  norm_num

/-- **Appendix A, line 734 literal expression**: at
$k = n^{1/2} \log_2 n = 2 n^{1/2} \log_2\sqrt{n}$ (where $K \sim 2 \sqrt{n} = 2^{m+1}$),
$\lim_{n \to \infty} \delta_{\mathrm{con}}(n, n^{1/2} \log_2 n) = -1/2$. -/
theorem tendsto_concatRelDistFormula_half :
    Tendsto (fun n : ℝ ↦ concatRelDistFormula n (n ^ (1 / 2 : ℝ) * Real.logb 2 n))
      atTop (nhds (-1 / 2)) := by
  unfold concatRelDistFormula
  have hloss := tendsto_concatRelDist_loss_of_tendsto (a := 1 / 2) (c := 1) (L := 1)
    (by simp [sub_self])
  simp only [one_mul] at hloss
  convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hloss using 2
  norm_num

/-- Counterexample refuting the paper's claim in Appendix A (lines 729–735) that
`concatRelDistFormula n (n ^ (1 / 2 : ℝ) * Real.logb 2 n)` tends to `0` as `n → ∞`. -/
theorem not_tendsto_concatRelDistFormula_half_zero :
    ¬ Tendsto (fun n : ℝ ↦ concatRelDistFormula n (n ^ (1 / 2 : ℝ) * Real.logb 2 n))
        atTop (nhds 0) := by
  intro h0
  have heq := tendsto_nhds_unique tendsto_concatRelDistFormula_half h0
  norm_num at heq

/-- Dimension $k(n, \epsilon) = \epsilon \sqrt{n}(\log_2 n + 2) + \log_2\sqrt{n} + 1$ required for
`concatRelDistFormula n k = 1 / 2 - ε` (Appendix A, line 744). -/
def concatDimForEps (n ε : ℝ) : ℝ :=
  ε * Real.sqrt n * (Real.logb 2 n + 2) + Real.logb 2 (Real.sqrt n) + 1

theorem concatDimForEps_def (n ε : ℝ) :
    concatDimForEps n ε =
      ε * Real.sqrt n * (Real.logb 2 n + 2) + Real.logb 2 (Real.sqrt n) + 1 := by rfl

/-- **Appendix A, lines 742–744**: for $n > 1$, setting
$k = \text{concatDimForEps}(n, \epsilon)$ gives $\delta_{\mathrm{con}}(n, k) = 1/2 - \epsilon$. -/
theorem concatRelDistFormula_concatDimForEps {n : ℝ} (hn : 1 < n) (ε : ℝ) :
    concatRelDistFormula n (concatDimForEps n ε) = 1 / 2 - ε := by
  unfold concatRelDistFormula concatDimForEps
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hlog_pos : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn
  have hden_ne : Real.sqrt n * (Real.logb 2 n + 2) ≠ 0 := mul_ne_zero hsqrt_ne (by linarith)
  have hnum :
      ε * Real.sqrt n * (Real.logb 2 n + 2) + Real.logb 2 (Real.sqrt n) + 1 -
          Real.logb 2 (Real.sqrt n) - 1 =
        ε * (Real.sqrt n * (Real.logb 2 n + 2)) := by ring
  rw [hnum, mul_div_cancel_right₀ ε hden_ne]

/-- **Appendix A, lines 747–748 (rate identity)**: for $n > 0$,
$\frac{k(n, \epsilon)}{n} =
\frac{\epsilon(\log_2 n + 2)}{\sqrt{n}} + \frac{\log_2\sqrt{n} + 1}{n}$. -/
theorem concatDimForEps_div_eq {n : ℝ} (hn : 0 < n) (ε : ℝ) :
    concatDimForEps n ε / n =
      ε * (Real.logb 2 n + 2) / Real.sqrt n + (Real.logb 2 (Real.sqrt n) + 1) / n := by
  unfold concatDimForEps
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  calc
    (ε * Real.sqrt n * (Real.logb 2 n + 2) + Real.logb 2 (Real.sqrt n) + 1) / n
      = ε * (Real.logb 2 n + 2) * Real.sqrt n / (Real.sqrt n * Real.sqrt n) +
          (Real.logb 2 (Real.sqrt n) + 1) / n := by rw [hsq]; ring
    _ = ε * (Real.logb 2 n + 2) / Real.sqrt n + (Real.logb 2 (Real.sqrt n) + 1) / n := by
        rw [mul_div_mul_right _ _ hsqrt_ne]

/-- **Appendix A, line 748 ($\Omega(\epsilon n^{-1/2} \log_2 n)$ rate lower bound)**: for
$n > 1$ and $\epsilon \ge 0$,
$\frac{\epsilon \log_2 n}{\sqrt{n}} \le \frac{k(n, \epsilon)}{n}$. -/
theorem le_concatDimForEps_div {n ε : ℝ} (hn : 1 < n) (hε : 0 ≤ ε) :
    ε * Real.logb 2 n / Real.sqrt n ≤ concatDimForEps n ε / n := by
  have hn0 : 0 < n := by linarith
  rw [concatDimForEps_div_eq hn0]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsqrt_gt1 : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hn
  have hlog_sqrt_pos : 0 < Real.logb 2 (Real.sqrt n) := Real.logb_pos (by norm_num) hsqrt_gt1
  have hfirst : ε * Real.logb 2 n / Real.sqrt n ≤ ε * (Real.logb 2 n + 2) / Real.sqrt n :=
    div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  have hsecond : 0 ≤ (Real.logb 2 (Real.sqrt n) + 1) / n := by positivity
  linarith

/-- **Appendix A, lines 754–758 ($\epsilon = n^{-\alpha}$ rate scaling)**: for $n > 1$ and any
$\alpha \in \mathbb{R}$, setting $\epsilon = n^{-\alpha}$ gives rate
$\frac{k(n, n^{-\alpha})}{n} \ge n^{-(1/2 + \alpha)} \log_2 n$. -/
theorem le_concatDimForEps_div_rpow {n α : ℝ} (hn : 1 < n) :
    n ^ (-(1 / 2 + α)) * Real.logb 2 n ≤ concatDimForEps n (n ^ (-α)) / n := by
  have hn0 : 0 < n := by linarith
  have hε : 0 ≤ n ^ (-α) := Real.rpow_nonneg hn0.le (-α)
  refine le_trans ?_ (le_concatDimForEps_div hn hε)
  apply le_of_eq
  have hpow : n ^ (-(1 / 2 + α)) = n ^ (-α) / Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]; ring_nf
  rw [hpow, div_mul_eq_mul_div]

end Papers.arxiv_2408_09287
