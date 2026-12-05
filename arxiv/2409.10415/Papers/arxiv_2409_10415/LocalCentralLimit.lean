module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2409_10415.HeightFunction
public import Papers.arxiv_2409_10415.RateFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2409_10415.QPochhammerAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Single-Point Local and Global Central Limit Theorems for the Mallows Measure

This module formalizes Section 1.1 (Theorem 1.1 `\label{th:main-intro}`) and Section 4.3
(Theorem 4.11 `\label{thm:LLT}` / `\label{eq:LLT}`, Remark 4.12, and Corollary 4.14
`\label{eq:CLT-global}` / `\label{eq:CLT}`) of Alexey Bufetov and Kailun Chen,
*Local central limit theorem for Mallows measure* (`arXiv:2409.10415v1`).

## Main declarations

* `Papers.arxiv_2409_10415.exists_abs_log_mallowsMeasure_heightFun_div_gaussianPDFReal_le`:
  uniform non-asymptotic bound of order $O((|\xi| + 1)^3 / \sqrt{N})$ on the log-ratio of the
  single-point Mallows height probability to the scaled standard Gaussian density on a
  macroscopic neighborhood $|k - h_\beta(x, y) N| \le c_0 N$.
* `Papers.arxiv_2409_10415.lltWindow`, `Papers.arxiv_2409_10415.lltWindow_def`,
  `Papers.arxiv_2409_10415.mem_lltWindow_iff`, `Papers.arxiv_2409_10415.finite_lltWindow`,
  `Papers.arxiv_2409_10415.eventually_nonempty_lltWindow`: window
  $\{k \in \mathbb{N} : |k - h_\beta(x, y) N| < \sqrt{N} A_N\}$ together with finiteness and
  eventual nonemptiness guards for `sSup`.
* `Papers.arxiv_2409_10415.exists_local_clt_uniform_bound`,
  `Papers.arxiv_2409_10415.local_clt_uniform`: uniform one-point local central limit theorem
  with rate $O(A_N^3 / \sqrt{N})$ when $A_N / N^{1/6} \to 0$.
* `Papers.arxiv_2409_10415.tendsto_local_clt_singlePoint`: pointwise local central limit
  theorem at $k = \lfloor h_\beta(x, y) N + \alpha \sqrt{N} \rfloor$.
* `Papers.arxiv_2409_10415.tendsto_global_clt`: global central limit theorem for the normalized
  height function $(H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(w) - h_\beta(x, y) N) /
  \sigma_{N, \beta}(x, y)$ under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10415v1`):
* Theorem 1.1 and Remark 4.12: `tendsto_local_clt_singlePoint`
* Theorem 4.11: `lltWindow`,
  `eventually_nonempty_lltWindow`, `finite_lltWindow`,
  `exists_abs_log_mallowsMeasure_heightFun_div_gaussianPDFReal_le`,
  `exists_local_clt_uniform_bound`, `local_clt_uniform`
* Corollary 4.14: `tendsto_global_clt`

## Formalization Notes

None in this module (note that in the display at the start of the proof of Theorem 4.11 in
`main.tex` line 666, $(x - h_\beta(x, y)) N$ appears twice in the exponent of $q$ as a harmless
typographical slip for $(y - h_\beta(x, y)) N (x - h_\beta(x, y)) N$, which is immediately
corrected on line 679).
-/

public section

namespace Papers.arxiv_2409_10415

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### Uniform One-Point Logarithmic Ratio Bound -/

section OnePointRatioBound

private noncomputable def qPochMain (β δ N ξ θ : ℝ) : ℝ :=
  -(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
    ξ * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
    ξ ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
    (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
    (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) -
    θ * Real.log (1 - Real.exp (-β * δ))

private noncomputable def quadMain (β x y h N ξ θ_L θ_K : ℝ) : ℝ :=
  -β * (x - h) * (y - h) * N + β * (x + y - 2 * h) * ξ * Real.sqrt N - β * ξ ^ 2 -
    β * (y - h) * θ_L - β * (x - h) * θ_K - (β ^ 2 / 2) * (x - h) * (y - h)

private noncomputable def selfMain (β N : ℝ) : ℝ :=
  -(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
    (1 / 2) * Real.log (β / (2 * Real.pi * N))

private noncomputable def prefactorMain (β x y N ξ : ℝ) : ℝ :=
  -(1 / 2) * Real.log (β / (2 * Real.pi * N)) - dBeta β x y +
    (1 / 2) * sigmaBeta β x y ^ 2 * ξ ^ 2

private lemma log_mul_five_div_five {a₀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄) (hb₅ : 0 < b₅) :
    Real.log (a₀ * (a₁ * a₂ * a₃ * a₄ * a₅) / (b₁ * b₂ * b₃ * b₄ * b₅)) =
      Real.log a₀ + Real.log a₁ + Real.log a₂ + Real.log a₃ + Real.log a₄ + Real.log a₅ -
        Real.log b₁ - Real.log b₂ - Real.log b₃ - Real.log b₄ - Real.log b₅ := by
  have ha12 := mul_pos ha₁ ha₂
  have ha123 := mul_pos ha12 ha₃
  have ha1234 := mul_pos ha123 ha₄
  have ha_all := mul_pos ha1234 ha₅
  have hb12 := mul_pos hb₁ hb₂
  have hb123 := mul_pos hb12 hb₃
  have hb1234 := mul_pos hb123 hb₄
  have hb_all := mul_pos hb1234 hb₅
  rw [Real.log_div (mul_pos ha₀ ha_all).ne' hb_all.ne', Real.log_mul ha₀.ne' ha_all.ne',
    Real.log_mul ha1234.ne' ha₅.ne', Real.log_mul ha123.ne' ha₄.ne',
    Real.log_mul ha12.ne' ha₃.ne', Real.log_mul ha₁.ne' ha₂.ne',
    Real.log_mul hb1234.ne' hb₅.ne', Real.log_mul hb123.ne' hb₄.ne',
    Real.log_mul hb12.ne' hb₃.ne', Real.log_mul hb₁.ne' hb₂.ne']
  ring

private lemma log_sigmaN_div_gaussianPDFReal {N : ℕ} (hN : 1 ≤ N) {β x y : ℝ}
    (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    let h := heightLimit β x y
    let ξ := ((k : ℝ) - h * N) / Real.sqrt N
    let z := ((k : ℝ) - h * N) / sigmaN N β x y
    Real.log (sigmaN N β x y) - Real.log (gaussianPDFReal 0 1 z) =
      prefactorMain β x y N ξ := by
  intro h ξ z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
  have hσβ : 0 < sigmaBeta β x y := sigmaBeta_pos hβ hx hy
  have hz_eq : z = ξ * sigmaBeta β x y := by
    dsimp only [z, ξ]
    rw [sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy]
    field_simp [hsN.ne', hσβ.ne']
  have hlog_σ : Real.log (sigmaN N β x y) =
      (1 / 2) * Real.log N - (1 / 2) * Real.log β - dBeta β x y := by
    rw [sigmaN_def, Real.log_div hsN.ne' (mul_pos hsβ (Real.exp_pos _)).ne',
      Real.log_mul hsβ.ne' (Real.exp_pos _).ne', Real.log_sqrt hNpos.le,
      Real.log_sqrt hβ.le, Real.log_exp]
    ring
  have hlog_φ : Real.log (gaussianPDFReal 0 1 z) =
      -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * sigmaBeta β x y ^ 2 * ξ ^ 2 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_pos.mpr hs2pi).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp, hz_eq]
    ring
  have hlog_quot : Real.log (β / (2 * Real.pi * N)) =
      Real.log β - Real.log (2 * Real.pi) - Real.log N := by
    rw [Real.log_div hβ.ne' (mul_pos h2pi hNpos).ne', Real.log_mul h2pi.ne' hNpos.ne']
    ring
  rw [hlog_σ, hlog_φ]
  dsimp only [prefactorMain]
  rw [hlog_quot]
  ring

private lemma abs_quad_log_one_sub_error_le {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ C₀ > 0, ∀ {N L K k : ℕ} {h ξ θ_L θ_K : ℝ}, 1 ≤ N → 2 * β ≤ (N : ℝ) →
      L ≤ N → K ≤ N → k ≤ L → k ≤ K →
      0 < h → h < x → h < y → |θ_L| ≤ 1 → |θ_K| ≤ 1 →
      (k : ℝ) = h * N + ξ * Real.sqrt N →
      (L : ℝ) = x * N + θ_L →
      (K : ℝ) = y * N + θ_K →
      |(((K - k) * (L - k) : ℕ) : ℝ) * Real.log (1 - β / N) -
          quadMain β x y h N ξ θ_L θ_K| ≤
        C₀ * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
  refine ⟨2 * β + 2 * β ^ 2 + (2 / 3) * β ^ 3 + 1, by positivity, ?_⟩
  intro N L K k h ξ θ_L θ_K hN1 hβN hLN hKN hkL hkK hh0 hhx hhy hθL hθK hk_eq hL_eq hK_eq
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  set s : ℝ := Real.sqrt N
  have hspos : 0 < s := Real.sqrt_pos.mpr hNpos
  have hsq : s ^ 2 = N := Real.sq_sqrt hNpos.le
  set t : ℝ := β / (N : ℝ)
  have ht0 : 0 < t := div_pos hβ hNpos
  have ht1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have hlog_bnd := neg_log_one_sub_bounds ht0.le ht1
  set r_q : ℝ := -Real.log (1 - t) - (t + t ^ 2 / 2)
  have hr_q0 : 0 ≤ r_q := by dsimp only [r_q]; linarith [hlog_bnd.1]
  have hr_q1 : r_q ≤ (2 / 3) * t ^ 3 := by dsimp only [r_q]; linarith [hlog_bnd.2]
  have hlog_eq : Real.log (1 - β / N) = -(t + t ^ 2 / 2) - r_q := by
    dsimp only [r_q, t]; ring
  have hk_s : (k : ℝ) = h * N + ξ * s := hk_eq
  have hAK_eq : ((K - k : ℕ) : ℝ) = (y - h) * N - ξ * s + θ_K := by
    rw [Nat.cast_sub hkK, hk_s, hK_eq]; ring
  have hAL_eq : ((L - k : ℕ) : ℝ) = (x - h) * N - ξ * s + θ_L := by
    rw [Nat.cast_sub hkL, hk_s, hL_eq]; ring
  set P : ℝ := (((K - k) * (L - k) : ℕ) : ℝ)
  have hP_nn : 0 ≤ P := Nat.cast_nonneg _
  have hP_le : P ≤ (N : ℝ) ^ 2 := by
    have h1 : (K - k) * (L - k) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (((K - k) * (L - k) : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa only [P, Nat.cast_mul, sq] using h2
  have hP_expand : P = (x - h) * (y - h) * N ^ 2 - (x + y - 2 * h) * ξ * N * s +
      ξ ^ 2 * N + ((y - h) * θ_L + (x - h) * θ_K) * N - (θ_K + θ_L) * ξ * s +
      θ_K * θ_L := by
    have hmul : P = ((y - h) * N - ξ * s + θ_K) * ((x - h) * N - ξ * s + θ_L) := by
      dsimp only [P]; rw [Nat.cast_mul, hAK_eq, hAL_eq]
    rw [hmul, ← hsq]
    generalize ξ = ξ₀, θ_K = aK, θ_L = aL, h = h₀, s = s₀
    ring
  have hdiff_eq : P * Real.log (1 - β / N) - quadMain β x y h N ξ θ_L θ_K =
      (β * (θ_K + θ_L) * ξ / s - β * θ_K * θ_L / N) +
      ((β ^ 2 / 2) * (x + y - 2 * h) * ξ / s - (β ^ 2 / 2) * ξ ^ 2 / N -
        (β ^ 2 / 2) * ((y - h) * θ_L + (x - h) * θ_K) / N +
        (β ^ 2 / 2) * (θ_K + θ_L) * ξ / (N * s) -
        (β ^ 2 / 2) * θ_K * θ_L / N ^ 2) - P * r_q := by
    have hqm : quadMain β x y h N ξ θ_L θ_K =
        -β * (x - h) * (y - h) * N + β * (x + y - 2 * h) * ξ * s - β * ξ ^ 2 -
          β * (y - h) * θ_L - β * (x - h) * θ_K - (β ^ 2 / 2) * (x - h) * (y - h) := rfl
    rw [hlog_eq, hqm, hP_expand]
    dsimp only [t]
    rw [← hsq]
    have hs_ne : s ≠ 0 := hspos.ne'
    generalize r_q = rq₀, ξ = ξ₀, θ_K = aK, θ_L = aL, h = h₀
    generalize s = s₀ at hs_ne ⊢
    field_simp [hs_ne]
    ring
  have h1N_le : 1 / (N : ℝ) ≤ 1 / s :=
    one_div_le_one_div_of_le hspos (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith only [hNge1]⟩)
  have h1N2_le : 1 / (N : ℝ) ^ 2 ≤ 1 / s :=
    (one_div_le_one_div_of_le hNpos (by nlinarith only [hNge1])).trans h1N_le
  have h1Ns_le : 1 / ((N : ℝ) * s) ≤ 1 / s :=
    one_div_le_one_div_of_le hspos (by nlinarith only [hNge1, hspos])
  have hθ_sum : |θ_K + θ_L| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hθK, hθL])
  have hθ_prod : |θ_K * θ_L| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hθL).trans hθK
  have hxy2h : |x + y - 2 * h| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [hx.1, hy.1, hhx, hhy], by linarith only [hx.2, hy.2, hh0]⟩
  have hyxθ : |(y - h) * θ_L + (x - h) * θ_K| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hhy), abs_of_pos (sub_pos.mpr hhx)]
    have h1 : (y - h) * |θ_L| ≤ 1 :=
      (mul_le_of_le_one_right (sub_pos.mpr hhy).le hθL).trans (by linarith only [hy.2, hh0])
    have h2 : (x - h) * |θ_K| ≤ 1 :=
      (mul_le_of_le_one_right (sub_pos.mpr hhx).le hθK).trans (by linarith only [hx.2, hh0])
    linarith only [h1, h2]
  set E : ℝ := (|ξ| + 1) ^ 3 / s
  have h1_le_E : 1 / s ≤ E := by
    dsimp only [E]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [abs_nonneg ξ])) hspos.le
  have hb1 : |β * (θ_K + θ_L) * ξ / s - β * θ_K * θ_L / N| ≤ 2 * β * E := by
    have ha : |β * (θ_K + θ_L) * ξ / s| ≤ 2 * β * (|ξ| / s) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hspos, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hθ_sum hβ.le])
        (div_nonneg (abs_nonneg ξ) hspos.le)
    have hb : |β * θ_K * θ_L / N| ≤ β * (1 / s) := by
      rw [abs_div, abs_of_pos hNpos, show |β * θ_K * θ_L| = β * |θ_K * θ_L| by
        rw [mul_assoc, abs_mul, abs_of_pos hβ]]
      calc
        β * |θ_K * θ_L| / N ≤ β * 1 / N := by gcongr
        _ = β * (1 / N) := by ring
        _ ≤ β * (1 / s) := mul_le_mul_of_nonneg_left h1N_le hβ.le
    have hpoly : 2 * |ξ| + 1 ≤ 2 * (|ξ| + 1) ^ 3 := by
      have hu : (0 : ℝ) ≤ |ξ| := abs_nonneg ξ
      nlinarith only [hu, sq_nonneg |ξ|, pow_nonneg hu 3]
    refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
    calc
      2 * β * (|ξ| / s) + β * (1 / s) = β * ((2 * |ξ| + 1) / s) := by ring
      _ ≤ β * (2 * (|ξ| + 1) ^ 3 / s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpoly hspos.le) hβ.le
      _ = 2 * β * E := by dsimp only [E]; ring
  have hb2 : |(β ^ 2 / 2) * (x + y - 2 * h) * ξ / s - (β ^ 2 / 2) * ξ ^ 2 / N -
      (β ^ 2 / 2) * ((y - h) * θ_L + (x - h) * θ_K) / N +
      (β ^ 2 / 2) * (θ_K + θ_L) * ξ / (N * s) -
      (β ^ 2 / 2) * θ_K * θ_L / N ^ 2| ≤ 2 * β ^ 2 * E := by
    have hc1 : |(β ^ 2 / 2) * (x + y - 2 * h) * ξ / s| ≤ β ^ 2 * (|ξ| / s) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 / 2),
        abs_of_pos hspos, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hxy2h (by positivity : 0 ≤ β ^ 2 / 2)])
        (div_nonneg (abs_nonneg ξ) hspos.le)
    have hc2 : |(β ^ 2 / 2) * ξ ^ 2 / N| = (β ^ 2 / 2) * (ξ ^ 2 / N) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 / 2),
        abs_of_nonneg (sq_nonneg ξ), abs_of_pos hNpos, mul_div_assoc]
    have hc3 : |(β ^ 2 / 2) * ((y - h) * θ_L + (x - h) * θ_K) / N| ≤ β ^ 2 * (1 / s) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 / 2), abs_of_pos hNpos]
      calc
        (β ^ 2 / 2) * |(y - h) * θ_L + (x - h) * θ_K| / N ≤ (β ^ 2 / 2) * 2 / N := by gcongr
        _ = β ^ 2 * (1 / N) := by ring
        _ ≤ β ^ 2 * (1 / s) := mul_le_mul_of_nonneg_left h1N_le (sq_nonneg β)
    have hc4 : |(β ^ 2 / 2) * (θ_K + θ_L) * ξ / (N * s)| ≤ β ^ 2 * (|ξ| / s) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 / 2),
        abs_of_pos (mul_pos hNpos hspos)]
      calc
        (β ^ 2 / 2) * |θ_K + θ_L| * |ξ| / (N * s) ≤ (β ^ 2 / 2) * 2 * |ξ| / (N * s) := by gcongr
        _ = β ^ 2 * |ξ| * (1 / (N * s)) := by ring
        _ ≤ β ^ 2 * |ξ| * (1 / s) := mul_le_mul_of_nonneg_left h1Ns_le (by positivity)
        _ = β ^ 2 * (|ξ| / s) := by ring
    have hc5 : |(β ^ 2 / 2) * θ_K * θ_L / N ^ 2| ≤ (β ^ 2 / 2) * (1 / s) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hNpos),
        show |(β ^ 2 / 2) * θ_K * θ_L| = (β ^ 2 / 2) * |θ_K * θ_L| by
          rw [mul_assoc, abs_mul, abs_of_pos (by positivity)]]
      calc
        (β ^ 2 / 2) * |θ_K * θ_L| / N ^ 2 ≤ (β ^ 2 / 2) * 1 / N ^ 2 := by gcongr
        _ = (β ^ 2 / 2) * (1 / N ^ 2) := by ring
        _ ≤ (β ^ 2 / 2) * (1 / s) := mul_le_mul_of_nonneg_left h1N2_le (by positivity)
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ,
        |a₁ - a₂ - a₃ + a₄ - a₅| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ ↦ by
      linarith only [abs_sub (a₁ - a₂ - a₃ + a₄) a₅, abs_add_le (a₁ - a₂ - a₃) a₄,
        abs_sub (a₁ - a₂) a₃, abs_sub a₁ a₂]
    have hsum := htri ((β ^ 2 / 2) * (x + y - 2 * h) * ξ / s)
      ((β ^ 2 / 2) * ξ ^ 2 / N) ((β ^ 2 / 2) * ((y - h) * θ_L + (x - h) * θ_K) / N)
      ((β ^ 2 / 2) * (θ_K + θ_L) * ξ / (N * s)) ((β ^ 2 / 2) * θ_K * θ_L / N ^ 2)
    have hpoly2 : 2 * |ξ| + (1 / 2) * |ξ| ^ 2 + 3 / 2 ≤ 2 * (|ξ| + 1) ^ 3 := by
      have hu : (0 : ℝ) ≤ |ξ| := abs_nonneg ξ
      nlinarith only [hu, sq_nonneg |ξ|, pow_nonneg hu 3]
    have hξ2_sqrt : ξ ^ 2 / (N : ℝ) ≤ |ξ| ^ 2 / s := by
      calc
        ξ ^ 2 / (N : ℝ) = ξ ^ 2 * (1 / N) := div_eq_mul_one_div _ _
        _ ≤ ξ ^ 2 * (1 / s) := mul_le_mul_of_nonneg_left h1N_le (sq_nonneg ξ)
        _ = |ξ| ^ 2 / s := by rw [sq_abs]; ring
    have hcomb : β ^ 2 * (|ξ| / s) + (β ^ 2 / 2) * (ξ ^ 2 / N) +
        β ^ 2 * (1 / s) + β ^ 2 * (|ξ| / s) + (β ^ 2 / 2) * (1 / s) ≤ 2 * β ^ 2 * E := by
      have hle1 : β ^ 2 * (|ξ| / s) + (β ^ 2 / 2) * (ξ ^ 2 / N) +
          β ^ 2 * (1 / s) + β ^ 2 * (|ξ| / s) + (β ^ 2 / 2) * (1 / s) ≤
          β ^ 2 * ((2 * |ξ| + (1 / 2) * |ξ| ^ 2 + 3 / 2) / s) := by
        have := mul_le_mul_of_nonneg_left hξ2_sqrt (by positivity : (0 : ℝ) ≤ β ^ 2 / 2)
        linarith [show β ^ 2 * ((2 * |ξ| + (1 / 2) * |ξ| ^ 2 + 3 / 2) / s) =
          2 * β ^ 2 * (|ξ| / s) + (β ^ 2 / 2) * (|ξ| ^ 2 / s) +
            (3 / 2) * β ^ 2 * (1 / s) by ring]
      exact hle1.trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpoly2 hspos.le) (sq_nonneg β)).trans_eq
        (by dsimp only [E]; ring))
    linarith only [hsum, hc1, hc2, hc3, hc4, hc5, hcomb]
  have hb3 : |P * r_q| ≤ (2 / 3) * β ^ 3 * E := by
    rw [abs_of_nonneg (mul_nonneg hP_nn hr_q0)]
    calc
      P * r_q ≤ (N : ℝ) ^ 2 * ((2 / 3) * t ^ 3) := mul_le_mul hP_le hr_q1 hr_q0 (sq_nonneg _)
      _ = (2 / 3) * β ^ 3 * (1 / N) := by dsimp only [t]; field_simp [hNpos.ne']
      _ ≤ (2 / 3) * β ^ 3 * (1 / s) := mul_le_mul_of_nonneg_left h1N_le (by positivity)
      _ ≤ (2 / 3) * β ^ 3 * E := mul_le_mul_of_nonneg_left h1_le_E (by positivity)
  rw [hdiff_eq]
  have htri3 : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith only [abs_sub (a + b) c, abs_add_le a b]
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  linarith only [htri3 (β * (θ_K + θ_L) * ξ / s - β * θ_K * θ_L / N)
    ((β ^ 2 / 2) * (x + y - 2 * h) * ξ / s - (β ^ 2 / 2) * ξ ^ 2 / N -
      (β ^ 2 / 2) * ((y - h) * θ_L + (x - h) * θ_K) / N +
      (β ^ 2 / 2) * (θ_K + θ_L) * ξ / (N * s) -
      (β ^ 2 / 2) * θ_K * θ_L / N ^ 2) (P * r_q), hb1, hb2, hb3, hE_nn]

private lemma main_log_expansion_sum_eq_zero {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (N ξ θ_L θ_K : ℝ) :
    let h := heightLimit β x y
    quadMain β x y h N ξ θ_L θ_K +
      qPochMain β h N ξ 0 +
      qPochMain β 1 N 0 0 +
      qPochMain β (y - h) N (-ξ) θ_K +
      qPochMain β (x - h) N (-ξ) θ_L +
      qPochMain β (1 - x - y + h) N ξ (-θ_K - θ_L) -
      qPochMain β y N 0 θ_K -
      qPochMain β x N 0 θ_L -
      qPochMain β (1 - y) N 0 (-θ_K) -
      qPochMain β (1 - x) N 0 (-θ_L) -
      selfMain β N +
      prefactorMain β x y N ξ = 0 := by
  intro h
  have hr0 := rateFun_heightLimit_eq_zero hβ hx hy
  have hrd := rateFunDeriv_heightLimit_eq_zero hβ hx hy
  have hrs := rateFunSecondDeriv_heightLimit_eq_sigmaBeta_sq hβ hx hy
  have hsl1 := shift_log_heightLimit_eq_zero hβ hx hy
  have hsl2 := shift_log_heightLimit_eq_zero hβ hy hx
  have hlin := log_heightLimit_linear_relation hβ hx hy
  rw [rateFun_def] at hr0
  rw [rateFunDeriv_def] at hrd
  rw [rateFunSecondDeriv_def] at hrs
  rw [heightLimit_symm β y x] at hsl2
  dsimp only [h] at *
  set h0 := heightLimit β x y
  have he1 : Real.exp (-h0 * β) = Real.exp (-β * h0) := by congr 1; ring
  have he2 : Real.exp (-(x - h0) * β) = Real.exp (-β * (x - h0)) := by congr 1; ring
  have he3 : Real.exp (-(y - h0) * β) = Real.exp (-β * (y - h0)) := by congr 1; ring
  have he4 : Real.exp (-(1 - x - y + h0) * β) = Real.exp (-β * (1 - x - y + h0)) := by
    congr 1; ring
  have he5 : Real.exp (-x * β) = Real.exp (-β * x) := by congr 1; ring
  have he6 : Real.exp (-y * β) = Real.exp (-β * y) := by congr 1; ring
  have he7 : Real.exp (-(1 - x) * β) = Real.exp (-β * (1 - x)) := by congr 1; ring
  have he8 : Real.exp (-(1 - y) * β) = Real.exp (-β * (1 - y)) := by congr 1; ring
  have he9 : Real.exp (-β * 1) = Real.exp (-β) := by congr 1; ring
  have he11 : -(1 - y - x + h0) * β = -β * (1 - x - y + h0) := by ring
  rw [he1, he2, he3, he4] at hrd hrs
  rw [he3, he4, he8] at hsl1
  rw [he2, he11, he7] at hsl2
  rw [he1, he2, he3, he4, he5, he6, he7, he8] at hlin
  dsimp only [quadMain, qPochMain, selfMain, prefactorMain]
  rw [dBeta_def, he9, show Real.pi ^ 2 / (6 * β) = Real.pi ^ 2 / 6 / β by rw [div_div]]
  have h1sub_ne : ∀ u : ℝ, 0 < u → 1 - Real.exp (-β * u) ≠ 0 := fun u hu ↦ by
    rw [neg_mul]; exact (one_sub_exp_neg_pos (mul_pos hβ hu)).ne'
  have h1a := h1sub_ne h0 (heightLimit_pos hβ hx hy)
  have h1b := h1sub_ne (x - h0) (sub_pos.mpr (heightLimit_lt_left hβ hx hy))
  have h1c := h1sub_ne (y - h0) (sub_pos.mpr (heightLimit_lt_right hβ hx hy))
  have h1d := h1sub_ne (1 - x - y + h0) (by linarith [add_sub_one_lt_heightLimit hβ hx hy])
  have hr0' : β ^ 2 * (x - h0) * (y - h0) - Real.pi ^ 2 / 6 +
      MultipleZeta.polylog 2 (Real.exp (-β * h0)) +
      MultipleZeta.polylog 2 (Real.exp (-β * (x - h0))) +
      MultipleZeta.polylog 2 (Real.exp (-β * (y - h0))) +
      MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + h0))) +
      MultipleZeta.polylog 2 (Real.exp (-β)) -
      MultipleZeta.polylog 2 (Real.exp (-β * x)) -
      MultipleZeta.polylog 2 (Real.exp (-β * y)) -
      MultipleZeta.polylog 2 (Real.exp (-β * (1 - x))) -
      MultipleZeta.polylog 2 (Real.exp (-β * (1 - y))) = 0 :=
    (mul_eq_zero.mp hr0).resolve_left (one_div_ne_zero hβ.ne')
  have hquad_xi :
      -β * ξ ^ 2 -
        ξ ^ 2 * (β * Real.exp (-β * h0) / (2 * (1 - Real.exp (-β * h0)))) -
        (-ξ) ^ 2 * (β * Real.exp (-β * (y - h0)) / (2 * (1 - Real.exp (-β * (y - h0))))) -
        (-ξ) ^ 2 * (β * Real.exp (-β * (x - h0)) / (2 * (1 - Real.exp (-β * (x - h0))))) -
        ξ ^ 2 * (β * Real.exp (-β * (1 - x - y + h0)) /
          (2 * (1 - Real.exp (-β * (1 - x - y + h0))))) +
        (1 / 2) * sigmaBeta β x y ^ 2 * ξ ^ 2 = 0 := by
    rw [← hrs]
    field_simp [h1a, h1b, h1c, h1d]
    ring
  simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  have hβ_inv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
  linear_combination
    (-N) * hr0 +
    (1 / 2) * hr0' +
    (β * (x - h0) * (y - h0) * N) * hβ_inv +
    (-ξ * Real.sqrt N - h0 * β / 2) * hrd +
    hquad_xi +
    (-θ_K) * hsl1 +
    (-θ_L) * hsl2 +
    hlin

/-- Uniform non-asymptotic logarithmic ratio bound for the single-point height distribution of the
Mallows measure: for $\beta > 0$ and $x, y \in (0, 1)$, there exist $C > 0$, $c_0 > 0$, and
$N_0 \in \mathbb{N}$ such that whenever $N \ge N_0$ and $|k - h_\beta(x, y) N| \le c_0 N$, the
event $\{w : H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(w) = k\}$ has strictly positive
Mallows probability and the log-ratio against the scaled standard normal density is bounded by
$C (|\xi| + 1)^3 / \sqrt{N}$ where $\xi = (k - h_\beta(x, y) N) / \sqrt{N}$. -/
theorem exists_abs_log_mallowsMeasure_heightFun_div_gaussianPDFReal_le
    {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ c₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
      |(k : ℝ) - heightLimit β x y * N| ≤ c₀ * N →
      let ξ := ((k : ℝ) - heightLimit β x y * N) / Real.sqrt N
      0 < (mallowsMeasure (1 - β / N) N).real
          {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} ∧
        |Real.log (sigmaN N β x y *
            (mallowsMeasure (1 - β / N) N).real
              {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} /
            gaussianPDFReal 0 1 (((k : ℝ) - heightLimit β x y * N) / sigmaN N β x y))| ≤
          C * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
  set h := heightLimit β x y
  have hh_mem := heightLimit_mem_Ioo hβ hx hy
  have hh0 : 0 < h := (le_max_right _ _).trans_lt hh_mem.1
  have hhx : 0 < x - h := sub_pos.mpr (hh_mem.2.trans_le (min_le_left _ _))
  have hhy : 0 < y - h := sub_pos.mpr (hh_mem.2.trans_le (min_le_right _ _))
  have hhc : 0 < 1 - x - y + h := by linarith [(le_max_left _ _).trans_lt hh_mem.1]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  set δ_min := min (min (min h (x - h)) (min (y - h) (1 - x - y + h)))
    (min (min x (1 - x)) (min y (1 - y)))
  have hδ_min : 0 < δ_min := by dsimp only [δ_min]; positivity
  have hB2 : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨C₀, hC₀, hquad⟩ := abs_quad_log_one_sub_error_le hβ hx hy
  obtain ⟨C₁, hC₁, hp₁⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hh0 hB2
  obtain ⟨C₂, hC₂, hp₂⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ one_pos hB2
  obtain ⟨C₃, hC₃, hp₃⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hhy hB2
  obtain ⟨C₄, hC₄, hp₄⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hhx hB2
  obtain ⟨C₅, hC₅, hp₅⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hhc hB2
  obtain ⟨C₆, hC₆, hp₆⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hy0 hB2
  obtain ⟨C₇, hC₇, hp₇⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hx0 hB2
  obtain ⟨C₈, hC₈, hp₈⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hy1 hB2
  obtain ⟨C₉, hC₉, hp₉⟩ := abs_log_qPochhammerInf_nat_perturbed_sqrt_bound hβ hx1 hB2
  obtain ⟨C₁₀, hC₁₀, hself⟩ := abs_log_qPochhammerInf_self_sub_le hβ
  refine ⟨C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + C₁₀, by positivity,
    δ_min / 4, by positivity,
    max (max 1 (Nat.ceil (2 * β))) (Nat.ceil (8 / δ_min)), ?_⟩
  intro N hN k hk ξ
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans
      (by exact_mod_cast ((le_max_right 1 _).trans (le_max_left _ _)).trans hN)
  have hδN : 8 / δ_min ≤ (N : ℝ) :=
    (Nat.le_ceil (8 / δ_min)).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have h2_le_δN : 2 ≤ (δ_min / 4) * N := by
    rw [← div_le_iff₀' (by positivity : 0 < δ_min / 4)]
    linarith [show 2 / (δ_min / 4) = 8 / δ_min by ring]
  set q : ℝ := 1 - β / N
  have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one hNpos]; linarith
  have hq0 : 0 ≤ q := hq_pos.le
  have hq1 : q < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
  set L : ℕ := Nat.floor (x * N)
  set K : ℕ := Nat.floor (y * N)
  set θ_L : ℝ := (L : ℝ) - x * N
  set θ_K : ℝ := (K : ℝ) - y * N
  have hL_eq : (L : ℝ) = x * N + θ_L := by dsimp only [θ_L]; ring
  have hK_eq : (K : ℝ) = y * N + θ_K := by dsimp only [θ_K]; ring
  have hθL_nonpos : θ_L ≤ 0 := sub_nonpos.mpr (Nat.floor_le (by positivity))
  have hθL_gt : -1 < θ_L := by linarith [Nat.lt_floor_add_one (x * N), hL_eq]
  have hθL_abs : |θ_L| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hθK_nonpos : θ_K ≤ 0 := sub_nonpos.mpr (Nat.floor_le (by positivity))
  have hθK_gt : -1 < θ_K := by linarith [Nat.lt_floor_add_one (y * N), hK_eq]
  have hθK_abs : |θ_K| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hk_eq : (k : ℝ) = h * N + ξ * Real.sqrt N := by
    dsimp only [ξ, h]; field_simp [hspos.ne']; ring
  have hξ_sqrt : |ξ| * Real.sqrt N ≤ (δ_min / 4) * N := by
    dsimp only [ξ, h] at hk ⊢
    rwa [abs_div, abs_of_pos hspos, div_mul_cancel₀ _ hspos.ne']
  have hξ_bounds := abs_le.mp (by
    rwa [← abs_of_pos hspos, ← abs_mul] at hξ_sqrt : |ξ * Real.sqrt N| ≤ (δ_min / 4) * N)
  have hδ_le_xh : δ_min ≤ x - h :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_yh : δ_min ≤ y - h :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_c : δ_min ≤ 1 - x - y + h :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_le_h : δ_min ≤ h :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_x : δ_min ≤ x :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_1x : δ_min ≤ 1 - x :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_y : δ_min ≤ y :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_1y : δ_min ≤ 1 - y :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_le_1 : δ_min ≤ 1 := hδ_le_x.trans hx.2.le
  have hLN : L ≤ N := (Nat.cast_le (α := ℝ)).mp (by
    linarith [hL_eq, hθL_nonpos, mul_le_of_le_one_left hNpos.le hx.2.le])
  have hKN : K ≤ N := (Nat.cast_le (α := ℝ)).mp (by
    linarith [hK_eq, hθK_nonpos, mul_le_of_le_one_left hNpos.le hy.2.le])
  have hkL : k ≤ L := (Nat.cast_le (α := ℝ)).mp (by
    linarith [hk_eq, hL_eq, hξ_bounds.2, mul_le_mul_of_nonneg_right hδ_le_xh hNpos.le,
      hθL_gt, h2_le_δN])
  have hkK : k ≤ K := (Nat.cast_le (α := ℝ)).mp (by
    linarith [hk_eq, hK_eq, hξ_bounds.2, mul_le_mul_of_nonneg_right hδ_le_yh hNpos.le,
      hθK_gt, h2_le_δN])
  have hLK_r : ((L + K : ℕ) : ℝ) ≤ ((N + k : ℕ) : ℝ) := by
    push_cast
    linarith [hk_eq, hL_eq, hK_eq, hξ_bounds.1, mul_le_mul_of_nonneg_right hδ_le_c hNpos.le,
      hθL_nonpos, hθK_nonpos, h2_le_δN]
  have hLK : L + K ≤ N + k := Nat.cast_le.mp hLK_r
  have hqPoch_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q ^ (m + 1)) q := fun m ↦
    qPochhammerInf_pos_of_Ico
      ⟨pow_nonneg hq0 _, pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m)⟩ ⟨hq0, hq1⟩
  have hqSelf_pos : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_Ico ⟨hq0, hq1⟩ ⟨hq0, hq1⟩
  have hexact := mallowsMeasure_real_heightFun_eq_qPochhammerInf hq0 hq1 hLN hKN hkL hkK hLK
  rw [show N + k + 1 - K - L = (N + k - K - L) + 1 by omega] at hexact
  have hprob_pos : 0 < (mallowsMeasure q N).real {w | heightFun L K w = k} := by
    rw [hexact]
    have hpow_pos : 0 < q ^ ((K - k) * (L - k)) := pow_pos hq_pos _
    have := hqPoch_pos k; have := hqPoch_pos N; have := hqPoch_pos (K - k)
    have := hqPoch_pos (L - k); have := hqPoch_pos (N + k - K - L)
    have := hqPoch_pos K; have := hqPoch_pos L
    have := hqPoch_pos (N - K); have := hqPoch_pos (N - L)
    positivity
  refine ⟨hprob_pos, ?_⟩
  set z : ℝ := ((k : ℝ) - h * N) / sigmaN N β x y
  have hσ_pos : 0 < sigmaN N β x y := sigmaN_pos hN1 hβ
  have hφ_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hlog_ratio :
      Real.log (sigmaN N β x y * (mallowsMeasure q N).real {w | heightFun L K w = k} /
          gaussianPDFReal 0 1 z) =
        (((K - k) * (L - k) : ℕ) : ℝ) * Real.log q +
        Real.log (TauCeti.qPochhammerInf (q ^ (k + 1)) q) +
        Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) +
        Real.log (TauCeti.qPochhammerInf (q ^ (K - k + 1)) q) +
        Real.log (TauCeti.qPochhammerInf (q ^ (L - k + 1)) q) +
        Real.log (TauCeti.qPochhammerInf (q ^ ((N + k - K - L) + 1)) q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (K + 1)) q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (L + 1)) q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (N - K + 1)) q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (N - L + 1)) q) -
        Real.log (TauCeti.qPochhammerInf q q) +
        prefactorMain β x y N ξ := by
    rw [Real.log_div (mul_pos hσ_pos hprob_pos).ne' hφ_pos.ne',
      Real.log_mul hσ_pos.ne' hprob_pos.ne', hexact,
      log_mul_five_div_five (pow_pos hq_pos _) (hqPoch_pos k) (hqPoch_pos N)
        (hqPoch_pos (K - k)) (hqPoch_pos (L - k)) (hqPoch_pos (N + k - K - L))
        (hqPoch_pos K) (hqPoch_pos L) (hqPoch_pos (N - K)) (hqPoch_pos (N - L)) hqSelf_pos,
      Real.log_pow]
    have hpref : Real.log (sigmaN N β x y) - Real.log (gaussianPDFReal 0 1 z) =
        prefactorMain β x y N ξ := log_sigmaN_div_gaussianPDFReal hN1 hβ hx hy k
    linarith only [hpref]
  have hξ_win : ∀ δ_i : ℝ, δ_min ≤ δ_i → |ξ| * Real.sqrt N + 2 ≤ (δ_i / 2) * N :=
    fun δ_i hle ↦ by
      linarith only [hξ_sqrt, h2_le_δN,
        mul_le_mul_of_nonneg_right (by linarith only [hle] : δ_min / 2 ≤ δ_i / 2) hNpos.le]
  have hneg_win : ∀ δ_i : ℝ, δ_min ≤ δ_i → |-ξ| * Real.sqrt N + 2 ≤ (δ_i / 2) * N :=
    fun δ_i hle ↦ by rw [abs_neg]; exact hξ_win δ_i hle
  have h0_win : ∀ δ_i : ℝ, δ_min ≤ δ_i → |(0 : ℝ)| * Real.sqrt N + 2 ≤ (δ_i / 2) * N :=
    fun δ_i hle ↦ by
      rw [abs_zero, zero_mul, zero_add]
      linarith only [h2_le_δN, mul_pos hδ_min hNpos,
        mul_le_mul_of_nonneg_right (by linarith only [hle] : δ_min / 2 ≤ δ_i / 2) hNpos.le]
  set E : ℝ := (|ξ| + 1) ^ 3 / Real.sqrt N
  have h0_err : (|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N ≤ E := by
    dsimp only [E]
    rw [abs_zero, zero_add, one_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [abs_nonneg ξ])) hspos.le
  have h1N_err : (N : ℝ)⁻¹ ≤ E := by
    have h1 : (N : ℝ)⁻¹ ≤ 1 / Real.sqrt N := by
      rw [one_div]
      exact inv_anti₀ hspos (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith only [hNge1]⟩)
    exact h1.trans (by simpa [abs_zero] using h0_err)
  have hh_lt_x : h < x := hh_mem.2.trans_le (min_le_left _ _)
  have hh_lt_y : h < y := hh_mem.2.trans_le (min_le_right _ _)
  have hb0 : |(((K - k) * (L - k) : ℕ) : ℝ) * Real.log q - quadMain β x y h N ξ θ_L θ_K| ≤
      C₀ * E :=
    hquad hN1 hβN hLN hKN hkL hkK hh0 hh_lt_x hh_lt_y hθL_abs hθK_abs hk_eq hL_eq hK_eq
  have hb1 : |Real.log (TauCeti.qPochhammerInf (q ^ (k + 1)) q) - qPochMain β h N ξ 0| ≤
      C₁ * E := by
    have hm : (k : ℝ) - (h * N + ξ * Real.sqrt N) = 0 := by linarith [hk_eq]
    simpa only [q, qPochMain, hm, E] using
      hp₁ N hN1 hβN k ξ (by rw [hm, abs_zero]; norm_num) (hξ_win h hδ_le_h)
  have hb2 : |Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) - qPochMain β 1 N 0 0| ≤
      C₂ * E := by
    have hm : (N : ℝ) - (1 * N + 0 * Real.sqrt N) = 0 := by ring
    have hstep : |Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) - qPochMain β 1 N 0 0| ≤
        C₂ * ((|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N) := by
      simpa only [q, qPochMain, hm] using
        hp₂ N hN1 hβN N 0 (by rw [hm, abs_zero]; norm_num) (h0_win 1 hδ_le_1)
    exact hstep.trans (mul_le_mul_of_nonneg_left h0_err hC₂.le)
  have hb3 : |Real.log (TauCeti.qPochhammerInf (q ^ (K - k + 1)) q) -
      qPochMain β (y - h) N (-ξ) θ_K| ≤ C₃ * E := by
    have hm : ((K - k : ℕ) : ℝ) - ((y - h) * N + (-ξ) * Real.sqrt N) = θ_K := by
      rw [Nat.cast_sub hkK, hk_eq, hK_eq]; ring
    simpa only [q, qPochMain, hm, abs_neg, E] using
      hp₃ N hN1 hβN (K - k) (-ξ) (by rw [hm]; linarith [hθK_abs]) (hneg_win (y - h) hδ_le_yh)
  have hb4 : |Real.log (TauCeti.qPochhammerInf (q ^ (L - k + 1)) q) -
      qPochMain β (x - h) N (-ξ) θ_L| ≤ C₄ * E := by
    have hm : ((L - k : ℕ) : ℝ) - ((x - h) * N + (-ξ) * Real.sqrt N) = θ_L := by
      rw [Nat.cast_sub hkL, hk_eq, hL_eq]; ring
    simpa only [q, qPochMain, hm, abs_neg, E] using
      hp₄ N hN1 hβN (L - k) (-ξ) (by rw [hm]; linarith [hθL_abs]) (hneg_win (x - h) hδ_le_xh)
  have hb5 : |Real.log (TauCeti.qPochhammerInf (q ^ ((N + k - K - L) + 1)) q) -
      qPochMain β (1 - x - y + h) N ξ (-θ_K - θ_L)| ≤ C₅ * E := by
    have hm : ((N + k - K - L : ℕ) : ℝ) - ((1 - x - y + h) * N + ξ * Real.sqrt N) =
        -θ_K - θ_L := by
      rw [show N + k - K - L = (N + k) - (K + L) by omega, Nat.cast_sub (by omega),
        Nat.cast_add, Nat.cast_add, hk_eq, hK_eq, hL_eq]
      ring
    have hm_abs : |-θ_K - θ_L| ≤ 2 := by
      rw [show -θ_K - θ_L = -(θ_K + θ_L) by ring, abs_neg]
      exact (abs_add_le _ _).trans (by linarith [hθK_abs, hθL_abs])
    simpa only [q, qPochMain, hm, E] using
      hp₅ N hN1 hβN (N + k - K - L) ξ (hm ▸ hm_abs) (hξ_win (1 - x - y + h) hδ_le_c)
  have hb6 : |Real.log (TauCeti.qPochhammerInf (q ^ (K + 1)) q) - qPochMain β y N 0 θ_K| ≤
      C₆ * E := by
    have hm : (K : ℝ) - (y * N + 0 * Real.sqrt N) = θ_K := by rw [hK_eq]; ring
    have hstep : |Real.log (TauCeti.qPochhammerInf (q ^ (K + 1)) q) - qPochMain β y N 0 θ_K| ≤
        C₆ * ((|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N) := by
      simpa only [q, qPochMain, hm] using
        hp₆ N hN1 hβN K 0 (by rw [hm]; linarith [hθK_abs]) (h0_win y hδ_le_y)
    exact hstep.trans (mul_le_mul_of_nonneg_left h0_err hC₆.le)
  have hb7 : |Real.log (TauCeti.qPochhammerInf (q ^ (L + 1)) q) - qPochMain β x N 0 θ_L| ≤
      C₇ * E := by
    have hm : (L : ℝ) - (x * N + 0 * Real.sqrt N) = θ_L := by rw [hL_eq]; ring
    have hstep : |Real.log (TauCeti.qPochhammerInf (q ^ (L + 1)) q) - qPochMain β x N 0 θ_L| ≤
        C₇ * ((|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N) := by
      simpa only [q, qPochMain, hm] using
        hp₇ N hN1 hβN L 0 (by rw [hm]; linarith [hθL_abs]) (h0_win x hδ_le_x)
    exact hstep.trans (mul_le_mul_of_nonneg_left h0_err hC₇.le)
  have hb8 : |Real.log (TauCeti.qPochhammerInf (q ^ (N - K + 1)) q) -
      qPochMain β (1 - y) N 0 (-θ_K)| ≤ C₈ * E := by
    have hm : ((N - K : ℕ) : ℝ) - ((1 - y) * N + 0 * Real.sqrt N) = -θ_K := by
      rw [Nat.cast_sub hKN, hK_eq]; ring
    have hstep : |Real.log (TauCeti.qPochhammerInf (q ^ (N - K + 1)) q) -
        qPochMain β (1 - y) N 0 (-θ_K)| ≤
        C₈ * ((|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N) := by
      simpa only [q, qPochMain, hm] using
        hp₈ N hN1 hβN (N - K) 0 (by rw [hm, abs_neg]; linarith [hθK_abs])
          (h0_win (1 - y) hδ_le_1y)
    exact hstep.trans (mul_le_mul_of_nonneg_left h0_err hC₈.le)
  have hb9 : |Real.log (TauCeti.qPochhammerInf (q ^ (N - L + 1)) q) -
      qPochMain β (1 - x) N 0 (-θ_L)| ≤ C₉ * E := by
    have hm : ((N - L : ℕ) : ℝ) - ((1 - x) * N + 0 * Real.sqrt N) = -θ_L := by
      rw [Nat.cast_sub hLN, hL_eq]; ring
    have hstep : |Real.log (TauCeti.qPochhammerInf (q ^ (N - L + 1)) q) -
        qPochMain β (1 - x) N 0 (-θ_L)| ≤
        C₉ * ((|(0 : ℝ)| + 1) ^ 3 / Real.sqrt N) := by
      simpa only [q, qPochMain, hm] using
        hp₉ N hN1 hβN (N - L) 0 (by rw [hm, abs_neg]; linarith [hθL_abs])
          (h0_win (1 - x) hδ_le_1x)
    exact hstep.trans (mul_le_mul_of_nonneg_left h0_err hC₉.le)
  have hb10 : |Real.log (TauCeti.qPochhammerInf q q) - selfMain β N| ≤ C₁₀ * E :=
    (hself N hN1 hβN).trans (mul_le_mul_of_nonneg_left h1N_err hC₁₀.le)
  have hcancel : quadMain β x y h N ξ θ_L θ_K +
      qPochMain β h N ξ 0 +
      qPochMain β 1 N 0 0 +
      qPochMain β (y - h) N (-ξ) θ_K +
      qPochMain β (x - h) N (-ξ) θ_L +
      qPochMain β (1 - x - y + h) N ξ (-θ_K - θ_L) -
      qPochMain β y N 0 θ_K -
      qPochMain β x N 0 θ_L -
      qPochMain β (1 - y) N 0 (-θ_K) -
      qPochMain β (1 - x) N 0 (-θ_L) -
      selfMain β N +
      prefactorMain β x y N ξ = 0 := main_log_expansion_sum_eq_zero hβ hx hy N ξ θ_L θ_K
  set e₀ := (((K - k) * (L - k) : ℕ) : ℝ) * Real.log q - quadMain β x y h N ξ θ_L θ_K
  set e₁ := Real.log (TauCeti.qPochhammerInf (q ^ (k + 1)) q) - qPochMain β h N ξ 0
  set e₂ := Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) - qPochMain β 1 N 0 0
  set e₃ := Real.log (TauCeti.qPochhammerInf (q ^ (K - k + 1)) q) -
    qPochMain β (y - h) N (-ξ) θ_K
  set e₄ := Real.log (TauCeti.qPochhammerInf (q ^ (L - k + 1)) q) -
    qPochMain β (x - h) N (-ξ) θ_L
  set e₅ := Real.log (TauCeti.qPochhammerInf (q ^ ((N + k - K - L) + 1)) q) -
    qPochMain β (1 - x - y + h) N ξ (-θ_K - θ_L)
  set e₆ := Real.log (TauCeti.qPochhammerInf (q ^ (K + 1)) q) - qPochMain β y N 0 θ_K
  set e₇ := Real.log (TauCeti.qPochhammerInf (q ^ (L + 1)) q) - qPochMain β x N 0 θ_L
  set e₈ := Real.log (TauCeti.qPochhammerInf (q ^ (N - K + 1)) q) -
    qPochMain β (1 - y) N 0 (-θ_K)
  set e₉ := Real.log (TauCeti.qPochhammerInf (q ^ (N - L + 1)) q) -
    qPochMain β (1 - x) N 0 (-θ_L)
  set e₁₀ := Real.log (TauCeti.qPochhammerInf q q) - selfMain β N
  have hsum_err :
      Real.log (sigmaN N β x y * (mallowsMeasure q N).real {w | heightFun L K w = k} /
          gaussianPDFReal 0 1 z) =
        e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆ - e₇ - e₈ - e₉ - e₁₀ := by
    rw [hlog_ratio]
    dsimp only [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀]
    linarith only [hcancel]
  rw [hsum_err]
  have htri11 : |e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆ - e₇ - e₈ - e₉ - e₁₀| ≤
      |e₀| + |e₁| + |e₂| + |e₃| + |e₄| + |e₅| + |e₆| + |e₇| + |e₈| + |e₉| + |e₁₀| := by
    linarith only [
      abs_sub (e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆ - e₇ - e₈ - e₉) e₁₀,
      abs_sub (e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆ - e₇ - e₈) e₉,
      abs_sub (e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆ - e₇) e₈,
      abs_sub (e₀ + e₁ + e₂ + e₃ + e₄ + e₅ - e₆) e₇,
      abs_sub (e₀ + e₁ + e₂ + e₃ + e₄ + e₅) e₆,
      abs_add_le (e₀ + e₁ + e₂ + e₃ + e₄) e₅,
      abs_add_le (e₀ + e₁ + e₂ + e₃) e₄,
      abs_add_le (e₀ + e₁ + e₂) e₃,
      abs_add_le (e₀ + e₁) e₂,
      abs_add_le e₀ e₁]
  change _ ≤ (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + C₁₀) * E
  linarith only [htri11, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]

end OnePointRatioBound

/-! ### Uniform One-Point Local Central Limit Theorem -/

section UniformLocalCLT

/-- The local central limit theorem window
$\{k \in \mathbb{N} : |k - h_\beta(x, y) N| < \sqrt{N} A_N\}$. -/
def lltWindow (β x y : ℝ) (A : ℕ → ℝ) (N : ℕ) : Set ℕ :=
  {k : ℕ | |(k : ℝ) - heightLimit β x y * N| < Real.sqrt N * A N}

/-- Defining equation for `lltWindow`. -/
theorem lltWindow_def (β x y : ℝ) (A : ℕ → ℝ) (N : ℕ) :
    lltWindow β x y A N =
      {k : ℕ | |(k : ℝ) - heightLimit β x y * N| < Real.sqrt N * A N} := by
  rfl

@[simp, grind =]
theorem mem_lltWindow_iff {β x y : ℝ} {A : ℕ → ℝ} {N k : ℕ} :
    k ∈ lltWindow β x y A N ↔
      |(k : ℝ) - heightLimit β x y * N| < Real.sqrt N * A N := by
  rfl

/-- When $A_N \le 0$, the window `lltWindow β x y A N` is empty. -/
theorem lltWindow_eq_empty_of_nonpos {β x y : ℝ} {A : ℕ → ℝ} {N : ℕ} (hA : A N ≤ 0) :
    lltWindow β x y A N = ∅ := by
  ext k
  simp only [mem_lltWindow_iff, mem_empty_iff_false, iff_false, not_lt]
  exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg N) hA).trans (abs_nonneg _)

/-- For every $N \in \mathbb{N}$, the window `lltWindow β x y A N` is finite. -/
theorem finite_lltWindow (β x y : ℝ) (A : ℕ → ℝ) (N : ℕ) :
    (lltWindow β x y A N).Finite := by
  refine (Set.finite_Iic (Nat.floor (heightLimit β x y * N + Real.sqrt N * A N))).subset
    fun k hk ↦ ?_
  rw [mem_lltWindow_iff] at hk
  exact Nat.le_floor (by linarith [(abs_lt.mp hk).2])

/-- For $\beta > 0$, $x, y \in (0, 1)$, and a non-decreasing sequence $A_N$ with $A_N > 0$ for
some $N$, the window `lltWindow β x y A N` is eventually nonempty as $N \to \infty$. -/
theorem eventually_nonempty_lltWindow {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) {A : ℕ → ℝ} (hA_pos : ∃ N, 0 < A N) (hA_mono : Monotone A) :
    ∀ᶠ N in atTop, (lltWindow β x y A N).Nonempty := by
  have hh_pos : 0 < heightLimit β x y := heightLimit_pos hβ hx hy
  obtain ⟨N₁, hAN₁⟩ := hA_pos
  filter_upwards [eventually_ge_atTop (max (max 1 N₁) (Nat.ceil ((A N₁)⁻¹ ^ 2)))] with N hN
  have hN_ge_N₁ : N₁ ≤ N := ((le_max_right 1 N₁).trans (le_max_left _ _)).trans hN
  have hNA : (A N₁)⁻¹ ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hs_ge : (A N₁)⁻¹ ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hNA
  have h1_le : 1 ≤ Real.sqrt N * A N := by
    calc
      (1 : ℝ) = (A N₁)⁻¹ * A N₁ := (inv_mul_cancel₀ hAN₁.ne').symm
      _ ≤ Real.sqrt N * A N₁ := mul_le_mul_of_nonneg_right hs_ge hAN₁.le
      _ ≤ Real.sqrt N * A N :=
          mul_le_mul_of_nonneg_left (hA_mono hN_ge_N₁) (Real.sqrt_nonneg _)
  refine ⟨Nat.floor (heightLimit β x y * N), ?_⟩
  rw [mem_lltWindow_iff, abs_lt]
  have hfl_le : (Nat.floor (heightLimit β x y * N) : ℝ) ≤ heightLimit β x y * N :=
    Nat.floor_le (by positivity)
  have hfl_gt : heightLimit β x y * N - 1 < (Nat.floor (heightLimit β x y * N) : ℝ) := by
    linarith [Nat.lt_floor_add_one (heightLimit β x y * N)]
  exact ⟨by linarith, by linarith⟩

private lemma eventually_sqrt_mul_le_const_mul {A : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt N * A N ≤ c₀ * N := by
  have hrpow := tendsto_const_div_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 3)
  have hprod := hA_lim.mul hrpow
  rw [mul_zero] at hprod
  have hlim : Tendsto (fun N : ℕ ↦ A N / Real.sqrt N) atTop (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [Real.sqrt_eq_rpow, div_mul_div_comm, mul_one, ← Real.rpow_add hNpos]
    congr 2
    norm_num
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hc₀)] with N hN1 hlt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hle := (div_lt_iff₀ hspos).mp hlt
  calc
    Real.sqrt N * A N ≤ Real.sqrt N * (c₀ * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hle.le hspos.le
    _ = c₀ * (Real.sqrt N * Real.sqrt N) := by ring
    _ = c₀ * N := by rw [Real.mul_self_sqrt hNpos.le]

/-- Explicit pointwise-uniform relative error bound for the single-point local central limit
theorem over `lltWindow β x y A N` when $A_N$ is non-decreasing, eventually positive, and
satisfies $A_N / N^{1/6} \to 0$. -/
theorem exists_local_clt_uniform_bound {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) {A : ℕ → ℝ} (hA_pos : ∃ N, 0 < A N) (hA_mono : Monotone A)
    (hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ k ∈ lltWindow β x y A N,
      |sigmaN N β x y *
          (mallowsMeasure (1 - β / N) N).real
            {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} /
          gaussianPDFReal 0 1 (((k : ℝ) - heightLimit β x y * N) / sigmaN N β x y) - 1| ≤
        C * (A N ^ 3 / Real.sqrt N) := by
  obtain ⟨C₁, hC₁, c₀, hc₀, N₀, hlog_bnd⟩ :=
    exists_abs_log_mallowsMeasure_heightFun_div_gaussianPDFReal_le hβ hx hy
  obtain ⟨N₁, hAN₁⟩ := hA_pos
  set C₂ : ℝ := C₁ * (1 + (A N₁)⁻¹) ^ 3
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨Real.exp 1 * C₂, by positivity, ?_⟩
  have hrate0 := tendsto_cube_div_sqrt_of_tendsto_rpow_one_sixth hA_lim
  have hsmall : ∀ᶠ N : ℕ in atTop, C₂ * (A N ^ 3 / Real.sqrt N) < 1 := by
    have ht := hrate0.const_mul C₂
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (max (max 1 N₀) N₁),
    eventually_sqrt_mul_le_const_mul hc₀ hA_lim, hsmall] with N hN hwin_sub hlt1
  intro k hk_mem
  have hN1 : 1 ≤ N := ((le_max_left 1 N₀).trans (le_max_left _ _)).trans hN
  have hN₀ : N ≥ N₀ := ((le_max_right 1 N₀).trans (le_max_left _ _)).trans hN
  have hN_ge_N₁ : N₁ ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [mem_lltWindow_iff] at hk_mem
  have hk_macro : |(k : ℝ) - heightLimit β x y * N| ≤ c₀ * N := hk_mem.le.trans hwin_sub
  obtain ⟨hprob_pos, hlog⟩ := hlog_bnd N hN₀ k hk_macro
  set z : ℝ := ((k : ℝ) - heightLimit β x y * N) / sigmaN N β x y
  set R : ℝ := sigmaN N β x y *
    (mallowsMeasure (1 - β / N) N).real
      {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} /
    gaussianPDFReal 0 1 z
  have hR_pos : 0 < R :=
    div_pos (mul_pos (sigmaN_pos hN1 hβ) hprob_pos) (gaussianPDFReal_pos 0 1 z one_ne_zero)
  set ξ : ℝ := ((k : ℝ) - heightLimit β x y * N) / Real.sqrt N
  have hξ_lt : |ξ| < A N := by
    dsimp only [ξ]
    rw [abs_div, abs_of_pos hspos, div_lt_iff₀ hspos, mul_comm (A N)]
    exact hk_mem
  have h1_le_A : 1 ≤ (A N₁)⁻¹ * A N := by
    calc
      (1 : ℝ) = (A N₁)⁻¹ * A N₁ := (inv_mul_cancel₀ hAN₁.ne').symm
      _ ≤ (A N₁)⁻¹ * A N :=
          mul_le_mul_of_nonneg_left (hA_mono hN_ge_N₁) (inv_nonneg.mpr hAN₁.le)
  have hξ1_le : |ξ| + 1 ≤ (1 + (A N₁)⁻¹) * A N := by linarith
  have hcube_le : (|ξ| + 1) ^ 3 ≤ (1 + (A N₁)⁻¹) ^ 3 * A N ^ 3 :=
    (pow_le_pow_left₀ (by positivity) hξ1_le 3).trans_eq (mul_pow _ _ 3)
  have hlog_le : |Real.log R| ≤ C₂ * (A N ^ 3 / Real.sqrt N) := by
    calc
      |Real.log R| ≤ C₁ * ((|ξ| + 1) ^ 3 / Real.sqrt N) := hlog
      _ ≤ C₁ * (((1 + (A N₁)⁻¹) ^ 3 * A N ^ 3) / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcube_le hspos.le) hC₁.le
      _ = C₂ * (A N ^ 3 / Real.sqrt N) := by dsimp only [C₂]; ring
  have hlog_le1 : |Real.log R| ≤ 1 := hlog_le.trans hlt1.le
  rw [← Real.exp_log hR_pos]
  calc
    |Real.exp (Real.log R) - 1| ≤ Real.exp 1 * |Real.log R| :=
      abs_exp_sub_one_le_of_abs_le_one hlog_le1
    _ ≤ Real.exp 1 * (C₂ * (A N ^ 3 / Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos 1).le
    _ = (Real.exp 1 * C₂) * (A N ^ 3 / Real.sqrt N) := by ring

/-- Uniform single-point local central limit theorem for the Mallows height function: for
$\beta > 0$, $x, y \in (0, 1)$, and an eventually positive non-decreasing sequence $A_N$ with
$A_N / N^{1/6} \to 0$, the supremum of the relative Gaussian approximation error over
$|k - h_\beta(x, y) N| < \sqrt{N} A_N$ is $O(A_N^3 / \sqrt{N})$. -/
theorem local_clt_uniform {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) {A : ℕ → ℝ} (hA_pos : ∃ N, 0 < A N) (hA_mono : Monotone A)
    (hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0)) :
    (fun N : ℕ ↦
      sSup ((fun k : ℕ ↦
        |sigmaN N β x y *
            (mallowsMeasure (1 - β / N) N).real
              {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} /
            gaussianPDFReal 0 1 (((k : ℝ) - heightLimit β x y * N) / sigmaN N β x y) - 1|) ''
          lltWindow β x y A N)) =O[atTop]
      (fun N : ℕ ↦ A N ^ 3 / Real.sqrt N) := by
  obtain ⟨C, hC, hunif⟩ := exists_local_clt_uniform_bound hβ hx hy hA_pos hA_mono hA_lim
  obtain ⟨N₁, hAN₁⟩ := hA_pos
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop N₁,
    eventually_nonempty_lltWindow hβ hx hy ⟨N₁, hAN₁⟩ hA_mono, hunif] with N hN_ge_N₁ hne hN_bnd
  set f : ℕ → ℝ := fun k ↦
    |sigmaN N β x y *
        (mallowsMeasure (1 - β / N) N).real
          {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k} /
        gaussianPDFReal 0 1 (((k : ℝ) - heightLimit β x y * N) / sigmaN N β x y) - 1|
  set B : ℝ := C * (A N ^ 3 / Real.sqrt N)
  have hAN_pos : 0 < A N := hAN₁.trans_le (hA_mono hN_ge_N₁)
  have himg_ne : (f '' lltWindow β x y A N).Nonempty := hne.image f
  have hub : ∀ v ∈ f '' lltWindow β x y A N, v ≤ B := by
    rintro _ ⟨k, hk, rfl⟩
    exact hN_bnd k hk
  have hbdd : BddAbove (f '' lltWindow β x y A N) := ⟨B, hub⟩
  have hsup_le : sSup (f '' lltWindow β x y A N) ≤ B := csSup_le himg_ne hub
  obtain ⟨k₀, hk₀⟩ := hne
  have hsup_nn : 0 ≤ sSup (f '' lltWindow β x y A N) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨k₀, hk₀, rfl⟩)
  have hrhs_nn : 0 ≤ A N ^ 3 / Real.sqrt N := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nn, abs_of_nonneg hrhs_nn]
  exact hsup_le

end UniformLocalCLT

/-! ### Pointwise Single-Point Local Central Limit Theorem -/

section SinglePointLocalCLT

/-- Pointwise single-point local central limit theorem for the Mallows height function: for any
$\alpha \in \mathbb{R}$, $\beta > 0$, and $x, y \in (0, 1)$,
$$\lim_{N \to \infty} \frac{\sqrt{2 \pi N}}{\sigma_\beta(x, y)}
\mathcal{M}_N^{1 - \beta / N}\!\left(H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(w) =
\lfloor h_\beta(x, y) N + \alpha \sqrt{N} \rfloor\right) =
\exp\!\left(-\frac{\sigma_\beta(x, y)^2}{2} \alpha^2\right).$$ -/
theorem tendsto_local_clt_singlePoint (α : ℝ) {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun N : ℕ ↦
        (Real.sqrt (2 * Real.pi * N) / sigmaBeta β x y) *
          (mallowsMeasure (1 - β / N) N).real
            {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w =
              Nat.floor (heightLimit β x y * N + α * Real.sqrt N)})
      atTop (𝓝 (Real.exp (-(sigmaBeta β x y ^ 2 / 2) * α ^ 2))) := by
  let A : ℕ → ℝ := fun _ ↦ |α| + 2
  have hA_pos : ∃ N, 0 < A N := ⟨0, by dsimp only [A]; positivity⟩
  have hA_mono : Monotone A := monotone_const
  have hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) :=
    tendsto_const_div_rpow_atTop (|α| + 2) (by norm_num)
  obtain ⟨C, _, hunif⟩ := exists_local_clt_uniform_bound hβ hx hy hA_pos hA_mono hA_lim
  set h := heightLimit β x y
  set σ := sigmaBeta β x y
  have hh_pos : 0 < h := heightLimit_pos hβ hx hy
  have hσ_pos : 0 < σ := sigmaBeta_pos hβ hx hy
  let kN : ℕ → ℕ := fun N ↦ Nat.floor (h * N + α * Real.sqrt N)
  let zN : ℕ → ℝ := fun N ↦ ((kN N : ℝ) - h * N) / sigmaN N β x y
  have hk_fl : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ |(kN N : ℝ) - (h * N + α * Real.sqrt N)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil ((|α| / h) ^ 2)))] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hα_le : (|α| / h) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hs_ge : |α| / h ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hα_le
    have harg_nn : 0 ≤ h * N + α * Real.sqrt N := by
      have h1 : |α| * Real.sqrt N ≤ h * (Real.sqrt N * Real.sqrt N) :=
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hh_pos).mp hs_ge)
          (Real.sqrt_nonneg N)).trans_eq (by ring)
      rw [Real.mul_self_sqrt hNpos.le] at h1
      have h2 : -(α * Real.sqrt N) ≤ |α| * Real.sqrt N := by
        linarith [neg_abs_le (α * Real.sqrt N),
          show |α * Real.sqrt N| = |α| * Real.sqrt N by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)]]
      linarith
    have hfl_le : (kN N : ℝ) ≤ h * N + α * Real.sqrt N := Nat.floor_le harg_nn
    have hfl_gt : h * N + α * Real.sqrt N - 1 < (kN N : ℝ) := by
      linarith [Nat.lt_floor_add_one (h * N + α * Real.sqrt N)]
    exact ⟨hN1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hk_mem : ∀ᶠ N : ℕ in atTop, kN N ∈ lltWindow β x y A N := by
    filter_upwards [hk_fl] with N ⟨hN1, hfl⟩
    have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN1)
    have habs_α : |α * Real.sqrt N| = |α| * Real.sqrt N := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)]
    have hfl' := abs_le.mp hfl
    rw [mem_lltWindow_iff]
    dsimp only [A]
    rw [abs_lt]
    exact ⟨by linarith [neg_abs_le (α * Real.sqrt N), habs_α, hs_ge1, hfl'.1],
      by linarith [le_abs_self (α * Real.sqrt N), habs_α, hs_ge1, hfl'.2]⟩
  have hratio_tend : Tendsto (fun N : ℕ ↦
      sigmaN N β x y *
        (mallowsMeasure (1 - β / N) N).real
          {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = kN N} /
        gaussianPDFReal 0 1 (zN N)) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have hdom := (tendsto_cube_div_sqrt_of_tendsto_rpow_one_sixth hA_lim).const_mul C
    rw [mul_zero] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hunif, hk_mem] with N hN_bnd hk
    rw [Real.norm_eq_abs]
    exact hN_bnd (kN N) hk
  have hz_tend : Tendsto zN atTop (𝓝 (σ * α)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_const_div_sqrt_atTop σ)
    filter_upwards [hk_fl] with N ⟨hN1, hfl_abs⟩
    have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
    have hz_diff : zN N - σ * α =
        σ * ((kN N : ℝ) - (h * N + α * Real.sqrt N)) / Real.sqrt N := by
      dsimp only [zN, h, σ]
      rw [sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy]
      field_simp [hspos.ne', hσ_pos.ne']
      ring
    rw [Real.norm_eq_abs, hz_diff, abs_div, abs_mul, abs_of_pos hσ_pos, abs_of_pos hspos]
    calc
      σ * |(kN N : ℝ) - (h * N + α * Real.sqrt N)| / Real.sqrt N ≤ σ * 1 / Real.sqrt N := by
        gcongr
      _ = σ / Real.sqrt N := by ring
  have hcont_φ : Continuous (gaussianPDFReal 0 1) := by
    have hfun : gaussianPDFReal 0 1 =
        fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
      ext u; exact TauCeti.Probability.gaussianPDFReal_zero_one u
    rw [hfun]
    exact continuous_const.mul ((((continuous_id.pow 2).div_const 2).neg).rexp)
  have hφ_tend : Tendsto (fun N : ℕ ↦ gaussianPDFReal 0 1 (zN N)) atTop
      (𝓝 (gaussianPDFReal 0 1 (σ * α))) :=
    (hcont_φ.tendsto (σ * α)).comp hz_tend
  have hprod := (hratio_tend.mul hφ_tend).const_mul (Real.sqrt (2 * Real.pi))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hs2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
  have hlim_eq : Real.sqrt (2 * Real.pi) * (1 * gaussianPDFReal 0 1 (σ * α)) =
      Real.exp (-(σ ^ 2 / 2) * α ^ 2) := by
    rw [one_mul, TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc,
      mul_inv_cancel₀ hs2pi_pos.ne', one_mul]
    congr 1; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  have hφ_ne : (gaussianPDFReal 0 1 (zN N) : ℝ) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (zN N) one_ne_zero).ne'
  rw [div_mul_cancel₀ _ hφ_ne, sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy,
    Real.sqrt_mul h2pi_pos.le N]
  dsimp only [σ, kN, h]
  ring

end SinglePointLocalCLT

/-! ### Global Central Limit Theorem -/

section GlobalCLT

private lemma gaussianPDFReal_zero_one_le_one (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge1
  have hexp_le1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  exact (mul_le_mul hinv_le1 hexp_le1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

private lemma abs_deriv_gaussianPDFReal_zero_one_le_one (t : ℝ) :
    |-t * gaussianPDFReal 0 1 t| ≤ 1 := by
  rw [abs_mul, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge1
  have ht_le_exp : |t| ≤ Real.exp (t ^ 2 / 2) := by
    have hquad : |t| ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    exact hquad.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 2)])
  have ht_exp_le1 : |t| * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
    calc
      |t| * Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right ht_le_exp (Real.exp_pos _).le
      _ = Real.exp 0 := by rw [← Real.exp_add, add_neg_cancel]
      _ = 1 := Real.exp_zero
  calc
    |t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (|t| * Real.exp (-(t ^ 2 / 2))) := by ring
    _ ≤ 1 * 1 := mul_le_mul hinv_le1 ht_exp_le1 (by positivity) zero_le_one
    _ = 1 := one_mul 1

private lemma abs_gaussianPDFReal_zero_one_sub_le (u v : ℝ) :
    |gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 v| ≤ |u - v| := by
  have hd : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) univ t := fun t _ ↦ by
    have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    simp only [sub_zero, NNReal.coe_one, div_one] at h
    exact h.hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_gaussianPDFReal_zero_one_le_one t)
    convex_univ (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma mallowsMeasure_real_heightFun_Ioo_eq_sum_Ico {q : ℝ} (hq0 : 0 ≤ q)
    {N L K : ℕ} {a b h σ_N : ℝ} (hσ : 0 < σ_N) (hu_nn : 0 ≤ a * σ_N + h * N) :
    (mallowsMeasure q N).real
        {w | a < ((heightFun L K w : ℝ) - h * N) / σ_N ∧
          ((heightFun L K w : ℝ) - h * N) / σ_N < b} =
      ∑ k ∈ Finset.Ico (Nat.floor (a * σ_N + h * N) + 1) (Nat.ceil (b * σ_N + h * N)),
        (mallowsMeasure q N).real {w | heightFun L K w = k} := by
  classical
  set u := a * σ_N + h * N
  set v := b * σ_N + h * N
  set k₁ := Nat.floor u + 1
  set k₂ := Nat.ceil v
  let S : Set (Equiv.Perm (Fin N)) :=
    {w | a < ((heightFun L K w : ℝ) - h * N) / σ_N ∧
      ((heightFun L K w : ℝ) - h * N) / σ_N < b}
  have hmem_iff : ∀ k : ℕ, (a < ((k : ℝ) - h * N) / σ_N ∧ ((k : ℝ) - h * N) / σ_N < b) ↔
      k ∈ Finset.Ico k₁ k₂ := fun k ↦ by
    rw [lt_div_iff₀ hσ, div_lt_iff₀ hσ, Finset.mem_Ico]
    have hleft : a * σ_N < (k : ℝ) - h * N ↔ k₁ ≤ k := by
      constructor
      · intro hlt
        have hu_lt : u < (k : ℝ) := by dsimp only [u]; linarith
        by_contra hnot
        have hkle : k ≤ Nat.floor u := by dsimp only [k₁] at hnot; omega
        have : (k : ℝ) ≤ u := (Nat.cast_le.mpr hkle).trans (Nat.floor_le hu_nn)
        linarith
      · intro hkle
        have hfl_gt : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
        have hcast : (Nat.floor u : ℝ) + 1 ≤ k := by exact_mod_cast hkle
        dsimp only [u] at hfl_gt
        linarith
    have hright : (k : ℝ) - h * N < b * σ_N ↔ k < k₂ := by
      have hk_lt_v : (k : ℝ) - h * N < b * σ_N ↔ (k : ℝ) < v := by
        dsimp only [v]
        constructor
        · intro h1
          linarith
        · intro h1
          linarith
      rw [hk_lt_v]
      dsimp only [k₂]
      exact Nat.lt_ceil.symm
    exact and_congr hleft hright
  change (mallowsMeasure q N).real S = _
  rw [mallowsMeasure_real_set hq0 N S]
  have hbiUnion : Finset.univ.filter (· ∈ S) =
      (Finset.Ico k₁ k₂).biUnion
        (fun k ↦ Finset.univ.filter (fun w : Equiv.Perm (Fin N) ↦ heightFun L K w = k)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun hw ↦ ⟨heightFun L K w, (hmem_iff (heightFun L K w)).mp hw, rfl⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact (hmem_iff _).mpr hk
  rw [hbiUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    exact mallowsMeasure_real_set hq0 N {w | heightFun L K w = k}
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (hwi.symm.trans hwj)

/-- Global central limit theorem for the single-point height function of the Mallows measure: for
$\beta > 0$, $x, y \in (0, 1)$, and $a < b$,
$$\lim_{N \to \infty} \mathcal{M}_N^{1 - \beta / N}\!\left(
a < \frac{H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(w) - h_\beta(x, y) N}
{\sigma_{N, \beta}(x, y)} < b\right) = \int_a^b \mathcal{N}(\alpha)\,d\alpha.$$ -/
theorem tendsto_global_clt {β x y a b : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hab : a < b) :
    Tendsto
      (fun N : ℕ ↦
        (mallowsMeasure (1 - β / N) N).real
          {w | a < ((heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) -
              heightLimit β x y * N) / sigmaN N β x y ∧
            ((heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) -
              heightLimit β x y * N) / sigmaN N β x y < b})
      atTop (𝓝 (∫ α in a..b, gaussianPDFReal 0 1 α)) := by
  set h := heightLimit β x y
  set σ := sigmaBeta β x y
  set φ := gaussianPDFReal 0 1
  have hh_pos : 0 < h := heightLimit_pos hβ hx hy
  have hσ_pos : 0 < σ := sigmaBeta_pos hβ hx hy
  let M : ℝ := max |a| |b|
  let A : ℕ → ℝ := fun _ ↦ M / σ + 2
  have hA_pos : ∃ N, 0 < A N := ⟨0, by
    dsimp only [A, M]
    have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    positivity⟩
  have hA_mono : Monotone A := monotone_const
  have hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) :=
    tendsto_const_div_rpow_atTop (M / σ + 2) (by norm_num)
  obtain ⟨C, hC, hunif⟩ := exists_local_clt_uniform_bound hβ hx hy hA_pos hA_mono hA_lim
  have hcont_φ : Continuous φ := by
    have hfun : φ = fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
      ext u; exact TauCeti.Probability.gaussianPDFReal_zero_one u
    rw [hfun]
    exact continuous_const.mul ((((continuous_id.pow 2).div_const 2).neg).rexp)
  have hinv_sqrt := tendsto_const_div_sqrt_atTop 1
  have hσN_inv_tend : Tendsto (fun N : ℕ ↦ (sigmaN N β x y)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_const_div_sqrt_atTop σ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    rw [sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy, inv_div]
  rw [← tendsto_sub_nhds_zero_iff]
  let errDom : ℕ → ℝ := fun N ↦
    C * (M / σ + 2) ^ 3 * (b - a + (sigmaN N β x y)⁻¹) * (1 / Real.sqrt N) +
      (b - a + 2) * (sigmaN N β x y)⁻¹ + (sigmaN N β x y)⁻¹ ^ 2
  have herr_tend : Tendsto errDom atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ ↦
        C * (M / σ + 2) ^ 3 * (b - a + (sigmaN N β x y)⁻¹) * (1 / Real.sqrt N)) atTop (𝓝 0) := by
      have ha1 := (hσN_inv_tend.const_add (b - a)).const_mul (C * (M / σ + 2) ^ 3)
      simpa using ha1.mul hinv_sqrt
    have ht2 : Tendsto (fun N : ℕ ↦ (b - a + 2) * (sigmaN N β x y)⁻¹) atTop (𝓝 0) := by
      simpa using hσN_inv_tend.const_mul (b - a + 2)
    have ht3 : Tendsto (fun N : ℕ ↦ (sigmaN N β x y)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using hσN_inv_tend.pow 2
    simpa only [errDom, add_zero] using (ht1.add ht2).add ht3
  refine squeeze_zero_norm' ?_ herr_tend
  have hev_u : ∀ᶠ N : ℕ in atTop, 1 ≤ a * sigmaN N β x y + h * N := by
    have hlim : Tendsto (fun N : ℕ ↦ (a * sigmaN N β x y + h * N) / N) atTop (𝓝 h) := by
      have ha1 : Tendsto (fun N : ℕ ↦ (a / σ) * (1 / Real.sqrt N) + h) atTop (𝓝 h) := by
        simpa using (hinv_sqrt.const_mul (a / σ)).add_const h
      refine ha1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      set s := Real.sqrt N
      have hspos : 0 < s := Real.sqrt_pos.mpr hNpos
      have hsq : s ^ 2 = N := Real.sq_sqrt hNpos.le
      rw [sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy]
      change a / σ * (1 / s) + h = (a * (s / σ) + h * N) / N
      rw [← hsq]
      have hs_ne : s ≠ 0 := hspos.ne'
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      generalize s = s₀ at hs_ne ⊢
      field_simp [hs_ne, hσ_ne]
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 / h))),
      hlim.eventually (Ioi_mem_nhds (by linarith : h / 2 < h))] with N hN hgt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
    have h2h : 2 / h ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have h1 : (h / 2) * N < a * sigmaN N β x y + h * N := (lt_div_iff₀ hNpos).mp hgt
    have h2 : 1 ≤ (h / 2) * N := by
      rw [← div_le_iff₀' (by positivity : 0 < h / 2)]
      linarith [show 1 / (h / 2) = 2 / h by ring]
    linarith
  have hev_gap : ∀ᶠ N : ℕ in atTop, 1 < (b - a) * sigmaN N β x y := by
    have hba : 0 < b - a := sub_pos.mpr hab
    filter_upwards [eventually_ge_atTop 1,
      hσN_inv_tend.eventually (Iio_mem_nhds hba)] with N hN1 hlt
    have := (inv_lt_iff_one_lt_mul₀' (sigmaN_pos hN1 hβ)).mp hlt
    linarith
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hunif, hev_u, hev_gap]
    with N hN hN_bnd hu_ge1 hgap
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hq0 : 0 ≤ 1 - β / N := by rw [sub_nonneg, div_le_one hNpos]; linarith
  set σN := sigmaN N β x y
  have hσN_pos : 0 < σN := sigmaN_pos hN1 hβ
  set u := a * σN + h * N
  set v := b * σN + h * N
  have hu_nn : 0 ≤ u := by linarith
  have hv_pos : 0 < v := by dsimp only [u, v] at hu_ge1 hgap ⊢; linarith
  set k₁ := Nat.floor u + 1
  set k₂ := Nat.ceil v
  have hk1_gt : u < (k₁ : ℝ) := by dsimp only [k₁]; push_cast; exact Nat.lt_floor_add_one u
  have hk1_le : (k₁ : ℝ) ≤ u + 1 := by dsimp only [k₁]; push_cast; linarith [Nat.floor_le hu_nn]
  have hk2_ge : v ≤ (k₂ : ℝ) := Nat.le_ceil v
  have hk2_lt : (k₂ : ℝ) < v + 1 := Nat.ceil_lt_add_one hv_pos.le
  have hk12 : k₁ ≤ k₂ :=
    (Nat.cast_lt.mp (by dsimp only [u, v] at hk1_le hk2_ge hgap; linarith : (k₁ : ℝ) < k₂)).le
  have hcard_le : ((Finset.Ico k₁ k₂).card : ℝ) ≤ (b - a) * σN + 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hk12]
    dsimp only [u, v] at hk1_gt hk2_lt; linarith
  let z : ℕ → ℝ := fun k ↦ ((k : ℝ) - h * N) / σN
  let P : ℕ → ℝ := fun k ↦
    (mallowsMeasure (1 - β / N) N).real
      {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = k}
  rw [mallowsMeasure_real_heightFun_Ioo_eq_sum_Ico hq0 hσN_pos hu_nn]
  have hllt_sum : |∑ k ∈ Finset.Ico k₁ k₂, P k - ∑ k ∈ Finset.Ico k₁ k₂, σN⁻¹ * φ (z k)| ≤
      C * (M / σ + 2) ^ 3 * (b - a + σN⁻¹) * (1 / Real.sqrt N) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico k₁ k₂,
        |P k - σN⁻¹ * φ (z k)| ≤ C * ((M / σ + 2) ^ 3 / Real.sqrt N) * σN⁻¹ := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_gt : u < (k : ℝ) := hk1_gt.trans_le (Nat.cast_le.mpr hk.1)
      have hk_lt : (k : ℝ) < v := Nat.lt_ceil.mp hk.2
      have hk_win : k ∈ lltWindow β x y A N := by
        rw [mem_lltWindow_iff]
        have habs_le : |(k : ℝ) - h * N| ≤ M * σN := by
          rw [abs_le]
          have ha_le : -M ≤ a := neg_le_of_abs_le (le_max_left |a| |b|)
          have hb_le : b ≤ M := le_of_abs_le (le_max_right |a| |b|)
          dsimp only [u, v] at hk_gt hk_lt
          exact ⟨by nlinarith, by nlinarith⟩
        have hM_eq : M * σN = Real.sqrt N * (M / σ) := by
          dsimp only [σN, σ]; rw [sigmaN_eq_sqrt_div_sigmaBeta N hβ hx hy]; ring
        dsimp only [A]; linarith [habs_le, hM_eq, hspos]
      have hbnd := hN_bnd k hk_win
      dsimp only [A] at hbnd
      have hφ_pos : 0 < φ (z k) := gaussianPDFReal_pos 0 1 (z k) one_ne_zero
      have hφ_le1 : φ (z k) ≤ 1 := gaussianPDFReal_zero_one_le_one (z k)
      have hfac : P k - σN⁻¹ * φ (z k) = (σN * P k / φ (z k) - 1) * (σN⁻¹ * φ (z k)) := by
        field_simp [hσN_pos.ne', hφ_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hσN_pos) hφ_pos)]
      calc
        |σN * P k / φ (z k) - 1| * (σN⁻¹ * φ (z k))
            ≤ (C * ((M / σ + 2) ^ 3 / Real.sqrt N)) * (σN⁻¹ * 1) :=
          mul_le_mul hbnd (mul_le_mul_of_nonneg_left hφ_le1 (inv_nonneg.mpr hσN_pos.le))
            (by positivity) (by positivity)
        _ = C * ((M / σ + 2) ^ 3 / Real.sqrt N) * σN⁻¹ := by ring
    calc
      ∑ k ∈ Finset.Ico k₁ k₂, |P k - σN⁻¹ * φ (z k)|
          ≤ ∑ _k ∈ Finset.Ico k₁ k₂, C * ((M / σ + 2) ^ 3 / Real.sqrt N) * σN⁻¹ :=
        Finset.sum_le_sum hterm
      _ = ((Finset.Ico k₁ k₂).card : ℝ) * (C * ((M / σ + 2) ^ 3 / Real.sqrt N) * σN⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b - a) * σN + 1) * (C * ((M / σ + 2) ^ 3 / Real.sqrt N) * σN⁻¹) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C * (M / σ + 2) ^ 3 * (b - a + σN⁻¹) * (1 / Real.sqrt N) := by
        field_simp [hσN_pos.ne', hspos.ne']
  have hriem_adj : |∑ k ∈ Finset.Ico k₁ k₂, σN⁻¹ * φ (z k) - ∫ α in z k₁..z k₂, φ α| ≤
      (b - a) * σN⁻¹ + σN⁻¹ ^ 2 := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico hk12
      (a := z) (f := φ) (μ := volume) fun k _ ↦ hcont_φ.intervalIntegrable _ _
    rw [← hadj, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ k ∈ Finset.Ico k₁ k₂,
        |σN⁻¹ * φ (z k) - ∫ α in z k..z (k + 1), φ α| ≤ σN⁻¹ ^ 2 := by
      intro k _
      have hz_step : z (k + 1) - z k = σN⁻¹ := by
        dsimp only [z]; push_cast; field_simp [hσN_pos.ne']; ring
      have hz_le : z k ≤ z (k + 1) := by linarith [inv_pos.mpr hσN_pos]
      have hconst_int : σN⁻¹ * φ (z k) = ∫ _α in z k..z (k + 1), φ (z k) := by
        rw [intervalIntegral.integral_const, hz_step, smul_eq_mul]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_φ.intervalIntegrable _ _)]
      refine (intervalIntegral.abs_integral_le_integral_abs hz_le).trans ?_
      have hf_cont : Continuous (fun α ↦ |φ (z k) - φ α|) :=
        (continuous_const.sub hcont_φ).abs
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hz_le
        (hf_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (g := fun _ ↦ σN⁻¹) fun α hα ↦ by
          calc
            |φ (z k) - φ α| ≤ |z k - α| := abs_gaussianPDFReal_zero_one_sub_le (z k) α
            _ = α - z k := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα.1)]
            _ ≤ z (k + 1) - z k := sub_le_sub_right hα.2 (z k)
            _ = σN⁻¹ := hz_step
      simpa only [intervalIntegral.integral_const, hz_step, smul_eq_mul, sq] using hmono
    calc
      ∑ k ∈ Finset.Ico k₁ k₂, |σN⁻¹ * φ (z k) - ∫ α in z k..z (k + 1), φ α|
          ≤ ∑ _k ∈ Finset.Ico k₁ k₂, σN⁻¹ ^ 2 := Finset.sum_le_sum hstep
      _ = ((Finset.Ico k₁ k₂).card : ℝ) * σN⁻¹ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b - a) * σN + 1) * σN⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      _ = (b - a) * σN⁻¹ + σN⁻¹ ^ 2 := by field_simp [hσN_pos.ne']
  have hsliver : |(∫ α in z k₁..z k₂, φ α) - ∫ α in a..b, φ α| ≤ 2 * σN⁻¹ := by
    have hzk1_ge : a ≤ z k₁ := (le_div_iff₀ hσN_pos).mpr (by dsimp only [u] at hk1_gt; linarith)
    have hzk1_le : z k₁ ≤ a + σN⁻¹ := (div_le_iff₀ hσN_pos).mpr (by
      have h1 : (a + σN⁻¹) * σN = a * σN + 1 := by field_simp [hσN_pos.ne']
      dsimp only [u] at hk1_le; linarith)
    have hzk2_ge : b ≤ z k₂ := (le_div_iff₀ hσN_pos).mpr (by dsimp only [v] at hk2_ge; linarith)
    have hzk2_le : z k₂ ≤ b + σN⁻¹ := (div_le_iff₀ hσN_pos).mpr (by
      have h1 : (b + σN⁻¹) * σN = b * σN + 1 := by field_simp [hσN_pos.ne']
      dsimp only [v] at hk2_lt; linarith)
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_φ.intervalIntegrable a (z k₁)) (hcont_φ.intervalIntegrable (z k₁) (z k₂))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_φ.intervalIntegrable a b) (hcont_φ.intervalIntegrable b (z k₂))
    have hsplit : (∫ α in z k₁..z k₂, φ α) - ∫ α in a..b, φ α =
        (∫ α in b..z k₂, φ α) - ∫ α in a..z k₁, φ α := by linarith
    have hb_int : |∫ α in b..z k₂, φ α| ≤ σN⁻¹ := by
      refine (intervalIntegral.abs_integral_le_integral_abs hzk2_ge).trans ?_
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hzk2_ge
        (hcont_φ.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (g := fun _ ↦ (1 : ℝ))
        fun α _ ↦ (abs_of_nonneg (gaussianPDFReal_nonneg 0 1 α)).trans_le
          (gaussianPDFReal_zero_one_le_one α)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
      linarith
    have ha_int : |∫ α in a..z k₁, φ α| ≤ σN⁻¹ := by
      refine (intervalIntegral.abs_integral_le_integral_abs hzk1_ge).trans ?_
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hzk1_ge
        (hcont_φ.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (g := fun _ ↦ (1 : ℝ))
        fun α _ ↦ (abs_of_nonneg (gaussianPDFReal_nonneg 0 1 α)).trans_le
          (gaussianPDFReal_zero_one_le_one α)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
      linarith
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs]
  have htri3 := le_trans
    (abs_sub_le (∑ k ∈ Finset.Ico k₁ k₂, P k) (∑ k ∈ Finset.Ico k₁ k₂, σN⁻¹ * φ (z k))
      (∫ α in a..b, φ α))
    (add_le_add le_rfl
      (abs_sub_le (∑ k ∈ Finset.Ico k₁ k₂, σN⁻¹ * φ (z k)) (∫ α in z k₁..z k₂, φ α)
        (∫ α in a..b, φ α)))
  dsimp only [errDom, P, φ, σN] at htri3 hllt_sum hriem_adj hsliver ⊢
  linarith

/-- Concrete growing-window non-vacuity witness for Theorem 4.11 (`local_clt_uniform`) at
$\beta = 1$, $x = y = 1 / 2$, and $A_N = (N + 1)^{1/12} \to \infty$. -/
theorem local_clt_uniform_nonvacuous_growing :
    let A : ℕ → ℝ := fun N ↦ (N + 1 : ℝ) ^ ((1 : ℝ) / 12)
    Tendsto A atTop atTop ∧ Monotone A ∧
      Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) ∧
      (fun N : ℕ ↦ sSup ((fun k : ℕ ↦
        |sigmaN N 1 (1 / 2) (1 / 2) *
            (mallowsMeasure (1 - 1 / (N : ℝ)) N).real
              {w | heightFun (Nat.floor ((1 / 2 : ℝ) * N))
                (Nat.floor ((1 / 2 : ℝ) * N)) w = k} /
            gaussianPDFReal 0 1
              (((k : ℝ) - heightLimit 1 (1 / 2) (1 / 2) * N) / sigmaN N 1 (1 / 2) (1 / 2)) -
          1|) '' lltWindow 1 (1 / 2) (1 / 2) A N)) =O[atTop]
        (fun N : ℕ ↦ A N ^ 3 / Real.sqrt N) := by
  intro A
  have htop : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmono : Monotone A := fun m n hmn ↦
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) (by norm_num)
  have hlim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 12))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hAN_le : A N ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h2N : (N + 1 : ℝ) ≤ 2 * N := by linarith
      calc
        A N ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow (by positivity) h2N (by norm_num)
        _ = 2 ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) :=
          Real.mul_rpow two_pos.le hNpos.le
        _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 12) :=
          mul_le_mul_of_nonneg_right
            (by calc
              (2 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      A N / (N : ℝ) ^ ((1 : ℝ) / 6)
          ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 12)) / (N : ℝ) ^ ((1 : ℝ) / 6) :=
        div_le_div_of_nonneg_right hAN_le (by positivity)
      _ = 2 / (N : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [mul_div_assoc, ← Real.rpow_sub hNpos,
          show (1 : ℝ) / 12 - 1 / 6 = -(1 / 12 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
          ← div_eq_mul_inv]
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA0 : ∃ N, 0 < A N := ⟨0, Real.rpow_pos_of_pos (by positivity) _⟩
  have hO := local_clt_uniform zero_lt_one hx hx hA0 hmono hlim
  exact ⟨htop, hmono, hlim, by simpa only [one_div] using hO⟩

end GlobalCLT

end Papers.arxiv_2409_10415
