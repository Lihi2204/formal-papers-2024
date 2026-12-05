module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_18774.FspdaSaConvergence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Post-Transient Linear Speedup, Deterministic, and Polyak–Łojasiewicz Rates for `FSPDA-SA`

This module derives the explicit asymptotic and non-asymptotic convergence rate corollaries for
`FSPDA-SA` (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms,
with pure universal numeric constants pulled outside all problem-instance quantifiers:
1. The transient time expression `fspdaSaTransientTime`.
2. The post-transient $\mathcal{O}(\bar{\sigma}/\sqrt{nT})$ linear-speedup gradient rate and
   simultaneous $\mathcal{O}(n^2 (\sigma_A + 1)^2 \rho_{\max}^2 / (\rho_{\min}^2 T))$ consensus
   rate (`fspdaSa_linear_speedup_rate`).
3. The deterministic-gradient ($\bar{\sigma}^2 = 0$) $\mathcal{O}((1 + \sigma_A)^4 \sqrt{n}/T)$
   rate (`fspdaSa_deterministic_rate`).
4. The Polyak–Łojasiewicz deterministic geometric rate (`fspdaSa_pl_deterministic_rate`) and
   stochastic $\mathcal{O}((L + n^2)\bar{\sigma}^2 \ln T / (\mu^2 n T))$ rate
   (`fspdaSa_pl_stochastic_rate`).

## Main declarations

- `fspdaSaTransientTime`, `fspdaSaTransientTime_def`.
- `fspdaSa_linear_speedup_rate`.
- `fspdaSa_deterministic_rate`.
- `fspdaSa_pl_deterministic_rate`, `fspdaSa_pl_stochastic_rate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 3 (`\label{eq:crude_bound}`, lines 553–562, and `\label{cor:pl_main}`, lines 585–593)
  and Appendix B (`\label{app:detail_analysis}`, lines 1205–1246):
  `fspdaSaTransientTime`, `fspdaSa_linear_speedup_rate`, `fspdaSa_deterministic_rate`,
  `fspdaSa_pl_deterministic_rate`, `fspdaSa_pl_stochastic_rate`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Transient Time Threshold and Analytic Rate Helpers -/

/-- Post-transient iteration threshold expression $T_{\mathrm{trans}}$ from Appendix B
(`\label{app:detail_analysis}`, line 1228) of `arXiv:2410.18774`:
$$\frac{\sigma_A^4}{\rho_{\min}^4} \cdot \max\left\{n^6 \rho_{\max}^2,\;
  \min\left\{\frac{\bar{\rho}_{\max}^4 \rho_{\max}^6}{n \bar{\sigma}^2 \rho_{\min}^3},\;
  \frac{n^{5/2} \bar{\rho}_{\max}^2 \rho_{\max}^4}{\bar{\sigma}^2 \rho_{\min}^2}\right\}\right\}.$$
-/
def fspdaSaTransientTime (n : ℕ) (ρ_min ρ_max bar_ρ_max σ_A sigavg : ℝ) : ℝ :=
  (σ_A ^ 4 / ρ_min ^ 4) *
    max ((n : ℝ) ^ 6 * ρ_max ^ 2)
      (min (bar_ρ_max ^ 4 * ρ_max ^ 6 / ((n : ℝ) * sigavg * ρ_min ^ 3))
        ((n : ℝ) ^ (5 / 2 : ℝ) * bar_ρ_max ^ 2 * ρ_max ^ 4 / (sigavg * ρ_min ^ 2)))

/-- Definitional unfolding of `fspdaSaTransientTime`. -/
theorem fspdaSaTransientTime_def (n : ℕ) (ρ_min ρ_max bar_ρ_max σ_A sigavg : ℝ) :
    fspdaSaTransientTime n ρ_min ρ_max bar_ρ_max σ_A sigavg =
      (σ_A ^ 4 / ρ_min ^ 4) *
        max ((n : ℝ) ^ 6 * ρ_max ^ 2)
          (min (bar_ρ_max ^ 4 * ρ_max ^ 6 / ((n : ℝ) * sigavg * ρ_min ^ 3))
            ((n : ℝ) ^ (5 / 2 : ℝ) * bar_ρ_max ^ 2 * ρ_max ^ 4 / (sigavg * ρ_min ^ 2))) := rfl

private theorem rpow_le_self_add_one {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    x ^ r ≤ x + 1 := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hr0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hr1).trans
      (by rw [Real.rpow_one]; linarith)

private theorem sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hx]⟩

private theorem inv_min_le {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hB : 0 < B)
    (hxB : x⁻¹ ≤ B) (hyB : y⁻¹ ≤ B) : (min x y)⁻¹ ≤ B := by
  rw [inv_le_comm₀ (lt_min hx hy) hB]
  exact le_min ((inv_le_comm₀ hx hB).mp hxB) ((inv_le_comm₀ hy hB).mp hyB)

private theorem gammaMax_le_one {ρ_min ρ_max σ_A : ℝ} (hσA : 0 ≤ σ_A) :
    fspdaSaGammaMax ρ_min ρ_max σ_A ≤ 1 := by
  rw [fspdaSaGammaMax_def]
  exact (min_le_right _ _).trans
    ((min_le_right _ _).trans (div_le_one_of_le₀ (by linarith) (by linarith)))

private theorem etaMax_le_quarter {ρ_min ρ_max bar_ρ_max γ : ℝ} :
    fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ ≤ 1 / 4 := by
  rw [fspdaSaEtaMax_def]
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)

private theorem alphaMax_le_eta {n : ℕ} {L ρ_min a η γ : ℝ} (hη : 0 ≤ η) :
    fspdaSaAlphaMax n L ρ_min a 8 η γ ≤ η := by
  rw [fspdaSaAlphaMax_def]
  have h1 : 2 * η / (3 * 8) ≤ η := by linarith only [hη]
  exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans h1))

private theorem etaMax_mul_rho_max_le {ρ_min ρ_max : ℝ} (bar_ρ_max σ_A : ℝ)
    (hρ : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
    64 * ρ_max * η ≤ 2 := by
  intro γ η
  have hrmax : 0 < ρ_max := lt_of_lt_of_le hρ hρ_le
  have hγ_le : γ ≤ ρ_min / ρ_max ^ 2 := by
    dsimp only [γ]; rw [fspdaSaGammaMax_def]; exact min_le_left _ _
  have hη_le : η ≤ γ * ρ_min / (24 * 8 * ρ_max) := by
    dsimp only [η]; rw [fspdaSaEtaMax_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : 64 * ρ_max * η ≤ γ * ρ_min / 3 :=
    (mul_le_mul_of_nonneg_left hη_le (by positivity)).trans_eq
      (by field_simp [hrmax.ne']; ring)
  have h2 : γ * ρ_min ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hγ_le hρ.le
    have hsq : ρ_min * ρ_min ≤ ρ_max ^ 2 := by nlinarith only [hρ, hρ_le]
    have hd : (ρ_min / ρ_max ^ 2) * ρ_min ≤ 1 := by
      rw [show (ρ_min / ρ_max ^ 2) * ρ_min = (ρ_min * ρ_min) / ρ_max ^ 2 by ring,
        div_le_one (sq_pos_of_pos hrmax)]
      exact hsq
    exact hm.trans hd
  linarith only [h1, h2]

private theorem gammaMax_inv_le {ρ_min ρ_max σ_A : ℝ}
    (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hσA : 0 ≤ σ_A) :
    (fspdaSaGammaMax ρ_min ρ_max σ_A)⁻¹ ≤
      2 * (σ_A + 1) ^ 2 * (ρ_max ^ 2 / ρ_min + 1 / ρ_min + 1) := by
  let G0 := ρ_max ^ 2 / ρ_min + 1 / ρ_min + 1
  let B := 2 * (σ_A + 1) ^ 2 * G0
  have hs1 : 1 ≤ σ_A + 1 := by linarith
  have hs2 : 1 ≤ (σ_A + 1) ^ 2 := one_le_pow₀ hs1
  have hG0 : 1 ≤ G0 := by
    dsimp only [G0]; linarith [show 0 ≤ ρ_max ^ 2 / ρ_min + 1 / ρ_min by positivity]
  have hB : 0 < B := by dsimp only [B, G0]; positivity
  rw [fspdaSaGammaMax_def]
  refine inv_min_le (by positivity) (lt_min (by positivity) (by positivity)) hB ?_
    (inv_min_le (by positivity) (by positivity) hB ?_ ?_)
  · rw [inv_div]
    have hm := mul_le_mul (by linarith : (1 : ℝ) ≤ 2 * (σ_A + 1) ^ 2)
      (by dsimp only [G0]; linarith [show 0 ≤ 1 / ρ_min + 1 by positivity] :
        ρ_max ^ 2 / ρ_min ≤ G0)
      (by positivity) (by positivity)
    linarith only [hm]
  · rw [inv_div]
    have hm := mul_le_mul (by nlinarith only [hσA] : 2 * σ_A ^ 2 + 1 ≤ 2 * (σ_A + 1) ^ 2)
      (by dsimp only [G0]; linarith [show 0 ≤ ρ_max ^ 2 / ρ_min + 1 by positivity] :
        1 / ρ_min ≤ G0)
      (by positivity) (by positivity)
    linarith only [hm, show (2 * σ_A ^ 2 + 1) / ρ_min = (2 * σ_A ^ 2 + 1) * (1 / ρ_min) by ring]
  · rw [inv_div, div_one]
    have hm := mul_le_mul_of_nonneg_left hG0 (by positivity : 0 ≤ 2 * (σ_A + 1) ^ 2)
    nlinarith only [hm, hs1, hs2]

private theorem inv_gammaMax_mul_rho_min_le {ρ_min ρ_max σ_A : ℝ}
    (hρ : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hσA : 0 ≤ σ_A) :
    (fspdaSaGammaMax ρ_min ρ_max σ_A * ρ_min)⁻¹ ≤
      2 * (ρ_max ^ 2 + (σ_A + 1) ^ 2 + (σ_A + 1) * ρ_max) / ρ_min ^ 2 := by
  have hrmax : 0 < ρ_max := lt_of_lt_of_le hρ hρ_le
  have hγ := fspdaSaGammaMax_pos hρ hrmax hσA
  let N := ρ_max ^ 2 + (σ_A + 1) ^ 2 + (σ_A + 1) * ρ_max
  have hN : 0 < N := by dsimp only [N]; positivity
  have hγ_inv : (fspdaSaGammaMax ρ_min ρ_max σ_A)⁻¹ ≤ 2 * N / ρ_min := by
    rw [fspdaSaGammaMax_def]
    refine inv_min_le (by positivity) (lt_min (by positivity) (by positivity)) (by positivity) ?_
      (inv_min_le (by positivity) (by positivity) (by positivity) ?_ ?_)
    · rw [inv_div]; refine div_le_div_of_nonneg_right ?_ hρ.le
      dsimp only [N]
      linarith [show 0 ≤ (σ_A + 1) ^ 2 + (σ_A + 1) * ρ_max by positivity, sq_nonneg ρ_max]
    · rw [inv_div]; refine div_le_div_of_nonneg_right ?_ hρ.le
      dsimp only [N]
      nlinarith [hσA, sq_nonneg ρ_max, mul_nonneg (by linarith : 0 ≤ σ_A + 1) hrmax.le]
    · rw [inv_div, div_one, le_div_iff₀ hρ]; dsimp only [N]
      nlinarith [sq_nonneg ρ_max, sq_nonneg (σ_A + 1),
        mul_le_mul_of_nonneg_left hρ_le (by linarith : 0 ≤ σ_A + 1)]
  rw [mul_inv, mul_comm]
  calc ρ_min⁻¹ * (fspdaSaGammaMax ρ_min ρ_max σ_A)⁻¹
      ≤ ρ_min⁻¹ * (2 * N / ρ_min) := mul_le_mul_of_nonneg_left hγ_inv (inv_nonneg.mpr hρ.le)
    _ = 2 * N / ρ_min ^ 2 := by field_simp [hρ.ne']

private theorem etaMax_inv_le {ρ_min ρ_max bar_ρ_max σ_A : ℝ}
    (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max) (hσA : 0 ≤ σ_A) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let G0 := ρ_max ^ 2 / ρ_min + 1 / ρ_min + 1
    let H0 := 1 + G0 + ρ_max + bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 +
      bar_ρ_max ^ 2 / ρ_min + ρ_max * G0 / ρ_min
    (fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ)⁻¹ ≤ 1024 * (σ_A + 1) ^ 2 * H0 := by
  intro γ G0 H0
  have hγ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hγ_inv := gammaMax_inv_le hρ hrmax hσA
  have hs2 : 1 ≤ (σ_A + 1) ^ 2 := one_le_pow₀ (by linarith)
  let B := 1024 * (σ_A + 1) ^ 2 * H0
  have hB : 0 < B := by dsimp only [B, H0, G0]; positivity
  have hnn_rest : 0 ≤ G0 ∧ 0 ≤ ρ_max ∧ 0 ≤ bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 ∧
      0 ≤ bar_ρ_max ^ 2 / ρ_min ∧ 0 ≤ ρ_max * G0 / ρ_min := by
    dsimp only [G0]; refine ⟨by positivity, hrmax.le, by positivity, by positivity, by positivity⟩
  have hterm : ∀ (C X : ℝ), 0 ≤ C → C ≤ 1024 → 0 ≤ X → X ≤ H0 → C * X * (σ_A + 1) ^ 2 ≤ B :=
    fun C X hC0 hC hX0 hX ↦ by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hC hX hX0 (by norm_num))
        (sq_nonneg (σ_A + 1))
      exact hm.trans_eq (by dsimp only [B]; ring)
  have h_leH : 1 ≤ H0 ∧ G0 ≤ H0 ∧ ρ_max ≤ H0 ∧ bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 ≤ H0 ∧
      bar_ρ_max ^ 2 / ρ_min ≤ H0 ∧ ρ_max * G0 / ρ_min ≤ H0 := by
    dsimp only [H0]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hnn_rest.1, hnn_rest.2.1,
      hnn_rest.2.2.1, hnn_rest.2.2.2.1, hnn_rest.2.2.2.2]
  rw [fspdaSaEtaMax_def]
  refine inv_min_le (lt_min (by positivity) (lt_min hγ (by positivity)))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))) hB ?_ ?_
  · refine inv_min_le (by positivity) (lt_min hγ (by positivity)) hB ?_
      (inv_min_le hγ (by positivity) hB ?_ ?_)
    · rw [inv_div]
      exact (by linarith [hs2] : (8 : ℝ) / 2 ≤ 4 * 1 * (σ_A + 1) ^ 2).trans
        (hterm 4 1 (by norm_num) (by norm_num) zero_le_one h_leH.1)
    · calc γ⁻¹ ≤ 2 * (σ_A + 1) ^ 2 * G0 := hγ_inv
        _ = 2 * G0 * (σ_A + 1) ^ 2 := by ring
        _ ≤ B := hterm 2 G0 (by norm_num) (by norm_num) hnn_rest.1 h_leH.2.1
    · rw [inv_div]
      have h3 : (8 : ℝ) ^ 2 * ρ_max / 4 ≤ 16 * ρ_max * (σ_A + 1) ^ 2 := by
        have hm := le_mul_of_one_le_right (by positivity : 0 ≤ 16 * ρ_max) hs2
        linarith only [hm]
      exact h3.trans (hterm 16 ρ_max (by norm_num) (by norm_num) hnn_rest.2.1 h_leH.2.2.1)
  · refine inv_min_le (by positivity) (lt_min (by positivity) (by positivity)) hB ?_
      (inv_min_le (by positivity) (by positivity) hB ?_ ?_)
    · rw [inv_div]
      calc 64 * bar_ρ_max ^ 2 / (γ * ρ_min ^ 2) = 64 * bar_ρ_max ^ 2 / ρ_min ^ 2 * γ⁻¹ := by ring
        _ ≤ 64 * bar_ρ_max ^ 2 / ρ_min ^ 2 * (2 * (σ_A + 1) ^ 2 * G0) :=
            mul_le_mul_of_nonneg_left hγ_inv (by positivity)
        _ = 128 * (bar_ρ_max ^ 2 * G0 / ρ_min ^ 2) * (σ_A + 1) ^ 2 := by ring
        _ ≤ B := hterm 128 (bar_ρ_max ^ 2 * G0 / ρ_min ^ 2)
            (by norm_num) (by norm_num) hnn_rest.2.2.1 h_leH.2.2.2.1
    · rw [inv_div]
      have h5 : 64 * 8 * bar_ρ_max ^ 2 / ρ_min ≤ 512 * (bar_ρ_max ^ 2 / ρ_min) * (σ_A + 1) ^ 2 := by
        have hm := le_mul_of_one_le_right (by positivity : 0 ≤ 512 * (bar_ρ_max ^ 2 / ρ_min)) hs2
        linarith only [hm, show 64 * 8 * bar_ρ_max ^ 2 / ρ_min =
          512 * (bar_ρ_max ^ 2 / ρ_min) by ring]
      exact h5.trans (hterm 512 (bar_ρ_max ^ 2 / ρ_min)
        (by norm_num) (by norm_num) hnn_rest.2.2.2.1 h_leH.2.2.2.2.1)
    · rw [inv_div]
      calc 24 * 8 * ρ_max / (γ * ρ_min) = (192 * ρ_max / ρ_min) * γ⁻¹ := by ring
        _ ≤ (192 * ρ_max / ρ_min) * (2 * (σ_A + 1) ^ 2 * G0) :=
            mul_le_mul_of_nonneg_left hγ_inv (by positivity)
        _ = 384 * (ρ_max * G0 / ρ_min) * (σ_A + 1) ^ 2 := by ring
        _ ≤ B := hterm 384 (ρ_max * G0 / ρ_min)
            (by norm_num) (by norm_num) hnn_rest.2.2.2.2 h_leH.2.2.2.2.2

private theorem fspdaSaPointPotential_ge_obj_add_half_consensus {E : Type*} [Fintype E]
    [DecidableEq E] {n d : ℕ} {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (hn : 0 < n) (hσA : 0 ≤ σ_A)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
    let b := 1 * η / 1
    let d_coef := 8 * η * 1
    let c := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
    globalObj f (netAvg x) - f_star +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤
      2 * (fspdaSaPointPotential 1 b c d_coef α η f gradf A R x lam - f_star) := by
  intro γ η b d_coef c
  have hρ := hspec.1; have hrmax := hspec.rho_max_pos
  have hγ : 0 < γ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη : 0 < η := fspdaSaEtaMax_pos (δ_1 := 8) hρ hrmax hspec.bar_rho_max_pos (by norm_num) hγ
  have h64 : 64 * ρ_max * η ≤ 2 := etaMax_mul_rho_max_le bar_ρ_max σ_A hρ hspec.2.1
  let K := consensusMat n d; let Q := lapPinv A R; let v := dualTrackVec α η gradf A x lam
  have hd_pos : 0 < d_coef := by dsimp only [d_coef]; positivity
  have hy := two_mul_weightedInner_le_of_posSemidef (posSemidef_consensusMat n d)
    (div_pos one_pos hd_pos) (-x) v
  rw [Matrix.weightedInner_def, inner_neg_left, ← Matrix.weightedInner_def,
    matWeightedNormSq_neg] at hy
  have hcross : -(1 / 2 : ℝ) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x -
      (d_coef ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      d_coef * K.weightedInner x v := by
    have hm := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ d_coef / 2)
    rw [show (d_coef / 2) * ((1 / d_coef) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (1 / d_coef)⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) =
        (1 / 2 : ℝ) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (d_coef ^ 2 / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v by
      field_simp [hd_pos.ne']] at hm
    linarith only [hm]
  have hQ_lb : ρ_max⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).weightedNormSq v := by
    simpa only [matWeightedNormSq_smul_mat] using
      matWeightedNormSq_le_of_le hspec.inv_rho_max_le_lapPinv v
  have hW_lb : b * (ρ_max⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • K)).weightedNormSq v := by
    rw [matWeightedNormSq_add_mat, matWeightedNormSq_smul_mat]
    nlinarith only [hη, show b = η by dsimp only [b]; ring, hQ_lb]
  have hcoef_nn : 0 ≤ b * (ρ_max⁻¹ + c) - d_coef ^ 2 / 2 := by
    have hc_eq : c = 4 * η + 3 * γ := by
      calc c = ((η + γ) * (8 * η) - 2 * η * γ) / (2 * η) := by dsimp only [c, b, d_coef]; ring
        _ = 4 * η + 3 * γ := by field_simp [hη.ne']; ring
    rw [show b * (ρ_max⁻¹ + c) - d_coef ^ 2 / 2 =
        (η / (2 * ρ_max)) * (2 - 64 * ρ_max * η) + 3 * η * γ + 4 * η ^ 2 by
      rw [hc_eq]; dsimp only [b, d_coef]; field_simp [hrmax.ne']; ring]
    have h2_64 : 0 ≤ 2 - 64 * ρ_max * η := by linarith only [h64]
    have h1 := mul_nonneg (by positivity : 0 ≤ η / (2 * ρ_max)) h2_64
    linarith only [h1, show 0 ≤ 3 * η * γ + 4 * η ^ 2 by positivity]
  have hprod_nn := mul_nonneg hcoef_nn
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v)
  have hhalf : globalObj f (netAvg x) +
      (1 / 2 : ℝ) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x ≤
      fspdaSaPointPotential 1 b c d_coef α η f gradf A R x lam := by
    rw [fspdaSaPointPotential_def]; dsimp only [K, Q, v]; linarith only [hcross, hW_lb, hprod_nn]
  have hf_nn : 0 ≤ globalObj f (netAvg x) - f_star :=
    sub_nonneg.mpr (hsmooth.le_globalObj hn (netAvg x))
  linarith only [hhalf, hf_nn]

private theorem fspdaSa_potential_init_le {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {ρ_min ρ_max bar_ρ_min bar_ρ_max f_star a α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (ha : 0 < a) (hη0 : 0 < η) (_hγ0 : 0 < γ)
    (hη_le : η ≤ 1 / 4) (hγ_le : γ ≤ 1) (hα_le_η : α ≤ η) (hα0 : 0 ≤ α)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) :
    let b := a * η / 1
    let d_coef := 8 * η * a
    let c := ((η * 1 + γ) * d_coef - 2 * η * γ * a) / (2 * 1 * b)
    fspdaSaPointPotential a b c d_coef α η f gradf A R x₀ lam₀ - f_star ≤
      (globalObj f (netAvg x₀) - f_star) +
        a * (2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
          4 * (ρ_min⁻¹ + 1) *
            (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 +
              ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2)) := by
  intro b d_coef c
  have hρ := hspec.1; let K := consensusMat n d; let v₀ := dualTrackVec α η gradf A x₀ lam₀
  have hv₀_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v₀ ≤
      2 * ‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 +
        2 * ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2 := by
    refine (weightedNormSq_consensusMat_le_norm_sq n d v₀).trans ?_
    dsimp only [v₀]; rw [dualTrackVec_def]
    let u1 := Aᵀ.toEuclideanLin lam₀
    let u2 := (α / η) • stackedGrad gradf (oneTensor n (netAvg x₀))
    have htri : ‖u1 + u2‖ ^ 2 ≤ 2 * ‖u1‖ ^ 2 + 2 * ‖u2‖ ^ 2 := by
      linarith only [norm_add_sq_real u1 u2, norm_sub_sq_real u1 u2, sq_nonneg ‖u1 - u2‖]
    dsimp only [u1, u2] at htri
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at htri
    have hq_le1 : (α / η) ^ 2 ≤ 1 := by
      have hq : α / η ≤ 1 := (div_le_one hη0).mpr hα_le_η
      have hq0 : 0 ≤ α / η := div_nonneg hα0 hη0.le
      nlinarith only [hq, hq0]
    nlinarith only [htri, mul_le_mul_of_nonneg_right hq_le1
      (sq_nonneg ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖)]
  have hc_eq : c = 4 * η + 3 * γ := by dsimp only [c, b, d_coef]; field_simp [ha.ne', hη0.ne']; ring
  have hQ_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq v₀ ≤
      (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v₀ := by
    have h1 := matWeightedNormSq_le_of_le hspec.lapPinv_le_inv_rho_min v₀
    rw [matWeightedNormSq_smul_mat] at h1
    rw [matWeightedNormSq_add_mat, matWeightedNormSq_smul_mat]; linarith only [h1]
  have hyoung : K.weightedInner x₀ v₀ ≤
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x₀ +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v₀) / 2 := by
    have hy := two_mul_weightedInner_le_of_posSemidef (posSemidef_consensusMat n d) zero_lt_one
      x₀ v₀
    rw [one_mul, inv_one, one_mul] at hy; linarith only [hy]
  have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x₀
  have hKv := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v₀
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hd0 : 0 ≤ d_coef := by dsimp only [d_coef]; positivity
  have ht2 := mul_le_mul_of_nonneg_left hQ_le hb0
  have ht3 := mul_le_mul_of_nonneg_left hyoung hd0
  have hpot_coef : b * (ρ_min⁻¹ + c) + d_coef / 2 ≤ 2 * a * (ρ_min⁻¹ + 1) := by
    rw [show b * (ρ_min⁻¹ + c) + d_coef / 2 =
        a * (η * ρ_min⁻¹ + 4 * η ^ 2 + 3 * η * γ + 4 * η) by
      rw [hc_eq]; dsimp only [b, d_coef]; ring]
    have h1 : η * ρ_min⁻¹ ≤ 2 * ρ_min⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have htail : η * ρ_min⁻¹ + 4 * η ^ 2 + 3 * η * γ + 4 * η ≤ 2 * (ρ_min⁻¹ + 1) := by
      nlinarith only [h1, hη0, hη_le, hγ_le]
    exact (mul_le_mul_of_nonneg_left htail ha.le).trans_eq (by ring)
  have h4η_le : a + d_coef / 2 ≤ 2 * a := by
    rw [show a + d_coef / 2 = a * (1 + 4 * η) by dsimp only [d_coef]; ring]
    nlinarith only [ha, hη_le]
  have h1 := mul_le_mul_of_nonneg_right h4η_le hKx
  have h2 := mul_le_mul_of_nonneg_right hpot_coef hKv
  have h3 := mul_le_mul_of_nonneg_left hv₀_le (by positivity : 0 ≤ 2 * a * (ρ_min⁻¹ + 1))
  rw [fspdaSaPointPotential_def]
  dsimp only [K, v₀] at ht2 ht3 h1 h2 h3 ⊢
  linarith only [ht2, ht3, h1, h2, h3]

private theorem measurable_euclideanSpace_of_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {f : Ω → EuclideanSpace ℝ ι} (hf : ∀ e : ι, Measurable (fun ω ↦ f ω e)) : Measurable f :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr hf)

private theorem continuous_euclideanSpace_of_coord {X ι : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ ι} (hf : ∀ e : ι, Continuous (fun x ↦ f x e)) : Continuous f :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hf)

private theorem continuous_globalObj_netAvg {n d : ℕ} {L f_star : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ globalObj f (netAvg x)) := by
  have havg : Continuous
      (netAvg : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ (Fin d)) := by
    refine continuous_euclideanSpace_of_coord fun l ↦ ?_
    simp_rw [netAvg_apply]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      PiLp.continuous_apply 2 _ (i, l))
  have hf_cont : ∀ i : Fin n, Continuous (f i) := fun i ↦
    continuous_iff_continuousAt.mpr fun z ↦ ((hsmooth.1 i).2.1 z).continuousAt
  have hobj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ globalObj f z) := by
    simp_rw [globalObj_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hf_cont i)
  exact hobj_cont.comp havg

private theorem measurable_fspdaSaTermState {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (α β η γ : ℝ)
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    (hm_g : ∀ i, Measurable (Function.uncurry (stocGrad i)))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    {mask : Ξ_a → E × Fin d → ℝ} (hm_m : Measurable mask)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) :
    ∀ t : ℕ, Measurable (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable
        (Fin.init : (Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a) → Fin t → (∀ i, Ξ_i i) × Ξ_a) :=
      measurable_pi_iff.mpr fun s ↦
        measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ (∀ i, Ξ_i i) × Ξ_a) s.castSucc
    have hcur := (measurable_fspdaSaTermState α β η γ hm_g A hm_m x₀ lam₀ t).comp hinit
    have hx := hcur.fst
    have hlam := hcur.snd
    have hlast : Measurable
        (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦ ω (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    have hsg : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        stackedStocGrad stocGrad
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1
          (ω (Fin.last t)).1) := by
      refine measurable_euclideanSpace_of_coord fun ⟨i, l⟩ ↦ ?_
      have hblk : Measurable (fun ω : Fin (t + 1) → (∀ j, Ξ_i j) × Ξ_a ↦
          agentBlock (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1 i) :=
        measurable_euclideanSpace_of_coord fun r ↦
          (PiLp.continuous_apply 2 _ (i, r)).measurable.comp hx
      have hxi := (measurable_pi_apply i).comp hlast.fst
      have hg_i := (hm_g i).comp (hblk.prodMk hxi)
      simpa [stackedStocGrad_def, ofAgentBlocks_apply, Function.uncurry, Function.comp_def] using
        (PiLp.continuous_apply 2 _ l).measurable.comp hg_i
    have hrand : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        (randIncidence A (mask (ω (Fin.last t)).2)).toEuclideanLin
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1) := by
      refine measurable_euclideanSpace_of_coord fun e ↦ ?_
      simp only [randIncidence_def, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
      exact (((measurable_pi_apply e).comp (hm_m.comp hlast.snd)).mul
        ((PiLp.continuous_apply 2 _ e).measurable.comp
          (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hx)))
    have hAT_rand : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        (Aᵀ * randIncidence A (mask (ω (Fin.last t)).2)).toEuclideanLin
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1) := by
      simp only [toEuclideanLin_mul]
      exact Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hrand
    have hp1 := ((hx.sub (hsg.const_smul α)).sub
      ((Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hlam).const_smul η)).sub
      (hAT_rand.const_smul γ)
    have hp2 := hlam.add (hrand.const_smul β)
    have hfn : fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) =
        fun ω ↦
          (let cur := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)
           let ω_last := ω (Fin.last t)
           (cur.1 - α • stackedStocGrad stocGrad cur.1 ω_last.1 - η • Aᵀ.toEuclideanLin cur.2 -
               γ • (Aᵀ * randIncidence A (mask ω_last.2)).toEuclideanLin cur.1,
             cur.2 + β • (randIncidence A (mask ω_last.2)).toEuclideanLin cur.1)) := by
      funext ω
      simp only [fspdaSaTermState_succ, fspdaSaPrimalStep_def, fspdaSaDualStep_def]
    rw [hfn]
    exact hp1.prodMk hp2

private theorem fspdaSa_pl_obj_cons_integrable_and_le {n d : ℕ} {Ξ_i : Fin n → Type*}
    {Ξ_a E : Type*} [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a]
    [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A 1 8 α 1
      (fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 (fspdaSaGammaMax ρ_min ρ_max σ_A))
      (fspdaSaGammaMax ρ_min ρ_max σ_A))
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) (T : ℕ) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
    let R := expectedMask P_a mask
    let b := 1 * η / 1
    let d_coef := 8 * η * 1
    let c := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
    let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
    let s_T (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) :=
      fspdaSaFinTraj α 1 η γ stocGrad A mask x₀ lam₀ T ω (Fin.last T)
    Integrable (fun ω ↦ globalObj f (netAvg (s_T ω).1) - f_star +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1) μ_traj ∧
      ∫ ω, (globalObj f (netAvg (s_T ω).1) - f_star +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1) ∂μ_traj ≤
        2 * ∫ ω, (fspdaSaPointPotential 1 b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 -
            f_star) ∂μ_traj := by
  intro γ η R b d_coef c μ_traj s_T
  have hpot_int := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar hvarA
    hn zero_lt_one hvalid x₀ lam₀ T).1
  have hcons_int := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar hvarA
    hn zero_lt_one hvalid x₀ lam₀ T).2.2.2.1
  have hpot_int' : Integrable (fun ω ↦
      fspdaSaPointPotential 1 b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 - f_star) μ_traj := by
    simpa only [s_T, fspdaSaFinTraj_last] using hpot_int
  have hcons_int' : Integrable (fun ω ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1) μ_traj := by
    simpa only [s_T, fspdaSaFinTraj_last] using hcons_int
  have hm_st := measurable_fspdaSaTermState α 1 η γ hvar.1 A hvarA.1.1 x₀ lam₀ T
  have hobj_int : Integrable (fun ω ↦ globalObj f (netAvg (s_T ω).1) - f_star) μ_traj := by
    refine hpot_int'.mono'
      (((continuous_globalObj_netAvg hsmooth).measurable.comp hm_st.fst).sub
        measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn := sub_nonneg.mpr (hsmooth.le_globalObj hn (netAvg (s_T ω).1))
    rw [Real.norm_of_nonneg hnn]
    have hlb : globalObj f (netAvg (s_T ω).1) ≤
        fspdaSaPointPotential 1 b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 :=
      (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn zero_lt_one
        hvalid (s_T ω).1 (s_T ω).2).1.1
    linarith only [hlb]
  have hsum_int : Integrable (fun ω ↦ globalObj f (netAvg (s_T ω).1) - f_star +
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1) μ_traj :=
    hobj_int.add hcons_int'
  have hpw : ∀ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
      globalObj f (netAvg (s_T ω).1) - f_star +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1 ≤
      2 * (fspdaSaPointPotential 1 b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 - f_star) :=
    fun ω ↦ fspdaSaPointPotential_ge_obj_add_half_consensus hsmooth hspec hn hvarA.2.1
      (s_T ω).1 (s_T ω).2
  have hint_mono := integral_mono hsum_int (hpot_int'.const_mul 2) hpw
  rw [integral_const_mul] at hint_mono
  exact ⟨hsum_int, hint_mono⟩

/-! ### 2. Post-Transient Linear-Speedup Rate (`FSPDA-SA`) -/

section RateTheorems

universe u₁ u₂ u₃

/-- Post-transient $\mathcal{O}(\bar{\sigma}/\sqrt{nT})$ linear-speedup gradient convergence and
simultaneous $\mathcal{O}(n^2 (\sigma_A + 1)^2 \rho_{\max}^2 / (\rho_{\min}^2 T))$ consensus
convergence for `FSPDA-SA` when $L > 0$ and $\bar{\sigma}^2 > 0$ under
$\alpha = \sqrt{n / (T \bar{\sigma}^2)}$ and $\beta = 1$. Pure universal numeric constants
`(C_grad, C_cons)` sit outside all problem-instance quantifiers, and the transient threshold `T_0`
dominates `fspdaSaTransientTime`. -/
theorem fspdaSa_linear_speedup_rate :
    ∃ (C_grad C_cons : ℝ), 0 < C_grad ∧ 0 < C_cons ∧
      ∀ {n d : ℕ} {Ξ_i : Fin n → Type u₁} {Ξ_a : Type u₂} {E : Type u₃}
        [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
        (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
        (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
        {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
        {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
        {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
        {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
        {mask : Ξ_a → E × Fin d → ℝ},
        IsSmoothLowerBounded L f_star f gradf →
        HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask) →
        HasBoundedGradVar P_i gradf stocGrad σ →
        HasBoundedGraphVar P_a mask A σ_A →
        0 < n → 0 < L → 0 < avgVar σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)),
          let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
          let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
          ∃ T_0 : ℕ, 0 < T_0 ∧
            fspdaSaTransientTime n ρ_min ρ_max bar_ρ_max σ_A (avgVar σ) ≤ (T_0 : ℝ) ∧
            ∀ T : ℕ, T_0 ≤ T →
              let α := Real.sqrt ((n : ℝ) / ((T : ℝ) * avgVar σ))
              let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
              let μ_stop := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
              let x_stop (p : (Fin T → (∀ i, Ξ_i i) × Ξ_a) × Fin T) :=
                (fspdaSaFinTraj α 1 η γ stocGrad A mask x₀ lam₀ T p.1 p.2.castSucc).1
              let Δ_init := (globalObj f (netAvg x₀) - f_star) +
                2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
                4 * (ρ_min⁻¹ + 1) *
                  (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 +
                    ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2)
              ∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂(μ_traj.prod μ_stop) ≤
                  C_grad * (globalObj f (netAvg x₀) - f_star + L) *
                    Real.sqrt (avgVar σ) / Real.sqrt ((n : ℝ) * (T : ℝ)) ∧
                ∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
                    ∂(μ_traj.prod μ_stop) ≤
                  C_cons * ((Δ_init + L + (n : ℝ) ^ 2) *
                    (ρ_max ^ 2 + (σ_A + 1) ^ 2 + (σ_A + 1) * ρ_max) /
                    (ρ_min ^ 2 * (T : ℝ))) := by
  refine ⟨8, 32, by norm_num, by norm_num, ?_⟩
  intro n d Ξ_i Ξ_a E _ _ _ _ P_i _ P_a _ L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A
    f gradf stocGrad σ A mask hsmooth hspec hvar hvarA hn hL hσ x₀ lam₀ γ η
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hn_ge1)
  have hρ := hspec.1; have hrmax := hspec.rho_max_pos; have hσA := hvarA.2.1
  have hγ : 0 < γ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη : 0 < η := fspdaSaEtaMax_pos (δ_1 := 8) hρ hrmax hspec.bar_rho_max_pos (by norm_num) hγ
  have hγ_le1 : γ ≤ 1 := gammaMax_le_one hσA; have hη_le_q : η ≤ 1 / 4 := etaMax_le_quarter
  let M_a : ℝ := 640 * L ^ 2 * Real.sqrt (n : ℝ) / (γ * ρ_min)
  have hMa : 0 < M_a := by dsimp only [M_a]; positivity
  let Δ_extra : ℝ := 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
    4 * (ρ_min⁻¹ + 1) *
      (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 + ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2)
  have hΔ_extra_nn : 0 ≤ Δ_extra := by
    have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x₀
    dsimp only [Δ_extra]; positivity
  let C_g_noise : ℝ := (n : ℝ) ^ 2 +
    (n : ℝ) * L ^ 2 * (5 / (η * ρ_min) + 40 * γ / η + 40) + 4 * (n : ℝ) ^ 2
  have hCgn_pos : 0 < C_g_noise := by dsimp only [C_g_noise]; positivity
  let C_c_noise : ℝ := (n : ℝ) * L ^ 2 * (5 / (η * ρ_min) + 40 * γ / η + 40) + 4 * (n : ℝ) ^ 2
  have hCcn_pos : 0 < C_c_noise := by dsimp only [C_c_noise]; positivity
  let α_thr : ℝ := min (min 1 η)
    (min (min (fspdaSaAlphaMax n L ρ_min 1 8 η γ) (fspdaSaAlphaMax n L ρ_min M_a 8 η γ))
      (min (L / (8 * M_a * (Δ_extra + C_g_noise))) ((n : ℝ) ^ 2 / C_c_noise)))
  have hα_thr_pos : 0 < α_thr := by
    have ha1 := fspdaSaAlphaMax_pos (δ_1 := 8) hn hL hρ zero_lt_one (by norm_num) hη hγ
    have ha2 := fspdaSaAlphaMax_pos (δ_1 := 8) hn hL hρ hMa (by norm_num) hη hγ
    dsimp only [α_thr]
    exact lt_min (lt_min zero_lt_one hη)
      (lt_min (lt_min ha1 ha2) (lt_min (by positivity) (by positivity)))
  let raw_T0 : ℝ := max (fspdaSaTransientTime n ρ_min ρ_max bar_ρ_max σ_A (avgVar σ))
    ((n : ℝ) / (avgVar σ * α_thr ^ 2))
  let T_0 : ℕ := Nat.ceil raw_T0 + 1
  refine ⟨T_0, Nat.succ_pos _, ?_, fun T hT ↦ ?_⟩
  · exact (le_max_left _ _).trans
      ((Nat.le_ceil raw_T0).trans (by exact_mod_cast Nat.le_succ (Nat.ceil raw_T0)))
  · intro α μ_traj μ_stop x_stop Δ_init
    have hT_pos_nat : 0 < T := lt_of_lt_of_le (Nat.succ_pos _) hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
    have hα0 : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_le_thr : α ≤ α_thr := by
      have hraw : (n : ℝ) / (avgVar σ * α_thr ^ 2) ≤ (T : ℝ) :=
        (le_max_right _ _).trans
          ((Nat.le_ceil raw_T0).trans (by exact_mod_cast (Nat.le_succ _).trans hT))
      have hsq : (n : ℝ) / ((T : ℝ) * avgVar σ) ≤ α_thr ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hm := (div_le_iff₀ (by positivity)).mp hraw
        linarith only [hm, show (T : ℝ) * (avgVar σ * α_thr ^ 2) =
          α_thr ^ 2 * ((T : ℝ) * avgVar σ) by ring]
      simpa only [α, Real.sqrt_sq hα_thr_pos.le] using Real.sqrt_le_sqrt hsq
    have hα_le1 : α ≤ 1 := hα_le_thr.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hα_le_η : α ≤ η := hα_le_thr.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hα_le_a1 : α ≤ fspdaSaAlphaMax n L ρ_min 1 8 η γ :=
      hα_le_thr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hα_le_aMa : α ≤ fspdaSaAlphaMax n L ρ_min M_a 8 η γ :=
      hα_le_thr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hα_le_g : α ≤ L / (8 * M_a * (Δ_extra + C_g_noise)) :=
      hα_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hα_le_c : α ≤ (n : ℝ) ^ 2 / C_c_noise :=
      hα_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let s_n := Real.sqrt (n : ℝ); let s_T := Real.sqrt (T : ℝ); let s_v := Real.sqrt (avgVar σ)
    have hsn : 0 < s_n := Real.sqrt_pos.mpr hn_pos; have hsT : 0 < s_T := Real.sqrt_pos.mpr hT_pos
    have hsv : 0 < s_v := Real.sqrt_pos.mpr hσ
    have hα_eq : α = s_n / (s_T * s_v) := by
      dsimp only [α, s_n, s_T, s_v]; rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hT_pos.le]
    have hsqrt_nT : Real.sqrt ((n : ℝ) * (T : ℝ)) = s_n * s_T := Real.sqrt_mul hn_pos.le _
    have h_rate_ident : 1 / (T : ℝ) = α * (s_v / (s_n * s_T)) := by
      rw [hα_eq, show (T : ℝ) = s_T ^ 2 from (Real.sq_sqrt hT_pos.le).symm]
      field_simp [hsn.ne', hsT.ne', hsv.ne']
    have h_noise_ident : α * (avgVar σ / (n : ℝ)) = s_v / (s_n * s_T) := by
      rw [hα_eq, show avgVar σ = s_v ^ 2 from (Real.sq_sqrt hσ.le).symm,
        show (n : ℝ) = s_n ^ 2 from (Real.sq_sqrt hn_pos.le).symm]
      field_simp [hsn.ne', hsT.ne', hsv.ne']
    have hvalid_1 := isFspdaSaValidStepSizes_of_le hn hL hρ hrmax hspec.bar_rho_max_pos hσA
      zero_lt_one (by norm_num) hγ le_rfl hη le_rfl hα0 hα_le_a1
    have hvalid_Ma := isFspdaSaValidStepSizes_of_le hn hL hρ hrmax hspec.bar_rho_max_pos hσA
      hMa (by norm_num) hγ le_rfl hη le_rfl hα0 hα_le_aMa
    let a_T : ℝ := 640 * L ^ 2 * (n : ℝ) / (Real.sqrt ((T : ℝ) * avgVar σ) * γ * ρ_min)
    have ha_T_eq : a_T = M_a * α := by
      dsimp only [a_T, M_a]; rw [hα_eq, Real.sqrt_mul hT_pos.le]; dsimp only [s_n, s_T, s_v]
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc 640 * L ^ 2 * (n : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (avgVar σ) * γ * ρ_min)
          = 640 * L ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              (Real.sqrt (T : ℝ) * Real.sqrt (avgVar σ) * γ * ρ_min) := by rw [hsq_n]
        _ = (640 * L ^ 2 * Real.sqrt (n : ℝ) / (γ * ρ_min)) *
              (Real.sqrt (n : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (avgVar σ))) := by ring
    have ha_T : 0 < a_T := by rw [ha_T_eq]; exact mul_pos hMa hα0
    have ha_T_le : a_T ≤ M_a := by rw [ha_T_eq]; nlinarith only [hMa, hα_le1]
    have hvalid_aT : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a_T 8 α 1 η γ := by
      rcases hvalid_Ma with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13,
        p14, p15, p16, p17, p18, p19, p20, p21, p22, _, p24, p25, p26⟩
      refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13,
        p14, p15, p16, p17, p18, p19, p20, p21, p22, ?_, ?_, ?_, ?_⟩
      · have hmul_eq : a_T * γ * (n : ℝ) * ρ_min = 640 * L ^ 2 * (s_n * (n : ℝ)) * α := by
          rw [ha_T_eq]; dsimp only [M_a, s_n]; field_simp [hγ.ne', hρ.ne']
        have hsn_n : (1 : ℝ) ≤ s_n * (n : ℝ) := by nlinarith only [hsn_ge1, hn_ge1]
        have h640 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsn_n (by positivity : 0 ≤ 640 * L ^ 2)) hα0.le
        nlinarith only [hmul_eq, h640, sq_nonneg L, hα0]
      · nlinarith only [mul_le_mul_of_nonneg_right ha_T_le
          (by positivity : 0 ≤ 240 * (n : ℝ) * L ^ 2 * α ^ 2), p24]
      · nlinarith only [mul_le_mul_of_nonneg_right ha_T_le
          (by positivity : 0 ≤ 240 * 8 * γ * (n : ℝ) * L ^ 2 * α ^ 2), p25]
      · nlinarith only [mul_le_mul_of_nonneg_right ha_T_le
          (by positivity : 0 ≤ 240 * 8 * (n : ℝ) * L ^ 2 * α ^ 2), p26]
    refine ⟨?_, ?_⟩
    · let b_T := a_T * η / 1; let d_T := 8 * η * a_T
      let c_T := ((η * 1 + γ) * d_T - 2 * η * γ * a_T) / (2 * 1 * b_T)
      have hmain_g := (fspdaSa_main_convergence P_i P_a hsmooth hspec hvar hvarA hn ha_T
        hvalid_aT x₀ lam₀ hT_pos_nat).1
      have hF0_g := fspdaSa_potential_init_le (f_star := f_star) (f := f) (gradf := gradf)
        hspec ha_T hη hγ hη_le_q hγ_le1 hα_le_η hα0.le x₀ lam₀
      have hF0_div : (fspdaSaPointPotential a_T b_T c_T d_T α η f gradf A
            (expectedMask P_a mask) x₀ lam₀ - f_star) / (α * (T : ℝ) / 8) ≤
          8 * (globalObj f (netAvg x₀) - f_star) * (s_v / (s_n * s_T)) +
            8 * M_a * Δ_extra / (T : ℝ) := by
        dsimp only [b_T, c_T, d_T]
        refine (div_le_div_of_nonneg_right hF0_g (by positivity)).trans_eq ?_
        rw [ha_T_eq, hα_eq, show (T : ℝ) = s_T ^ 2 from (Real.sq_sqrt hT_pos.le).symm]
        dsimp only [Δ_extra]; field_simp [hsn.ne', hsT.ne', hsv.ne']
      have hC_g_ub : fspdaSaNoiseConst n L ρ_min a_T b_T c_T d_T α η ≤
          L / 2 + a_T * C_g_noise := by
        have hpot_c := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha_T
          hvalid_aT x₀ lam₀).2.2
        have h1 : a_T * (n : ℝ) * α * L ^ 2 *
              (5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8) ≤
            a_T * ((n : ℝ) * L ^ 2 * (5 / (η * ρ_min) + 40 * γ / η + 40)) := by
          rw [show 5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8 =
            5 / (η * ρ_min) + 40 * γ / η + 40 by ring]
          have hm := mul_le_mul_of_nonneg_left hα_le1
            (by positivity : 0 ≤ a_T * ((n : ℝ) * L ^ 2 * (5 / (η * ρ_min) + 40 * γ / η + 40)))
          linarith only [hm]
        have h2 : a_T * 8 * (n : ℝ) ^ 2 * α / 2 ≤ a_T * (4 * (n : ℝ) ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left hα_le1 (by positivity : 0 ≤ a_T * (4 * (n : ℝ) ^ 2))
          linarith only [hm]
        dsimp only [b_T, c_T, d_T, C_g_noise]; linarith only [hpot_c, h1, h2]
      have hnoise_g_ub : 8 * α * fspdaSaNoiseConst n L ρ_min a_T b_T c_T d_T α η *
            (avgVar σ / (n : ℝ)) ≤
          4 * L * (s_v / (s_n * s_T)) + 8 * M_a * C_g_noise * α * (s_v / (s_n * s_T)) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC_g_ub (by positivity : 0 ≤ 8 * α))
          (by positivity : 0 ≤ avgVar σ / (n : ℝ))
        refine hm.trans_eq ?_
        rw [ha_T_eq, show 8 * α * (L / 2 + M_a * α * C_g_noise) * (avgVar σ / (n : ℝ)) =
          4 * L * (α * (avgVar σ / (n : ℝ))) +
            8 * M_a * C_g_noise * α * (α * (avgVar σ / (n : ℝ))) by ring, h_noise_ident]
      have htrans_g : 8 * M_a * Δ_extra / (T : ℝ) +
          8 * M_a * C_g_noise * α * (s_v / (s_n * s_T)) ≤ L * (s_v / (s_n * s_T)) := by
        rw [show 8 * M_a * Δ_extra / (T : ℝ) = 8 * M_a * Δ_extra * (1 / (T : ℝ)) by ring,
          h_rate_ident,
          show 8 * M_a * Δ_extra * (α * (s_v / (s_n * s_T))) +
            8 * M_a * C_g_noise * α * (s_v / (s_n * s_T)) =
            (8 * M_a * (Δ_extra + C_g_noise) * α) * (s_v / (s_n * s_T)) by ring]
        have hcoef : 8 * M_a * (Δ_extra + C_g_noise) * α ≤ L :=
          (le_div_iff₀' (by positivity : 0 < 8 * M_a * (Δ_extra + C_g_noise))).mp hα_le_g
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      rw [hsqrt_nT]
      have htot : 8 * (globalObj f (netAvg x₀) - f_star) * (s_v / (s_n * s_T)) +
          4 * L * (s_v / (s_n * s_T)) + L * (s_v / (s_n * s_T)) ≤
          8 * (globalObj f (netAvg x₀) - f_star + L) * s_v / (s_n * s_T) := by
        rw [show 8 * (globalObj f (netAvg x₀) - f_star + L) * s_v / (s_n * s_T) =
          8 * (globalObj f (netAvg x₀) - f_star) * (s_v / (s_n * s_T)) +
            8 * L * (s_v / (s_n * s_T)) by ring]
        have hm : 0 ≤ 3 * L * (s_v / (s_n * s_T)) := by positivity
        linarith only [hm]
      dsimp only [b_T, c_T, d_T] at hF0_div hnoise_g_ub
      dsimp only [s_v, x_stop, μ_traj, μ_stop] at hF0_div hnoise_g_ub htrans_g htot ⊢
      linarith only [hmain_g, hF0_div, hnoise_g_ub, htrans_g, htot]
    · let b_1 := 1 * η / 1; let d_1 := 8 * η * 1
      let c_1 := ((η * 1 + γ) * d_1 - 2 * η * γ * 1) / (2 * 1 * b_1)
      have hmain_c := (fspdaSa_main_convergence P_i P_a hsmooth hspec hvar hvarA hn zero_lt_one
        hvalid_1 x₀ lam₀ hT_pos_nat).2
      have hF0_c : fspdaSaPointPotential 1 b_1 c_1 d_1 α η f gradf A
          (expectedMask P_a mask) x₀ lam₀ - f_star ≤ Δ_init := by
        have h1 := fspdaSa_potential_init_le (f_star := f_star) (f := f) (gradf := gradf)
          hspec zero_lt_one hη hγ hη_le_q hγ_le1 hα_le_η hα0.le x₀ lam₀
        dsimp only [b_1, c_1, d_1, Δ_init]; linarith only [h1]
      have hC_c_ub : fspdaSaNoiseConst n L ρ_min 1 b_1 c_1 d_1 α η ≤ L / 2 + 2 * (n : ℝ) ^ 2 := by
        have hpot_c := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn zero_lt_one
          hvalid_1 x₀ lam₀).2.2
        have htail : 1 * (n : ℝ) * α * L ^ 2 *
              (5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8) +
            1 * 8 * (n : ℝ) ^ 2 * α / 2 ≤ (n : ℝ) ^ 2 := by
          rw [show 1 * (n : ℝ) * α * L ^ 2 *
              (5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8) +
              1 * 8 * (n : ℝ) ^ 2 * α / 2 = C_c_noise * α by dsimp only [C_c_noise]; ring]
          exact (le_div_iff₀' hCcn_pos).mp hα_le_c
        dsimp only [b_1, c_1, d_1]; linarith only [hpot_c, htail]
      have hα2_ident : α ^ 2 * avgVar σ / (n : ℝ) = (T : ℝ)⁻¹ := by
        dsimp only [α]; rw [Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne', hT_pos.ne', hσ.ne']
      have hΔ_nn : 0 ≤ Δ_init := by
        have hf := sub_nonneg.mpr (hsmooth.le_globalObj hn (netAvg x₀))
        have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x₀
        dsimp only [Δ_init]; positivity
      have hcomb : (fspdaSaPointPotential 1 b_1 c_1 d_1 α η f gradf A
              (expectedMask P_a mask) x₀ lam₀ - f_star) / (1 * γ * ρ_min * (T : ℝ) / 8) +
            8 * α ^ 2 * fspdaSaNoiseConst n L ρ_min 1 b_1 c_1 d_1 α η * avgVar σ /
              (1 * γ * ρ_min * (n : ℝ)) ≤
          16 * (Δ_init + L + (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) := by
        have ht1 : (fspdaSaPointPotential 1 b_1 c_1 d_1 α η f gradf A
              (expectedMask P_a mask) x₀ lam₀ - f_star) / (1 * γ * ρ_min * (T : ℝ) / 8) ≤
            8 * Δ_init * (γ * ρ_min)⁻¹ / (T : ℝ) :=
          (div_le_div_of_nonneg_right hF0_c (by positivity)).trans_eq
            (by field_simp [hγ.ne', hρ.ne', hT_pos.ne'])
        have ht2 : 8 * α ^ 2 * fspdaSaNoiseConst n L ρ_min 1 b_1 c_1 d_1 α η * avgVar σ /
              (1 * γ * ρ_min * (n : ℝ)) ≤
            (4 * L + 16 * (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) := by
          rw [show 8 * α ^ 2 * fspdaSaNoiseConst n L ρ_min 1 b_1 c_1 d_1 α η * avgVar σ /
              (1 * γ * ρ_min * (n : ℝ)) =
            8 * fspdaSaNoiseConst n L ρ_min 1 b_1 c_1 d_1 α η * (α ^ 2 * avgVar σ / (n : ℝ)) *
              (γ * ρ_min)⁻¹ by ring, hα2_ident, mul_assoc]
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC_c_ub (by norm_num : (0 : ℝ) ≤ 8))
            (by positivity : 0 ≤ (T : ℝ)⁻¹ * (γ * ρ_min)⁻¹)
          exact hm.trans_eq (by ring)
        have hγρ_nn : 0 ≤ (γ * ρ_min)⁻¹ / (T : ℝ) := by positivity
        have h1 : 8 * Δ_init * (γ * ρ_min)⁻¹ / (T : ℝ) +
            (4 * L + 16 * (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) ≤
            16 * (Δ_init + L + (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) := by
          rw [show 8 * Δ_init * (γ * ρ_min)⁻¹ / (T : ℝ) +
              (4 * L + 16 * (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) =
            (8 * Δ_init + 4 * L + 16 * (n : ℝ) ^ 2) * ((γ * ρ_min)⁻¹ / (T : ℝ)) by ring,
            show 16 * (Δ_init + L + (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) =
              (16 * Δ_init + 16 * L + 16 * (n : ℝ) ^ 2) * ((γ * ρ_min)⁻¹ / (T : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hΔ_nn, hL]) hγρ_nn
        exact (add_le_add ht1 ht2).trans h1
      dsimp only [b_1, c_1, d_1] at hcomb
      have hinv_γρ := inv_gammaMax_mul_rho_min_le hρ hspec.2.1 hσA
      have hm_final := mul_le_mul_of_nonneg_left hinv_γρ
        (by positivity : 0 ≤ 16 * (Δ_init + L + (n : ℝ) ^ 2) / (T : ℝ))
      have hmid : 16 * (Δ_init + L + (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) ≤
          32 * ((Δ_init + L + (n : ℝ) ^ 2) *
            (ρ_max ^ 2 + (σ_A + 1) ^ 2 + (σ_A + 1) * ρ_max) / (ρ_min ^ 2 * (T : ℝ))) :=
        (by dsimp only [γ]; ring :
          16 * (Δ_init + L + (n : ℝ) ^ 2) * (γ * ρ_min)⁻¹ / (T : ℝ) =
            (16 * (Δ_init + L + (n : ℝ) ^ 2) / (T : ℝ)) *
              (fspdaSaGammaMax ρ_min ρ_max σ_A * ρ_min)⁻¹).trans_le
          (hm_final.trans_eq (by ring))
      exact hmain_c.trans (hcomb.trans hmid)

/-! ### 3. Deterministic-Gradient $\mathcal{O}((1 + \sigma_A)^4 \sqrt{n} / T)$ Rate -/

private theorem add_nonneg_bounds8 {a b c d e f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    let S := a + b + c + d + e + f + g + h
    a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ d ≤ S ∧ e ≤ S ∧ f ≤ S ∧ g ≤ S ∧ h ≤ S := by
  intro S; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [S] <;>
    linarith only [ha, hb, hc, hd, he, hf, hg, hh]

private theorem alphaMax_inv_le_det_core {n : ℕ} {L ρ_min σ_A γ η a G0 H0 Φ_det : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hρ : 0 < ρ_min) (hσA : 0 ≤ σ_A)
    (hγ : 0 < γ) (hη : 0 < η) (ha : 0 < a) (hγ_le1 : γ ≤ 1)
    (hγ_inv : γ⁻¹ ≤ 2 * (σ_A + 1) ^ 2 * G0) (hη_inv : η⁻¹ ≤ 1024 * (σ_A + 1) ^ 2 * H0)
    (hG0_nn : 0 ≤ G0) (hH0_ge1 : 1 ≤ H0) (hΦ_ge1 : 1 ≤ Φ_det) (hL2_le_Φ : L ^ 2 ≤ Φ_det)
    (hH_le_Φ : H0 ≤ Φ_det) (hHρ_le_Φ : H0 / ρ_min ≤ Φ_det)
    (hLGρ_le_Φ : (L ^ 2 + 1) * G0 / ρ_min ≤ Φ_det) (hGH_le_Φ : G0 * H0 / ρ_min ^ 2 ≤ Φ_det)
    (hL2_inv_le_Φ : (L ^ 2 + 1) * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min ≤ Φ_det)
    (hL2prod_le_Φ : L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * (1 + ρ_min⁻¹) ≤ Φ_det)
    (ha_ub : a ≤ L ^ 2 * ρ_min + 1)
    (ha_inv_ub : a⁻¹ ≤ 1024 * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * (σ_A + 1) ^ 2) :
    (fspdaSaAlphaMax n L ρ_min a 8 η γ)⁻¹ ≤
      2000000 * Φ_det * (σ_A + 1) ^ 4 * Real.sqrt (n : ℝ) ∧
      (a * γ * ρ_min)⁻¹ ≤ 2048 * Φ_det * (σ_A + 1) ^ 4 := by
  have hs1 : 1 ≤ σ_A + 1 := by linarith only [hσA]
  have hs2 : 1 ≤ (σ_A + 1) ^ 2 := one_le_pow₀ hs1
  have hs_le4 : σ_A + 1 ≤ (σ_A + 1) ^ 4 := le_self_pow₀ hs1 (by norm_num)
  have hs2_le4 : (σ_A + 1) ^ 2 ≤ (σ_A + 1) ^ 4 :=
    (le_self_pow₀ hs2 (by norm_num : (2 : ℕ) ≠ 0)).trans_eq (by ring)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hn_ge1)
  have hΦ_pos : 0 < Φ_det := by linarith only [hΦ_ge1]
  have ht1 : 0 ≤ L ^ 2 := sq_nonneg L
  have hL_le_Φ : L ≤ Φ_det := by
    by_cases hL1 : L ≤ 1
    · exact hL1.trans hΦ_ge1
    · exact (by rw [sq]; exact le_mul_of_one_le_left hL.le (le_of_not_ge hL1) : L ≤ L ^ 2).trans
        hL2_le_Φ
  have haγρ_inv : (a * γ * ρ_min)⁻¹ ≤ 2048 * Φ_det * (σ_A + 1) ^ 4 := by
    have hL1 : (1 : ℝ) ≤ L ^ 2 + 1 := by linarith only [ht1]
    have h1 : ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min ≤ Φ_det :=
      ((le_mul_of_one_le_left (by positivity) hL1).trans_eq
        (by ring : (L ^ 2 + 1) * (((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min) =
          (L ^ 2 + 1) * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min)).trans hL2_inv_le_Φ
    have hprod := mul_le_mul (mul_le_mul ha_inv_ub hγ_inv (by positivity) (by positivity))
      (le_refl ρ_min⁻¹) (by positivity) (by positivity)
    rw [show (a * γ * ρ_min)⁻¹ = a⁻¹ * γ⁻¹ * ρ_min⁻¹ by ring]
    refine hprod.trans ?_
    rw [show (1024 * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * (σ_A + 1) ^ 2) *
          (2 * (σ_A + 1) ^ 2 * G0) * ρ_min⁻¹ =
        2048 * (((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min) * (σ_A + 1) ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
  refine ⟨?_, haγρ_inv⟩
  let B := 2000000 * Φ_det * (σ_A + 1) ^ 4 * Real.sqrt (n : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB_ge : 2000000 * Φ_det * (σ_A + 1) ^ 4 ≤ B := by
    dsimp only [B]; exact le_mul_of_one_le_right (by positivity) hsn_ge1
  have hscale : ∀ {C_c X : ℝ}, C_c ≤ 2000000 → X ≤ Φ_det → 0 ≤ C_c → 0 ≤ X →
      C_c * X * (σ_A + 1) ^ 2 ≤ B := fun hCc hX hCc0 hX0 ↦ by
    have h1 := mul_le_mul (mul_le_mul hCc hX hX0 (by norm_num)) hs2_le4
      (by positivity) (by positivity)
    linarith only [h1, hB_ge]
  have hscale4 : ∀ {C_c X : ℝ}, C_c ≤ 2000000 → X ≤ Φ_det → 0 ≤ C_c → 0 ≤ X →
      C_c * X * (σ_A + 1) ^ 4 ≤ B := fun hCc hX hCc0 hX0 ↦ by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hCc hX hX0 (by norm_num))
      (by positivity : 0 ≤ (σ_A + 1) ^ 4)
    linarith only [h1, hB_ge]
  have hsqrt_bd : ∀ {C_c X : ℝ}, 0 ≤ C_c → C_c ≤ 1966080 → 0 ≤ X → X ≤ Φ_det →
      Real.sqrt (C_c * X * (n : ℝ) * (σ_A + 1) ^ 2) ≤ B := fun {C_c X} hC0 hC hX0 hX ↦ by
    have h1 : Real.sqrt (C_c * X) ≤ 1966081 * Φ_det := by
      have hm := mul_le_mul hC hX hX0 (by norm_num)
      linarith only [sqrt_le_self_add_one (mul_nonneg hC0 hX0), hm, hΦ_ge1]
    have h2 : Real.sqrt (C_c * X * (n : ℝ) * (σ_A + 1) ^ 2) =
        Real.sqrt (C_c * X) * (Real.sqrt (n : ℝ) * (σ_A + 1)) := by
      rw [mul_assoc (C_c * X), Real.sqrt_mul (mul_nonneg hC0 hX0),
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by linarith only [hσA] : 0 ≤ σ_A + 1)]
    have h3 : 1966081 * Φ_det * (Real.sqrt (n : ℝ) * (σ_A + 1)) ≤ B := by
      have hm := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (by norm_num : (1966081 : ℝ) ≤ 2000000) hΦ_pos.le) (le_refl (Real.sqrt (n : ℝ)))
        (Real.sqrt_nonneg _) (by positivity)) hs_le4 (by positivity) (by positivity)
      exact (by ring : 1966081 * Φ_det * (Real.sqrt (n : ℝ) * (σ_A + 1)) =
        1966081 * Φ_det * Real.sqrt (n : ℝ) * (σ_A + 1)).le.trans
        (hm.trans_eq (by dsimp only [B]; ring))
    exact h2.le.trans ((mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ Real.sqrt (n : ℝ) * (σ_A + 1))).trans h3)
  have hα_pos := fspdaSaAlphaMax_pos (δ_1 := 8) hn hL hρ ha (by norm_num) hη hγ
  have hinv : ∀ {x : ℝ}, 0 < x → x⁻¹ ≤ B → B⁻¹ ≤ x := fun hx hxB ↦ (inv_le_comm₀ hx hB).mp hxB
  rw [inv_le_comm₀ hα_pos hB, fspdaSaAlphaMax_def]
  refine le_min (le_min (le_min ?_ ?_) (le_min (le_min ?_ ?_) ?_))
    (le_min (le_min ?_ (le_min ?_ ?_)) (le_min ?_ (le_min ?_ ?_)))
  · refine hinv (by positivity) ?_; rw [one_div, inv_inv]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * L) hs2).trans
      (hscale (C_c := 4) (X := L) (by norm_num) hL_le_Φ (by norm_num) hL.le)
  · refine hinv (by positivity) ?_; rw [one_div, inv_inv]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * L ^ 2) hs2).trans
      (hscale (C_c := 4) (X := L ^ 2) (by norm_num) hL2_le_Φ (by norm_num) ht1)
  · refine hinv (by positivity) ?_; rw [inv_div]
    calc 80 * 8 / (η * ρ_min) = 640 * ρ_min⁻¹ * η⁻¹ := by ring
      _ ≤ 640 * ρ_min⁻¹ * (1024 * (σ_A + 1) ^ 2 * H0) :=
          mul_le_mul_of_nonneg_left hη_inv (by positivity)
      _ = 655360 * (H0 / ρ_min) * (σ_A + 1) ^ 2 := by ring
      _ ≤ B := hscale (by norm_num) hHρ_le_Φ (by norm_num) (by positivity)
  · refine hinv (by positivity) ?_; rw [inv_div]
    calc 6 * 8 * γ / η = 48 * γ * η⁻¹ := by ring
      _ ≤ 48 * 1 * (1024 * (σ_A + 1) ^ 2 * H0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hγ_le1 (by norm_num)) hη_inv
            (by positivity) (by positivity)
      _ = 49152 * H0 * (σ_A + 1) ^ 2 := by ring
      _ ≤ B := hscale (by norm_num) hH_le_Φ (by norm_num) (by positivity)
  · refine hinv (by positivity) ?_; rw [inv_div]
    calc 3 * 8 / (2 * η) = 12 * η⁻¹ := by ring
      _ ≤ 12 * (1024 * (σ_A + 1) ^ 2 * H0) := mul_le_mul_of_nonneg_left hη_inv (by norm_num)
      _ = 12288 * H0 * (σ_A + 1) ^ 2 := by ring
      _ ≤ B := hscale (by norm_num) hH_le_Φ (by norm_num) (by positivity)
  · refine hinv (by positivity) ?_; rw [inv_div]
    calc 16 * (1 + 3 * L ^ 2 + 4 * 8) / (γ * ρ_min)
        = 16 * (33 + 3 * L ^ 2) * ρ_min⁻¹ * γ⁻¹ := by ring
      _ ≤ 16 * (33 * (L ^ 2 + 1)) * ρ_min⁻¹ * (2 * (σ_A + 1) ^ 2 * G0) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith only [ht1]) (by norm_num)) (by positivity)) hγ_inv
            (by positivity) (by positivity)
      _ = 1056 * ((L ^ 2 + 1) * G0 / ρ_min) * (σ_A + 1) ^ 2 := by ring
      _ ≤ B := hscale (by norm_num) hLGρ_le_Φ (by norm_num) (by positivity)
  · refine hinv (by positivity) ?_; rw [inv_div]
    calc 80 / (γ * η * ρ_min ^ 2) = 80 * (ρ_min ^ 2)⁻¹ * γ⁻¹ * η⁻¹ := by ring
      _ ≤ 80 * (ρ_min ^ 2)⁻¹ * (2 * (σ_A + 1) ^ 2 * G0) * (1024 * (σ_A + 1) ^ 2 * H0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hγ_inv (by positivity)) hη_inv
            (by positivity) (by positivity)
      _ = 163840 * (G0 * H0 / ρ_min ^ 2) * (σ_A + 1) ^ 4 := by ring
      _ ≤ B := hscale4 (by norm_num) hGH_le_Φ (by norm_num) (by positivity)
  · refine hinv (by positivity) ?_; rw [inv_div]
    have h1 : 6 * L ^ 2 / (a * γ * (n : ℝ) * ρ_min) ≤ 6 * (L ^ 2 + 1) * (a * γ * ρ_min)⁻¹ := by
      rw [show 6 * L ^ 2 / (a * γ * (n : ℝ) * ρ_min) =
        (6 * L ^ 2 * (a * γ * ρ_min)⁻¹) / (n : ℝ) by ring]
      exact (div_le_self (by positivity) hn_ge1).trans
        (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    have h2 : 6 * (L ^ 2 + 1) * (a * γ * ρ_min)⁻¹ ≤ 12288 * Φ_det * (σ_A + 1) ^ 4 := by
      have hp := mul_le_mul (mul_le_mul ha_inv_ub hγ_inv (by positivity) (by positivity))
        (le_refl ρ_min⁻¹) (by positivity) (by positivity)
      rw [show (a * γ * ρ_min)⁻¹ = a⁻¹ * γ⁻¹ * ρ_min⁻¹ by ring]
      refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 6 * (L ^ 2 + 1))).trans ?_
      rw [show 6 * (L ^ 2 + 1) * ((1024 * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * (σ_A + 1) ^ 2) *
            (2 * (σ_A + 1) ^ 2 * G0) * ρ_min⁻¹) = 12288 * ((L ^ 2 + 1) *
            ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min) * (σ_A + 1) ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL2_inv_le_Φ (by norm_num)) (by positivity)
    exact h1.trans (h2.trans (hscale4 (by norm_num) le_rfl (by norm_num) hΦ_pos.le))
  · refine hinv (Real.sqrt_pos.mpr (by positivity)) ?_; rw [← Real.sqrt_inv, inv_div]
    have hΦ_term : L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * ρ_min⁻¹ ≤ Φ_det :=
      (mul_le_mul_of_nonneg_left (by linarith only)
        (by positivity : 0 ≤ L ^ 2 * (L ^ 2 * ρ_min + 1) * H0)).trans hL2prod_le_Φ
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul ha_ub hη_inv (by positivity) (by positivity))
      (by positivity : 0 ≤ 240 * (n : ℝ) * L ^ 2 * ρ_min⁻¹)
    have h_in : 240 * a * (n : ℝ) * L ^ 2 / (η * ρ_min) ≤
        245760 * (L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * ρ_min⁻¹) * (n : ℝ) * (σ_A + 1) ^ 2 :=
      (by ring : 240 * a * (n : ℝ) * L ^ 2 / (η * ρ_min) =
        240 * (n : ℝ) * L ^ 2 * ρ_min⁻¹ * (a * η⁻¹)).le.trans (hm.trans_eq (by ring))
    exact (Real.sqrt_le_sqrt h_in).trans
      (hsqrt_bd (by norm_num) (by norm_num) (by positivity) hΦ_term)
  · refine hinv (Real.sqrt_pos.mpr (by positivity)) ?_; rw [← Real.sqrt_inv, inv_div]
    have hΦ_term : L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 ≤ Φ_det :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ L ^ 2 * (L ^ 2 * ρ_min + 1) * H0)
        (by linarith only [inv_nonneg.mpr hρ.le])).trans hL2prod_le_Φ
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul ha_ub hγ_le1 hγ.le (by positivity)) hη_inv
        (by positivity) (by positivity)) (by positivity : 0 ≤ 1920 * (n : ℝ) * L ^ 2)
    have h_in : 240 * a * 8 * γ * (n : ℝ) * L ^ 2 / η ≤
        1966080 * (L ^ 2 * (L ^ 2 * ρ_min + 1) * H0) * (n : ℝ) * (σ_A + 1) ^ 2 :=
      (by ring : 240 * a * 8 * γ * (n : ℝ) * L ^ 2 / η =
        1920 * (n : ℝ) * L ^ 2 * (a * γ * η⁻¹)).le.trans (hm.trans_eq (by ring))
    exact (Real.sqrt_le_sqrt h_in).trans
      (hsqrt_bd (by norm_num) (by norm_num) (by positivity) hΦ_term)
  · refine hinv (Real.sqrt_pos.mpr (by positivity)) ?_; rw [← Real.sqrt_inv, one_div, inv_inv]
    have hΦ_term : L ^ 2 * (L ^ 2 * ρ_min + 1) ≤ Φ_det :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ L ^ 2 * (L ^ 2 * ρ_min + 1)) hH0_ge1).trans
        ((le_mul_of_one_le_right (by positivity : 0 ≤ L ^ 2 * (L ^ 2 * ρ_min + 1) * H0)
          (by linarith only [inv_nonneg.mpr hρ.le])).trans hL2prod_le_Φ)
    have hm := mul_le_mul_of_nonneg_left ha_ub (by positivity : 0 ≤ 1920 * (n : ℝ) * L ^ 2)
    have hmul := le_mul_of_one_le_right
      (by positivity : 0 ≤ 1920 * (L ^ 2 * (L ^ 2 * ρ_min + 1)) * (n : ℝ)) hs2
    have h_in : 240 * a * 8 * (n : ℝ) * L ^ 2 ≤
        1920 * (L ^ 2 * (L ^ 2 * ρ_min + 1)) * (n : ℝ) * (σ_A + 1) ^ 2 :=
      (by ring : 240 * a * 8 * (n : ℝ) * L ^ 2 = 1920 * (n : ℝ) * L ^ 2 * a).le.trans
        (hm.trans ((by ring : 1920 * (n : ℝ) * L ^ 2 * (L ^ 2 * ρ_min + 1) =
          1920 * (L ^ 2 * (L ^ 2 * ρ_min + 1)) * (n : ℝ)).le.trans hmul))
    exact (Real.sqrt_le_sqrt h_in).trans
      (hsqrt_bd (by norm_num) (by norm_num) (by positivity) hΦ_term)

private theorem det_a_ub {L η ρ_min : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hρ : 0 ≤ ρ_min) :
    (L ^ 2 * η * ρ_min) ^ (1 / 3 : ℝ) ≤ L ^ 2 * ρ_min + 1 := by
  have h1 : L ^ 2 * η * ρ_min ≤ L ^ 2 * ρ_min :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 (sq_nonneg L)) hρ).trans_eq (by ring)
  exact (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans
    (rpow_le_self_add_one (by positivity) (by norm_num) (by norm_num))

private theorem alphaMax_inv_le_det {n : ℕ} {L ρ_min ρ_max bar_ρ_max σ_A : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max)
    (hσA : 0 ≤ σ_A) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
    let a := (L ^ 2 * η * ρ_min) ^ (1 / 3 : ℝ)
    let G0 := ρ_max ^ 2 / ρ_min + 1 / ρ_min + 1
    let H0 := 1 + G0 + ρ_max + bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 +
      bar_ρ_max ^ 2 / ρ_min + ρ_max * G0 / ρ_min
    let Φ_det := 1 + L ^ 2 + H0 + H0 / ρ_min + (L ^ 2 + 1) * G0 / ρ_min +
      G0 * H0 / ρ_min ^ 2 + (L ^ 2 + 1) * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min +
      L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * (1 + ρ_min⁻¹)
    0 ≤ Φ_det ∧
      (fspdaSaAlphaMax n L ρ_min a 8 η γ)⁻¹ ≤
        2000000 * Φ_det * (σ_A + 1) ^ 4 * Real.sqrt (n : ℝ) ∧
      (a * γ * ρ_min)⁻¹ ≤ 2048 * Φ_det * (σ_A + 1) ^ 4 := by
  intro γ η a G0 H0 Φ_det
  have hγ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη := fspdaSaEtaMax_pos (δ_1 := 8) hρ hrmax hbrmax (by norm_num) hγ
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hγ_le1 : γ ≤ 1 := gammaMax_le_one hσA
  have hη_le1 : η ≤ 1 := etaMax_le_quarter.trans (by norm_num)
  have hγ_inv : γ⁻¹ ≤ 2 * (σ_A + 1) ^ 2 * G0 := gammaMax_inv_le hρ hrmax hσA
  have hη_inv : η⁻¹ ≤ 1024 * (σ_A + 1) ^ 2 * H0 := etaMax_inv_le hρ hrmax hbrmax hσA
  have hG0_nn : 0 ≤ G0 := by dsimp only [G0]; positivity
  have hH0_ge1 : 1 ≤ H0 := by
    dsimp only [H0]; linarith only [hG0_nn, hrmax, show 0 ≤ bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 +
      bar_ρ_max ^ 2 / ρ_min + ρ_max * G0 / ρ_min by positivity]
  have ⟨hΦ_ge1, hL2_le_Φ, hH_le_Φ, hHρ_le_Φ, hLGρ_le_Φ, hGH_le_Φ, hL2_inv_le_Φ, hL2prod_le_Φ⟩ :
      1 ≤ Φ_det ∧ L ^ 2 ≤ Φ_det ∧ H0 ≤ Φ_det ∧ H0 / ρ_min ≤ Φ_det ∧
      (L ^ 2 + 1) * G0 / ρ_min ≤ Φ_det ∧ G0 * H0 / ρ_min ^ 2 ≤ Φ_det ∧
      (L ^ 2 + 1) * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min ≤ Φ_det ∧
      L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * (1 + ρ_min⁻¹) ≤ Φ_det := by
    dsimp only [Φ_det]
    exact add_nonneg_bounds8 zero_le_one (sq_nonneg L) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
  have ha_ub : a ≤ L ^ 2 * ρ_min + 1 := det_a_ub hη.le hη_le1 hρ.le
  have ha_inv_ub : a⁻¹ ≤ 1024 * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * (σ_A + 1) ^ 2 := by
    have ha_inv_eq : a⁻¹ = ((L ^ 2 * ρ_min)⁻¹) ^ (1 / 3 : ℝ) * (η⁻¹) ^ (1 / 3 : ℝ) := by
      dsimp only [a]; rw [← Real.inv_rpow (by positivity),
        show (L ^ 2 * η * ρ_min)⁻¹ = (L ^ 2 * ρ_min)⁻¹ * η⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have hp1 := rpow_le_self_add_one (r := (1 / 3 : ℝ))
      (by positivity : 0 ≤ (L ^ 2 * ρ_min)⁻¹) (by norm_num) (by norm_num)
    have hp2 : (η⁻¹) ^ (1 / 3 : ℝ) ≤ η⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hη).mpr hη_le1)
        (by norm_num)).trans_eq (Real.rpow_one _)
    rw [ha_inv_eq]
    exact (mul_le_mul hp1 (hp2.trans hη_inv) (by positivity) (by positivity)).trans_eq (by ring)
  exact ⟨zero_le_one.trans hΦ_ge1, alphaMax_inv_le_det_core hn hL hρ hσA hγ hη ha hγ_le1
    hγ_inv hη_inv hG0_nn hH0_ge1 hΦ_ge1 hL2_le_Φ hH_le_Φ hHρ_le_Φ hLGρ_le_Φ hGH_le_Φ
    hL2_inv_le_Φ hL2prod_le_Φ ha_ub ha_inv_ub⟩

private theorem det_rate_algebra {g_int c_int F0 Δ_det Φ_det σ_A α a γ ρ_min T sn : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hγ : 0 < γ) (hρ : 0 < ρ_min) (hT : 0 < T)
    (hΔ : 0 ≤ Δ_det) (hΦ : 0 ≤ Φ_det) (hσA : 0 ≤ σ_A) (hF0 : F0 ≤ Δ_det)
    (hg : g_int ≤ F0 / (α * T / 8)) (hc : c_int ≤ F0 / (a * γ * ρ_min * T / 8))
    (hα_inv : α⁻¹ ≤ 2000000 * Φ_det * (σ_A + 1) ^ 4 * sn)
    (haγρ_inv : (a * γ * ρ_min)⁻¹ ≤ 2048 * Φ_det * (σ_A + 1) ^ 4) :
    g_int ≤ 16000000 * Δ_det * Φ_det * (σ_A + 1) ^ 4 * sn / T ∧
      c_int ≤ 16000000 * Δ_det * Φ_det * (σ_A + 1) ^ 4 / T := by
  refine ⟨?_, ?_⟩
  · have hdiv : F0 / (α * T / 8) ≤ (8 * Δ_det / T) * α⁻¹ :=
      (div_le_div_of_nonneg_right hF0 (by positivity)).trans_eq (by field_simp [hα.ne', hT.ne'])
    exact hg.trans (hdiv.trans ((mul_le_mul_of_nonneg_left hα_inv (by positivity)).trans_eq
      (by ring)))
  · have hdiv : F0 / (a * γ * ρ_min * T / 8) ≤ (8 * Δ_det / T) * (a * γ * ρ_min)⁻¹ :=
      (div_le_div_of_nonneg_right hF0 (by positivity)).trans_eq
        (by field_simp [ha.ne', hγ.ne', hρ.ne', hT.ne'])
    have hm := (mul_le_mul_of_nonneg_left haγρ_inv (by positivity : 0 ≤ 8 * Δ_det / T)).trans_eq
      (by ring : (8 * Δ_det / T) * (2048 * Φ_det * (σ_A + 1) ^ 4) =
        16384 * (Δ_det * Φ_det * (σ_A + 1) ^ 4 / T))
    have hpos : 0 ≤ Δ_det * Φ_det * (σ_A + 1) ^ 4 / T := by positivity
    exact hc.trans (hdiv.trans (hm.trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (16384 : ℝ) ≤ 16000000) hpos).trans_eq
        (by ring))))

/-- Exact $\mathcal{O}((1 + \sigma_A)^4 \sqrt{n} / T)$ convergence rate of `FSPDA-SA` with zero
residual noise floor when stochastic gradients are deterministic ($\bar{\sigma}^2 = 0$), under
$a = (L^2 \eta \rho_{\min})^{1/3}$ and $\alpha = \alpha_{\max}$. A pure universal numeric
constant `C_det` sits outside all problem-instance quantifiers. -/
theorem fspdaSa_deterministic_rate :
    ∃ C_det : ℝ, 0 < C_det ∧
      ∀ {n d : ℕ} {Ξ_i : Fin n → Type u₁} {Ξ_a : Type u₂} {E : Type u₃}
        [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
        (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
        (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
        {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
        {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
        {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
        {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
        {mask : Ξ_a → E × Fin d → ℝ},
        IsSmoothLowerBounded L f_star f gradf →
        HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask) →
        HasBoundedGradVar P_i gradf stocGrad σ →
        HasBoundedGraphVar P_a mask A σ_A →
        0 < n → 0 < L → avgVar σ = 0 →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
          {T : ℕ}, 0 < T →
          let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
          let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
          let a := (L ^ 2 * η * ρ_min) ^ (1 / 3 : ℝ)
          let α := fspdaSaAlphaMax n L ρ_min a 8 η γ
          let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
          let μ_stop := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
          let x_stop (p : (Fin T → (∀ i, Ξ_i i) × Ξ_a) × Fin T) :=
            (fspdaSaFinTraj α 1 η γ stocGrad A mask x₀ lam₀ T p.1 p.2.castSucc).1
          let G0 := ρ_max ^ 2 / ρ_min + 1 / ρ_min + 1
          let H0 := 1 + G0 + ρ_max + bar_ρ_max ^ 2 * G0 / ρ_min ^ 2 +
            bar_ρ_max ^ 2 / ρ_min + ρ_max * G0 / ρ_min
          let Φ_det := 1 + L ^ 2 + H0 + H0 / ρ_min + (L ^ 2 + 1) * G0 / ρ_min +
            G0 * H0 / ρ_min ^ 2 + (L ^ 2 + 1) * ((L ^ 2 * ρ_min)⁻¹ + 1) * H0 * G0 / ρ_min +
            L ^ 2 * (L ^ 2 * ρ_min + 1) * H0 * (1 + ρ_min⁻¹)
          let Δ_det := (globalObj f (netAvg x₀) - f_star) +
            (L ^ 2 * ρ_min + 1) *
              (2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
                4 * (ρ_min⁻¹ + 1) *
                  (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 +
                    ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2))
          0 < α ∧ 0 < η ∧ 0 < γ ∧
            ∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂(μ_traj.prod μ_stop) ≤
                C_det * Δ_det * Φ_det * (σ_A + 1) ^ 4 * Real.sqrt (n : ℝ) / (T : ℝ) ∧
              ∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
                  ∂(μ_traj.prod μ_stop) ≤
                C_det * Δ_det * Φ_det * (σ_A + 1) ^ 4 / (T : ℝ) := by
  refine ⟨16000000, by norm_num, ?_⟩
  intro n d Ξ_i Ξ_a E _ _ _ _ P_i _ P_a _ L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A
    f gradf stocGrad σ A mask hsmooth hspec hvar hvarA hn hL hσ0 x₀ lam₀ T hT
    γ η a α μ_traj μ_stop x_stop G0 H0 Φ_det Δ_det
  have hρ := hspec.1; have hrmax := hspec.rho_max_pos; have hbrmax := hspec.bar_rho_max_pos
  have hσA := hvarA.2.1; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hγ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη := fspdaSaEtaMax_pos (δ_1 := 8) hρ hrmax hbrmax (by norm_num) hγ
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hα := fspdaSaAlphaMax_pos (δ_1 := 8) hn hL hρ ha (by norm_num) hη hγ
  have hvalid := isFspdaSaValidStepSizes_of_le hn hL hρ hrmax hbrmax hσA
    ha (by norm_num) hγ le_rfl hη le_rfl hα le_rfl
  obtain ⟨hg, hc⟩ := fspdaSa_main_convergence P_i P_a hsmooth hspec hvar hvarA hn ha hvalid
    x₀ lam₀ hT
  simp only [hσ0, zero_div, mul_zero, add_zero] at hg hc
  have hγ_le1 : γ ≤ 1 := gammaMax_le_one hσA; have hη_le_q : η ≤ 1 / 4 := etaMax_le_quarter
  have hη_le1 : η ≤ 1 := hη_le_q.trans (by norm_num)
  have hα_le_η : α ≤ η := alphaMax_le_eta hη.le
  have ha_ub : a ≤ L ^ 2 * ρ_min + 1 := det_a_ub hη.le hη_le1 hρ.le
  let F0 := fspdaSaPointPotential a (a * η / 1)
      (((η * 1 + γ) * (8 * η * a) - 2 * η * γ * a) / (2 * 1 * (a * η / 1)))
      (8 * η * a) α η f gradf A (expectedMask P_a mask) x₀ lam₀ - f_star
  have hF0_ub : F0 ≤ Δ_det := by
    have h1 := fspdaSa_potential_init_le (f_star := f_star) (f := f) (gradf := gradf)
      hspec ha hη hγ hη_le_q hγ_le1 hα_le_η hα.le x₀ lam₀
    have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x₀
    have h2 := mul_le_mul_of_nonneg_right ha_ub (by positivity : 0 ≤
      2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
        4 * (ρ_min⁻¹ + 1) *
          (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 + ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2))
    dsimp only [F0, Δ_det]; linarith only [h1, h2]
  have hΔ_nn : 0 ≤ Δ_det := (sub_nonneg.mpr (fspdaSa_potential_step P_i P_a hsmooth hspec
    hvar hvarA hn ha hvalid x₀ lam₀).1.2).trans hF0_ub
  obtain ⟨hΦ_nn, hα_inv, haγρ_inv⟩ := alphaMax_inv_le_det hn hL hρ hrmax hbrmax hσA
  have hα_inv' : α⁻¹ ≤ 2000000 * Φ_det * (σ_A + 1) ^ 4 * Real.sqrt (n : ℝ) := hα_inv
  have haγρ_inv' : (a * γ * ρ_min)⁻¹ ≤ 2048 * Φ_det * (σ_A + 1) ^ 4 := haγρ_inv
  exact ⟨hα, hη, hγ, det_rate_algebra hα ha hγ hρ hT_pos hΔ_nn hΦ_nn hσA
    hF0_ub hg hc hα_inv' haγρ_inv'⟩

/-! ### 4. Polyak–Łojasiewicz Deterministic and Stochastic Rates -/

/-- Deterministic-gradient geometric Polyak–Łojasiewicz rate for `FSPDA-SA` ($\bar{\sigma}^2 = 0$,
$a = 1$, $\beta = 1$, $\delta_1 = 8$, $\alpha = \alpha_{\max}$): the expected optimality plus
consensus error decays geometrically as $2 (1 - \delta)^T (F_0 - f_\star)$. -/
theorem fspdaSa_pl_deterministic_rate {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L μ f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A)
    (hpl : TauCeti.IsPolyakLojasiewicz μ f_star (globalObj f) (globalGrad gradf))
    (hn : 0 < n) (hL : 0 < L) (hσ0 : avgVar σ = 0)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) (T : ℕ) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
    let α := fspdaSaAlphaMax n L ρ_min 1 8 η γ
    let R := expectedMask P_a mask
    let b := 1 * η / 1
    let d_coef := 8 * η * 1
    let c := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
    let δ := fspdaSaPlRate μ ρ_min 8 α 1 η γ
    let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
    let s_T (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) :=
      fspdaSaFinTraj α 1 η γ stocGrad A mask x₀ lam₀ T ω (Fin.last T)
    (0 < δ ∧ δ < 1) ∧
      Integrable (fun ω ↦ globalObj f (netAvg (s_T ω).1) - f_star +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1) μ_traj ∧
      ∫ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
        (globalObj f (netAvg (s_T ω).1) - f_star +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1)
        ∂μ_traj ≤
      2 * (1 - δ) ^ T * (fspdaSaPointPotential 1 b c d_coef α η f gradf A R x₀ lam₀ - f_star) := by
  intro γ η α R b d_coef c δ μ_traj s_T
  obtain ⟨_, _, hα, hvalid_fn⟩ := exists_isFspdaSaValidStepSizes hn hL hspec.1
    hspec.rho_max_pos hspec.bar_rho_max_pos hvarA.2.1 zero_lt_one (le_refl 8)
  have hvalid := hvalid_fn α hα le_rfl
  obtain ⟨hδ, hpl_T⟩ := fspdaSa_pl_iterated_convergence P_i P_a hsmooth hspec hvar hvarA hpl
    hn zero_lt_one hvalid x₀ lam₀ T
  rw [hσ0, mul_zero, zero_div, zero_div, add_zero] at hpl_T
  obtain ⟨hsum_int, hint_mono⟩ := fspdaSa_pl_obj_cons_integrable_and_le P_i P_a hsmooth hspec
    hvar hvarA hn hvalid x₀ lam₀ T
  dsimp only [R, b, d_coef, c, μ_traj, s_T] at hint_mono ⊢
  exact ⟨hδ, hsum_int, hint_mono.trans
    ((mul_le_mul_of_nonneg_left hpl_T (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))⟩

/-- Stochastic Polyak–Łojasiewicz convergence rate for `FSPDA-SA` (`0 < avgVar σ`, $a = 1$,
$\beta = 1$, $\delta_1 = 8$, $\alpha = c \ln(T) / (n^2 T)$ with $c = 8 n^2 / \mu$): for all
$T \ge T_0$, the expected optimality plus consensus error is at most
`C_pl * (L + n^2) * avgVar σ * Real.log T / (μ^2 * n * T)`, with a pure universal numeric
constant `C_pl` outside all problem-instance quantifiers. -/
theorem fspdaSa_pl_stochastic_rate :
    ∃ C_pl : ℝ, 0 < C_pl ∧
      ∀ {n d : ℕ} {Ξ_i : Fin n → Type u₁} {Ξ_a : Type u₂} {E : Type u₃}
        [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
        (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
        (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
        {L μ f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
        {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
        {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
        {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
        {mask : Ξ_a → E × Fin d → ℝ},
        IsSmoothLowerBounded L f_star f gradf →
        HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask) →
        HasBoundedGradVar P_i gradf stocGrad σ →
        HasBoundedGraphVar P_a mask A σ_A →
        TauCeti.IsPolyakLojasiewicz μ f_star (globalObj f) (globalGrad gradf) →
        0 < n → 0 < L → 0 < avgVar σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)),
          let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
          let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max 8 γ
          ∃ T_0 : ℕ, 3 ≤ T_0 ∧
            ∀ T : ℕ, T_0 ≤ T →
              let c := 8 * (n : ℝ) ^ 2 / μ
              let α := c * Real.log (T : ℝ) / ((n : ℝ) ^ 2 * (T : ℝ))
              let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
              let s_T (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) :=
                fspdaSaFinTraj α 1 η γ stocGrad A mask x₀ lam₀ T ω (Fin.last T)
              0 < α ∧ α ≤ fspdaSaAlphaMax n L ρ_min 1 8 η γ ∧
                Integrable (fun ω ↦ globalObj f (netAvg (s_T ω).1) - f_star +
                  (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1)
                  μ_traj ∧
                ∫ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
                  (globalObj f (netAvg (s_T ω).1) - f_star +
                    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s_T ω).1)
                  ∂μ_traj ≤
                  C_pl * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) /
                    (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by
  refine ⟨130, by norm_num, ?_⟩
  intro n d Ξ_i Ξ_a E _ _ _ _ P_i _ P_a _ L μ f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A
    f gradf stocGrad σ A mask hsmooth hspec hvar hvarA hpl hn hL hσ x₀ lam₀ γ η
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ := hpl.pos; have hρ := hspec.1; have hrmax := hspec.rho_max_pos; have hσA := hvarA.2.1
  have hγ : 0 < γ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη : 0 < η := fspdaSaEtaMax_pos (δ_1 := 8) hρ hrmax hspec.bar_rho_max_pos (by norm_num) hγ
  have hγ_le1 : γ ≤ 1 := gammaMax_le_one hσA; have hη_le_q : η ≤ 1 / 4 := etaMax_le_quarter
  let δ_branch_cap : ℝ := (4 / μ) *
    min (γ * ρ_min / 16) (min (min (η * ρ_min / 3) (η / (24 * γ))) (η / 12))
  have hδb_pos : 0 < δ_branch_cap := mul_pos (by positivity)
    (lt_min (by positivity) (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
  let C_c_noise : ℝ := (n : ℝ) * L ^ 2 * (5 / (η * ρ_min) + 40 * γ / η + 40) + 4 * (n : ℝ) ^ 2
  have hCcn_pos : 0 < C_c_noise := by dsimp only [C_c_noise]; positivity
  let α_cap : ℝ := min (min η (fspdaSaAlphaMax n L ρ_min 1 8 η γ))
    (min δ_branch_cap ((n : ℝ) ^ 2 / C_c_noise))
  have hα_cap_pos : 0 < α_cap :=
    lt_min (lt_min hη (fspdaSaAlphaMax_pos (δ_1 := 8) hn hL hρ zero_lt_one (by norm_num) hη hγ))
      (lt_min hδb_pos (by positivity))
  let Δ_init : ℝ := (globalObj f (netAvg x₀) - f_star) +
    2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x₀ +
    4 * (ρ_min⁻¹ + 1) *
      (‖Aᵀ.toEuclideanLin lam₀‖ ^ 2 + ‖stackedGrad gradf (oneTensor n (netAvg x₀))‖ ^ 2)
  have hΔ_nn : 0 ≤ Δ_init := by
    have hf := sub_nonneg.mpr (hsmooth.le_globalObj hn (netAvg x₀))
    have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x₀
    dsimp only [Δ_init]; positivity
  let raw_T0 : ℝ := max ((16 / (μ * α_cap)) ^ 2) (Δ_init * μ ^ 2 * (n : ℝ) / avgVar σ)
  let T_0 : ℕ := max 3 (Nat.ceil raw_T0)
  refine ⟨T_0, le_max_left _ _, fun T hT ↦ ?_⟩
  intro c α μ_traj s_T
  have hT_ge3_r : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_left _ _).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_ge3_r]
  have hlog_ge1 : 1 ≤ Real.log (T : ℝ) := by
    have he3 : Real.exp 1 ≤ (T : ℝ) := by linarith only [Real.exp_one_lt_d9, hT_ge3_r]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he3)
  have hlog_pos : 0 < Real.log (T : ℝ) := by linarith only [hlog_ge1]
  have hα_eq : α = 8 * Real.log (T : ℝ) / (μ * (T : ℝ)) := by
    dsimp only [α, c]; field_simp [hn_pos.ne', hμ.ne', hT_pos.ne']
  have hα0 : 0 < α := by rw [hα_eq]; positivity
  have hT_ge_raw : raw_T0 ≤ (T : ℝ) :=
    (Nat.le_ceil raw_T0).trans (by exact_mod_cast (le_max_right 3 _).trans hT)
  have hα_le_cap : α ≤ α_cap := by
    have hsT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hlog_bd : Real.log (T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
      have hsq : Real.log (T : ℝ) = 2 * Real.log (Real.sqrt (T : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (Real.sqrt (T : ℝ)) =
            ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (T : ℝ)) by norm_num,
          ← Real.log_pow, Real.sq_sqrt hT_pos.le]
      linarith only [hsq, Real.log_le_sub_one_of_pos hsT_pos]
    have hα_sqrt : α ≤ 16 / (μ * Real.sqrt (T : ℝ)) := by
      rw [hα_eq]
      have h8 : 8 * Real.log (T : ℝ) ≤ 16 * Real.sqrt (T : ℝ) := by linarith only [hlog_bd]
      refine (div_le_div_of_nonneg_right h8 (by positivity)).trans_eq ?_
      calc 16 * Real.sqrt (T : ℝ) / (μ * (T : ℝ))
          = 16 * Real.sqrt (T : ℝ) / (μ * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))) := by
            rw [Real.mul_self_sqrt hT_pos.le]
        _ = 16 / (μ * Real.sqrt (T : ℝ)) := by field_simp [hμ.ne', hsT_pos.ne']
    have hsT_ge : 16 / (μ * α_cap) ≤ Real.sqrt (T : ℝ) := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ 16 / (μ * α_cap))] using
        Real.sqrt_le_sqrt ((le_max_left _ _).trans hT_ge_raw)
    have h3 := (div_le_iff₀ (by positivity : 0 < μ * α_cap)).mp hsT_ge
    exact hα_sqrt.trans ((div_le_iff₀ (by positivity)).mpr (h3.trans_eq
      (by ring : Real.sqrt (T : ℝ) * (μ * α_cap) = α_cap * (μ * Real.sqrt (T : ℝ)))))
  have hα_le_η : α ≤ η := hα_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα_le_amax : α ≤ fspdaSaAlphaMax n L ρ_min 1 8 η γ :=
    hα_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα_le_δb : α ≤ δ_branch_cap :=
    hα_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_le_c : α ≤ (n : ℝ) ^ 2 / C_c_noise :=
    hα_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvalid := isFspdaSaValidStepSizes_of_le hn hL hρ hrmax hspec.bar_rho_max_pos hσA
    zero_lt_one (by norm_num) hγ le_rfl hη le_rfl hα0 hα_le_amax
  obtain ⟨hδ_bd, hpl_T⟩ := fspdaSa_pl_iterated_convergence P_i P_a hsmooth hspec hvar hvarA hpl
    hn zero_lt_one hvalid x₀ lam₀ T
  obtain ⟨hsum_int, hint_mono⟩ := fspdaSa_pl_obj_cons_integrable_and_le P_i P_a hsmooth hspec
    hvar hvarA hn hvalid x₀ lam₀ T
  refine ⟨hα0, hα_le_amax, hsum_int, ?_⟩
  let R := expectedMask P_a mask; let b := 1 * η / 1
  let d_coef := 8 * η * 1; let c_pot := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
  let δ := fspdaSaPlRate μ ρ_min 8 α 1 η γ
  have hδ_eq : δ = α * μ / 4 := by
    dsimp only [δ]; rw [fspdaSaPlRate_at_eight, mul_one]
    have hαμ : α * μ / 4 ≤ min (γ * ρ_min / 16)
        (min (min (η * ρ_min / 3) (η / (24 * γ))) (η / 12)) := by
      refine (by ring : α * μ / 4 = α * (μ / 4)).le.trans
        ((mul_le_mul_of_nonneg_right hα_le_δb (by positivity : 0 ≤ μ / 4)).trans_eq ?_)
      dsimp only [δ_branch_cap]; field_simp [hμ.ne']
    exact (congrArg (min · _) (min_eq_left (hαμ.trans (min_le_left _ _)))).trans
      (min_eq_left (hαμ.trans (min_le_right _ _)))
  have hF0_ub : fspdaSaPointPotential 1 b c_pot d_coef α η f gradf A R x₀ lam₀ -
      f_star ≤ Δ_init := by
    have h1 := fspdaSa_potential_init_le (f_star := f_star) (f := f) (gradf := gradf)
      hspec zero_lt_one hη hγ hη_le_q hγ_le1 hα_le_η hα0.le x₀ lam₀
    dsimp only [R, b, c_pot, d_coef, Δ_init]; linarith only [h1]
  have h1mδ_ub : (1 - δ) ^ T ≤ (T : ℝ)⁻¹ ^ 2 := by
    have h1m_le_exp : 1 - δ ≤ Real.exp (-δ) := by
      simpa only [sub_eq_add_neg, add_comm (-δ) 1] using Real.add_one_le_exp (-δ)
    have hpow := pow_le_pow_left₀ (by linarith only [hδ_bd.2] : 0 ≤ 1 - δ) h1m_le_exp T
    have hexp_pow : (Real.exp (-δ)) ^ T = Real.exp (-((T : ℝ) * δ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hTδ : (T : ℝ) * δ = 2 * Real.log (T : ℝ) := by
      rw [hδ_eq, hα_eq]; field_simp [hT_pos.ne', hμ.ne']; ring
    have hexp_T2 : Real.exp (-(2 * Real.log (T : ℝ))) = (T : ℝ)⁻¹ ^ 2 := by
      rw [Real.exp_neg,
        show (2 : ℝ) * Real.log (T : ℝ) = ((2 : ℕ) : ℝ) * Real.log (T : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hT_pos, inv_pow]
    exact hpow.trans_eq (hexp_pow.trans (by rw [hTδ, hexp_T2]))
  have hterm1 : (1 - δ) ^ T * (fspdaSaPointPotential 1 b c_pot d_coef α η f gradf A R x₀ lam₀ -
        f_star) ≤ avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by
    have hF0_nn : 0 ≤ fspdaSaPointPotential 1 b c_pot d_coef α η f gradf A R x₀ lam₀ - f_star :=
      sub_nonneg.mpr
        (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn zero_lt_one hvalid x₀ lam₀).1.2
    have h1 := mul_le_mul h1mδ_ub hF0_ub hF0_nn (by positivity)
    have hΔ_div : ((T : ℝ) ^ 2)⁻¹ * Δ_init ≤ avgVar σ / (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by
      have hm := (div_le_iff₀ hσ).mp ((le_max_right _ _).trans hT_ge_raw)
      rw [inv_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hT_pos) (by positivity)]
      nlinarith only [hm, hT_pos, hσ]
    have hlog_mul : avgVar σ / (μ ^ 2 * (n : ℝ) * (T : ℝ)) ≤
        avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) :=
      (le_mul_of_one_le_right (by positivity) hlog_ge1).trans_eq (by ring)
    rw [inv_pow] at h1
    exact h1.trans (hΔ_div.trans hlog_mul)
  have hC_ub : fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η ≤ L / 2 + 2 * (n : ℝ) ^ 2 := by
    have hpot_c := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn zero_lt_one
      hvalid x₀ lam₀).2.2
    have htail : 1 * (n : ℝ) * α * L ^ 2 *
          (5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8) +
        1 * 8 * (n : ℝ) ^ 2 * α / 2 ≤ (n : ℝ) ^ 2 := by
      rw [show 1 * (n : ℝ) * α * L ^ 2 *
          (5 / (η * 1 * ρ_min) + 5 * 8 * γ / (η * 1) + 5 * 8) +
          1 * 8 * (n : ℝ) ^ 2 * α / 2 = C_c_noise * α by dsimp only [C_c_noise]; ring]
      exact (le_div_iff₀' hCcn_pos).mp hα_le_c
    dsimp only [b, c_pot, d_coef]; linarith only [hpot_c, htail]
  have hterm2 : (fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η * α ^ 2 * avgVar σ / (n : ℝ)) /
        δ ≤
      64 * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by
    rw [show (fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η * α ^ 2 * avgVar σ / (n : ℝ)) /
        δ = 4 * fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η * α * avgVar σ / (μ * (n : ℝ)) by
      rw [hδ_eq]; field_simp [hμ.ne', hα0.ne', hn_pos.ne']]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC_ub (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : 0 ≤ α * avgVar σ / (μ * (n : ℝ)))
    have hmid : 4 * fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η * α * avgVar σ /
          (μ * (n : ℝ)) ≤ (2 * L + 8 * (n : ℝ) ^ 2) * α * avgVar σ / (μ * (n : ℝ)) :=
      (by ring : 4 * fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η * α * avgVar σ /
          (μ * (n : ℝ)) = 4 * fspdaSaNoiseConst n L ρ_min 1 b c_pot d_coef α η *
            (α * avgVar σ / (μ * (n : ℝ)))).trans_le (hm.trans_eq (by ring))
    refine hmid.trans ?_
    rw [hα_eq, show (2 * L + 8 * (n : ℝ) ^ 2) * (8 * Real.log (T : ℝ) / (μ * (T : ℝ))) *
        avgVar σ / (μ * (n : ℝ)) =
      (16 * L + 64 * (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) /
        (μ ^ 2 * (n : ℝ) * (T : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) hσ.le) hlog_pos.le) (by positivity)
  have htot : 2 * (avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) +
        64 * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ))) ≤
      130 * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by
    let u := avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ))
    have h1 : u ≤ (L + (n : ℝ) ^ 2) * u := le_mul_of_one_le_left (by positivity : 0 ≤ u)
      (by have hnsq : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_ge1; linarith only [hL, hnsq])
    calc 2 * (avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)) +
          64 * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) / (μ ^ 2 * (n : ℝ) * (T : ℝ)))
        = 2 * u + 128 * ((L + (n : ℝ) ^ 2) * u) := by dsimp only [u]; ring
      _ ≤ 2 * ((L + (n : ℝ) ^ 2) * u) + 128 * ((L + (n : ℝ) ^ 2) * u) := by linarith only [h1]
      _ = 130 * (L + (n : ℝ) ^ 2) * avgVar σ * Real.log (T : ℝ) /
          (μ ^ 2 * (n : ℝ) * (T : ℝ)) := by dsimp only [u]; ring
  dsimp only [R, b, c_pot, d_coef, δ, μ_traj, s_T] at hint_mono hterm1 hterm2 hpl_T ⊢
  exact hint_mono.trans ((mul_le_mul_of_nonneg_left
    (hpl_T.trans (add_le_add hterm1 hterm2)) (by norm_num)).trans htot)

end RateTheorems

end Papers.arxiv_2410_18774

end
