module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_14054.IANSGD

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# IAN-SGD Descent Inequality under Generalized PŁ Geometry (Lemma 3, Appendix J)

Formalization of Lemma 3 (, Section 6.3, lines 553–560; Appendix J,
lines 1635–1697) of Yang, Tripp, Sun, Zou, and Zhou, *Adaptive Gradient Normalization and
Independent Sampling for (Stochastic) Generalized-Smooth Optimization* (`arXiv:2410.14054`, TMLR
07/2025 camera-ready source).

## Main declarations

- `Optimization.ianSgdPLStepSize`: learning rate rule of Lemma 3.
- `Optimization.ianSgd_pl_progress_lower_bound`: exact pointwise lower bound
  `γ^(3/2) * (L₁ * (2τ₁² + 1))^(1/2) * g^(2-β) - γ² * L₁ * (2τ₁² + 1) ≤ γ * g² / h^β`
  for all `0 ≤ β ≤ 1`.
- `Optimization.ianSgd_pl_noise_absorption`: pointwise noise-plus-bias absorption bound under the
  exact denominator `((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2)) ^ 2` of Lemma 3.
- `Optimization.ianSgd_genPL_descent`: Lemma 3 for `0 < β ≤ 1` (`α ≤ β`), stated directly on the
  actual IAN-SGD iterate `ianSgdIterate` starting from deterministic `w₀ : E`, proving the
  one-step expected descent inequality under Assumptions 1, 2, 3, and 4.
- `Optimization.ianSgd_genPL_descent_zero_beta`: companion unnormalized `α = β = 0` theorem
  (with arbitrary scaling `Γ : ℝ`, avoiding `1 / 0`).

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 6.3, Lemma 3 (, lines 553–560;
  eq. `\ref{eq: IAN-SGD PL recursion}`; Appendix J lines 1635–1697, eqs. `\ref{LHS stochastic PL}`
  and `\ref{descent PL2 stochastic}`): `Optimization.ianSgdPLStepSize`,
  `Optimization.ianSgd_pl_progress_lower_bound`, `Optimization.ianSgd_pl_noise_absorption`,
  `Optimization.ianSgd_genPL_descent`, `Optimization.ianSgd_genPL_descent_zero_beta`.

## Formalization Notes

None for the statement of Lemma 3; see `README.md#formalization-notes` for minor intermediate
proof typos in Appendix J bypassed by our direct proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient RealInnerProductSpace

namespace Optimization

section Lemma3

/-- Canonical learning rate for IAN-SGD under generalized PŁ geometry:
`γ = (2 μ ε)^((4 - 2 β) / ρ) * min (1 / (4 L₀ (2 τ₁² + 1)), ...)` -/
noncomputable def ianSgdPLStepSize (L₀ L₁ μ ρ β τ₁ τ₂ ε : ℝ) : ℝ :=
  (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
    min (1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
      (min (1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)))
        (min (1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))
          (L₁ * (2 * τ₁ ^ 2 + 1) /
            (16 * ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)) ^ 2))))

/-- Definitional unfolding of `Optimization.ianSgdPLStepSize`. -/
theorem ianSgdPLStepSize_def (L₀ L₁ μ ρ β τ₁ τ₂ ε : ℝ) :
    ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε =
      (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
        min (1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
          (min (1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)))
            (min (1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))
              (L₁ * (2 * τ₁ ^ 2 + 1) /
                (16 * ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)) ^ 2)))) :=
  rfl

/-- Positivity of `ianSgdPLStepSize`. -/
theorem ianSgdPLStepSize_pos {L₀ L₁ μ ρ β τ₁ τ₂ ε : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hμ : 0 < μ) (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1)
    (hτ₂ : 0 < τ₂) (hε : 0 < ε) :
    0 < ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have hpow1 : 0 < (2 * μ * ε) ^ ((4 - 2 * β) / ρ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpow2 : 0 < (2 * τ₂ / (1 - τ₁)) ^ β :=
    Real.rpow_pos_of_pos (div_pos (by linarith) h1τ) β
  have hsum : 0 < (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ) := by positivity
  simp only [ianSgdPLStepSize]
  exact mul_pos hpow1
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

private lemma one_le_two_mul_C₁_rpow {τ₁ β : ℝ} (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1)
    (hβ1 : β ≤ 1) :
    (2 * ((1 + τ₁) / (1 - τ₁))) ^ β ≤ (2 * τ₁ + 2) / (1 - τ₁) := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have heq : 2 * ((1 + τ₁) / (1 - τ₁)) = (2 * τ₁ + 2) / (1 - τ₁) := by ring
  have hge1 : 1 ≤ (2 * τ₁ + 2) / (1 - τ₁) := by
    rw [one_le_div h1τ]; linarith
  rw [heq]
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hβ1

/-- Pointwise gradient lower bound eliminating normalization randomness for generalized PŁ descent:
for `0 ≤ β ≤ 1` and `γ` satisfying the two normalization step-size bounds,
`γ ^ (3 / 2) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2) * g ^ (2 - β) -`
`  γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤ γ * g ^ 2 / hβ`. -/
theorem ianSgd_pl_progress_lower_bound {L₁ β τ₁ τ₂ γ g g' : ℝ}
    (hL₁ : 0 < L₁) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1) (hτ₂ : 0 < τ₂) (hγ_pos : 0 < γ)
    (hγ2 : γ ≤ 1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)))
    (hγ3 : γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))
    (hg : 0 ≤ g) (hg' : 0 ≤ g') (herr : g' ≤ (1 + τ₁) * g + τ₂) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let hβ := max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * g' + δ) ^ β)
    γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ (2 - β) -
        γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
      γ * g ^ 2 / hβ := by
  intro A δ hβ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hC₁2 : (2 * ((1 + τ₁) / (1 - τ₁))) ^ β ≤ (2 * τ₁ + 2) / (1 - τ₁) :=
    one_le_two_mul_C₁_rpow hτ₁0 hτ₁1 hβ1
  have hγ_c2 : 4 * L₁ * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * (2 * τ₁ ^ 2 + 1) * γ ≤ 1 := by
    have hden_pos : 0 < 4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) := by positivity
    have h1 := (le_div_iff₀ hden_pos).1 hγ2
    have hC_nn : 0 ≤ (2 * ((1 + τ₁) / (1 - τ₁))) ^ β := Real.rpow_nonneg (by positivity) β
    have h2 : 4 * L₁ * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * (2 * τ₁ ^ 2 + 1) * γ ≤
        4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) * γ := by
      have hfac := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC₁2 (by positivity : 0 ≤ 4 * L₁))
        (mul_nonneg hτ_pos.le hγ_pos.le)
      linarith
    linarith
  have hc_lt1 : L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1 := by
    have hge1 : 1 ≤ (2 * ((1 + τ₁) / (1 - τ₁))) ^ β :=
      Real.one_le_rpow (by
        rw [show 2 * ((1 + τ₁) / (1 - τ₁)) = (2 * τ₁ + 2) / (1 - τ₁) by ring, one_le_div h1τ]
        linarith) hβ0
    have h0 : L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤
        4 * L₁ * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * (2 * τ₁ ^ 2 + 1) * γ := by
      nlinarith [mul_nonneg (mul_nonneg hL₁.le hτ_pos.le) hγ_pos.le]
    linarith
  have hγ_32 : γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) =
      γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hγ_pos, Real.rpow_one, mul_assoc,
      ← Real.mul_rpow hγ_pos.le (by positivity : 0 ≤ L₁ * (2 * τ₁ ^ 2 + 1))]
    congr 2; ring
  have hlow := ianSgd_progress_lower_bound hL₁ hβ0 hβ1 hτ₁0 hτ₁1 hτ₂ hγ_pos hγ3 hg hg' herr
  refine le_trans ?_ hlow
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp only [sub_zero, Real.rpow_two, Real.rpow_zero, mul_one]
    have h1 : (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) hc_lt1 (by norm_num)
    have h2 : γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ 2 ≤ γ * g ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hγ_pos.le) (sq_nonneg g)
      linarith
    have h3 : γ * g ^ 2 ≤ g ^ 2 / (4 * 1 * L₁ * (2 * τ₁ ^ 2 + 1)) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * 1 * L₁ * (2 * τ₁ ^ 2 + 1))]
      have := mul_le_mul_of_nonneg_right hγ_c2 (sq_nonneg g)
      simp only [Real.rpow_zero] at this
      linarith
    have hnn : 0 ≤ γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) := by positivity
    rw [hγ_32]
    exact le_min (by linarith) (by linarith)
  · have hc_pos : 0 < L₁ * γ * (2 * τ₁ ^ 2 + 1) := by positivity
    have htech := mul_rpow_le_rpow_add_rpow (x := g) (C := (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (β / 2))
      (Δ := β) (w := 2 - β) (w' := 2) hg
      (Real.rpow_nonneg hc_pos.le _) (Real.rpow_le_one hc_pos.le hc_lt1 (by positivity))
      hβ_pos (by linarith) (by linarith) (by ring_nf; rfl)
    have hC_exp : ((L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (β / 2)) ^ (2 / β) =
        L₁ * γ * (2 * τ₁ ^ 2 + 1) := by
      rw [← Real.rpow_mul hc_pos.le]
      have : β / 2 * (2 / β) = 1 := by field_simp [hβ_pos.ne']
      rw [this, Real.rpow_one]
    rw [hC_exp] at htech
    have hC_ge : (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) ≤
        (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (β / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hc_pos hc_lt1 (by linarith)
    rw [Real.rpow_two] at htech
    have hmul_left : γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ (2 - β) -
        γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤ γ * g ^ 2 := by
      have h1 : (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ (2 - β) ≤
          g ^ 2 + L₁ * γ * (2 * τ₁ ^ 2 + 1) :=
        (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hg _)).trans htech
      have h2 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      linarith
    have hmul_right : γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ (2 - β) -
        γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
        g ^ (2 - β) / (4 * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * L₁ * (2 * τ₁ ^ 2 + 1)) := by
      have hsqrt_le : γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) ≤ γ :=
        mul_le_of_le_one_right hγ_pos.le (Real.rpow_le_one hc_pos.le hc_lt1 (by norm_num))
      have hγ_le_inv :
          γ ≤ 1 / (4 * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * L₁ * (2 * τ₁ ^ 2 + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h1 : γ * (L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) * g ^ (2 - β) ≤
          g ^ (2 - β) / (4 * (2 * ((1 + τ₁) / (1 - τ₁))) ^ β * L₁ * (2 * τ₁ ^ 2 + 1)) := by
        have hstep := mul_le_mul_of_nonneg_right (hsqrt_le.trans hγ_le_inv)
          (Real.rpow_nonneg hg (2 - β))
        simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hstep
      have hnn : 0 ≤ γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) := by positivity
      linarith
    rw [hγ_32]
    exact le_min hmul_left hmul_right

/-- Pointwise noise-plus-bias absorption bound for generalized PŁ IAN-SGD descent:
splitting `g ≤ 1` vs `1 < g` directly on the un-weakened noise term proves
`(1 / 2) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) +`
`  (1 / 4) * γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤`
`  (γ / (4 * h ^ β)) * g ^ 2 +`
`  (1 / 8) * γ ^ (3 / 2) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2) * (2 * μ * ε) ^ ((2 - β) / ρ)`
for all `g ≥ 0` and `h ≥ 1`. -/
theorem ianSgd_pl_noise_absorption {L₀ L₁ α μ ρ β τ₁ τ₂ ε γ g h : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) (hρ : 0 < ρ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1)
    (hγ_pos : 0 < γ) (hg : 0 ≤ g) (hh : 1 ≤ h)
    (hγ4 : γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
      (L₁ * (2 * τ₁ ^ 2 + 1) /
        (16 * ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)) ^ 2))) :
    (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) +
        (1 / 4 : ℝ) * γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
      (γ / (4 * h ^ β)) * g ^ 2 +
        (1 / 8 : ℝ) * γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) *
          (2 * μ * ε) ^ ((2 - β) / ρ) := by
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have h2με_pos : 0 < 2 * μ * ε := by positivity
  set S : ℝ := 2 * τ₁ ^ 2 + 1
  set D : ℝ := (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)
  have hD_pos : 0 < D := by positivity
  have hL₁_half : L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ) = (1 / 2 : ℝ) * L₁ * S := by
    simp only [S]; ring
  have hγ_sqrt : γ ^ (1 / 2 : ℝ) ≤
      (2 * μ * ε) ^ ((2 - β) / ρ) * ((L₁ * S) ^ (1 / 2 : ℝ) / (4 * D)) := by
    have h1 := Real.rpow_le_rpow hγ_pos.le hγ4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg h2με_pos.le _) (by positivity),
      ← Real.rpow_mul h2με_pos.le,
      show (4 - 2 * β) / ρ * (1 / 2 : ℝ) = (2 - β) / ρ by ring,
      Real.div_rpow (by positivity) (by positivity),
      show (16 * D ^ 2 : ℝ) = (4 * D) ^ 2 by ring,
      ← Real.rpow_natCast (4 * D) 2, ← Real.rpow_mul (by positivity : 0 ≤ 4 * D)] at h1
    norm_num at h1
    exact h1
  have hD_step : (1 / 2 : ℝ) * γ ^ 2 * D ≤
      (1 / 8 : ℝ) * γ ^ (3 / 2 : ℝ) * (L₁ * S) ^ (1 / 2 : ℝ) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
    have hmul := mul_le_mul_of_nonneg_left hγ_sqrt
      (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ (3 / 2 : ℝ) * D)
    have hγ_comb : γ ^ (3 / 2 : ℝ) * γ ^ (1 / 2 : ℝ) = γ ^ 2 := by
      rw [← Real.rpow_add hγ_pos]
      norm_num [Real.rpow_two]
    have hlhs : (1 / 2 : ℝ) * γ ^ (3 / 2 : ℝ) * D * γ ^ (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * γ ^ 2 * D := by
      calc (1 / 2 : ℝ) * γ ^ (3 / 2 : ℝ) * D * γ ^ (1 / 2 : ℝ)
          = (1 / 2 : ℝ) * (γ ^ (3 / 2 : ℝ) * γ ^ (1 / 2 : ℝ)) * D := by ring
        _ = (1 / 2 : ℝ) * γ ^ 2 * D := by rw [hγ_comb]
    have hrhs : (1 / 2 : ℝ) * γ ^ (3 / 2 : ℝ) * D *
          ((2 * μ * ε) ^ ((2 - β) / ρ) * ((L₁ * S) ^ (1 / 2 : ℝ) / (4 * D))) =
        (1 / 8 : ℝ) * γ ^ (3 / 2 : ℝ) * (L₁ * S) ^ (1 / 2 : ℝ) *
          (2 * μ * ε) ^ ((2 - β) / ρ) := by
      field_simp [hD_pos.ne']; ring
    linarith
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hhβ_ge1 : 1 ≤ h ^ β := Real.one_le_rpow hh hβ0
  have hh2β_ge1 : 1 ≤ h ^ (2 * β) := Real.one_le_rpow hh (by linarith)
  by_cases hg1 : g ≤ 1
  · have hgα : g ^ α ≤ 1 := Real.rpow_le_one hg hg1 hα0
    have hnum_nn : 0 ≤ (L₀ + L₁ * g ^ α) / h ^ (2 * β) :=
      div_nonneg (add_nonneg hL₀.le (mul_nonneg hL₁.le (Real.rpow_nonneg hg α)))
        (Real.rpow_nonneg hh_pos.le _)
    have hnum_le : (L₀ + L₁ * g ^ α) / h ^ (2 * β) ≤ L₀ + L₁ := by
      refine (div_le_self (add_nonneg hL₀.le (mul_nonneg hL₁.le (Real.rpow_nonneg hg α)))
        hh2β_ge1).trans ?_
      nlinarith
    have hnoise_le : (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) +
          (1 / 4 : ℝ) * γ ^ 2 * L₁ * S ≤
        (1 / 2 : ℝ) * γ ^ 2 * D := by
      have h1 : ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) + (1 / 2 : ℝ) * L₁ * S ≤ D := by
        have h4τ : 4 * τ₂ ^ 2 ≤ 1 + 4 * τ₂ ^ 2 := by linarith
        have h1' : ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
            (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) :=
          mul_le_mul hnum_le h4τ (by positivity) (by linarith)
        simp only [D]
        linarith [hL₁_half]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2)
      linarith
    have hprog_nn : 0 ≤ (γ / (4 * h ^ β)) * g ^ 2 := by positivity
    linarith
  · push Not at hg1
    have h2με_pow : (2 * μ * ε) ^ ((4 - 2 * β) / ρ) ≤ 1 :=
      Real.rpow_le_one h2με_pos.le hεμ (div_nonneg (by linarith) hρ.le)
    have hγ_le_D : γ ≤ L₁ * S / (16 * D ^ 2) :=
      hγ4.trans (mul_le_of_le_one_left (by positivity) h2με_pow)
    have hD2_ge : 8 * (L₀ + L₁) * L₁ * S * τ₂ ^ 2 ≤ D ^ 2 := by
      have hD_ge : 4 * (L₀ + L₁) * τ₂ ^ 2 + (1 / 2 : ℝ) * L₁ * S ≤ D := by
        simp only [D]
        nlinarith [hL₁_half]
      have hsq : (4 * (L₀ + L₁) * τ₂ ^ 2 + (1 / 2 : ℝ) * L₁ * S) ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (by positivity) hD_ge 2
      have hamgm : 8 * (L₀ + L₁) * L₁ * S * τ₂ ^ 2 ≤
          (4 * (L₀ + L₁) * τ₂ ^ 2 + (1 / 2 : ℝ) * L₁ * S) ^ 2 := by
        have hd : 0 ≤ (4 * (L₀ + L₁) * τ₂ ^ 2 - (1 / 2 : ℝ) * L₁ * S) ^ 2 := sq_nonneg _
        linarith [hd]
      exact hamgm.trans hsq
    have hcoeff_le : 8 * γ * (L₀ + L₁) * τ₂ ^ 2 ≤ 1 := by
      have h1 : 8 * γ * (L₀ + L₁) * τ₂ ^ 2 ≤
          8 * (L₁ * S / (16 * D ^ 2)) * (L₀ + L₁) * τ₂ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le_D (by norm_num))
            (by linarith)) (sq_nonneg τ₂)
      have h2 : 8 * (L₁ * S / (16 * D ^ 2)) * (L₀ + L₁) * τ₂ ^ 2 =
          (8 * (L₀ + L₁) * L₁ * S * τ₂ ^ 2) / (16 * D ^ 2) := by ring
      have h3 : (8 * (L₀ + L₁) * L₁ * S * τ₂ ^ 2) / (16 * D ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hDsq : 0 ≤ 15 * D ^ 2 := by positivity
        linarith
      linarith
    have hgα_le : g ^ α ≤ g ^ 2 := by
      rw [← Real.rpow_two g]
      exact Real.rpow_le_rpow_of_exponent_le hg1.le (by linarith)
    have h1_le_g2 : 1 ≤ g ^ 2 := by nlinarith
    have hL_le : L₀ + L₁ * g ^ α ≤ (L₀ + L₁) * g ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left h1_le_g2 hL₀.le
      have h2 := mul_le_mul_of_nonneg_left hgα_le hL₁.le
      linarith
    have hh2β_ge : h ^ β ≤ h ^ (2 * β) :=
      Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    have hhβ_pos : 0 < h ^ β := Real.rpow_pos_of_pos hh_pos β
    have hh2β_pos : 0 < h ^ (2 * β) := Real.rpow_pos_of_pos hh_pos (2 * β)
    have hh_div : 1 / h ^ (2 * β) ≤ 1 / h ^ β :=
      one_div_le_one_div_of_le hhβ_pos hh2β_ge
    have hnoise_quad :
        (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
          (γ / (4 * h ^ β)) * g ^ 2 := by
      have h1 : (L₀ + L₁ * g ^ α) / h ^ (2 * β) ≤ (L₀ + L₁) * g ^ 2 / h ^ β := by
        rw [div_eq_mul_one_div, div_eq_mul_one_div ((L₀ + L₁) * g ^ 2)]
        exact mul_le_mul hL_le hh_div (one_div_nonneg.2 hh2β_pos.le)
          (mul_nonneg (by linarith) (sq_nonneg g))
      have h2 : (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
          (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁) * g ^ 2 / h ^ β) * (4 * τ₂ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      have h3 : (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁) * g ^ 2 / h ^ β) * (4 * τ₂ ^ 2) =
          (8 * γ * (L₀ + L₁) * τ₂ ^ 2) * ((γ / (4 * h ^ β)) * g ^ 2) := by
        ring
      rw [h3] at h2
      exact h2.trans (mul_le_of_le_one_left (div_nonneg hγ_pos.le (by positivity) |>.trans_eq rfl
        |> fun _ ↦ mul_nonneg (div_nonneg hγ_pos.le (by positivity)) (sq_nonneg g)) hcoeff_le)
    have hbias_le : (1 / 4 : ℝ) * γ ^ 2 * L₁ * S ≤
        (1 / 8 : ℝ) * γ ^ (3 / 2 : ℝ) * (L₁ * S) ^ (1 / 2 : ℝ) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
      have h1 : (1 / 4 : ℝ) * γ ^ 2 * L₁ * S ≤ (1 / 2 : ℝ) * γ ^ 2 * D := by
        have : (1 / 2 : ℝ) * L₁ * S ≤ D := by
          simp only [D]
          have : 0 ≤ (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) := by positivity
          linarith [hL₁_half]
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2)
        linarith
      exact h1.trans hD_step
    linarith

private lemma ianSgd_pl_stepSize_bounds {L₀ L₁ μ ρ β τ₁ τ₂ ε : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hβ1 : β ≤ 1) (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1) (hτ₂ : 0 < τ₂)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) :
    let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
    γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)) ∧
    γ ≤ 1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)) ∧
    γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β) ∧
    γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)) ∧
    γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
      (L₁ * (2 * τ₁ ^ 2 + 1) /
        (16 * ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)) ^ 2)) := by
  intro γ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have h2με_pos : 0 < 2 * μ * ε := mul_pos (mul_pos two_pos hμ) hε
  have hpow_le1 : (2 * μ * ε) ^ ((4 - 2 * β) / ρ) ≤ 1 :=
    Real.rpow_le_one h2με_pos.le hεμ (div_nonneg (by linarith) hρ.le)
  have hγ1 : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)) := by
    have hden_pos : 0 < 4 * L₀ * (2 * τ₁ ^ 2 + 1) := mul_pos (mul_pos (by norm_num) hL₀) hτ_pos
    have hle : γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) * (1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg h2με_pos.le _)
    exact hle.trans (mul_le_of_le_one_left (one_div_nonneg.2 hden_pos.le) hpow_le1)
  have hγ2 : γ ≤ 1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)) := by
    have hden_pos : 0 < 4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hL₁) (div_pos (by linarith) h1τ)) hτ_pos
    have hle : γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
        (1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        (Real.rpow_nonneg h2με_pos.le _)
    exact hle.trans (mul_le_of_le_one_left (one_div_nonneg.2 hden_pos.le) hpow_le1)
  have hγ3 : γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β) := by
    have hpow2 : 0 < (2 * τ₂ / (1 - τ₁)) ^ β :=
      Real.rpow_pos_of_pos (div_pos (by linarith) h1τ) β
    have hden_pos : 0 < 8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β :=
      mul_pos (mul_pos (mul_pos (by norm_num) hL₁) hτ_pos) hpow2
    have hle : γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
        (1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β)) :=
      mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (Real.rpow_nonneg h2με_pos.le _)
    exact hle.trans (mul_le_of_le_one_left (one_div_nonneg.2 hden_pos.le) hpow_le1)
  have hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)) := by
    have hge1 : 1 ≤ (2 * τ₁ + 2) / (1 - τ₁) := by rw [one_le_div h1τ]; linarith
    have hden_pos : 0 < 4 * L₁ * (2 * τ₁ ^ 2 + 1) := mul_pos (mul_pos (by norm_num) hL₁) hτ_pos
    have hden : 4 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
        4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) := by
      nlinarith [mul_nonneg hL₁.le hτ_pos.le]
    exact hγ2.trans (one_div_le_one_div_of_le hden_pos hden)
  have hγ4 : γ ≤ (2 * μ * ε) ^ ((4 - 2 * β) / ρ) *
      (L₁ * (2 * τ₁ ^ 2 + 1) /
        (16 * ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) + L₁ * (τ₁ ^ 2 + 1 / 2 : ℝ)) ^ 2)) :=
    mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (Real.rpow_nonneg h2με_pos.le _)
  exact ⟨hγ1, hγ2, hγ3, hγL₁, hγ4⟩

private lemma ianSgd_pl_integrable_pow {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μm : Measure Ω} [IsProbabilityMeasure μm] {L₀ L₁ α μ ρ β : ℝ} {F : E → ℝ}
    (hF : IsAsymGenSmooth L₀ L₁ α F) (hpl : IsGenPL μ ρ F) (hβ1 : β ≤ 1)
    {wt : Ω → E} (hwt_meas : Measurable wt)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μm, ‖wt ω‖ ≤ R) :
    Integrable (fun ω ↦ (2 * μ * (F (wt ω) - ⨅ x, F x)) ^ ((2 - β) / ρ)) μm := by
  obtain ⟨R, _, hR⟩ := hwt_bdd
  set Fstar : ℝ := ⨅ x, F x
  set K0 : ℝ := L₀ + L₁ * ‖∇ F 0‖ ^ α
  have hK0 : 0 ≤ K0 :=
    add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  have hF_up : ∀ ω, ‖wt ω‖ ≤ R →
      F (wt ω) - Fstar ≤ |F 0| + ‖∇ F 0‖ * R + (1 / 2 : ℝ) * K0 * R ^ 2 + |Fstar| := by
    intro ω hω
    have habs := hF.abs_sub_sub_inner_le (wt ω) 0
    rw [sub_zero] at habs
    have h1 : |F (wt ω) - F 0| ≤ ‖∇ F 0‖ * ‖wt ω‖ + (1 / 2 : ℝ) * K0 * ‖wt ω‖ ^ 2 := by
      have htri : |F (wt ω) - F 0| ≤ |F (wt ω) - F 0 - ⟪∇ F 0, wt ω⟫| + |⟪∇ F 0, wt ω⟫| := by
        simpa [sub_add_cancel] using abs_add_le (F (wt ω) - F 0 - ⟪∇ F 0, wt ω⟫) ⟪∇ F 0, wt ω⟫
      linarith [abs_real_inner_le_norm (∇ F 0) (wt ω)]
    have hsq : ‖wt ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hF_bd : F (wt ω) ≤ |F 0| + ‖∇ F 0‖ * R + (1 / 2 : ℝ) * K0 * R ^ 2 := by
      have := (abs_le.1 h1).2
      have := le_abs_self (F 0)
      nlinarith [mul_le_mul_of_nonneg_left hω (norm_nonneg (∇ F 0)),
        mul_le_mul_of_nonneg_left hsq hK0]
    have hFs_bd : -Fstar ≤ |Fstar| := neg_le_abs Fstar
    linarith
  have hmeas : Measurable (fun ω ↦ (2 * μ * (F (wt ω) - Fstar)) ^ ((2 - β) / ρ)) :=
    ((measurable_const.mul
      ((hF.differentiable.continuous.measurable.comp hwt_meas).sub measurable_const)).pow_const
        ((2 - β) / ρ))
  set B0 : ℝ := |F 0| + ‖∇ F 0‖ * R + (1 / 2 : ℝ) * K0 * R ^ 2 + |Fstar|
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 * μ * B0) ^ ((2 - β) / ρ)) ?_
  filter_upwards [hR] with ω hω
  have hnn : 0 ≤ (2 * μ * (F (wt ω) - Fstar)) ^ ((2 - β) / ρ) :=
    Real.rpow_nonneg (mul_nonneg (by linarith [hpl.mu_pos]) (hF.sub_iInf_nonneg _)) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact Real.rpow_le_rpow (mul_nonneg (by linarith [hpl.mu_pos]) (hF.sub_iInf_nonneg _))
    (mul_le_mul_of_nonneg_left (hF_up ω hω) (by linarith [hpl.mu_pos]))
    (div_nonneg (by linarith) hpl.rho_pos.le)

private lemma ianSgd_genPL_descent_core {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μm : Measure Ω} [IsProbabilityMeasure μm]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α μ ρ β τ₁ τ₂ ε Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hpl : IsGenPL μ ρ F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1)
    (hhβ_max : ∀ v : E,
      let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
      (ianSgdNorm (1 / (1 - τ₁)) Γ (τ₂ / (1 - τ₁)) v) ^ β =
        max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) *
          ((1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁)) ^ β))
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μm.map x = P) (hx'_map : μm.map x' = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μm)
    (hind_wx' : IndepFun wt x' μm)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μm, ‖wt ω‖ ≤ R) :
    let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let wt1 := fun ω ↦ ianSgdStep γ β A Γ δ (g (x ω) (wt ω)) (g (x' ω) (wt ω)) (wt ω)
    let Fstar := ⨅ w, F w
    let Δt := fun ω ↦ F (wt ω) - Fstar
    let Δt1 := fun ω ↦ F (wt1 ω) - Fstar
    Integrable Δt μm ∧
    Integrable Δt1 μm ∧
    Integrable (fun ω ↦
      Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 - β) / ρ)) μm ∧
    ∫ ω, Δt1 ω ∂μm ≤
      ∫ ω, (Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 - β) / ρ)) ∂μm := by
  intro γ A δ wt1 Fstar Δt Δt1
  have hβ0 : 0 ≤ β := hF.alpha_nonneg.trans hαβ
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hγ_pos : 0 < γ :=
    ianSgdPLStepSize_pos hF.L₀_pos hF.L₁_pos hpl.mu_pos herr.1 herr.2.1 herr.2.2.1 hε
  obtain ⟨hγ1, hγ2, hγ3, hγL₁, hγ4⟩ := ianSgd_pl_stepSize_bounds hF.L₀_pos hF.L₁_pos
    hpl.mu_pos hpl.rho_pos hβ1 herr.1 herr.2.1 herr.2.2.1 hε hεμ
  obtain ⟨hInt_Fwt, hInt_Fwt1, hInt_lhs, hInt_quadBdd, hint_raw⟩ :=
    ianSgd_one_step_raw_bound (Γ := Γ) hF hunb herr hg_meas hβ0 hγ_pos hwt_meas hx_meas hx'_meas
      hx_map hind_pair hwt_bdd
  have hae_x' : ∀ᵐ ω ∂μm, ‖g (x' ω) (wt ω) - ∇ F (wt ω)‖ ≤ τ₁ * ‖∇ F (wt ω)‖ + τ₂ :=
    ae_of_indepFun_forall_ae hwt_meas hx'_meas hind_wx' hx'_map
      (measurableSet_affineGradError hF.continuous_gradient hg_meas τ₁ τ₂) herr.2.2.2
  set ht : Ω → ℝ := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
  set quadBdd : Ω → ℝ := fun ω ↦
    (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) *
      (((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β))
  set Kcoef : ℝ := γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ)
  set rhsFn : Ω → ℝ := fun ω ↦
    -(Kcoef / 4) * (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
      (Kcoef / 8) * (2 * μ * ε) ^ ((2 - β) / ρ)
  have hpt_comb : ∀ᵐ ω ∂μm, -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + quadBdd ω ≤ rhsFn ω := by
    filter_upwards [hae_x'] with ω hωx'
    have hbounds := norm_bounds_of_affine_error herr.2.1 hωx'
    have hhβ_eq := hhβ_max (g (x' ω) (wt ω))
    have hhβ_ge : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ‖∇ F (wt ω)‖ ^ β ≤ (ht ω) ^ β := by
      have h1 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ‖∇ F (wt ω)‖ ^ β ≤
          4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g (x' ω) (wt ω)‖ + δ) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hbounds.1 hβ0)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF.L₁_pos.le) hγ_pos.le) hτ_pos.le)
      exact h1.trans (by rw [show (ht ω) ^ β = _ from hhβ_eq]; exact le_max_right _ _)
    have hcoeff := ianSgd_coeff_le_half hF.L₀_pos hF.L₁_pos hF.alpha_nonneg hαβ hγ_pos hγ1 hγL₁
      (norm_nonneg _) (one_le_ianSgdNorm _ _ _ _) hhβ_ge
    have hh2β : (ht ω) ^ (2 * β) = (ht ω) ^ β * (ht ω) ^ β := by
      rw [show 2 * β = β + β by ring, Real.rpow_add (ianSgdNorm_pos _ _ _ _)]
    have hsplit : quadBdd ω =
        (γ / (ht ω) ^ β) * (γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ β)) *
          ‖∇ F (wt ω)‖ ^ 2 +
        (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ (2 * β)) * (4 * τ₂ ^ 2) := by
      simp only [quadBdd]; rw [hh2β]; ring
    have hmain_le : (γ / (ht ω) ^ β) *
          (γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ β)) *
          ‖∇ F (wt ω)‖ ^ 2 ≤
        (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by
      have hhβ_pos : 0 < (ht ω) ^ β := Real.rpow_pos_of_pos (ianSgdNorm_pos _ _ _ _) β
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff (div_nonneg hγ_pos.le hhβ_pos.le))
        (sq_nonneg ‖∇ F (wt ω)‖)
      have h2 : (γ / (ht ω) ^ β) * (1 / 2 : ℝ) * ‖∇ F (wt ω)‖ ^ 2 =
          (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by ring
      linarith
    have hnoise := ianSgd_pl_noise_absorption hF.L₀_pos hF.L₁_pos hF.alpha_nonneg hF.alpha_le_one
      hpl.mu_pos hpl.rho_pos hβ0 hβ1 hε hεμ hγ_pos (norm_nonneg (∇ F (wt ω)))
      (one_le_ianSgdNorm A Γ δ (g (x' ω) (wt ω))) hγ4
    have hprog := ianSgd_pl_progress_lower_bound hF.L₁_pos hβ0 hβ1 herr.1 herr.2.1 herr.2.2.1
      hγ_pos hγ2 hγ3 (norm_nonneg (∇ F (wt ω))) (norm_nonneg (g (x' ω) (wt ω))) hbounds.2
    have hprog' : Kcoef * ‖∇ F (wt ω)‖ ^ (2 - β) - γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
        γ * ‖∇ F (wt ω)‖ ^ 2 / (ht ω) ^ β := by
      have hheq : (ht ω) ^ β =
          max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g (x' ω) (wt ω)‖ + δ) ^ β) := hhβ_eq
      rw [hheq]
      exact hprog
    have hprog4 : (1 / 4 : ℝ) * Kcoef * ‖∇ F (wt ω)‖ ^ (2 - β) -
          (1 / 4 : ℝ) * γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
        (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hprog' (by norm_num : (0 : ℝ) ≤ 4)
      have hl : (Kcoef * ‖∇ F (wt ω)‖ ^ (2 - β) - γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1)) / 4 =
          (1 / 4 : ℝ) * Kcoef * ‖∇ F (wt ω)‖ ^ (2 - β) -
            (1 / 4 : ℝ) * γ ^ 2 * L₁ * (2 * τ₁ ^ 2 + 1) := by ring
      have hr : γ * ‖∇ F (wt ω)‖ ^ 2 / (ht ω) ^ β / 4 =
          (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by ring
      linarith
    have hpl_pow := hpl.mul_rpow_le_norm_gradient_rpow (hF.sub_iInf_nonneg (wt ω))
      (s := 2 - β) (by linarith)
    have hpl_mul : (Kcoef / 4) * (2 * μ * Δt ω) ^ ((2 - β) / ρ) ≤
        (1 / 4 : ℝ) * Kcoef * ‖∇ F (wt ω)‖ ^ (2 - β) := by
      have hK_nn : 0 ≤ Kcoef / 4 :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hγ_pos.le _)
          (Real.rpow_nonneg (mul_nonneg hF.L₁_pos.le hτ_pos.le) _)) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hpl_pow hK_nn
      change (Kcoef / 4) * (2 * μ * Δt ω) ^ ((2 - β) / ρ) ≤
        (Kcoef / 4) * ‖∇ F (wt ω)‖ ^ (2 - β) at h1
      linarith
    simp only [rhsFn, Kcoef]
    have hcomb_eq : -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + quadBdd ω ≤
        (-(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) +
          (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ (2 * β)) *
            (4 * τ₂ ^ 2) := by
      rw [hsplit]; linarith
    have hcancel :
        -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 =
        -((γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by ring
    have hcancel2 :
        -((γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) + (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 =
        -((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by ring
    linarith
  have hInt_Δt : Integrable Δt μm := hInt_Fwt.sub (integrable_const _)
  have hInt_Δt1 : Integrable Δt1 μm := hInt_Fwt1.sub (integrable_const _)
  have hInt_pow : Integrable (fun ω ↦ (2 * μ * Δt ω) ^ ((2 - β) / ρ)) μm :=
    ianSgd_pl_integrable_pow hF hpl hβ1 hwt_meas hwt_bdd
  have hInt_rhs : Integrable rhsFn μm :=
    (hInt_pow.const_mul (-(Kcoef / 4))).add (integrable_const _)
  have hInt_goal : Integrable (fun ω ↦ Δt ω + rhsFn ω) μm := hInt_Δt.add hInt_rhs
  have hgoal_eq : (fun ω ↦ Δt ω -
      (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
        (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
      (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
        (2 * μ * ε) ^ ((2 - β) / ρ)) =
      fun ω ↦ Δt ω + rhsFn ω := by
    ext ω; simp only [rhsFn, Kcoef]; ring
  refine ⟨hInt_Δt, hInt_Δt1, ?_, ?_⟩
  · rw [hgoal_eq]
    exact hInt_goal
  · have hInt_lin2 : Integrable (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) μm := by
      have heq : (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) =
          fun ω ↦ (-4 : ℝ) * ((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by
        ext ω; ring
      rw [heq]; exact hInt_lhs.const_mul (-4)
    have hint_comb : ∫ ω, (-(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + quadBdd ω) ∂μm ≤
        ∫ ω, rhsFn ω ∂μm :=
      integral_mono_ae (hInt_lin2.add hInt_quadBdd) hInt_rhs hpt_comb
    have hint_diff : ∫ ω, Δt1 ω ∂μm - ∫ ω, Δt ω ∂μm =
        ∫ ω, F (wt1 ω) ∂μm - ∫ ω, F (wt ω) ∂μm := by
      have h1 : ∫ ω, Δt1 ω ∂μm = ∫ ω, F (wt1 ω) ∂μm - Fstar := by
        simpa only [Δt1, integral_const, probReal_univ, one_smul] using
          integral_sub hInt_Fwt1 (integrable_const Fstar)
      have h2 : ∫ ω, Δt ω ∂μm = ∫ ω, F (wt ω) ∂μm - Fstar := by
        simpa only [Δt, integral_const, probReal_univ, one_smul] using
          integral_sub hInt_Fwt (integrable_const Fstar)
      linarith
    have hint_add : ∫ ω, (Δt ω + rhsFn ω) ∂μm = ∫ ω, Δt ω ∂μm + ∫ ω, rhsFn ω ∂μm :=
      integral_add hInt_Δt hInt_rhs
    rw [hgoal_eq, hint_add]
    linarith

/-- One-step expected descent inequality for IAN-SGD iterates under asymmetric generalized
smoothness, generalized PŁ geometry, unbiasedness, and affine stochastic gradient error for
`0 < β ≤ 1` (`α ≤ β`), starting from deterministic `w₀ : E` with `0 < ε` and `2 * μ * ε ≤ 1`:
`∫ Δ_{t+1} ≤ ∫ (Δ_t - (γ^(3/2) * (L₁ (2τ₁² + 1))^(1/2) / 4) * (2μ Δ_t)^((2-β)/ρ) + ...)`
at step `t`, with measurability and almost-sure boundedness of `w_t` derived automatically from
the trajectory definition. -/
theorem ianSgd_genPL_descent {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μm : Measure Ω} [IsProbabilityMeasure μm]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α μ ρ β τ₁ τ₂ ε : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hpl : IsGenPL μ ρ F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hβ_pos : 0 < β) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1)
    (w₀ : E) (t : ℕ) {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ'_meas : ∀ k, Measurable (ξ' k))
    (hξ_map : ∀ k, μm.map (ξ k) = P) (hξ'_map : ∀ k, μm.map (ξ' k) = P)
    (hind_pair : ∀ k ≤ t,
      let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
      IndepFun (fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' k ω, ξ' k ω)) (ξ k) μm)
    (hind_wx' :
      let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μm) :
    let γ := ianSgdPLStepSize L₀ L₁ μ ρ β τ₁ τ₂ ε
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
    let w := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
    let Fstar := ⨅ x, F x
    let Δt := fun ω ↦ F (w t ω) - Fstar
    let Δt1 := fun ω ↦ F (w (t + 1) ω) - Fstar
    Integrable Δt μm ∧
    Integrable Δt1 μm ∧
    Integrable (fun ω ↦
      Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 - β) / ρ)) μm ∧
    ∫ ω, Δt1 ω ∂μm ≤
      ∫ ω, (Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 - β) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 - β) / ρ)) ∂μm := by
  intro γ A δ Γ w Fstar Δt Δt1
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  have hγ_pos : 0 < γ :=
    ianSgdPLStepSize_pos hF.L₀_pos hF.L₁_pos hpl.mu_pos herr.1 herr.2.1 herr.2.2.1 hε
  have hwt_bdd := ianSgdIterate_ae_bdd hF herr hg_meas hγ_pos hβ_pos.le w₀
    hξ_meas hξ'_meas hξ_map
    (T := t) (fun k hk ↦ (hind_pair k hk.le).comp measurable_fst measurable_id) t le_rfl
  exact ianSgd_genPL_descent_core (Γ := Γ) hF hpl hunb herr hg_meas hαβ hβ1 hε hεμ
    (fun v ↦ ianSgdNorm_rpow_eq_max hF.L₁_pos hγ_pos hβ_pos (div_nonneg zero_le_one h1τ.le)
      (div_nonneg herr.2.2.1.le h1τ.le) v)
    (measurable_ianSgdIterate hg_meas γ β A Γ δ w₀ hξ_meas hξ'_meas t)
    (hξ_meas t) (hξ'_meas t) (hξ_map t) (hξ'_map t) (hind_pair t le_rfl) hind_wx' hwt_bdd

/-- Companion generalized-PŁ one-step expected descent inequality for IAN-SGD in the unnormalized
`α = β = 0` regime (for arbitrary scaling `Γ : ℝ`, avoiding division by `β = 0`). -/
theorem ianSgd_genPL_descent_zero_beta {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μm : Measure Ω} [IsProbabilityMeasure μm]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ μ ρ τ₁ τ₂ ε Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ 0 F)
    (hpl : IsGenPL μ ρ F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1)
    (w₀ : E) (t : ℕ) {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ'_meas : ∀ k, Measurable (ξ' k))
    (hξ_map : ∀ k, μm.map (ξ k) = P) (hξ'_map : ∀ k, μm.map (ξ' k) = P)
    (hind_pair : ∀ k ≤ t,
      let γ := ianSgdPLStepSize L₀ L₁ μ ρ 0 τ₁ τ₂ ε
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (fun ω ↦ (ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ' k ω, ξ' k ω)) (ξ k) μm)
    (hind_wx' :
      let γ := ianSgdPLStepSize L₀ L₁ μ ρ 0 τ₁ τ₂ ε
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ' t) (ξ' t) μm) :
    let γ := ianSgdPLStepSize L₀ L₁ μ ρ 0 τ₁ τ₂ ε
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let w := ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ'
    let Fstar := ⨅ x, F x
    let Δt := fun ω ↦ F (w t ω) - Fstar
    let Δt1 := fun ω ↦ F (w (t + 1) ω) - Fstar
    Integrable Δt μm ∧
    Integrable Δt1 μm ∧
    Integrable (fun ω ↦
      Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 : ℝ) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 : ℝ) / ρ)) μm ∧
    ∫ ω, Δt1 ω ∂μm ≤
      ∫ ω, (Δt ω -
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 4) *
          (2 * μ * Δt ω) ^ ((2 : ℝ) / ρ) +
        (γ ^ (3 / 2 : ℝ) * (L₁ * (2 * τ₁ ^ 2 + 1)) ^ (1 / 2 : ℝ) / 8) *
          (2 * μ * ε) ^ ((2 : ℝ) / ρ)) ∂μm := by
  intro γ A δ w Fstar Δt Δt1
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hγ_pos : 0 < γ :=
    ianSgdPLStepSize_pos hF.L₀_pos hF.L₁_pos hpl.mu_pos herr.1 herr.2.1 herr.2.2.1 hε
  have h2με_pos : 0 < 2 * μ * ε := mul_pos (mul_pos two_pos hpl.mu_pos) hε
  have hpow_le1 : (2 * μ * ε) ^ ((4 - 2 * (0 : ℝ)) / ρ) ≤ 1 :=
    Real.rpow_le_one h2με_pos.le hεμ (div_nonneg (by norm_num) hpl.rho_pos.le)
  have hγL₁' : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1 := by
    have hden_pos : 0 < 4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hF.L₁_pos) (div_pos (by linarith [herr.1]) h1τ))
        hτ_pos
    have hγ2 : γ ≤ 1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1)) := by
      have hle : γ ≤ (2 * μ * ε) ^ ((4 - 2 * (0 : ℝ)) / ρ) *
          (1 / (4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
          (Real.rpow_nonneg h2με_pos.le _)
      exact hle.trans (mul_le_of_le_one_left (one_div_nonneg.2 hden_pos.le) hpow_le1)
    have hge1 : 1 ≤ (2 * τ₁ + 2) / (1 - τ₁) := by rw [one_le_div h1τ]; linarith [herr.1]
    have hden0 : 0 < 4 * L₁ * (2 * τ₁ ^ 2 + 1) :=
      mul_pos (mul_pos (by norm_num) hF.L₁_pos) hτ_pos
    have hden : 4 * L₁ * (2 * τ₁ ^ 2 + 1) ≤
        4 * L₁ * ((2 * τ₁ + 2) / (1 - τ₁)) * (2 * τ₁ ^ 2 + 1) := by
      nlinarith [mul_nonneg hF.L₁_pos.le hτ_pos.le]
    have hγL₁ := hγ2.trans (one_div_le_one_div_of_le hden0 hden)
    have := (le_div_iff₀ hden0).1 hγL₁
    linarith
  have hwt_bdd := ianSgdIterate_ae_bdd hF herr hg_meas hγ_pos le_rfl w₀
    hξ_meas hξ'_meas hξ_map
    (T := t) (fun k hk ↦ (hind_pair k hk.le).comp measurable_fst measurable_id) t le_rfl
  have hcore := ianSgd_genPL_descent_core (Γ := Γ) hF hpl hunb herr hg_meas le_rfl zero_le_one
    hε hεμ (fun v ↦ ianSgdNorm_rpow_zero_eq_max hγL₁' v)
    (measurable_ianSgdIterate hg_meas γ 0 A Γ δ w₀ hξ_meas hξ'_meas t)
    (hξ_meas t) (hξ'_meas t) (hξ_map t) (hξ'_map t) (hind_pair t le_rfl) hind_wx' hwt_bdd
  dsimp only at hcore
  rw [sub_zero] at hcore
  exact hcore

end Lemma3

end Optimization
