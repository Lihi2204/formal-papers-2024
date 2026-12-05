module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_01563.AppendixProbability
public import Papers.arxiv_2402_01563.CausalAutocovariance
public import Papers.arxiv_2402_01563.Causality

import Papers.arxiv_2402_01563.Autocovariance
import Papers.arxiv_2402_01563.SpectralMeasure

/-!
# Non-Identifiability, Causal Parameter Recovery, and Autocovariance Classification

Complete characterization of parameter identifiability, equal-autocovariance equivalence classes,
and quadrant autocovariance separability for wide-sense stationary solutions of
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on $\mathbb{Z}^2$, proved under standard Lean axioms:

1. **Unique parameter recovery under causality**: strict positivity of the Yule–Walker
   denominators $\gamma_X(0, 0)$, $\gamma_X(0, 0)^2 - \gamma_X(0, 1)^2$, and
   $\gamma_X(0, 0)^2 - \gamma_X(1, 0)^2$, closed-form recovery of $(a, b, c, \sigma^2)$, and
   uniqueness of causal parameters for equal autocovariance functions.
2. **Necessary condition for equal autocovariance functions**: any two stationary planar AR(1)
   parameter quadruples generating the same autocovariance function arise as lattice-reflection
   transforms $T_m \theta_0$ and $T_n \theta_0$ of a common causal parameter quadruple
   $\theta_0 \in \Theta$, and satisfy $\theta_2 = T_k \theta_1$ for a valid
   $k \in \mathrm{Fin}\, 4$.
3. **Three-case autocovariance separability dichotomy**: full multiplicative separability on
   $\mathbb{Z}^2$ when $a b + c = 0$, anti-diagonal separability ($h_1 h_2 \le 0$) with failure at
   $(1, 1)$ when $a b + c \ne 0$ and $a^2 + b^2 < 1 + c^2$, and main-diagonal separability
   ($h_1 h_2 \ge 0$) with failure at $(1, -1)$ when $a b + c \ne 0$ and $1 + c^2 < a^2 + b^2$.
4. **Equal-autocovariance equivalence classes and semiparametric identifiability**: decomposition of
   $\Theta$ into two-element, four-element, and one-element classes, realization of identical
   stationary fields across equivalent parameters, non-identifiability on $\Theta$ for the Gaussian
   planar AR(1) model, and identifiability on the causal parameter region.

## Main declarations

- `fst_eq_of_isPlanarCausalCoeffs`, `snd_eq_of_isPlanarCausalCoeffs`,
  `trd_eq_of_isPlanarCausalCoeffs`, `noiseVar_eq_of_isPlanarCausalCoeffs`,
  `causal_param_recovery_of_isPlanarCausalCoeffs`, `causal_param_recovery_of_isPlanarCausal`,
  `causal_params_eq_of_planarAutocov_eq`, `causal_params_eq_of_isPlanarCausal`.
- `exists_planarParamTransform_comp`, `exists_causal_base_of_planarAutocov_eq`,
  `exists_planarParamTransform_of_planarAutocov_eq`, `necessary_cond_of_planarAutocov_eq`.
- `planarAutocov_eq_div_of_symmetric`, `planarAutocov_asymmetric_of_sq_add_sq_lt`,
  `planarAutocov_asymmetric_of_one_add_sq_lt`, `planarAutocov_one_neg_one_ne_one_one_of_asymmetric`,
  `planarAutocov_three_cases`.
- `planarModelAutocov`, `planarAutocovEquivClass`,
  `planarAutocovEquivClass_eq_of_asymmetric_of_ne_zero`,
  `planarAutocovEquivClass_eq_of_symmetric_of_ne_zero`,
  `planarAutocovEquivClass_eq_of_fst_ne_zero_zero_zero`,
  `planarAutocovEquivClass_eq_of_zero_snd_ne_zero_zero`,
  `planarAutocovEquivClass_eq_singleton_of_identifiable`, `ncard_planarAutocovEquivClass_mem`,
  `exists_whiteNoise_isPlanarARSol_of_mem_planarAutocovEquivClass`, `planarGaussianLaw`,
  `not_isIdentifiableParam_planarGaussianModel`, `isIdentifiableParam_causalPlanarGaussianModel`.

## Source correspondence

- `\label{lemma:covtotheta_causal}` (`arXiv:2402.01563v1`):
  `planarAutocov_zero_zero_pos_of_isPlanarARSol`,
  `planarAutocov_sq_sub_zero_one_sq_pos_of_isPlanarARSol`,
  `planarAutocov_sq_sub_one_zero_sq_pos_of_isPlanarARSol`, `fst_eq_of_isPlanarCausalCoeffs`,
  `snd_eq_of_isPlanarCausalCoeffs`, `trd_eq_of_isPlanarCausalCoeffs`,
  `noiseVar_eq_of_isPlanarCausalCoeffs`, `causal_param_recovery_of_isPlanarCausalCoeffs`,
  `causal_param_recovery_of_isPlanarCausal`, `causal_params_eq_of_planarAutocov_eq`,
  `causal_params_eq_of_isPlanarCausal`.
- `\label{prop:necessary-equalacf}` (`arXiv:2402.01563v1`): `exists_planarParamTransform_comp`,
  `exists_causal_base_of_planarAutocov_eq`, `exists_planarParamTransform_of_planarAutocov_eq`,
  `necessary_cond_of_planarAutocov_eq`.
- Section 5.2, Corollary 2 and semiparametric non-identifiability (`arXiv:2402.01563v1`):
  `planarModelAutocov`, `planarAutocovEquivClass`,
  `planarAutocovEquivClass_eq_of_asymmetric_of_ne_zero`,
  `ncard_planarAutocovEquivClass_of_asymmetric_of_ne_zero`,
  `planarAutocovEquivClass_eq_of_symmetric_of_ne_zero`,
  `ncard_planarAutocovEquivClass_of_symmetric_of_ne_zero`,
  `planarAutocovEquivClass_eq_of_fst_ne_zero_zero_zero`,
  `ncard_planarAutocovEquivClass_of_fst_ne_zero_zero_zero`,
  `planarAutocovEquivClass_eq_of_zero_snd_ne_zero_zero`,
  `ncard_planarAutocovEquivClass_of_zero_snd_ne_zero_zero`,
  `planarAutocovEquivClass_eq_singleton_of_identifiable`,
  `ncard_planarAutocovEquivClass_of_identifiable`, `ncard_planarAutocovEquivClass_mem`,
  `exists_whiteNoise_isPlanarARSol_of_mem_planarAutocovEquivClass`, `planarGaussianLaw`,
  `not_isIdentifiableParam_planarGaussianModel`, `isIdentifiableParam_causalPlanarGaussianModel`.
- `\label{prop:3cases}` (`arXiv:2402.01563v1`): `planarAutocov_eq_div_of_symmetric`,
  `planarAutocov_asymmetric_of_sq_add_sq_lt`, `planarAutocov_asymmetric_of_one_add_sq_lt`,
  `planarAutocov_one_neg_one_ne_one_one_of_asymmetric`, `planarAutocov_three_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ProbabilityTheory Real Topology

private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide

private lemma fin4_parity (m : Fin 4) : (m = 0 ∨ m = 1) ∨ (m = 2 ∨ m = 3) := by revert m; decide

private lemma disc_pos_of_mem {θ : ℝ × ℝ × ℝ × ℝ} (hθ : θ ∈ planarParamSet) :
    0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1 := (mem_planarParamSet_iff.mp hθ).1

private lemma var_pos_of_mem {θ : ℝ × ℝ × ℝ × ℝ} (hθ : θ ∈ planarParamSet) :
    0 < θ.2.2.2 := (mem_planarParamSet_iff.mp hθ).2

/-! ### Unique parameter recovery in the causal case -/

section CausalParameterRecovery

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- Strict positivity $\gamma_X(0, 0) > 0$ for any wide-sense stationary planar AR(1) solution
driven by planar white noise with variance $\sigma^2 > 0$. -/
theorem planarAutocov_zero_zero_pos_of_isPlanarARSol (hσ : 0 < σSq)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) : 0 < planarAutocov X P (0, 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  rw [planarAutocov_zero_zero_of_planarDiscriminant_pos hD hε hX hsol]
  exact div_pos hσ (Real.sqrt_pos.mpr hD)

/-- Strict positivity $\gamma_X(0, 0)^2 - \gamma_X(0, 1)^2 > 0$ when $\sigma^2 > 0$. -/
theorem planarAutocov_sq_sub_zero_one_sq_pos_of_isPlanarARSol (hσ : 0 < σSq)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    0 < planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (0, 1) ^ 2 := by
  have hlt := abs_planarAutocov_zero_one_lt_zero_zero hσ hε hX hsol
  have hpos := planarAutocov_zero_zero_pos_of_isPlanarARSol hσ hε hX hsol
  linarith [sq_lt_sq.mpr (by rwa [abs_of_pos hpos] :
    |planarAutocov X P (0, 1)| < |planarAutocov X P (0, 0)|)]

/-- Strict positivity $\gamma_X(0, 0)^2 - \gamma_X(1, 0)^2 > 0$ when $\sigma^2 > 0$. -/
theorem planarAutocov_sq_sub_one_zero_sq_pos_of_isPlanarARSol (hσ : 0 < σSq)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    0 < planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (1, 0) ^ 2 := by
  have hlt := abs_planarAutocov_one_zero_lt_zero_zero hσ hε hX hsol
  have hpos := planarAutocov_zero_zero_pos_of_isPlanarARSol hσ hε hX hsol
  linarith [sq_lt_sq.mpr (by rwa [abs_of_pos hpos] :
    |planarAutocov X P (1, 0)| < |planarAutocov X P (0, 0)|)]

/-- Explicit recovery formula for $a$ from $(\gamma_X(0, 0), \gamma_X(1, 0), \gamma_X(0, 1),
\gamma_X(1, 1))$ under `IsPlanarCausalCoeffs a b c` and $\sigma^2 > 0$. -/
theorem fst_eq_of_isPlanarCausalCoeffs (hσ : 0 < σSq) (hc : IsPlanarCausalCoeffs a b c)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    a = (planarAutocov X P (1, 0) * planarAutocov X P (0, 0) -
          planarAutocov X P (0, 1) * planarAutocov X P (1, 1)) /
        (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (0, 1) ^ 2) := by
  have hyw := (yuleWalker_of_isPlanarCausalCoeffs hc hX hε hsol).2.2
  have hyw10 := hyw 1 0 (by omega)
  have hyw11 := hyw 1 1 (by omega)
  have heven : planarAutocov X P (0, -1) = planarAutocov X P (0, 1) := by
    simpa using hX.planarAutocov_neg (0, 1)
  rw [sub_self, zero_sub, heven] at hyw10
  rw [sub_self] at hyw11
  have hprod := planarAutocov_one_neg_one_mul_zero_zero_of_isPlanarCausalCoeffs hc hX hε hsol
  refine (eq_div_iff (planarAutocov_sq_sub_zero_one_sq_pos_of_isPlanarARSol
    hσ hε hX hsol).ne').mpr ?_
  linear_combination
    -planarAutocov X P (0, 0) * hyw10 + planarAutocov X P (0, 1) * hyw11 - b * hprod

/-- Explicit recovery formula for $b$ from $(\gamma_X(0, 0), \gamma_X(1, 0), \gamma_X(0, 1),
\gamma_X(1, 1))$ under `IsPlanarCausalCoeffs a b c` and $\sigma^2 > 0$. -/
theorem snd_eq_of_isPlanarCausalCoeffs (hσ : 0 < σSq) (hc : IsPlanarCausalCoeffs a b c)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    b = (planarAutocov X P (0, 1) * planarAutocov X P (0, 0) -
          planarAutocov X P (1, 0) * planarAutocov X P (1, 1)) /
        (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (1, 0) ^ 2) := by
  have hyw := (yuleWalker_of_isPlanarCausalCoeffs hc hX hε hsol).2.2
  have hyw01 := hyw 0 1 (by omega)
  have hyw11 := hyw 1 1 (by omega)
  have heven1 : planarAutocov X P (-1, 1) = planarAutocov X P (1, -1) := by
    simpa using hX.planarAutocov_neg (1, -1)
  have heven2 : planarAutocov X P (-1, 0) = planarAutocov X P (1, 0) := by
    simpa using hX.planarAutocov_neg (1, 0)
  rw [zero_sub, sub_self, heven1, heven2] at hyw01
  rw [sub_self] at hyw11
  have hprod := planarAutocov_one_neg_one_mul_zero_zero_of_isPlanarCausalCoeffs hc hX hε hsol
  refine (eq_div_iff (planarAutocov_sq_sub_one_zero_sq_pos_of_isPlanarARSol
    hσ hε hX hsol).ne').mpr ?_
  linear_combination
    -planarAutocov X P (0, 0) * hyw01 + planarAutocov X P (1, 0) * hyw11 - a * hprod

/-- Explicit recovery formula for $c$ from $(\gamma_X(0, 0), \gamma_X(1, 0), \gamma_X(0, 1),
\gamma_X(1, 1))$ and $(a, b)$ under `IsPlanarCausalCoeffs a b c` and $\sigma^2 > 0$. -/
theorem trd_eq_of_isPlanarCausalCoeffs (hσ : 0 < σSq) (hc : IsPlanarCausalCoeffs a b c)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    c = (planarAutocov X P (1, 1) - a * planarAutocov X P (0, 1) -
          b * planarAutocov X P (1, 0)) / planarAutocov X P (0, 0) := by
  have hyw11 := (yuleWalker_of_isPlanarCausalCoeffs hc hX hε hsol).2.2 1 1 (by omega)
  rw [sub_self] at hyw11
  exact (eq_div_iff (planarAutocov_zero_zero_pos_of_isPlanarARSol hσ hε hX hsol).ne').mpr
    (by linarith)

/-- Explicit recovery formula $\sigma^2 = \gamma_X(0, 0) \sqrt{D(a, b, c)}$ under
`IsPlanarCausalCoeffs a b c` and $\sigma^2 > 0$. -/
theorem noiseVar_eq_of_isPlanarCausalCoeffs (hσ : 0 < σSq) (hc : IsPlanarCausalCoeffs a b c)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    σSq = planarAutocov X P (0, 0) * Real.sqrt (planarDiscriminant a b c) := by
  rw [planarAutocov_zero_zero_of_isPlanarARSol hσ hε hX hsol,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc.planarDiscriminant_pos).ne']

/-- Bundled closed-form recovery of $(a, b, c, \sigma^2)$ under `IsPlanarCausalCoeffs a b c`. -/
theorem causal_param_recovery_of_isPlanarCausalCoeffs (hσ : 0 < σSq)
    (hc : IsPlanarCausalCoeffs a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    a = (planarAutocov X P (1, 0) * planarAutocov X P (0, 0) -
          planarAutocov X P (0, 1) * planarAutocov X P (1, 1)) /
        (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (0, 1) ^ 2) ∧
      b = (planarAutocov X P (0, 1) * planarAutocov X P (0, 0) -
            planarAutocov X P (1, 0) * planarAutocov X P (1, 1)) /
          (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (1, 0) ^ 2) ∧
      c = (planarAutocov X P (1, 1) - a * planarAutocov X P (0, 1) -
            b * planarAutocov X P (1, 0)) / planarAutocov X P (0, 0) ∧
      σSq = planarAutocov X P (0, 0) * Real.sqrt (planarDiscriminant a b c) :=
  ⟨fst_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol,
    snd_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol,
    trd_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol,
    noiseVar_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol⟩

/-- Bundled closed-form recovery of $(a, b, c, \sigma^2)$ under stochastic causality
`IsPlanarCausal ε X P`. -/
theorem causal_param_recovery_of_isPlanarCausal (hσ : 0 < σSq) (hc : IsPlanarCausal ε X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hsol : IsPlanarARSol a b c ε X P) :
    a = (planarAutocov X P (1, 0) * planarAutocov X P (0, 0) -
          planarAutocov X P (0, 1) * planarAutocov X P (1, 1)) /
        (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (0, 1) ^ 2) ∧
      b = (planarAutocov X P (0, 1) * planarAutocov X P (0, 0) -
            planarAutocov X P (1, 0) * planarAutocov X P (1, 1)) /
          (planarAutocov X P (0, 0) ^ 2 - planarAutocov X P (1, 0) ^ 2) ∧
      c = (planarAutocov X P (1, 1) - a * planarAutocov X P (0, 1) -
            b * planarAutocov X P (1, 0)) / planarAutocov X P (0, 0) ∧
      σSq = planarAutocov X P (0, 0) * Real.sqrt (planarDiscriminant a b c) := by
  have hX := hc.isPlanarStationary hε
  exact causal_param_recovery_of_isPlanarCausalCoeffs hσ
    ((isPlanarCausal_iff_isPlanarCausalCoeffs hσ hε hX hsol).mp hc) hε hX hsol

end CausalParameterRecovery

/-- **Unique parameter determination in the causal case.** If two wide-sense stationary planar
AR(1) solutions driven by positive-variance white noises satisfy `IsPlanarCausalCoeffs` and have
the same autocovariance function, then their parameter quadruples $(a, b, c, \sigma^2)$ are
equal. -/
theorem causal_params_eq_of_planarAutocov_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X₁ : ℤ × ℤ → Ω₁ → ℝ} {ε₂ X₂ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₁ : 0 < σSq₁) (hc₁ : IsPlanarCausalCoeffs a₁ b₁ c₁)
    (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P₁) (hX₁ : IsPlanarStationary X₁ P₁)
    (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X₁ P₁)
    (hσ₂ : 0 < σSq₂) (hc₂ : IsPlanarCausalCoeffs a₂ b₂ c₂)
    (hε₂ : IsPlanarWhiteNoise ε₂ σSq₂ P₂) (hX₂ : IsPlanarStationary X₂ P₂)
    (hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X₂ P₂)
    (hγ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂) :
    (a₁, b₁, c₁, σSq₁) = (a₂, b₂, c₂, σSq₂) := by
  rcases causal_param_recovery_of_isPlanarCausalCoeffs hσ₁ hc₁ hε₁ hX₁ hsol₁ with
    ⟨ha₁, hb₁, hc₁_eq, hσ₁_eq⟩
  rcases causal_param_recovery_of_isPlanarCausalCoeffs hσ₂ hc₂ hε₂ hX₂ hsol₂ with
    ⟨ha₂, hb₂, hc₂_eq, hσ₂_eq⟩
  have ha : a₁ = a₂ := by rw [ha₁, ha₂, hγ]
  have hb : b₁ = b₂ := by rw [hb₁, hb₂, hγ]
  have hc : c₁ = c₂ := by rw [hc₁_eq, hc₂_eq, ha, hb, hγ]
  have hσ : σSq₁ = σSq₂ := by rw [hσ₁_eq, hσ₂_eq, ha, hb, hc, hγ]
  simp [ha, hb, hc, hσ]

/-- Convenience wrapper for `causal_params_eq_of_planarAutocov_eq` formulated directly under
stochastic causality `IsPlanarCausal ε₁ X₁ P₁` and `IsPlanarCausal ε₂ X₂ P₂`. -/
theorem causal_params_eq_of_isPlanarCausal
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X₁ : ℤ × ℤ → Ω₁ → ℝ} {ε₂ X₂ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₁ : 0 < σSq₁) (hc₁ : IsPlanarCausal ε₁ X₁ P₁)
    (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P₁) (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X₁ P₁)
    (hσ₂ : 0 < σSq₂) (hc₂ : IsPlanarCausal ε₂ X₂ P₂)
    (hε₂ : IsPlanarWhiteNoise ε₂ σSq₂ P₂) (hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X₂ P₂)
    (hγ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂) :
    (a₁, b₁, c₁, σSq₁) = (a₂, b₂, c₂, σSq₂) := by
  have hX₁ := hc₁.isPlanarStationary hε₁
  have hX₂ := hc₂.isPlanarStationary hε₂
  exact causal_params_eq_of_planarAutocov_eq
    hσ₁ ((isPlanarCausal_iff_isPlanarCausalCoeffs hσ₁ hε₁ hX₁ hsol₁).mp hc₁) hε₁ hX₁ hsol₁
    hσ₂ ((isPlanarCausal_iff_isPlanarCausalCoeffs hσ₂ hε₂ hX₂ hsol₂).mp hc₂) hε₂ hX₂ hsol₂ hγ

/-! ### Necessary condition for two parameter quadruples to share an autocovariance function -/

private lemma planarAutocov_eq_div_of_isPlanarCausalCoeffs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hc : IsPlanarCausalCoeffs a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact (eq_div_iff (planarAutocov_zero_zero_pos_of_isPlanarARSol hσ hε hX hsol).ne').mpr
    (planarAutocov_mul_zero_zero_eq_of_mul_nonpos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hX hε hsol hh)

private lemma exists_causal_planarFieldFlip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    ∃ m : Fin 4,
      IsPlanarTransformValid m (a, b, c, σSq) ∧
      planarParamTransform m (a, b, c, σSq) ∈ planarParamSet ∧
      IsPlanarCausalCoeffs (planarParamTransform m (a, b, c, σSq)).1
        (planarParamTransform m (a, b, c, σSq)).2.1
        (planarParamTransform m (a, b, c, σSq)).2.2.1 ∧
      0 < (planarParamTransform m (a, b, c, σSq)).2.2.2 ∧
      IsPlanarStationary (planarFieldFlip m X) P ∧
      IsPlanarWhiteNoise (planarNoiseFlip m a b c ε)
        (planarParamTransform m (a, b, c, σSq)).2.2.2 P ∧
      IsPlanarARSol (planarParamTransform m (a, b, c, σSq)).1
        (planarParamTransform m (a, b, c, σSq)).2.1
        (planarParamTransform m (a, b, c, σSq)).2.2.1
        (planarNoiseFlip m a b c ε) (planarFieldFlip m X) P := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  obtain ⟨m, ⟨hv, hc₃⟩, -⟩ :=
    existsUnique_causal_planarParamTransform (θ := (a, b, c, σSq)) hD
  have hθ₃ := mem_planarParamSet_planarParamTransform (mem_planarParamSet_iff.mpr ⟨hD, hσ⟩) hv
  exact ⟨m, hv, hθ₃, hc₃, var_pos_of_mem hθ₃, hX.planarFieldFlip m,
    hε.planarNoiseFlip (σSq := σSq) m a b c, hsol.planarParamTransform (σSq := σSq) hv⟩

/-- Klein four-group closure of valid parameter transformations `planarParamTransform`: whenever
$T_m$ is valid at $\theta$ and $T_n$ is valid at $T_m \theta$, the composite $T_n(T_m \theta)$
equals $T_k \theta$ for a valid index $k \in \mathrm{Fin}\, 4$. -/
theorem exists_planarParamTransform_comp {m n : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hvm : IsPlanarTransformValid m θ)
    (hvn : IsPlanarTransformValid n (planarParamTransform m θ)) :
    ∃ k : Fin 4, IsPlanarTransformValid k θ ∧
      planarParamTransform n (planarParamTransform m θ) = planarParamTransform k θ := by
  rcases θ with ⟨a, b, c, v⟩
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rw [planarParamTransform_zero] at hvn ⊢; exact ⟨n, hvn, rfl⟩
  · rcases fin4_cases n with rfl | rfl | rfl | rfl
    · exact ⟨1, hvm, planarParamTransform_zero _⟩
    · exact ⟨0, by simp,
        (planarParamTransform_involutive hvm).trans (planarParamTransform_zero _).symm⟩
    · have hc : c ≠ 0 := by simpa using hvm
      have hb : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hvn
      refine ⟨3, by simpa using hb, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
    · have hc : c ≠ 0 := by simpa using hvm
      have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hvn
      refine ⟨2, by simpa using ha, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
  · rcases fin4_cases n with rfl | rfl | rfl | rfl
    · exact ⟨2, hvm, planarParamTransform_zero _⟩
    · have ha : a ≠ 0 := by simpa using hvm
      have hb : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hvn
      refine ⟨3, by simpa using hb, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
    · exact ⟨0, by simp,
        (planarParamTransform_involutive hvm).trans (planarParamTransform_zero _).symm⟩
    · have ha : a ≠ 0 := by simpa using hvm
      have hc : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hvn
      refine ⟨1, by simpa using hc, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
  · rcases fin4_cases n with rfl | rfl | rfl | rfl
    · exact ⟨3, hvm, planarParamTransform_zero _⟩
    · have hb : b ≠ 0 := by simpa using hvm
      have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hvn
      refine ⟨2, by simpa using ha, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
    · have hb : b ≠ 0 := by simpa using hvm
      have hc : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hvn
      refine ⟨1, by simpa using hc, ?_⟩
      simp only [planarParamTransform_one, planarParamTransform_two, planarParamTransform_three,
        Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
    · exact ⟨0, by simp,
        (planarParamTransform_involutive hvm).trans (planarParamTransform_zero _).symm⟩

private lemma causal_autocov_eq_of_flip_symm
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₃ b₃ c₃ σSq₃ a₄ b₄ c₄ σSq₄ : ℝ} {ε₃ X₃ : ℤ × ℤ → Ω₁ → ℝ} {ε₄ X₄ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₃ : 0 < σSq₃) (hc₃ : IsPlanarCausalCoeffs a₃ b₃ c₃)
    (hε₃ : IsPlanarWhiteNoise ε₃ σSq₃ P₁) (hX₃ : IsPlanarStationary X₃ P₁)
    (hsol₃ : IsPlanarARSol a₃ b₃ c₃ ε₃ X₃ P₁)
    (hσ₄ : 0 < σSq₄) (hc₄ : IsPlanarCausalCoeffs a₄ b₄ c₄)
    (hε₄ : IsPlanarWhiteNoise ε₄ σSq₄ P₂) (hX₄ : IsPlanarStationary X₄ P₂)
    (hsol₄ : IsPlanarARSol a₄ b₄ c₄ ε₄ X₄ P₂)
    (hflip : ∀ h₁ h₂ : ℤ, planarAutocov X₄ P₂ (h₁, h₂) = planarAutocov X₃ P₁ (-h₁, h₂)) :
    planarAutocov X₃ P₁ = planarAutocov X₄ P₂ := by
  have h0_fst (h₂ : ℤ) : planarAutocov X₄ P₂ (0, h₂) = planarAutocov X₃ P₁ (0, h₂) := by
    simpa using hflip 0 h₂
  have h0_snd (h₁ : ℤ) : planarAutocov X₄ P₂ (h₁, 0) = planarAutocov X₃ P₁ (h₁, 0) := by
    have heven : planarAutocov X₃ P₁ (-h₁, 0) = planarAutocov X₃ P₁ (h₁, 0) := by
      simpa using hX₃.planarAutocov_neg (h₁, 0)
    rw [hflip h₁ 0, heven]
  have hnonpos {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
      planarAutocov X₄ P₂ (h₁, h₂) = planarAutocov X₃ P₁ (h₁, h₂) := by
    rw [planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₄ hc₄ hε₄ hX₄ hsol₄ hh,
      planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₃ hc₃ hε₃ hX₃ hsol₃ hh,
      h0_snd h₁, h0_fst h₂, h0_fst 0]
  ext ⟨h₁, h₂⟩
  rcases le_or_gt (h₁ * h₂) 0 with hh | hh
  · exact (hnonpos hh).symm
  · have hh_neg : (-h₁) * h₂ ≤ 0 := by linarith [neg_mul h₁ h₂]
    calc planarAutocov X₃ P₁ (h₁, h₂)
        = planarAutocov X₃ P₁ (- -h₁, h₂) := by simp
      _ = planarAutocov X₄ P₂ (-h₁, h₂) := (hflip (-h₁) h₂).symm
      _ = planarAutocov X₃ P₁ (-h₁, h₂) := hnonpos hh_neg
      _ = planarAutocov X₄ P₂ (h₁, h₂) := (hflip h₁ h₂).symm

/-- **Causal base-parameter representation for equal autocovariance functions.** If two wide-sense
stationary planar AR(1) solutions with parameters $\theta_1, \theta_2$ ($\sigma_1^2, \sigma_2^2 >
0$) have the same autocovariance function, then there exist a causal parameter quadruple
$\theta_0 \in \Theta$ and valid indices $m, n \in \mathrm{Fin}\, 4$ such that
$\theta_1 = T_m \theta_0$ and $\theta_2 = T_n \theta_0$. -/
theorem exists_causal_base_of_planarAutocov_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X₁ : ℤ × ℤ → Ω₁ → ℝ} {ε₂ X₂ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₁ : 0 < σSq₁) (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P₁)
    (hX₁ : IsPlanarStationary X₁ P₁) (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X₁ P₁)
    (hσ₂ : 0 < σSq₂) (hε₂ : IsPlanarWhiteNoise ε₂ σSq₂ P₂)
    (hX₂ : IsPlanarStationary X₂ P₂) (hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X₂ P₂)
    (hγ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂) :
    ∃ θ₀ ∈ planarParamSet, IsPlanarCausalCoeffs θ₀.1 θ₀.2.1 θ₀.2.2.1 ∧
      ∃ m n : Fin 4, IsPlanarTransformValid m θ₀ ∧ IsPlanarTransformValid n θ₀ ∧
        (a₁, b₁, c₁, σSq₁) = planarParamTransform m θ₀ ∧
        (a₂, b₂, c₂, σSq₂) = planarParamTransform n θ₀ := by
  obtain ⟨m, hvm, hθ₃_mem, hc₃, hσ₃, hX₃, hε₃, hsol₃⟩ :=
    exists_causal_planarFieldFlip hσ₁ hε₁ hX₁ hsol₁
  obtain ⟨n, hvn, _, hc₄, hσ₄, hX₄, hε₄, hsol₄⟩ :=
    exists_causal_planarFieldFlip hσ₂ hε₂ hX₂ hsol₂
  have hγ₃₄ : planarAutocov (planarFieldFlip m X₁) P₁ =
      planarAutocov (planarFieldFlip n X₂) P₂ := by
    rcases fin4_parity m with hm01 | hm23 <;> rcases fin4_parity n with hn01 | hn23
    · ext h
      rw [hX₁.planarAutocov_planarFieldFlip_zero_or_one hm01,
        hX₂.planarAutocov_planarFieldFlip_zero_or_one hn01, hγ]
    · refine causal_autocov_eq_of_flip_symm hσ₃ hc₃ hε₃ hX₃ hsol₃
        hσ₄ hc₄ hε₄ hX₄ hsol₄ fun h₁ h₂ ↦ ?_
      rw [(planarAutocov_planarFieldFlip_two_or_three hX₂ hn23 (h₁, h₂)).1, ← hγ,
        hX₁.planarAutocov_planarFieldFlip_zero_or_one hm01]
    · refine causal_autocov_eq_of_flip_symm hσ₃ hc₃ hε₃ hX₃ hsol₃
        hσ₄ hc₄ hε₄ hX₄ hsol₄ fun h₁ h₂ ↦ ?_
      rw [hX₂.planarAutocov_planarFieldFlip_zero_or_one hn01, ← hγ,
        (planarAutocov_planarFieldFlip_two_or_three hX₁ hm23 (-h₁, h₂)).1, neg_neg]
    · ext h
      rw [(planarAutocov_planarFieldFlip_two_or_three hX₁ hm23 h).1,
        (planarAutocov_planarFieldFlip_two_or_three hX₂ hn23 h).1, hγ]
  have hθ₃₄ : planarParamTransform m (a₁, b₁, c₁, σSq₁) =
      planarParamTransform n (a₂, b₂, c₂, σSq₂) := by
    simpa using causal_params_eq_of_planarAutocov_eq hσ₃ hc₃ hε₃ hX₃ hsol₃
      hσ₄ hc₄ hε₄ hX₄ hsol₄ hγ₃₄
  refine ⟨planarParamTransform m (a₁, b₁, c₁, σSq₁), hθ₃_mem, hc₃, m, n,
    hvm.planarParamTransform, ?_, (planarParamTransform_involutive hvm).symm, ?_⟩
  · rw [hθ₃₄]; exact hvn.planarParamTransform
  · rw [hθ₃₄]; exact (planarParamTransform_involutive hvn).symm

/-- **Direct transformation relation for equal autocovariance functions.** If two wide-sense
stationary planar AR(1) solutions with parameters $\theta_1, \theta_2$ ($\sigma_1^2, \sigma_2^2 >
0$) have the same autocovariance function, then $\theta_2 = T_k \theta_1$ for a valid index
$k \in \mathrm{Fin}\, 4$. -/
theorem exists_planarParamTransform_of_planarAutocov_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X₁ : ℤ × ℤ → Ω₁ → ℝ} {ε₂ X₂ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₁ : 0 < σSq₁) (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P₁)
    (hX₁ : IsPlanarStationary X₁ P₁) (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X₁ P₁)
    (hσ₂ : 0 < σSq₂) (hε₂ : IsPlanarWhiteNoise ε₂ σSq₂ P₂)
    (hX₂ : IsPlanarStationary X₂ P₂) (hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X₂ P₂)
    (hγ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂) :
    ∃ k : Fin 4, IsPlanarTransformValid k (a₁, b₁, c₁, σSq₁) ∧
      (a₂, b₂, c₂, σSq₂) = planarParamTransform k (a₁, b₁, c₁, σSq₁) := by
  obtain ⟨θ₀, _, _, m, n, hvm₀, hvn₀, hθ₁, hθ₂⟩ :=
    exists_causal_base_of_planarAutocov_eq hσ₁ hε₁ hX₁ hsol₁ hσ₂ hε₂ hX₂ hsol₂ hγ
  have hvm₁ : IsPlanarTransformValid m (a₁, b₁, c₁, σSq₁) := by
    rw [hθ₁]; exact hvm₀.planarParamTransform
  have hθ₀_eq : planarParamTransform m (a₁, b₁, c₁, σSq₁) = θ₀ := by
    rw [hθ₁]; exact planarParamTransform_involutive hvm₀
  obtain ⟨k, hvk, hcomp⟩ := exists_planarParamTransform_comp hvm₁ (hθ₀_eq.symm ▸ hvn₀)
  exact ⟨k, hvk, by rw [hθ₂, ← hθ₀_eq, hcomp]⟩

/-- **Necessary condition for equal autocovariance functions.** Combining the causal base-parameter
representation $\theta_1 = T_m \theta_0, \theta_2 = T_n \theta_0$ and the direct relation
$\theta_2 = T_k \theta_1$. -/
theorem necessary_cond_of_planarAutocov_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X₁ : ℤ × ℤ → Ω₁ → ℝ} {ε₂ X₂ : ℤ × ℤ → Ω₂ → ℝ}
    (hσ₁ : 0 < σSq₁) (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P₁)
    (hX₁ : IsPlanarStationary X₁ P₁) (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X₁ P₁)
    (hσ₂ : 0 < σSq₂) (hε₂ : IsPlanarWhiteNoise ε₂ σSq₂ P₂)
    (hX₂ : IsPlanarStationary X₂ P₂) (hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X₂ P₂)
    (hγ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂) :
    (∃ θ₀ ∈ planarParamSet, IsPlanarCausalCoeffs θ₀.1 θ₀.2.1 θ₀.2.2.1 ∧
      ∃ m n : Fin 4, IsPlanarTransformValid m θ₀ ∧ IsPlanarTransformValid n θ₀ ∧
        (a₁, b₁, c₁, σSq₁) = planarParamTransform m θ₀ ∧
        (a₂, b₂, c₂, σSq₂) = planarParamTransform n θ₀) ∧
      (∃ k : Fin 4, IsPlanarTransformValid k (a₁, b₁, c₁, σSq₁) ∧
        (a₂, b₂, c₂, σSq₂) = planarParamTransform k (a₁, b₁, c₁, σSq₁)) :=
  ⟨exists_causal_base_of_planarAutocov_eq hσ₁ hε₁ hX₁ hsol₁ hσ₂ hε₂ hX₂ hsol₂ hγ,
    exists_planarParamTransform_of_planarAutocov_eq hσ₁ hε₁ hX₁ hsol₁ hσ₂ hε₂ hX₂ hsol₂ hγ⟩

/-! ### Three-case autocovariance separability dichotomy -/

section ThreeCases

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

private lemma planarAutocov_neg_fst_of_symmetric (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hsym : a * b + c = 0) (h₁ h₂ : ℤ) :
    planarAutocov X P (-h₁, h₂) = planarAutocov X P (h₁, h₂) := by
  have hden (ν₁ ν₂ : ℝ) : planarDenom a b c (-ν₁, ν₂) = planarDenom a b c (ν₁, ν₂) := by
    rw [planarDenom_eq_trig, planarDenom_eq_trig, hsym]; simp
  let F : ℝ → ℝ := fun ν₁ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
    σSq * Real.cos (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) / planarDenom a b c (ν₁, ν₂)
  rw [planarAutocov_eq_cos_spectral_intervalIntegral_of_isPlanarARSol hσ hε hX hsol (-h₁) h₂,
    planarAutocov_eq_cos_spectral_intervalIntegral_of_isPlanarARSol hσ hε hX hsol h₁ h₂]
  have hpt (ν₁ : ℝ) :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        σSq * Real.cos (2 * Real.pi * ((-h₁ : ℤ) * ν₁ + h₂ * ν₂)) /
          planarDenom a b c (ν₁, ν₂)) = F (-ν₁) :=
    intervalIntegral.integral_congr fun ν₂ _ ↦ by rw [hden ν₁ ν₂]; congr 3; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_neg F, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    show -(-1 / 2 : ℝ) = 1 / 2 by ring]

/-- **Separable autocovariance in the symmetric case ($a b + c = 0$).** For any wide-sense
stationary planar AR(1) solution driven by positive-variance white noise with $a b + c = 0$,
$\gamma_X(h_1, h_2) = \gamma_X(h_1, 0) \gamma_X(0, h_2) / \gamma_X(0, 0)$ holds for all
$(h_1, h_2) \in \mathbb{Z}^2$. -/
theorem planarAutocov_eq_div_of_symmetric (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hsym : a * b + c = 0) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
  obtain ⟨m, _, _, hc₃, hσ₃, hX₃, hε₃, hsol₃⟩ := exists_causal_planarFieldFlip hσ hε hX hsol
  have hγ₃ (k₁ k₂ : ℤ) : planarAutocov (planarFieldFlip m X) P (k₁, k₂) =
      planarAutocov X P (k₁, k₂) := by
    rcases fin4_parity m with hm01 | hm23
    · exact hX.planarAutocov_planarFieldFlip_zero_or_one hm01 (k₁, k₂)
    · rw [(planarAutocov_planarFieldFlip_two_or_three hX hm23 (k₁, k₂)).1,
        planarAutocov_neg_fst_of_symmetric hσ hε hX hsol hsym k₁ k₂]
  rcases le_or_gt (h₁ * h₂) 0 with hh | hh
  · rw [← hγ₃ h₁ h₂, ← hγ₃ h₁ 0, ← hγ₃ 0 h₂, ← hγ₃ 0 0]
    exact planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₃ hc₃ hε₃ hX₃ hsol₃ hh
  · have hh_neg : (-h₁) * h₂ ≤ 0 := by linarith [neg_mul h₁ h₂]
    rw [← planarAutocov_neg_fst_of_symmetric hσ hε hX hsol hsym h₁ h₂,
      ← planarAutocov_neg_fst_of_symmetric hσ hε hX hsol hsym h₁ 0,
      ← hγ₃ (-h₁) h₂, ← hγ₃ (-h₁) 0, ← hγ₃ 0 h₂, ← hγ₃ 0 0]
    exact planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₃ hc₃ hε₃ hX₃ hsol₃ hh_neg

private lemma symmetric_of_isPlanarCausalCoeffs_of_one_one_eq (hσ : 0 < σSq)
    (hc : IsPlanarCausalCoeffs a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (h11 : planarAutocov X P (1, 1) =
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0)) :
    a * b + c = 0 := by
  have h00 := (planarAutocov_zero_zero_pos_of_isPlanarARSol hσ hε hX hsol).ne'
  have hden_a := (planarAutocov_sq_sub_zero_one_sq_pos_of_isPlanarARSol hσ hε hX hsol).ne'
  have hden_b := (planarAutocov_sq_sub_one_zero_sq_pos_of_isPlanarARSol hσ hε hX hsol).ne'
  have ha_simp : a = planarAutocov X P (1, 0) / planarAutocov X P (0, 0) := by
    rw [fst_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol, h11]; field_simp
  have hb_simp : b = planarAutocov X P (0, 1) / planarAutocov X P (0, 0) := by
    rw [snd_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol, h11]; field_simp
  rw [trd_eq_of_isPlanarCausalCoeffs hσ hc hε hX hsol, ha_simp, hb_simp, h11]
  field_simp; ring

/-- **Asymmetric autocovariance structure when $a^2 + b^2 < 1 + c^2$.** If $a b + c \ne 0$ and
$a^2 + b^2 < 1 + c^2$, then $\gamma_X(h_1, h_2) = \gamma_X(h_1, 0)\gamma_X(0, h_2)/\gamma_X(0, 0)$
for all $h_1 h_2 \le 0$ (including $(1, -1)$), whereas the ratio strictly differs from
$\gamma_X(1, 1)$. -/
theorem planarAutocov_asymmetric_of_sq_add_sq_lt (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hasym : a * b + c ≠ 0) (hlt : a ^ 2 + b ^ 2 < 1 + c ^ 2) :
    planarAutocov X P (1, -1) =
        planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ∧
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ≠
        planarAutocov X P (1, 1) ∧
      ∀ h₁ h₂ : ℤ, h₁ * h₂ ≤ 0 →
        planarAutocov X P (h₁, h₂) =
          planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  obtain ⟨m, hv, _, hc₃, hσ₃, hX₃, hε₃, hsol₃⟩ := exists_causal_planarFieldFlip hσ hε hX hsol
  have hm01 := (sq_add_sq_lt_one_add_sq_iff_zero_or_one (θ := (a, b, c, σSq)) hD ⟨hv, hc₃⟩).mp hlt
  have hγ₃ (h : ℤ × ℤ) : planarAutocov (planarFieldFlip m X) P h = planarAutocov X P h :=
    hX.planarAutocov_planarFieldFlip_zero_or_one hm01 h
  have hquad (h₁ h₂ : ℤ) (hh : h₁ * h₂ ≤ 0) :
      planarAutocov X P (h₁, h₂) =
        planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
    rw [← hγ₃ (h₁, h₂), ← hγ₃ (h₁, 0), ← hγ₃ (0, h₂), ← hγ₃ (0, 0)]
    exact planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₃ hc₃ hε₃ hX₃ hsol₃ hh
  have h1m1 : planarAutocov X P (1, -1) =
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) := by
    have h := hquad 1 (-1) (by omega)
    have heven : planarAutocov X P (0, -1) = planarAutocov X P (0, 1) := by
      simpa using hX.planarAutocov_neg (0, 1)
    rwa [heven] at h
  refine ⟨h1m1, fun heq ↦ ?_, hquad⟩
  have h11_₃ : planarAutocov (planarFieldFlip m X) P (1, 1) =
      planarAutocov (planarFieldFlip m X) P (1, 0) *
        planarAutocov (planarFieldFlip m X) P (0, 1) /
        planarAutocov (planarFieldFlip m X) P (0, 0) := by
    rw [hγ₃ (1, 1), hγ₃ (1, 0), hγ₃ (0, 1), hγ₃ (0, 0), heq]
  exact hasym ((planarParamTransform_symmetric_iff hv).mp
    (symmetric_of_isPlanarCausalCoeffs_of_one_one_eq hσ₃ hc₃ hε₃ hX₃ hsol₃ h11_₃))

/-- **Asymmetric autocovariance structure when $1 + c^2 < a^2 + b^2$.** If $a b + c \ne 0$ and
$1 + c^2 < a^2 + b^2$, then $\gamma_X(h_1, h_2) = \gamma_X(h_1, 0)\gamma_X(0, h_2)/\gamma_X(0, 0)$
for all $h_1 h_2 \ge 0$ (including $(1, 1)$), whereas the ratio strictly differs from
$\gamma_X(1, -1)$. -/
theorem planarAutocov_asymmetric_of_one_add_sq_lt (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hasym : a * b + c ≠ 0) (hgt : 1 + c ^ 2 < a ^ 2 + b ^ 2) :
    planarAutocov X P (1, -1) ≠
        planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ∧
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) =
        planarAutocov X P (1, 1) ∧
      ∀ h₁ h₂ : ℤ, 0 ≤ h₁ * h₂ →
        planarAutocov X P (h₁, h₂) =
          planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  obtain ⟨m, hv, _, hc₃, hσ₃, hX₃, hε₃, hsol₃⟩ := exists_causal_planarFieldFlip hσ hε hX hsol
  have hm23 := (one_add_sq_lt_sq_add_sq_iff_two_or_three (θ := (a, b, c, σSq)) hD ⟨hv, hc₃⟩).mp hgt
  have hγ₃ (h₁ h₂ : ℤ) :
      planarAutocov (planarFieldFlip m X) P (h₁, h₂) = planarAutocov X P (h₁, -h₂) := by
    rcases planarAutocov_planarFieldFlip_two_or_three hX hm23 (h₁, h₂) with ⟨h1, h2⟩
    exact h1.trans h2
  have hquad (h₁ h₂ : ℤ) (hh : 0 ≤ h₁ * h₂) :
      planarAutocov X P (h₁, h₂) =
        planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0) := by
    have hh_neg : h₁ * (-h₂) ≤ 0 := by linarith [mul_neg h₁ h₂]
    have h₃ := planarAutocov_eq_div_of_isPlanarCausalCoeffs hσ₃ hc₃ hε₃ hX₃ hsol₃ hh_neg
    rwa [hγ₃ h₁ (-h₂), hγ₃ h₁ 0, hγ₃ 0 (-h₂), hγ₃ 0 0, neg_neg, neg_zero] at h₃
  refine ⟨fun heq ↦ ?_, (hquad 1 1 (by omega)).symm, hquad⟩
  have h11_₃ : planarAutocov (planarFieldFlip m X) P (1, 1) =
      planarAutocov (planarFieldFlip m X) P (1, 0) *
        planarAutocov (planarFieldFlip m X) P (0, 1) /
        planarAutocov (planarFieldFlip m X) P (0, 0) := by
    have heven : planarAutocov X P (0, -1) = planarAutocov X P (0, 1) := by
      simpa using hX.planarAutocov_neg (0, 1)
    rw [hγ₃ 1 1, hγ₃ 1 0, hγ₃ 0 1, hγ₃ 0 0, neg_zero, heven, heq]
  exact hasym ((planarParamTransform_symmetric_iff hv).mp
    (symmetric_of_isPlanarCausalCoeffs_of_one_one_eq hσ₃ hc₃ hε₃ hX₃ hsol₃ h11_₃))

/-- Whenever $a b + c \ne 0$ and $\sigma^2 > 0$, a wide-sense stationary planar AR(1) solution has
$\gamma_X(1, -1) \ne \gamma_X(1, 1)$. -/
theorem planarAutocov_one_neg_one_ne_one_one_of_asymmetric (hσ : 0 < σSq)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) (hasym : a * b + c ≠ 0) :
    planarAutocov X P (1, -1) ≠ planarAutocov X P (1, 1) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  rcases lt_or_gt_of_ne (sq_add_sq_ne_one_add_sq_of_planarDiscriminant_pos hD) with hlt | hgt
  · rcases planarAutocov_asymmetric_of_sq_add_sq_lt hσ hε hX hsol hasym hlt with ⟨h1, h2, -⟩
    rwa [h1]
  · rcases planarAutocov_asymmetric_of_one_add_sq_lt hσ hε hX hsol hasym hgt with ⟨h1, h2, -⟩
    rwa [← h2]

/-- **Three-case autocovariance separability theorem.** Bundled formulation covering the symmetric
regime $a b + c = 0$ and the two asymmetric subregimes $a^2 + b^2 < 1 + c^2$ and
$1 + c^2 < a^2 + b^2$. -/
theorem planarAutocov_three_cases (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (a * b + c = 0 → ∀ h₁ h₂ : ℤ, planarAutocov X P (h₁, h₂) =
        planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0)) ∧
    (a * b + c ≠ 0 → a ^ 2 + b ^ 2 < 1 + c ^ 2 →
      planarAutocov X P (1, -1) =
          planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ∧
        planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ≠
          planarAutocov X P (1, 1) ∧
        ∀ h₁ h₂ : ℤ, h₁ * h₂ ≤ 0 → planarAutocov X P (h₁, h₂) =
          planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0)) ∧
    (a * b + c ≠ 0 → 1 + c ^ 2 < a ^ 2 + b ^ 2 →
      planarAutocov X P (1, -1) ≠
          planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) ∧
        planarAutocov X P (1, 0) * planarAutocov X P (0, 1) / planarAutocov X P (0, 0) =
          planarAutocov X P (1, 1) ∧
        ∀ h₁ h₂ : ℤ, 0 ≤ h₁ * h₂ → planarAutocov X P (h₁, h₂) =
          planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) / planarAutocov X P (0, 0)) :=
  ⟨planarAutocov_eq_div_of_symmetric hσ hε hX hsol,
    planarAutocov_asymmetric_of_sq_add_sq_lt hσ hε hX hsol,
    planarAutocov_asymmetric_of_one_add_sq_lt hσ hε hX hsol⟩

end ThreeCases

/-! ### Equal-autocovariance equivalence classes and semiparametric identifiability -/

/-- Model autocovariance function $\gamma_\theta(h_1, h_2)$ determined by a parameter quadruple
$\theta = (a, b, c, \sigma^2)$ via the cosine spectral integral of `planarSpectralDensity`. -/
noncomputable def planarModelAutocov (θ : ℝ × ℝ × ℝ × ℝ) (h : ℤ × ℤ) : ℝ :=
  planarSpectralCovKernel (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2) h (0, 0)

lemma planarModelAutocov_def (θ : ℝ × ℝ × ℝ × ℝ) :
    planarModelAutocov θ = fun h ↦
      planarSpectralCovKernel (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2) h (0, 0) := by rfl

@[simp, grind =]
lemma planarModelAutocov_apply (θ : ℝ × ℝ × ℝ × ℝ) (h : ℤ × ℤ) :
    planarModelAutocov θ h =
      planarSpectralCovKernel (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2) h (0, 0) := by rfl

/-- Equivalence class in $\Theta$ of parameter quadruples generating the same model autocovariance
function as $\theta$. -/
def planarAutocovEquivClass (θ : ℝ × ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {θ' ∈ planarParamSet | planarModelAutocov θ' = planarModelAutocov θ}

lemma planarAutocovEquivClass_def (θ : ℝ × ℝ × ℝ × ℝ) :
    planarAutocovEquivClass θ =
      {θ' ∈ planarParamSet | planarModelAutocov θ' = planarModelAutocov θ} := by rfl

@[simp, grind =]
lemma mem_planarAutocovEquivClass_iff {θ θ' : ℝ × ℝ × ℝ × ℝ} :
    θ' ∈ planarAutocovEquivClass θ ↔
      θ' ∈ planarParamSet ∧ planarModelAutocov θ' = planarModelAutocov θ := by rfl

/-- For any wide-sense stationary planar AR(1) solution $X$ with $D(a, b, c) > 0$, its
autocovariance function coincides identically with `planarModelAutocov (a, b, c, σSq)`. -/
theorem planarAutocov_eq_planarModelAutocov_of_planarDiscriminant_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P = planarModelAutocov (a, b, c, σSq) := by
  have hsd := (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
    hD hε hX hsol).2
  ext ⟨h₁, h₂⟩
  rw [hsd.planarAutocov_eq_cos_integral h₁ h₂, planarModelAutocov_apply,
    planarSpectralCovKernel_apply]
  simp

/-- For any wide-sense stationary planar AR(1) solution $X$ driven by white noise with variance
$\sigma^2 > 0$, `planarAutocov X P = planarModelAutocov (a, b, c, σSq)`. -/
theorem planarAutocov_eq_planarModelAutocov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P = planarModelAutocov (a, b, c, σSq) :=
  planarAutocov_eq_planarModelAutocov_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol

private lemma exists_transform_of_mem_planarAutocovEquivClass {θ θ' : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) (hmem : θ' ∈ planarAutocovEquivClass θ) :
    ∃ k : Fin 4, IsPlanarTransformValid k θ ∧ θ' = planarParamTransform k θ := by
  rcases θ with ⟨a, b, c, σSq⟩; rcases θ' with ⟨a', b', c', σSq'⟩
  rcases mem_planarAutocovEquivClass_iff.mp hmem with ⟨hθ', hγ⟩
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, ε₁, X₁, hε₁, hX₁, hsol₁, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (var_pos_of_mem hθ) (disc_pos_of_mem hθ)
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, ε₂, X₂, hε₂, hX₂, hsol₂, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (var_pos_of_mem hθ') (disc_pos_of_mem hθ')
  have hγ₁₂ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂ := by
    rw [planarAutocov_eq_planarModelAutocov (var_pos_of_mem hθ) hε₁ hX₁ hsol₁,
      planarAutocov_eq_planarModelAutocov (var_pos_of_mem hθ') hε₂ hX₂ hsol₂, hγ]
  exact exists_planarParamTransform_of_planarAutocov_eq
    (var_pos_of_mem hθ) hε₁ hX₁ hsol₁ (var_pos_of_mem hθ') hε₂ hX₂ hsol₂ hγ₁₂

private lemma mem_planarAutocovEquivClass_iff_of_symmetric {θ θ' : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) (hsym : θ.1 * θ.2.1 + θ.2.2.1 = 0) :
    θ' ∈ planarAutocovEquivClass θ ↔
      ∃ k : Fin 4, IsPlanarTransformValid k θ ∧ θ' = planarParamTransform k θ := by
  refine ⟨exists_transform_of_mem_planarAutocovEquivClass hθ, fun ⟨k, hvk, h_eq⟩ ↦ ?_⟩
  subst h_eq; rw [mem_planarAutocovEquivClass_iff]
  refine ⟨mem_planarParamSet_planarParamTransform hθ hvk, ?_⟩
  rcases θ with ⟨a, b, c, σSq⟩
  ext h; rw [planarModelAutocov_apply, planarModelAutocov_apply,
    planarSpectralDensity_planarParamTransform_of_symmetric (σSq := σSq) hsym hvk]

private lemma mem_planarAutocovEquivClass_iff_of_asymmetric {θ θ' : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) (hasym : θ.1 * θ.2.1 + θ.2.2.1 ≠ 0) :
    θ' ∈ planarAutocovEquivClass θ ↔
      ∃ k : Fin 4, (k = 0 ∨ k = 1) ∧ IsPlanarTransformValid k θ ∧
        θ' = planarParamTransform k θ := by
  rcases θ with ⟨a, b, c, σSq⟩
  constructor
  · intro hmem
    obtain ⟨k, hvk, rfl⟩ := exists_transform_of_mem_planarAutocovEquivClass hθ hmem
    rcases fin4_parity k with hk01 | hk23
    · exact ⟨k, hk01, hvk, rfl⟩
    · exfalso
      have hγ := (mem_planarAutocovEquivClass_iff.mp hmem).2
      obtain ⟨Ω₁, mΩ₁, P₁, hP₁, ε₁, X₁, hε₁, hX₁, hsol₁, -⟩ :=
        exists_jointly_gaussian_stationary_planarARSol (var_pos_of_mem hθ) (disc_pos_of_mem hθ)
      have hγ_flip := planarAutocov_eq_planarModelAutocov_of_planarDiscriminant_pos
        (planarDiscriminant_planarParamTransform_pos (disc_pos_of_mem hθ) hvk)
        (hε₁.planarNoiseFlip (σSq := σSq) k a b c) (hX₁.planarFieldFlip k)
        (hsol₁.planarParamTransform (σSq := σSq) hvk)
      have hrel := planarAutocov_planarFieldFlip_two_or_three hX₁ hk23 (1, 1)
      have h11_eq : planarAutocov X₁ P₁ (1, -1) = planarAutocov X₁ P₁ (1, 1) := by
        calc planarAutocov X₁ P₁ (1, -1)
            = planarAutocov (planarFieldFlip k X₁) P₁ (1, 1) := (hrel.1.trans hrel.2).symm
          _ = planarModelAutocov (planarParamTransform k (a, b, c, σSq)) (1, 1) := by rw [hγ_flip]
          _ = planarModelAutocov (a, b, c, σSq) (1, 1) := by rw [hγ]
          _ = planarAutocov X₁ P₁ (1, 1) := by
              rw [planarAutocov_eq_planarModelAutocov (var_pos_of_mem hθ) hε₁ hX₁ hsol₁]
      exact planarAutocov_one_neg_one_ne_one_one_of_asymmetric
        (var_pos_of_mem hθ) hε₁ hX₁ hsol₁ hasym h11_eq
  · rintro ⟨k, rfl | rfl, hvk, rfl⟩
    · rw [planarParamTransform_zero, mem_planarAutocovEquivClass_iff]; exact ⟨hθ, rfl⟩
    · rw [mem_planarAutocovEquivClass_iff]
      refine ⟨mem_planarParamSet_planarParamTransform hθ hvk, ?_⟩
      ext h; rw [planarModelAutocov_apply, planarModelAutocov_apply, planarParamTransform_one,
        planarSpectralDensity_transform_one (by simpa using hvk)]

private lemma ne_transform_one_of_mem_planarParamSet {a b c σSq : ℝ}
    (hθ : (a, b, c, σSq) ∈ planarParamSet) (hc : c ≠ 0) :
    (a, b, c, σSq) ≠ (-b / c, -a / c, 1 / c, c⁻¹ ^ 2 * σSq) := by
  intro heq
  have hD := disc_pos_of_mem hθ; dsimp only at hD
  injection heq with ha hrest; injection hrest with _ hrest2; injection hrest2 with hc_inv _
  have hcsq : c ^ 2 = 1 := by
    calc c ^ 2 = c * c := sq c
      _ = c * (1 / c) := by nth_rw 2 [hc_inv]
      _ = 1 := mul_one_div_cancel hc
  rcases sq_eq_one_iff.mp hcsq with rfl | rfl
  · have hab : b = -a := by linarith [show a = -b by simpa using ha]
    rw [hab, planarDiscriminant_apply] at hD
    linarith [show (1 - a - -a - 1) * (1 - a + -a + 1) * (1 + a - -a + 1) *
      (1 + a + -a - 1) = 0 by ring]
  · have hab : b = a := by linarith [show a = b by simpa using ha]
    rw [hab, planarDiscriminant_apply] at hD
    linarith [show (1 - a - a - -1) * (1 - a + a + -1) * (1 + a - a + -1) *
      (1 + a + a - -1) = 0 by ring]

/-- **Generic asymmetric equivalence class ($a b + c \ne 0$, $c \ne 0$).** The parameter
$(a, b, c, \sigma^2) \in \Theta$ forms a two-element equal-autocovariance class with
$(-b/c, -a/c, 1/c, c^{-2}\sigma^2)$. -/
theorem planarAutocovEquivClass_eq_of_asymmetric_of_ne_zero {a b c σSq : ℝ}
    (hθ : (a, b, c, σSq) ∈ planarParamSet) (hasym : a * b + c ≠ 0) (hc : c ≠ 0) :
    planarAutocovEquivClass (a, b, c, σSq) =
      {(a, b, c, σSq), (-b / c, -a / c, 1 / c, c⁻¹ ^ 2 * σSq)} := by
  ext θ'; rw [mem_planarAutocovEquivClass_iff_of_asymmetric hθ hasym]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl | rfl, _, rfl⟩
    · exact Or.inl (planarParamTransform_zero _)
    · exact Or.inr (planarParamTransform_one _)
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by simp, by simp⟩
    · exact ⟨1, Or.inr rfl, by simpa using hc, by simp⟩

/-- The generic asymmetric equivalence class ($a b + c \ne 0$, $c \ne 0$) has cardinality $2$. -/
theorem ncard_planarAutocovEquivClass_of_asymmetric_of_ne_zero {a b c σSq : ℝ}
    (hθ : (a, b, c, σSq) ∈ planarParamSet) (hasym : a * b + c ≠ 0) (hc : c ≠ 0) :
    (planarAutocovEquivClass (a, b, c, σSq)).ncard = 2 := by
  rw [planarAutocovEquivClass_eq_of_asymmetric_of_ne_zero hθ hasym hc]
  exact Set.ncard_pair (ne_transform_one_of_mem_planarParamSet hθ hc)

/-- **Nonzero symmetric equivalence class ($c = -a b \ne 0$).** The parameter
$(a, b, -a b, \sigma^2) \in \Theta$ forms the four-element equal-autocovariance class
`Set.range (fun m : Fin 4 ↦ planarSymParam m a b σSq)`. -/
theorem planarAutocovEquivClass_eq_of_symmetric_of_ne_zero {a b σSq : ℝ}
    (hθ : (a, b, -a * b, σSq) ∈ planarParamSet) (hc : -a * b ≠ 0) :
    planarAutocovEquivClass (a, b, -a * b, σSq) =
      Set.range (fun m : Fin 4 ↦ planarSymParam m a b σSq) := by
  have ha : a ≠ 0 := fun ha0 ↦ hc (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 ↦ hc (by simp [hb0])
  ext θ'; rw [mem_planarAutocovEquivClass_iff_of_symmetric hθ (by ring), Set.mem_range]
  refine ⟨fun ⟨k, _, h⟩ ↦ ⟨k, (planarParamTransform_neg_mul_eq_planarSymParam ha hb k).symm.trans
    h.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk.symm.trans
    (planarParamTransform_neg_mul_eq_planarSymParam ha hb k).symm⟩⟩
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [ha, hb]

/-- The nonzero symmetric equivalence class ($c = -a b \ne 0$) has cardinality $4$. -/
theorem ncard_planarAutocovEquivClass_of_symmetric_of_ne_zero {a b σSq : ℝ}
    (hθ : (a, b, -a * b, σSq) ∈ planarParamSet) (hc : -a * b ≠ 0) :
    (planarAutocovEquivClass (a, b, -a * b, σSq)).ncard = 4 := by
  have ha : a ≠ 0 := fun ha0 ↦ hc (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 ↦ hc (by simp [hb0])
  have hD : 0 < (1 - a ^ 2) ^ 2 * (1 - b ^ 2) ^ 2 := by
    have h0 := disc_pos_of_mem hθ; dsimp only at h0; rwa [planarDiscriminant_neg_mul] at h0
  have ha1 : |a| ≠ 1 := fun h1 ↦ by
    have hsq : a ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
    simp [hsq] at hD
  have hb1 : |b| ≠ 1 := fun h1 ↦ by
    have hsq : b ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
    simp [hsq] at hD
  rw [planarAutocovEquivClass_eq_of_symmetric_of_ne_zero hθ hc,
    ← Set.image_univ, Set.InjOn.ncard_image (injective_planarSymParam ha hb ha1 hb1).injOn,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Horizontal axial symmetric equivalence class ($a \ne 0$, $b = c = 0$).** The parameter
$(a, 0, 0, \sigma^2) \in \Theta$ forms the two-element class
$\{(a, 0, 0, \sigma^2), (a^{-1}, 0, 0, a^{-2}\sigma^2)\}$. -/
theorem planarAutocovEquivClass_eq_of_fst_ne_zero_zero_zero {a σSq : ℝ}
    (hθ : (a, 0, 0, σSq) ∈ planarParamSet) (ha : a ≠ 0) :
    planarAutocovEquivClass (a, 0, 0, σSq) =
      {(a, 0, 0, σSq), (a⁻¹, 0, 0, a⁻¹ ^ 2 * σSq)} := by
  ext θ'; rw [mem_planarAutocovEquivClass_iff_of_symmetric hθ (by ring)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hvk, rfl⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact Or.inl (planarParamTransform_zero _)
    · simp at hvk
    · exact Or.inr (by simp [one_div])
    · simp at hvk
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨2, by simpa using ha, by simp [one_div]⟩

/-- The horizontal axial symmetric equivalence class ($a \ne 0$, $b = c = 0$) has cardinality
$2$. -/
theorem ncard_planarAutocovEquivClass_of_fst_ne_zero_zero_zero {a σSq : ℝ}
    (hθ : (a, 0, 0, σSq) ∈ planarParamSet) (ha : a ≠ 0) :
    (planarAutocovEquivClass (a, 0, 0, σSq)).ncard = 2 := by
  rw [planarAutocovEquivClass_eq_of_fst_ne_zero_zero_zero hθ ha]
  refine Set.ncard_pair fun heq ↦ ?_
  have hsq : a ^ 2 = 1 := by
    calc a ^ 2 = a * a := sq a
      _ = a * a⁻¹ := by nth_rw 2 [(Prod.mk.inj heq).1]
      _ = 1 := mul_inv_cancel₀ ha
  have hD := disc_pos_of_mem hθ; dsimp only at hD; rw [planarDiscriminant_apply] at hD; nlinarith

/-- **Vertical axial symmetric equivalence class ($a = 0$, $b \ne 0$, $c = 0$).** The parameter
$(0, b, 0, \sigma^2) \in \Theta$ forms the two-element class
$\{(0, b, 0, \sigma^2), (0, b^{-1}, 0, b^{-2}\sigma^2)\}$. -/
theorem planarAutocovEquivClass_eq_of_zero_snd_ne_zero_zero {b σSq : ℝ}
    (hθ : (0, b, 0, σSq) ∈ planarParamSet) (hb : b ≠ 0) :
    planarAutocovEquivClass (0, b, 0, σSq) =
      {(0, b, 0, σSq), (0, b⁻¹, 0, b⁻¹ ^ 2 * σSq)} := by
  ext θ'; rw [mem_planarAutocovEquivClass_iff_of_symmetric hθ (by ring)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hvk, rfl⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact Or.inl (planarParamTransform_zero _)
    · simp at hvk
    · simp at hvk
    · exact Or.inr (by simp [one_div])
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨3, by simpa using hb, by simp [one_div]⟩

/-- The vertical axial symmetric equivalence class ($a = 0$, $b \ne 0$, $c = 0$) has cardinality
$2$. -/
theorem ncard_planarAutocovEquivClass_of_zero_snd_ne_zero_zero {b σSq : ℝ}
    (hθ : (0, b, 0, σSq) ∈ planarParamSet) (hb : b ≠ 0) :
    (planarAutocovEquivClass (0, b, 0, σSq)).ncard = 2 := by
  rw [planarAutocovEquivClass_eq_of_zero_snd_ne_zero_zero hθ hb]
  refine Set.ncard_pair fun heq ↦ ?_
  have hsq : b ^ 2 = 1 := by
    calc b ^ 2 = b * b := sq b
      _ = b * b⁻¹ := by nth_rw 2 [(Prod.mk.inj (Prod.mk.inj heq).2).1]
      _ = 1 := mul_inv_cancel₀ hb
  have hD := disc_pos_of_mem hθ; dsimp only at hD; rw [planarDiscriminant_apply] at hD; nlinarith

/-- **Exceptional singleton equivalence classes ($c = 0$ with $a b \ne 0$ or $a = b = 0$).** In
these boundary regimes, $(a, b, 0, \sigma^2) \in \Theta$ is uniquely determined within $\Theta$ by
its autocovariance function. -/
theorem planarAutocovEquivClass_eq_singleton_of_identifiable {a b σSq : ℝ}
    (hθ : (a, b, 0, σSq) ∈ planarParamSet) (hid : a * b ≠ 0 ∨ (a = 0 ∧ b = 0)) :
    planarAutocovEquivClass (a, b, 0, σSq) = {(a, b, 0, σSq)} := by
  ext θ'; rcases hid with hab | ⟨rfl, rfl⟩
  · rw [mem_planarAutocovEquivClass_iff_of_asymmetric hθ (by simpa using hab)]
    simp only [Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, Or.inl rfl, by simp, by simp⟩⟩
    rintro ⟨k, rfl | rfl, hvk, rfl⟩
    · exact planarParamTransform_zero _
    · simp at hvk
  · rw [mem_planarAutocovEquivClass_iff_of_symmetric hθ (by ring)]
    simp only [Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, by simp, by simp⟩⟩
    rintro ⟨k, hvk, rfl⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact planarParamTransform_zero _
    · simp at hvk
    · simp at hvk
    · simp at hvk

/-- Every exceptional identifiable class ($c = 0$ with $a b \ne 0$ or $a = b = 0$) has cardinality
$1$. -/
theorem ncard_planarAutocovEquivClass_of_identifiable {a b σSq : ℝ}
    (hθ : (a, b, 0, σSq) ∈ planarParamSet) (hid : a * b ≠ 0 ∨ (a = 0 ∧ b = 0)) :
    (planarAutocovEquivClass (a, b, 0, σSq)).ncard = 1 := by
  rw [planarAutocovEquivClass_eq_singleton_of_identifiable hθ hid, Set.ncard_singleton]

/-- **Exhaustive cardinality partition of $\Theta$.** Every parameter $\theta \in \Theta$ belongs
to an equal-autocovariance equivalence class of cardinality $1$, $2$, or $4$. -/
theorem ncard_planarAutocovEquivClass_mem {θ : ℝ × ℝ × ℝ × ℝ} (hθ : θ ∈ planarParamSet) :
    (planarAutocovEquivClass θ).ncard ∈ ({1, 2, 4} : Set ℕ) := by
  rcases θ with ⟨a, b, c, σSq⟩
  by_cases hasym : a * b + c ≠ 0
  · by_cases hc : c ≠ 0
    · rw [ncard_planarAutocovEquivClass_of_asymmetric_of_ne_zero hθ hasym hc]; simp
    · push Not at hc; subst hc
      rw [ncard_planarAutocovEquivClass_of_identifiable hθ (Or.inl (by simpa using hasym))]; simp
  · push Not at hasym; replace hasym : c = -a * b := by linarith
    subst hasym
    by_cases hc : -a * b ≠ 0
    · rw [ncard_planarAutocovEquivClass_of_symmetric_of_ne_zero hθ hc]; simp
    · push Not at hc
      have hab0 : a * b = 0 := by linarith
      rw [show -a * b = 0 from hc] at hθ ⊢
      rcases mul_eq_zero.mp hab0 with rfl | rfl
      · by_cases hb : b ≠ 0
        · rw [ncard_planarAutocovEquivClass_of_zero_snd_ne_zero_zero hθ hb]; simp
        · push Not at hb; subst hb
          rw [ncard_planarAutocovEquivClass_of_identifiable hθ (Or.inr ⟨rfl, rfl⟩)]; simp
      · by_cases ha : a ≠ 0
        · rw [ncard_planarAutocovEquivClass_of_fst_ne_zero_zero_zero hθ ha]; simp
        · push Not at ha; subst ha
          rw [ncard_planarAutocovEquivClass_of_identifiable hθ (Or.inr ⟨rfl, rfl⟩)]; simp

/-- Parameters in the same `planarAutocovEquivClass` have identical `planarSpectralDensity`. -/
theorem planarSpectralDensity_eq_of_mem_planarAutocovEquivClass {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ planarParamSet) (hmem : θ₂ ∈ planarAutocovEquivClass θ₁) :
    planarSpectralDensity θ₂.1 θ₂.2.1 θ₂.2.2.1 θ₂.2.2.2 =
      planarSpectralDensity θ₁.1 θ₁.2.1 θ₁.2.2.1 θ₁.2.2.2 := by
  by_cases hsym : θ₁.1 * θ₁.2.1 + θ₁.2.2.1 = 0
  · obtain ⟨k, hvk, rfl⟩ := (mem_planarAutocovEquivClass_iff_of_symmetric hθ₁ hsym).mp hmem
    rcases θ₁ with ⟨a, b, c, σSq⟩
    exact planarSpectralDensity_planarParamTransform_of_symmetric (σSq := σSq) hsym hvk
  · obtain ⟨k, rfl | rfl, hvk, rfl⟩ :=
      (mem_planarAutocovEquivClass_iff_of_asymmetric hθ₁ hsym).mp hmem
    · rw [planarParamTransform_zero]
    · rcases θ₁ with ⟨a, b, c, σSq⟩
      rw [planarParamTransform_one]
      exact planarSpectralDensity_transform_one (by simpa using hvk)

/-- **General semiparametric indistinguishability of equal-autocovariance parameters.** For any
wide-sense stationary planar AR(1) solution $X$ on $(\Omega, P)$ with parameter
$\theta_1 = (a_1, b_1, c_1, \sigma_1^2)$ ($\sigma_1^2 > 0$) and any
$\theta_2 = (a_2, b_2, c_2, \sigma_2^2) \in \text{`planarAutocovEquivClass` } \theta_1$, there
exists a planar white noise $\epsilon_2$ with variance $\sigma_2^2$ on $(\Omega, P)$ such that the
exact same random field $X$ solves `IsPlanarARSol a₂ b₂ c₂ ε₂ X P`. -/
theorem exists_whiteNoise_isPlanarARSol_of_mem_planarAutocovEquivClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a₁ b₁ c₁ σSq₁ a₂ b₂ c₂ σSq₂ : ℝ} {ε₁ X : ℤ × ℤ → Ω → ℝ}
    (hσ₁ : 0 < σSq₁) (hε₁ : IsPlanarWhiteNoise ε₁ σSq₁ P)
    (hX : IsPlanarStationary X P) (hsol₁ : IsPlanarARSol a₁ b₁ c₁ ε₁ X P)
    (hmem : (a₂, b₂, c₂, σSq₂) ∈ planarAutocovEquivClass (a₁, b₁, c₁, σSq₁)) :
    ∃ ε₂ : ℤ × ℤ → Ω → ℝ, IsPlanarWhiteNoise ε₂ σSq₂ P ∧ IsPlanarARSol a₂ b₂ c₂ ε₂ X P := by
  have hD₁ := planarDiscriminant_pos_of_isPlanarARSol hσ₁ hε₁ hX hsol₁
  have hθ₁ : (a₁, b₁, c₁, σSq₁) ∈ planarParamSet := mem_planarParamSet_iff.mpr ⟨hD₁, hσ₁⟩
  have hD₂ : 0 < planarDiscriminant a₂ b₂ c₂ := disc_pos_of_mem (mem_planarAutocovEquivClass_iff.mp
    hmem).1
  obtain ⟨hXmean, hXsd₁⟩ :=
    integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD₁ hε₁ hX hsol₁
  have hsd_eq := planarSpectralDensity_eq_of_mem_planarAutocovEquivClass hθ₁ hmem
  have hXsd₂ : HasPlanarSpectralDensity X (planarSpectralDensity a₂ b₂ c₂ σSq₂) P := by
    dsimp only at hsd_eq; rwa [hsd_eq]
  let ε₂ : ℤ × ℤ → Ω → ℝ := fun p ω ↦
    X p ω - a₂ * X (p.1 - 1, p.2) ω - b₂ * X (p.1, p.2 - 1) ω - c₂ * X (p.1 - 1, p.2 - 1) ω
  have hsol₂ : IsPlanarARSol a₂ b₂ c₂ ε₂ X P := fun i j ↦
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [ε₂]; ring
  have hε₂_stat : IsPlanarStationary ε₂ P := IsPlanarARSol.isPlanarStationary_noise hX hsol₂
  have hX_int (q : ℤ × ℤ) : Integrable (X q) P := (hX.memLp q).integrable one_le_two
  have hε₂_mean (p : ℤ × ℤ) : ∫ ω, ε₂ p ω ∂P = 0 := by
    dsimp only [ε₂]
    have h1 := (hX_int (p.1 - 1, p.2)).const_mul a₂
    have h2 := (hX_int (p.1, p.2 - 1)).const_mul b₂
    have h3 := (hX_int (p.1 - 1, p.2 - 1)).const_mul c₂
    have h01 : Integrable (fun ω ↦ X p ω - a₂ * X (p.1 - 1, p.2) ω) P := (hX_int p).sub h1
    have h012 : Integrable (fun ω ↦ X p ω - a₂ * X (p.1 - 1, p.2) ω - b₂ * X (p.1, p.2 - 1) ω) P :=
      h01.sub h2
    rw [integral_sub h012 h3, integral_sub h01 h2, integral_sub (hX_int p) h1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hXmean, hXmean, hXmean, hXmean]
    ring
  have hε₂_sd : HasPlanarSpectralDensity ε₂ (fun _ ↦ σSq₂) P := by
    have hrel := (hasPlanarSpectralDensity_ar_relation hX hsol₂ hXsd₂).1
    have hfun : (fun ν ↦ planarDenom a₂ b₂ c₂ ν * planarSpectralDensity a₂ b₂ c₂ σSq₂ ν) =
        fun _ ↦ σSq₂ := by
      ext ν; rw [planarSpectralDensity_apply,
        mul_div_cancel₀ _ (planarDenom_pos_of_planarDiscriminant_pos hD₂ ν).ne']
    rwa [hfun] at hrel
  exact ⟨ε₂, isPlanarWhiteNoise_of_integral_eq_zero_of_hasPlanarSpectralDensity_const
    hε₂_stat hε₂_mean hε₂_sd, hsol₂⟩

/-- Integrability of `planarSpectralDensity` on $[-1/2, 1/2]^2$ for every $\theta \in \Theta$. -/
theorem integrableOn_planarSpectralDensity_of_mem_planarParamSet {θ : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) :
    IntegrableOn (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
  have hcont : Continuous (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2) := by
    rw [planarSpectralDensity_def]
    exact continuous_const.div (continuous_planarDenom θ.1 θ.2.1 θ.2.2.1) fun ν ↦
      (planarDenom_pos_of_planarDiscriminant_pos (disc_pos_of_mem hθ) ν).ne'
  exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Nonnegativity of `planarSpectralDensity` on $[-1/2, 1/2]^2$ for every $\theta \in \Theta$. -/
theorem planarSpectralDensity_nonneg_of_mem_planarParamSet {θ : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) :
    ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      0 ≤ planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 ν :=
  fun ν _ ↦ by
    rw [planarSpectralDensity_apply]
    exact div_nonneg (var_pos_of_mem hθ).le (planarDenom_nonneg θ.1 θ.2.1 θ.2.2.1 ν)

/-- Canonical centered Gaussian path-space law on $(\mathbb{Z} \times \mathbb{Z}) \to \mathbb{R}$
associated with parameter $\theta = (a, b, c, \sigma^2)$ via `planarSpectralGaussianLaw` on
`planarParamSet` (and the zero measure outside `planarParamSet`). -/
noncomputable def planarGaussianLaw (θ : ℝ × ℝ × ℝ × ℝ) : Measure ((ℤ × ℤ) → ℝ) := by
  classical
  exact if hθ : θ ∈ planarParamSet then
    planarSpectralGaussianLaw (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)
      (integrableOn_planarSpectralDensity_of_mem_planarParamSet hθ)
      (planarSpectralDensity_nonneg_of_mem_planarParamSet hθ)
  else 0

/-- On `planarParamSet`, `planarGaussianLaw θ` equals `planarSpectralGaussianLaw`. -/
@[simp]
theorem planarGaussianLaw_of_mem_planarParamSet {θ : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) :
    planarGaussianLaw θ =
      planarSpectralGaussianLaw (planarSpectralDensity θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)
        (integrableOn_planarSpectralDensity_of_mem_planarParamSet hθ)
        (planarSpectralDensity_nonneg_of_mem_planarParamSet hθ) := by
  dsimp only [planarGaussianLaw]
  simp [hθ]

/-- Outside `planarParamSet`, `planarGaussianLaw θ` is the zero measure. -/
@[simp]
theorem planarGaussianLaw_of_not_mem_planarParamSet {θ : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∉ planarParamSet) :
    planarGaussianLaw θ = 0 := by
  dsimp only [planarGaussianLaw]
  simp [hθ]

/-- Every measurable Gaussian wide-sense stationary planar AR(1) solution $X$ on $(\Omega, P)$ with
parameter $\theta = (a, b, c, \sigma^2) \in \Theta$ has path-space law `planarGaussianLaw θ`. -/
theorem map_eq_planarGaussianLaw_of_isGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hX_meas : ∀ p, Measurable (X p)) (hX_gp : IsGaussianProcess X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    P.map (fun ω p ↦ X p ω) = planarGaussianLaw (a, b, c, σSq) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  have hθ : (a, b, c, σSq) ∈ planarParamSet := mem_planarParamSet_iff.mpr ⟨hD, hσ⟩
  obtain ⟨hmean, _⟩ :=
    integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX hsol
  have hγ := planarAutocov_eq_planarModelAutocov hσ hε hX hsol
  have hcov (p q : ℤ × ℤ) :
      cov[X p, X q; P] = planarSpectralCovKernel (planarSpectralDensity a b c σSq) p q := by
    rw [hX.cov_eq_planarAutocov, hγ, planarModelAutocov_apply, planarSpectralCovKernel_apply,
      planarSpectralCovKernel_apply]
    simp
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp
    (m := 0) (K := planarSpectralCovKernel (planarSpectralDensity a b c σSq))
    (fun p ↦ hmean p) hcov
  rw [hmap, planarGaussianLaw_of_mem_planarParamSet hθ, planarSpectralGaussianLaw_def]

/-- For $\theta_1, \theta_2 \in \Theta$, the canonical Gaussian path-space laws coincide if and
only if their model autocovariance functions coincide. -/
theorem planarGaussianLaw_eq_iff_planarModelAutocov_eq {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ planarParamSet) (hθ₂ : θ₂ ∈ planarParamSet) :
    planarGaussianLaw θ₁ = planarGaussianLaw θ₂ ↔
      planarModelAutocov θ₁ = planarModelAutocov θ₂ := by
  rw [planarGaussianLaw_of_mem_planarParamSet hθ₁, planarGaussianLaw_of_mem_planarParamSet hθ₂]
  constructor
  · intro hlaw; ext h
    have h1 := covariance_eval_planarSpectralGaussianLaw
      (integrableOn_planarSpectralDensity_of_mem_planarParamSet hθ₁)
      (planarSpectralDensity_nonneg_of_mem_planarParamSet hθ₁) h (0, 0)
    have h2 := covariance_eval_planarSpectralGaussianLaw
      (integrableOn_planarSpectralDensity_of_mem_planarParamSet hθ₂)
      (planarSpectralDensity_nonneg_of_mem_planarParamSet hθ₂) h (0, 0)
    rw [planarModelAutocov_apply, planarModelAutocov_apply, ← h1, ← h2, hlaw]
  · intro hγ
    have hK : planarSpectralCovKernel (planarSpectralDensity θ₁.1 θ₁.2.1 θ₁.2.2.1 θ₁.2.2.2) =
        planarSpectralCovKernel (planarSpectralDensity θ₂.1 θ₂.2.1 θ₂.2.2.1 θ₂.2.2.2) := by
      ext p q
      have hsub := congrFun hγ (p - q)
      simp only [planarModelAutocov_apply, planarSpectralCovKernel_apply, Prod.fst_sub,
        Prod.snd_sub, Int.cast_sub, Int.cast_zero, sub_zero] at hsub ⊢
      exact hsub
    rw [planarSpectralGaussianLaw_def, planarSpectralGaussianLaw_def]
    congr 1

/-- **Non-identifiability of the Gaussian planar AR(1) model over $\Theta$.** Over the full
stationary parameter space $\Theta$, the parameter $\theta = (a, b, c, \sigma^2)$ is not
identifiable from the Gaussian path-space law. -/
theorem not_isIdentifiableParam_planarGaussianModel {Φ : Type*} {S : Set Φ} (hS : S.Nonempty) :
    ¬ IsIdentifiableParam (planarParamSet ×ˢ S) (fun p ↦ planarGaussianLaw p.1) := by
  rcases hS with ⟨φ, hφ⟩
  rw [not_isIdentifiableParam_iff]
  let θ₁ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1 / 2, 1)
  let θ₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 2, 4)
  have hθ₁ : θ₁ ∈ planarParamSet := by
    rw [mem_planarParamSet_iff, planarDiscriminant_apply]; norm_num
  have hθ₂ : θ₂ ∈ planarParamSet := by
    rw [mem_planarParamSet_iff, planarDiscriminant_apply]; norm_num
  have hγ : planarModelAutocov θ₁ = planarModelAutocov θ₂ := by
    have hmem : θ₂ ∈ planarAutocovEquivClass θ₁ := by
      rw [planarAutocovEquivClass_eq_of_asymmetric_of_ne_zero hθ₁ (by norm_num) (by norm_num)]
      right; dsimp only [θ₁, θ₂]; norm_num
    exact (mem_planarAutocovEquivClass_iff.mp hmem).2.symm
  exact ⟨(θ₁, φ), ⟨hθ₁, hφ⟩, (θ₂, φ), ⟨hθ₂, hφ⟩,
    (planarGaussianLaw_eq_iff_planarModelAutocov_eq hθ₁ hθ₂).mpr hγ,
    fun h ↦ by norm_num [θ₁, θ₂] at h⟩

/-- **Identifiability of the causal Gaussian planar AR(1) model.** Restricted to the causal subset
$\{\theta \in \Theta : \text{`IsPlanarCausalCoeffs` } \theta_1 \; \theta_2 \; \theta_3\}$, the
parameter $\theta$ is identifiable from the Gaussian path-space law. -/
theorem isIdentifiableParam_causalPlanarGaussianModel {Φ : Type*} (S : Set Φ) :
    IsIdentifiableParam
      ({θ ∈ planarParamSet | IsPlanarCausalCoeffs θ.1 θ.2.1 θ.2.2.1} ×ˢ S)
      (fun p ↦ planarGaussianLaw p.1) := by
  rw [isIdentifiableParam_iff]
  rintro ⟨θ₁, φ₁⟩ ⟨⟨hθ₁, hc₁⟩, _⟩ ⟨θ₂, φ₂⟩ ⟨⟨hθ₂, hc₂⟩, _⟩ hlaw
  have hγ := (planarGaussianLaw_eq_iff_planarModelAutocov_eq hθ₁ hθ₂).mp hlaw
  rcases θ₁ with ⟨a₁, b₁, c₁, σSq₁⟩; rcases θ₂ with ⟨a₂, b₂, c₂, σSq₂⟩
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, ε₁, X₁, hε₁, hX₁, hsol₁, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (var_pos_of_mem hθ₁) (disc_pos_of_mem hθ₁)
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, ε₂, X₂, hε₂, hX₂, hsol₂, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (var_pos_of_mem hθ₂) (disc_pos_of_mem hθ₂)
  have hγ₁₂ : planarAutocov X₁ P₁ = planarAutocov X₂ P₂ := by
    rw [planarAutocov_eq_planarModelAutocov (var_pos_of_mem hθ₁) hε₁ hX₁ hsol₁,
      planarAutocov_eq_planarModelAutocov (var_pos_of_mem hθ₂) hε₂ hX₂ hsol₂, hγ]
  exact causal_params_eq_of_planarAutocov_eq
    (var_pos_of_mem hθ₁) hc₁ hε₁ hX₁ hsol₁ (var_pos_of_mem hθ₂) hc₂ hε₂ hX₂ hsol₂ hγ₁₂

end Papers.arxiv_2402_01563
