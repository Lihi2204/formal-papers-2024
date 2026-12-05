module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15815.SuccessProbability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimality of `λ^*`, Monotonicity, and Success Probability Ratio Bounds

This module formalizes Sections 4.1–4.3 of Chang and Xu (`arXiv:2401.15815v1`), establishing:
- Continuous differentiability of `\rho_k^{RB}` with respect to `r_{kk} > 0` at
  `\lambda = \lambda^*`, and continuity in `\lambda \ge 0` and `p \in (0, 2M / (2M + 1)]`.
- Global optimality of `\lambda^* = \sigma^2 \ln((1 - p)/(p / (2M)))` for maximizing both
  `\rho_k^{RB}` and `P^{RB}(R)`, implying `P^{RB}(R) \ge P^{BB}(R)` with equality iff
  `p = 2M / (2M + 1)`.
- Strict monotonicity of `\rho_k^{RB}`, `\rho_k^{BB}`, `P^{RB}(R)`, and `P^{BB}(R)` in the
  positive diagonal entries `r_{kk}`.
- Strict antitonicity of `P^{RB}(R) / P^{BB}(R)` in `p \in (0, 2M / (2M + 1)]` and its sharp
  lower and upper bounds.

## Main declarations

* `jIndexGamma`, `rhoRBGamma`, `rhoRBGammaDeriv`, `gammaThreshold`, `blamThreshold`, `pThreshold`:
  dimensionless parameterization in `\gamma = r_{kk} / (\sqrt{2}\sigma)` and
  `\bar\lambda = \lambda / \sigma^2`, derivative formula, and piecewise threshold sequences.
* `hasDerivAt_rhoRBGamma`, `continuousOn_rhoRBGammaDeriv`, `differentiableOn_rhoRBGamma`,
  `continuousOn_rhoRBGamma`, `hasDerivAt_rhoRB_rkk`: continuous differentiability of
  `\rho_k^{RB}` with respect to `\gamma > 0` and `r_{kk} > 0`.
* `continuousOn_rhoRB_lam`, `continuousOn_rhoRB_p`: continuity of `\rho_k^{RB}` in `\lambda`
  and in `p` when `\lambda = \lambda^*`.
* `rhoRB_pos`, `rhoBB_pos`, `rhoRB_le_rhoRB_lambdaStar`, `rhoRB_lt_rhoRB_lambdaStar`,
  `successProbRB_le_lambdaStar`, `successProbRB_lt_lambdaStar`,
  `successProbRB_lambdaStar_ge_successProbBB`, `successProbRB_lambdaStar_eq_successProbBB_iff`:
  global optimality of `\lambda^*` and superiority of `x^{RB}` over `x^{BB}`.
* `strictMonoOn_rhoRB_rkk`, `strictMonoOn_rhoBB_rkk`, `successProbRB_strictMono_diag`,
  `successProbBB_strictMono_diag`: strict monotonicity in the diagonal elements `r_{kk} > 0`.
* `strictAntiOn_rhoRB_div_rhoBB_p`, `strictAntiOn_successProb_ratio_p`,
  `one_le_successProb_ratio`, `one_lt_successProb_ratio`, `tendsto_successProb_ratio_zero_right`,
  `successProb_ratio_lt_inv_prod_erf`: strict antitonicity of `P^{RB}(R) / P^{BB}(R)` in `p` and
  sharp bounds `1 \le P^{RB}(R) / P^{BB}(R) < (\prod_k \mathrm{erf}(r_{kk}/(2\sqrt{2}\sigma)))⁻¹`.

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 4.1 (`\eqref{eq:gj}`–`\eqref{eq:piexp}`, Lemma `\label{le:rkcts}`,
    Lemma `\label{le:rlpcts}`): `jIndexGamma`, `rhoRBGamma`, `rhoRBGammaDeriv`, `gammaThreshold`,
    `blamThreshold`, `pThreshold`, `hasDerivAt_rhoRBGamma`, `continuousOn_rhoRBGammaDeriv`,
    `differentiableOn_rhoRBGamma`, `continuousOn_rhoRBGamma`, `hasDerivAt_rhoRB_rkk`,
    `continuousOn_rhoRB_lam`, `continuousOn_rhoRB_p`.
  - Section 4.2 (Theorem `\label{th:relation}`, `\eqref{eq:probineq}`):
    `rhoRB_le_rhoRB_lambdaStar`, `rhoRB_lt_rhoRB_lambdaStar`, `successProbRB_le_lambdaStar`,
    `successProbRB_lt_lambdaStar`, `successProbRB_lambdaStar_ge_successProbBB`,
    `successProbRB_lambdaStar_eq_successProbBB_iff`.
  - Section 4.3 (Theorem `\label{th:rmono}`, Theorem `\label{th:spratiomono}`,
    Corollary `\label{eq:rbbbbounds}`): `strictMonoOn_rhoRB_rkk`, `strictMonoOn_rhoBB_rkk`,
    `successProbRB_strictMono_diag`, `successProbBB_strictMono_diag`,
    `strictAntiOn_rhoRB_div_rhoBB_p`, `strictAntiOn_successProb_ratio_p`,
    `one_le_successProb_ratio`, `one_lt_successProb_ratio`,
    `tendsto_successProb_ratio_zero_right`, `successProb_ratio_lt_inv_prod_erf`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix Topology

namespace Papers.arxiv_2401_15815

/-! ### 1. Dimensionless parameterization and piecewise thresholds -/

/-- Dimensionless cutoff index
`j_\gamma = \min\{M, \lfloor (1/2)\sqrt{1 + \bar\lambda/\gamma^2} \rfloor + 1\}`. -/
noncomputable def jIndexGamma (M : ℕ) (blam γ : ℝ) : ℕ :=
  min M (⌊(1 / 2) * Real.sqrt (1 + blam / γ ^ 2)⌋₊ + 1)

/-- Definitional expansion of `jIndexGamma`. -/
theorem jIndexGamma_def (M : ℕ) (blam γ : ℝ) :
    jIndexGamma M blam γ = min M (⌊(1 / 2) * Real.sqrt (1 + blam / γ ^ 2)⌋₊ + 1) := by rfl

/-- When `1 ≤ M`, `1 ≤ jIndexGamma M blam γ`. -/
theorem one_le_jIndexGamma {M : ℕ} (hM : 1 ≤ M) (blam γ : ℝ) : 1 ≤ jIndexGamma M blam γ :=
  le_min hM (Nat.le_add_left 1 _)

/-- `jIndexGamma M blam γ ≤ M`. -/
theorem jIndexGamma_le (M : ℕ) (blam γ : ℝ) : jIndexGamma M blam γ ≤ M := min_le_left _ _

/-- Equivalence between `jIndex` and `jIndexGamma` under `\bar\lambda = \lambda / \sigma^2` and
`\gamma = r_{kk} / (\sqrt{2}\sigma)`. -/
theorem jIndex_eq_jIndexGamma (M : ℕ) (lam : ℝ) {σ rkk : ℝ} (hσ : σ ≠ 0) (hrkk : rkk ≠ 0) :
    jIndex M lam rkk = jIndexGamma M (lam / σ ^ 2) (rkk / (Real.sqrt 2 * σ)) := by
  rw [jIndex_def, jIndexGamma_def]
  have hq : (lam / σ ^ 2) / (rkk / (Real.sqrt 2 * σ)) ^ 2 = 2 * lam / rkk ^ 2 := by
    field_simp [hσ, hrkk]; rw [Real.sq_sqrt (by positivity)]
  rw [hq]

/-- For `\bar\lambda = 0` and `1 ≤ M`, `jIndexGamma M 0 γ = 1`. -/
theorem jIndexGamma_zero_blam {M : ℕ} (hM : 1 ≤ M) (γ : ℝ) : jIndexGamma M 0 γ = 1 := by
  rw [jIndexGamma_def, zero_div, add_zero, Real.sqrt_one, mul_one,
    Nat.floor_eq_zero.mpr (by norm_num), zero_add]
  exact min_eq_right hM

/-- Dimensionless single-layer success probability `\rho_k^{RB}(\gamma)` in terms of
`\bar\lambda = \lambda / \sigma^2` and `\gamma = r_{kk} / (\sqrt{2}\sigma)`. -/
noncomputable def rhoRBGamma (M : ℕ) (p blam γ : ℝ) : ℝ :=
  let jk := jIndexGamma M blam γ
  p / (2 * (M : ℝ)) + ((M : ℝ) - (jk : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf γ -
    p / (2 * (M : ℝ)) *
      TauCeti.Real.erf ((1 / (2 * (2 * (jk : ℝ) - 1))) * (blam / γ) -
        (1 / 2) * (2 * (jk : ℝ) - 1) * γ) +
    (1 - p) *
      TauCeti.Real.erf ((1 / (2 * (2 * (jk : ℝ) - 1))) * (blam / γ) +
        (1 / 2) * (2 * (jk : ℝ) - 1) * γ)

/-- Definitional expansion of `rhoRBGamma`. -/
theorem rhoRBGamma_def (M : ℕ) (p blam γ : ℝ) :
    rhoRBGamma M p blam γ =
      p / (2 * (M : ℝ)) +
        ((M : ℝ) - (jIndexGamma M blam γ : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf γ -
        p / (2 * (M : ℝ)) *
          TauCeti.Real.erf ((1 / (2 * (2 * (jIndexGamma M blam γ : ℝ) - 1))) * (blam / γ) -
            (1 / 2) * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) +
        (1 - p) *
          TauCeti.Real.erf ((1 / (2 * (2 * (jIndexGamma M blam γ : ℝ) - 1))) * (blam / γ) +
            (1 / 2) * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) := by rfl

/-- Dimensionless identity `\rho_k^{RB}(M, p, \lambda, \sigma, r_{kk}) = \rho_k^{RB}(\gamma)`. -/
theorem rhoRB_eq_rhoRBGamma {M : ℕ} (hM : 1 ≤ M) (p lam : ℝ) {σ rkk : ℝ}
    (hσ : σ ≠ 0) (hrkk : rkk ≠ 0) :
    rhoRB M p lam σ rkk = rhoRBGamma M p (lam / σ ^ 2) (rkk / (Real.sqrt 2 * σ)) := by
  rw [rhoRB_def, rhoRBGamma_def, ← jIndex_eq_jIndexGamma M lam hσ hrkk]
  set jk := jIndex M lam rkk
  have hjk1 : (1 : ℝ) ≤ (jk : ℝ) := by exact_mod_cast one_le_jIndex hM lam rkk
  have hd : (2 * (jk : ℝ) - 1) ≠ 0 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hu1 : alphaKj lam rkk jk * (rkk / (Real.sqrt 2 * σ)) =
      (1 / (2 * (2 * (jk : ℝ) - 1))) * ((lam / σ ^ 2) / (rkk / (Real.sqrt 2 * σ))) -
        (1 / 2) * (2 * (jk : ℝ) - 1) * (rkk / (Real.sqrt 2 * σ)) := by
    rw [alphaKj_def]; field_simp [hσ, hrkk, hd]; rw [hsq2]
  have hu2 : (2 * (jk : ℝ) - 1 + alphaKj lam rkk jk) * (rkk / (Real.sqrt 2 * σ)) =
      (1 / (2 * (2 * (jk : ℝ) - 1))) * ((lam / σ ^ 2) / (rkk / (Real.sqrt 2 * σ))) +
        (1 / 2) * (2 * (jk : ℝ) - 1) * (rkk / (Real.sqrt 2 * σ)) := by
    rw [alphaKj_def]; field_simp [hσ, hrkk, hd]; rw [hsq2]; ring
  rw [hu1, hu2]

/-- Derivative formula `\partial \rho_k^{RB} / \partial \gamma` when `\lambda = \lambda^*`. -/
noncomputable def rhoRBGammaDeriv (M : ℕ) (p blam γ : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) *
    (((M - jIndexGamma M blam γ : ℝ) / M) * p * Real.exp (-γ ^ 2) +
      (1 - p) * (2 * (jIndexGamma M blam γ : ℝ) - 1) *
        Real.exp (-((1 / (2 * (2 * (jIndexGamma M blam γ : ℝ) - 1))) * (blam / γ) +
          (1 / 2) * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) ^ 2))

/-- Definitional expansion of `rhoRBGammaDeriv`. -/
theorem rhoRBGammaDeriv_def (M : ℕ) (p blam γ : ℝ) :
    rhoRBGammaDeriv M p blam γ =
      (2 / Real.sqrt Real.pi) *
        (((M - jIndexGamma M blam γ : ℝ) / M) * p * Real.exp (-γ ^ 2) +
          (1 - p) * (2 * (jIndexGamma M blam γ : ℝ) - 1) *
            Real.exp (-((1 / (2 * (2 * (jIndexGamma M blam γ : ℝ) - 1))) * (blam / γ) +
              (1 / 2) * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) ^ 2)) := by rfl

/-- Switching threshold `\gamma^{(i)}` where `j_\gamma` transitions between `M - i + 1` and
`M - i` for `i = 1, \dots, M - 1`. -/
noncomputable def gammaThreshold (M : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (Real.log ((1 - p) / (p / (2 * (M : ℝ)))) /
    ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3)))

/-- Definitional expansion of `gammaThreshold`. -/
theorem gammaThreshold_def (M : ℕ) (p : ℝ) (i : ℕ) :
    gammaThreshold M p i =
      Real.sqrt (Real.log ((1 - p) / (p / (2 * (M : ℝ)))) /
        ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3))) := by rfl

/-- Switching threshold `\bar\lambda^{(i)} = \gamma^2 (2i - 1)(2i + 1)` where `j_\gamma`
transitions between `i` and `i + 1`. -/
noncomputable def blamThreshold (γ : ℝ) (i : ℕ) : ℝ :=
  γ ^ 2 * (2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1)

/-- Definitional expansion of `blamThreshold`. -/
theorem blamThreshold_def (γ : ℝ) (i : ℕ) :
    blamThreshold γ i = γ ^ 2 * (2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1) := by rfl

/-- Prior probability threshold `p^{(i)} = 2M / (2M + \exp(\bar\lambda^{(i)}))`. -/
noncomputable def pThreshold (M : ℕ) (γ : ℝ) (i : ℕ) : ℝ :=
  2 * (M : ℝ) / (2 * (M : ℝ) + Real.exp (blamThreshold γ i))

/-- Definitional expansion of `pThreshold`. -/
theorem pThreshold_def (M : ℕ) (γ : ℝ) (i : ℕ) :
    pThreshold M γ i = 2 * (M : ℝ) / (2 * (M : ℝ) + Real.exp (blamThreshold γ i)) := by rfl

private noncomputable def blamOfP (M : ℕ) (p : ℝ) : ℝ := Real.log ((1 - p) / (p / (2 * (M : ℝ))))
private lemma lambdaStar_div_sq (M : ℕ) (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lambdaStar M p σ / σ ^ 2 = blamOfP M p := by rw [lambdaStar_def, blamOfP]; field_simp [hσ]
private lemma blamOfP_nonneg {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : 0 ≤ blamOfP M p := by
  simpa [lambdaStar_def, blamOfP] using lambdaStar_nonneg hM hp0 hpM 1
private lemma blamOfP_pos_iff {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    0 < blamOfP M p ↔ p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  simpa [lambdaStar_def, blamOfP] using lambdaStar_pos_iff hM hp0 hpM zero_lt_one
private lemma one_sub_pos_of_le {M : ℕ} {p : ℝ} (hM : 1 ≤ M)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : 0 < 1 - p := by
  have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1)] at hpM; nlinarith
private lemma exp_blamOfP {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Real.exp (blamOfP M p) = (1 - p) / (p / (2 * (M : ℝ))) :=
  Real.exp_log (div_pos (one_sub_pos_of_le hM hpM) (div_pos hp0 (by positivity)))
private lemma blamThreshold_pos {i : ℕ} (hi1 : 1 ≤ i) {γ : ℝ} (hγ : 0 < γ) :
    0 < blamThreshold γ i := by
  have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  rw [blamThreshold_def]; exact mul_pos (mul_pos (sq_pos_of_pos hγ) (by linarith)) (by linarith)
private lemma blamThreshold_strictMono {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hlt : i₁ < i₂)
    {γ : ℝ} (hγ : 0 < γ) : blamThreshold γ i₁ < blamThreshold γ i₂ := by
  have : (1 : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hi1
  have : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast hlt
  rw [blamThreshold_def, blamThreshold_def]; simp only [mul_assoc]
  exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_pos hγ)
private lemma blamOfP_pThreshold {M i : ℕ} (hM : 1 ≤ M) (γ : ℝ) :
    blamOfP M (pThreshold M γ i) = blamThreshold γ i := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hden : 2 * (M : ℝ) + Real.exp (blamThreshold γ i) ≠ 0 := by positivity
  rw [blamOfP, pThreshold_def]
  have hrat : (1 - 2 * (M : ℝ) / (2 * (M : ℝ) + Real.exp (blamThreshold γ i))) /
      ((2 * (M : ℝ) / (2 * (M : ℝ) + Real.exp (blamThreshold γ i))) / (2 * (M : ℝ))) =
      Real.exp (blamThreshold γ i) := by field_simp [hden, h2M.ne']; ring
  rw [hrat, Real.log_exp]
private lemma pThreshold_mem_Ioo {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i) {γ : ℝ} (hγ : 0 < γ) :
    pThreshold M γ i ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ) / (2 * (M : ℝ) + 1)) := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have he : 1 < Real.exp (blamThreshold γ i) := Real.one_lt_exp_iff.mpr (blamThreshold_pos hi1 hγ)
  rw [Set.mem_Ioo, pThreshold_def]
  exact ⟨div_pos h2M (by positivity), div_lt_div_of_pos_left h2M (by positivity) (by linarith)⟩
private lemma le_jIndexGamma_iff {M j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M)
    {blam γ : ℝ} (hblam : 0 ≤ blam) (hγ : 0 < γ) :
    j ≤ jIndexGamma M blam γ ↔ ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) - 3)) * γ ^ 2 ≤ blam := by
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hrad : 0 ≤ 1 + blam / γ ^ 2 := by positivity
  rw [jIndexGamma_def, le_min_iff, iff_true_intro hjM, true_and]
  have hfl := Nat.le_floor_iff (n := j - 1)
    (by positivity : 0 ≤ (1 / 2) * Real.sqrt (1 + blam / γ ^ 2))
  rw [Nat.cast_sub hj1, Nat.cast_one] at hfl
  have h1 : j ≤ ⌊(1 / 2) * Real.sqrt (1 + blam / γ ^ 2)⌋₊ + 1 ↔
      (2 * (j : ℝ) - 2) ≤ Real.sqrt (1 + blam / γ ^ 2) :=
    ⟨fun h ↦ by have := hfl.mp (by omega); linarith,
     fun h ↦ by have := hfl.mpr (by linarith); omega⟩
  have h2 : (2 * (j : ℝ) - 2) ≤ Real.sqrt (1 + blam / γ ^ 2) ↔
      (2 * (j : ℝ) - 2) ^ 2 ≤ 1 + blam / γ ^ 2 := by
    conv_rhs => rw [← Real.sq_sqrt hrad]
    rw [sq_le_sq, abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : (2 * (j : ℝ) - 2) ^ 2 ≤ 1 + blam / γ ^ 2 ↔
      ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) - 3)) * γ ^ 2 ≤ blam := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hγ)]
    exact ⟨fun h ↦ by nlinarith [sq_nonneg γ], fun h ↦ by nlinarith [sq_nonneg γ]⟩
  exact h1.trans (h2.trans h3)
private lemma gammaThreshold_pos {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 < blamOfP M p) : 0 < gammaThreshold M p i := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [gammaThreshold_def]; exact Real.sqrt_pos.mpr (div_pos hblam (by nlinarith))
private lemma gammaThreshold_strictMono {M i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hlt : i₁ < i₂)
    (hiM : i₂ ≤ M - 1) {p : ℝ} (hblam : 0 < blamOfP M p) :
    gammaThreshold M p i₁ < gammaThreshold M p i₂ := by
  have : (2 : ℝ) ≤ ((M - i₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i₂ + 1 by omega)
  have : ((M - i₂ + 1 : ℕ) : ℝ) < ((M - i₁ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show M - i₂ + 1 < M - i₁ + 1 by omega)
  rw [gammaThreshold_def, gammaThreshold_def]
  exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
    (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))
private lemma gammaThreshold_sq {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 ≤ blamOfP M p) :
    gammaThreshold M p i ^ 2 =
      blamOfP M p / ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3)) := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [gammaThreshold_def]; exact Real.sq_sqrt (div_nonneg hblam (by nlinarith))
private lemma le_jIndexGamma_iff_gammaThreshold {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p γ : ℝ} (hblam : 0 ≤ blamOfP M p) (hγ : 0 < γ) :
    M - i + 1 ≤ jIndexGamma M (blamOfP M p) γ ↔ γ ≤ gammaThreshold M p i := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [le_jIndexGamma_iff (by omega) (by omega) hblam hγ, mul_comm _ (γ ^ 2),
    ← le_div_iff₀ (by nlinarith), ← gammaThreshold_sq hi1 hiM hblam,
    sq_le_sq, abs_of_pos hγ, abs_of_nonneg (show 0 ≤ gammaThreshold M p i from Real.sqrt_nonneg _)]
private lemma le_jIndexGamma_iff_blamThreshold {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {blam γ : ℝ} (hblam : 0 ≤ blam) (hγ : 0 < γ) :
    i + 1 ≤ jIndexGamma M blam γ ↔ blamThreshold γ i ≤ blam := by
  rw [le_jIndexGamma_iff (by omega) (by omega) hblam hγ, blamThreshold_def]; push_cast
  exact ⟨fun h ↦ by nlinarith [sq_nonneg γ], fun h ↦ by nlinarith [sq_nonneg γ]⟩
private lemma eventuallyEq_of_step_jumps {f : ℝ → ℕ} {P : ℝ → Prop} (S : Finset ℝ)
    {l : Filter ℝ} {x₀ : ℝ} (hP₀ : P x₀) (hPl : ∀ᶠ x in l, P x)
    (hxl : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ x in l, x ∈ Metric.ball x₀ δ) (hx₀ : x₀ ∉ S)
    (hjump : ∀ {a b : ℝ}, P a → P b → f a < f b → ∃ c ∈ S, min a b ≤ c ∧ c ≤ max a b) :
    ∀ᶠ x in l, f x = f x₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl x₀ hx₀
  filter_upwards [hPl, hxl hδ] with x hPx hx
  have hle : ∀ {a b : ℝ}, P a → P b → a ∈ Metric.ball x₀ δ → b ∈ Metric.ball x₀ δ →
      f a ≤ f b := by
    intro a b hPa hPb ha hb; by_contra hgt; push Not at hgt
    obtain ⟨c, hcS, hmin, hmax⟩ := hjump hPb hPa hgt
    rw [Metric.mem_ball (α := ℝ), Real.dist_eq, abs_lt] at ha hb
    have hlo : x₀ - δ < c := by rcases min_le_iff.mp hmin with hbc | hac <;> linarith
    have hhi : c < x₀ + δ := by rcases le_max_iff.mp hmax with hcb | hca <;> linarith
    exact hball ((Metric.mem_ball (α := ℝ)).mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)) hcS
  exact le_antisymm (hle hPx hP₀ hx (Metric.mem_ball_self hδ))
    (hle hP₀ hPx (Metric.mem_ball_self hδ) hx)
private lemma jIndexGamma_eventuallyEq_gamma {M : ℕ} (hM : 1 ≤ M) {p γ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), γ ≠ gammaThreshold M p i) :
    ∀ᶠ x in 𝓝 γ, jIndexGamma M (blamOfP M p) x = jIndexGamma M (blamOfP M p) γ := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  refine eventuallyEq_of_step_jumps ((Finset.Icc 1 (M - 1)).image (gammaThreshold M p))
    hγ (Ioi_mem_nhds hγ) (fun hδ ↦ Metric.ball_mem_nhds γ hδ)
    (by simp only [Finset.mem_image, Finset.mem_Icc]
        rintro ⟨i, hi, heq⟩; exact hnot i (Finset.mem_Icc.mpr hi) heq.symm)
    fun {a b} ha hb hlt ↦ ?_
  set i := M + 1 - jIndexGamma M (blamOfP M p) b
  have hi1 : 1 ≤ i := by have := jIndexGamma_le M (blamOfP M p) b; omega
  have hiM : i ≤ M - 1 := by have := one_le_jIndexGamma hM (blamOfP M p) a; omega
  have h1 := (le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam hb).mp (by omega)
  have h2 := not_le.mp ((le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam ha).not.mp (by omega))
  exact ⟨gammaThreshold M p i, Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiM⟩, rfl⟩,
    (min_le_right a b).trans h1, h2.le.trans (le_max_left a b)⟩
private lemma jIndexGamma_eventuallyEq_blam_within {M : ℕ} (hM : 1 ≤ M) {blam γ : ℝ}
    (hblam : 0 ≤ blam) (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), blam ≠ blamThreshold γ i) :
    ∀ᶠ x in 𝓝[Set.Ici 0] blam, jIndexGamma M x γ = jIndexGamma M blam γ := by
  refine eventuallyEq_of_step_jumps ((Finset.Icc 1 (M - 1)).image (blamThreshold γ))
    hblam self_mem_nhdsWithin (fun hδ ↦ nhdsWithin_le_nhds (Metric.ball_mem_nhds blam hδ))
    (by simp only [Finset.mem_image, Finset.mem_Icc]
        rintro ⟨i, hi, heq⟩; exact hnot i (Finset.mem_Icc.mpr hi) heq.symm)
    fun {a b} ha hb hlt ↦ ?_
  set i := jIndexGamma M a γ; have hi1 : 1 ≤ i := one_le_jIndexGamma hM a γ
  have hiM : i ≤ M - 1 := by have := jIndexGamma_le M b γ; omega
  have h1 := (le_jIndexGamma_iff_blamThreshold hi1 hiM hb hγ).mp (by omega)
  have h2 := not_le.mp ((le_jIndexGamma_iff_blamThreshold hi1 hiM ha hγ).not.mp (by omega))
  exact ⟨blamThreshold γ i, Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiM⟩, rfl⟩,
    (min_le_left a b).trans h2.le, h1.trans (le_max_right a b)⟩
private lemma jIndexGamma_eventuallyEq_blam {M : ℕ} (hM : 1 ≤ M) {blam γ : ℝ}
    (hblam : 0 < blam) (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), blam ≠ blamThreshold γ i) :
    ∀ᶠ x in 𝓝 blam, jIndexGamma M x γ = jIndexGamma M blam γ := by
  have hev := jIndexGamma_eventuallyEq_blam_within hM hblam.le hγ hnot
  rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hblam)] at hev

/-! ### 2. Smooth branches and differentiability in `γ` and `r_{kk}` (Lemma 2) -/

private noncomputable def rhoRBBranch (M j : ℕ) (p blam γ : ℝ) : ℝ :=
  p / (2 * (M : ℝ)) + ((M : ℝ) - (j : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf γ -
    p / (2 * (M : ℝ)) *
      TauCeti.Real.erf ((1 / (2 * (2 * (j : ℝ) - 1))) * (blam / γ) -
        (1 / 2) * (2 * (j : ℝ) - 1) * γ) +
    (1 - p) *
      TauCeti.Real.erf ((1 / (2 * (2 * (j : ℝ) - 1))) * (blam / γ) +
        (1 / 2) * (2 * (j : ℝ) - 1) * γ)
private noncomputable def rhoRBBranchDeriv (M j : ℕ) (p blam γ : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) *
    (((M - j : ℝ) / M) * p * Real.exp (-γ ^ 2) +
      (1 - p) * (2 * (j : ℝ) - 1) *
        Real.exp (-((1 / (2 * (2 * (j : ℝ) - 1))) * (blam / γ) +
          (1 / 2) * (2 * (j : ℝ) - 1) * γ) ^ 2))
private lemma hasDerivAt_rhoRBBranch {M j : ℕ} (hM : 1 ≤ M) (hj : 1 ≤ j) {p γ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hγ : 0 < γ) :
    HasDerivAt (rhoRBBranch M j p (blamOfP M p)) (rhoRBBranchDeriv M j p (blamOfP M p) γ) γ := by
  set blam := blamOfP M p; set a : ℝ := 2 * (j : ℝ) - 1
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have ha : 0 < a := by dsimp only [a]; linarith
  set u : ℝ → ℝ := fun x ↦ (1 / (2 * a)) * (blam / x) - (1 / 2) * a * x
  set v : ℝ → ℝ := fun x ↦ (1 / (2 * a)) * (blam / x) + (1 / 2) * a * x
  have hdiv : HasDerivAt (fun x ↦ blam / x) (-blam / γ ^ 2) γ :=
    ((hasDerivAt_const γ blam).div (hasDerivAt_id γ) hγ.ne').congr_deriv (by simp)
  have hu_d : HasDerivAt u (-(1 / (2 * a)) * (blam / γ ^ 2) - (1 / 2) * a) γ :=
    ((hdiv.const_mul (1 / (2 * a))).sub ((hasDerivAt_id γ).const_mul ((1 / 2) * a))).congr_deriv
      (by ring)
  have hv_d : HasDerivAt v (-(1 / (2 * a)) * (blam / γ ^ 2) + (1 / 2) * a) γ :=
    ((hdiv.const_mul (1 / (2 * a))).add ((hasDerivAt_id γ).const_mul ((1 / 2) * a))).congr_deriv
      (by ring)
  have hall := (((hasDerivAt_const γ (p / (2 * (M : ℝ)))).add
    ((TauCeti.Real.hasDerivAt_erf γ).const_mul (((M : ℝ) - (j : ℝ)) * p / (M : ℝ)))).sub
    (((TauCeti.Real.hasDerivAt_erf (u γ)).comp γ hu_d).const_mul (p / (2 * (M : ℝ))))).add
    (((TauCeti.Real.hasDerivAt_erf (v γ)).comp γ hv_d).const_mul (1 - p))
  have hexp_rel : (p / (2 * (M : ℝ))) * Real.exp (-(u γ) ^ 2) =
      (1 - p) * Real.exp (-(v γ) ^ 2) := by
    have hv_sub_u : -(u γ) ^ 2 = blam - (v γ) ^ 2 := by
      dsimp only [u, v]; field_simp [ha.ne', hγ.ne']; ring
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hv_sub_u, Real.exp_sub, exp_blamOfP hM hp0 hpM, Real.exp_neg]
    field_simp [hM0, hp0.ne', (Real.exp_pos ((v γ) ^ 2)).ne']
  refine hall.congr_deriv ?_; dsimp only [rhoRBBranchDeriv, Function.comp_apply, a]
  calc _ = ((M : ℝ) - (j : ℝ)) * p / (M : ℝ) * (2 / Real.sqrt Real.pi * Real.exp (-γ ^ 2)) -
        (2 / Real.sqrt Real.pi) * ((p / (2 * (M : ℝ))) * Real.exp (-(u γ) ^ 2)) *
          (-(1 / (2 * a)) * (blam / γ ^ 2) - (1 / 2) * a) +
        (1 - p) * ((2 / Real.sqrt Real.pi * Real.exp (-(v γ) ^ 2)) *
          (-(1 / (2 * a)) * (blam / γ ^ 2) + (1 / 2) * a)) := by ring
    _ = _ := by rw [hexp_rel]; ring
private lemma continuousOn_rhoRBBranchDeriv (M j : ℕ) (p blam : ℝ) :
    ContinuousOn (rhoRBBranchDeriv M j p blam) (Set.Ioi 0) := by
  intro γ hγ; have : γ ≠ 0 := ne_of_gt hγ
  unfold rhoRBBranchDeriv; fun_prop (disch := assumption)
private lemma args_at_gammaThreshold {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 < blamOfP M p) :
    let γ₀ := gammaThreshold M p i; let blam := blamOfP M p
    let jL := M - i + 1; let jR := M - i
    (1 / (2 * (2 * (jL : ℝ) - 1))) * (blam / γ₀) - (1 / 2) * (2 * (jL : ℝ) - 1) * γ₀ = -γ₀ ∧
    (1 / (2 * (2 * (jL : ℝ) - 1))) * (blam / γ₀) + (1 / 2) * (2 * (jL : ℝ) - 1) * γ₀ =
      2 * (jR : ℝ) * γ₀ ∧
    (1 / (2 * (2 * (jR : ℝ) - 1))) * (blam / γ₀) - (1 / 2) * (2 * (jR : ℝ) - 1) * γ₀ = γ₀ ∧
    (1 / (2 * (2 * (jR : ℝ) - 1))) * (blam / γ₀) + (1 / 2) * (2 * (jR : ℝ) - 1) * γ₀ =
      2 * (jR : ℝ) * γ₀ := by
  intro γ₀ blam jL jR
  have hγ₀_pos : 0 < γ₀ := gammaThreshold_pos hi1 hiM hblam
  have hjL_cast : (jL : ℝ) = (jR : ℝ) + 1 := by exact_mod_cast (show M - i + 1 = M - i + 1 by rfl)
  have hjR_ge : (1 : ℝ) ≤ (jR : ℝ) := by exact_mod_cast (show 1 ≤ M - i by omega)
  have hdL : (2 * (jL : ℝ) - 1) ≠ 0 := by linarith
  have hdR : (2 * (jR : ℝ) - 1) ≠ 0 := by linarith
  have hblam_eq : blam = (2 * (jL : ℝ) - 1) * (2 * (jR : ℝ) - 1) * γ₀ ^ 2 := by
    have hsq := gammaThreshold_sq hi1 hiM hblam.le
    change γ₀ ^ 2 = blam / ((2 * (jL : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3)) at hsq
    rw [show 2 * ((M - i + 1 : ℕ) : ℝ) - 3 = 2 * (jR : ℝ) - 1 by
      change 2 * (jL : ℝ) - 3 = _; linarith, eq_div_iff (mul_ne_zero hdL hdR)] at hsq; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hblam_eq]; field_simp [hγ₀_pos.ne', hdL, hdR]; linarith)
private lemma rhoRBBranch_eq_at_gammaThreshold {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i)
    (hiM : i ≤ M - 1) {p : ℝ} (hblam : 0 < blamOfP M p) :
    rhoRBBranch M (M - i) p (blamOfP M p) (gammaThreshold M p i) =
      rhoRBBranch M (M - i + 1) p (blamOfP M p) (gammaThreshold M p i) := by
  obtain ⟨huL, hvL, huR, hvR⟩ := args_at_gammaThreshold hi1 hiM hblam
  dsimp only [rhoRBBranch]; rw [huL, hvL, huR, hvR, TauCeti.Real.erf_neg]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [show ((M - i + 1 : ℕ) : ℝ) = ((M - i : ℕ) : ℝ) + 1 by push_cast; ring]; field_simp [hM0]; ring
private lemma rhoRBBranchDeriv_eq_at_gammaThreshold {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i)
    (hiM : i ≤ M - 1) {p : ℝ} (hp0 : 0 < p) (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    rhoRBBranchDeriv M (M - i) p (blamOfP M p) (gammaThreshold M p i) =
      rhoRBBranchDeriv M (M - i + 1) p (blamOfP M p) (gammaThreshold M p i) := by
  have hblam : 0 < blamOfP M p := (blamOfP_pos_iff hM hp0 hpM.le).mpr hpM
  obtain ⟨_, hvL, _, hvR⟩ := args_at_gammaThreshold hi1 hiM hblam
  dsimp only [rhoRBBranchDeriv]; rw [hvL, hvR]; set γ₀ := gammaThreshold M p i; set jR := M - i
  have hjL_cast : ((M - i + 1 : ℕ) : ℝ) = (jR : ℝ) + 1 := by push_cast; ring
  have hjR_ge : (1 : ℝ) ≤ (jR : ℝ) := by exact_mod_cast (show 1 ≤ M - i by omega)
  have hsq := gammaThreshold_sq hi1 hiM hblam.le
  have hcast : (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3) =
      4 * (jR : ℝ) ^ 2 - 1 := by rw [hjL_cast]; ring
  have hblam_eq : blamOfP M p = (4 * (jR : ℝ) ^ 2 - 1) * γ₀ ^ 2 := by
    change γ₀ ^ 2 = _ at hsq; rw [hcast, eq_div_iff (by nlinarith)] at hsq; linarith
  have h1p : (1 - p) ≠ 0 := (one_sub_pos_of_le hM hpM.le).ne'
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-(2 * (jR : ℝ) * γ₀) ^ 2) =
      (p / (2 * (M : ℝ))) / (1 - p) * Real.exp (-γ₀ ^ 2) := by
    rw [show -(2 * (jR : ℝ) * γ₀) ^ 2 = -γ₀ ^ 2 - blamOfP M p by rw [hblam_eq]; ring,
      Real.exp_sub, exp_blamOfP hM hp0 hpM.le]; field_simp [hM0, hp0.ne', h1p]
  rw [hjL_cast, hexp]; field_simp [hM0, h1p]; ring
private lemma rhoRBGamma_eq_branch {M j : ℕ} (p blam γ : ℝ) (hj : jIndexGamma M blam γ = j) :
    rhoRBGamma M p blam γ = rhoRBBranch M j p blam γ := by rw [rhoRBGamma_def, hj]; rfl
private lemma rhoRBGammaDeriv_eq_branchDeriv {M j : ℕ} (p blam γ : ℝ)
    (hj : jIndexGamma M blam γ = j) :
    rhoRBGammaDeriv M p blam γ = rhoRBBranchDeriv M j p blam γ := by
  rw [rhoRBGammaDeriv_def, hj]; rfl
private lemma gammaThreshold_split_pieces {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 < blamOfP M p) :
    jIndexGamma M (blamOfP M p) (gammaThreshold M p i) = M - i + 1 ∧
    (∀ᶠ x in 𝓝[Set.Iic (gammaThreshold M p i)] (gammaThreshold M p i),
      jIndexGamma M (blamOfP M p) x = M - i + 1) ∧
    (∀ᶠ x in 𝓝[Set.Ioi (gammaThreshold M p i)] (gammaThreshold M p i),
      jIndexGamma M (blamOfP M p) x = M - i) := by
  have hγ := gammaThreshold_pos hi1 hiM hblam
  have hub : ∀ {x : ℝ}, 0 < x → (∀ h : 1 < i, gammaThreshold M p (i - 1) < x) →
      jIndexGamma M (blamOfP M p) x ≤ M - i + 1 := by
    intro x hx hgt; by_cases hi_eq : i = 1
    · subst hi_eq; have := jIndexGamma_le M (blamOfP M p) x; omega
    · by_contra hle; push Not at hle
      have := (le_jIndexGamma_iff_gammaThreshold (by omega : 1 ≤ i - 1)
        (by omega : i - 1 ≤ M - 1) hblam.le hx).mp (by omega)
      linarith [hgt (by omega)]
  refine ⟨le_antisymm (hub hγ fun _ ↦ gammaThreshold_strictMono (by omega) (by omega) hiM hblam)
    ((le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam.le hγ).mpr le_rfl), ?_, ?_⟩
  · let hlo : ℝ := if i = 1 then 0 else gammaThreshold M p (i - 1)
    have hlo_lt : hlo < gammaThreshold M p i := by
      dsimp only [hlo]; split_ifs with hi_eq
      · exact hγ
      · exact gammaThreshold_strictMono (by omega) (by omega) hiM hblam
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlo_lt), self_mem_nhdsWithin] with x hx1 hx2
    rw [Set.mem_Ioi] at hx1; rw [Set.mem_Iic] at hx2
    have hx_pos : 0 < x := by
      dsimp only [hlo] at hx1; split_ifs at hx1 with hi_eq
      · exact hx1
      · exact lt_trans (gammaThreshold_pos (by omega) (by omega) hblam) hx1
    refine le_antisymm (hub hx_pos fun hi' ↦ ?_)
      ((le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam.le hx_pos).mpr hx2)
    have hne : i ≠ 1 := by omega
    simpa [hlo, hne] using hx1
  · have hhi_ev : ∀ᶠ x in 𝓝 (gammaThreshold M p i),
        ∀ h : i < M - 1, x < gammaThreshold M p (i + 1) := by
      by_cases htop : i < M - 1
      · filter_upwards [Iio_mem_nhds (gammaThreshold_strictMono hi1 (Nat.lt_succ_self i)
          (by omega) hblam)] with x hx _; exact hx
      · exact Eventually.of_forall fun _ h ↦ absurd h htop
    filter_upwards [nhdsWithin_le_nhds hhi_ev, self_mem_nhdsWithin] with x hx_lt hx_gt
    rw [Set.mem_Ioi] at hx_gt; have hx_pos : 0 < x := lt_trans hγ hx_gt
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have := (le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam.le hx_pos).mp (by omega); linarith
    · by_cases htop : i < M - 1
      · have := (le_jIndexGamma_iff_gammaThreshold (by omega : 1 ≤ i + 1)
          (by omega : i + 1 ≤ M - 1) hblam.le hx_pos).mpr (hx_lt htop).le; omega
      · have := one_le_jIndexGamma hM (blamOfP M p) x; omega
private lemma gammaThreshold_branch_gluing {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1))
    (hγ : 0 < gammaThreshold M p i) :
    let γ₀ := gammaThreshold M p i; let blam := blamOfP M p
    let jL := M - i + 1; let jR := M - i
    jIndexGamma M blam γ₀ = jL ∧
    (∀ᶠ x in 𝓝[Set.Iic γ₀] γ₀, rhoRBGamma M p blam x = rhoRBBranch M jL p blam x) ∧
    (∀ᶠ x in 𝓝[Set.Ici γ₀] γ₀, rhoRBGamma M p blam x = rhoRBBranch M jR p blam x) ∧
    (∀ᶠ x in 𝓝[Set.Iic γ₀] γ₀, rhoRBGammaDeriv M p blam x = rhoRBBranchDeriv M jL p blam x) ∧
    (∀ᶠ x in 𝓝[Set.Ici γ₀] γ₀, rhoRBGammaDeriv M p blam x = rhoRBBranchDeriv M jR p blam x) ∧
    rhoRBBranchDeriv M jR p blam γ₀ = rhoRBBranchDeriv M jL p blam γ₀ := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  have hblam_pos : 0 < blamOfP M p := by
    by_contra h0; push Not at h0
    have hsq := gammaThreshold_sq hi1 hiM hblam
    rw [le_antisymm h0 hblam, zero_div, sq_eq_zero_iff] at hsq; exact hγ.ne' hsq
  have hp_lt : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := (blamOfP_pos_iff hM hp0 hpM).mp hblam_pos
  obtain ⟨hj₀, hevL, hevR⟩ := gammaThreshold_split_pieces hM hi1 hiM hblam_pos
  have hR_val := rhoRBBranch_eq_at_gammaThreshold hM hi1 hiM hblam_pos
  have hR_drv := rhoRBBranchDeriv_eq_at_gammaThreshold hM hi1 hiM hp0 hp_lt
  refine ⟨hj₀, hevL.mono fun x hx ↦ rhoRBGamma_eq_branch p _ x hx, ?_,
    hevL.mono fun x hx ↦ rhoRBGammaDeriv_eq_branchDeriv p _ x hx, ?_, hR_drv⟩
  · rw [← Set.Ioi_union_left, nhdsWithin_union, Filter.eventually_sup]
    exact ⟨hevR.mono fun x hx ↦ rhoRBGamma_eq_branch p _ x hx,
      by simp [rhoRBGamma_eq_branch p _ _ hj₀, hR_val]⟩
  · rw [← Set.Ioi_union_left, nhdsWithin_union, Filter.eventually_sup]
    exact ⟨hevR.mono fun x hx ↦ rhoRBGammaDeriv_eq_branchDeriv p _ x hx,
      by simp [rhoRBGammaDeriv_eq_branchDeriv p _ _ hj₀, hR_drv]⟩

/-- Lemma 2 (`\label{le:rkcts}`, `\eqref{eq:drk}`): for `\lambda = \lambda^*`, `\rho_k^{RB}(\gamma)`
is differentiable on `(0, \infty)` with derivative `rhoRBGammaDeriv`. -/
theorem hasDerivAt_rhoRBGamma {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))))
      (rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) γ) γ := by
  change HasDerivAt (rhoRBGamma M p (blamOfP M p)) (rhoRBGammaDeriv M p (blamOfP M p) γ) γ
  by_cases hbreak : ∃ i ∈ Finset.Icc 1 (M - 1), γ = gammaThreshold M p i
  · obtain ⟨i, hi_mem, rfl⟩ := hbreak; obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi_mem
    obtain ⟨hj₀, hevL, hevR, _, _, hdrv⟩ := gammaThreshold_branch_gluing hM hi1 hiM hp0 hpM hγ
    set γ₀ := gammaThreshold M p i
    have hL := (hasDerivAt_rhoRBBranch hM (by omega : 1 ≤ M - i + 1) hp0 hpM hγ).hasDerivWithinAt
      |>.congr_of_eventuallyEq hevL (rhoRBGamma_eq_branch p _ γ₀ hj₀)
    have hR : HasDerivWithinAt (rhoRBGamma M p (blamOfP M p))
        (rhoRBBranchDeriv M (M - i + 1) p (blamOfP M p) γ₀) (Set.Ici γ₀) γ₀ := by
      rw [← hdrv]
      exact (hasDerivAt_rhoRBBranch hM (by omega : 1 ≤ M - i) hp0 hpM hγ).hasDerivWithinAt
        |>.congr_of_eventuallyEq hevR (hevR.self_of_nhdsWithin le_rfl)
    have hunion := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ,
      ← rhoRBGammaDeriv_eq_branchDeriv p (blamOfP M p) γ₀ hj₀] at hunion
  · push Not at hbreak
    have hderiv := hasDerivAt_rhoRBBranch hM (one_le_jIndexGamma hM (blamOfP M p) γ) hp0 hpM hγ
    rw [← rhoRBGammaDeriv_eq_branchDeriv p (blamOfP M p) γ rfl] at hderiv
    exact hderiv.congr_of_eventuallyEq
      ((jIndexGamma_eventuallyEq_gamma hM hp0 hpM hγ fun i hi ↦ hbreak i hi).mono
        fun x hx ↦ rhoRBGamma_eq_branch p (blamOfP M p) x hx)

/-- Continuity of `\partial \rho_k^{RB} / \partial \gamma` on `(0, \infty)` at `\lambda = \lambda^*`
(Lemma 2). -/
theorem continuousOn_rhoRBGammaDeriv {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    ContinuousOn (rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))))
      (Set.Ioi 0) := by
  change ContinuousOn (rhoRBGammaDeriv M p (blamOfP M p)) (Set.Ioi 0)
  intro γ hγ; rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hγ)]
  by_cases hbreak : ∃ i ∈ Finset.Icc 1 (M - 1), γ = gammaThreshold M p i
  · obtain ⟨i, hi_mem, rfl⟩ := hbreak; obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi_mem
    obtain ⟨hj₀, _, _, hevL, hevR, _⟩ := gammaThreshold_branch_gluing hM hi1 hiM hp0 hpM hγ
    set γ₀ := gammaThreshold M p i
    have hcL := ((continuousOn_rhoRBBranchDeriv M (M - i + 1) p (blamOfP M p)).continuousAt
      (Ioi_mem_nhds hγ)).continuousWithinAt.congr_of_eventuallyEq hevL
      (rhoRBGammaDeriv_eq_branchDeriv p _ γ₀ hj₀)
    have hcR := ((continuousOn_rhoRBBranchDeriv M (M - i) p (blamOfP M p)).continuousAt
      (Ioi_mem_nhds hγ)).continuousWithinAt.congr_of_eventuallyEq hevR
      (hevR.self_of_nhdsWithin le_rfl)
    have hunion := hcL.union hcR; rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · push Not at hbreak
    exact ((continuousOn_rhoRBBranchDeriv M (jIndexGamma M (blamOfP M p) γ) p
      (blamOfP M p)).continuousAt (Ioi_mem_nhds hγ)).congr_of_eventuallyEq
      ((jIndexGamma_eventuallyEq_gamma hM hp0 hpM hγ fun i hi ↦ hbreak i hi).mono
        fun x hx ↦ rhoRBGammaDeriv_eq_branchDeriv p (blamOfP M p) x hx)

/-- Differentiability of `\rho_k^{RB}(\gamma)` on `(0, \infty)` at `\lambda = \lambda^*`. -/
theorem differentiableOn_rhoRBGamma {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    DifferentiableOn ℝ (rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))))
      (Set.Ioi 0) :=
  fun _ hγ ↦ (hasDerivAt_rhoRBGamma hM hp0 hpM hγ).differentiableAt.differentiableWithinAt

/-- Continuity of `\rho_k^{RB}(\gamma)` on `(0, \infty)` at `\lambda = \lambda^*`. -/
theorem continuousOn_rhoRBGamma {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    ContinuousOn (rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ)))))) (Set.Ioi 0) :=
  (differentiableOn_rhoRBGamma hM hp0 hpM).continuousOn

/-- Differentiability of `\rho_k^{RB}` with respect to `r_{kk} > 0` at `\lambda = \lambda^*`
(Lemma 2). -/
theorem hasDerivAt_rhoRB_rkk {M : ℕ} {p σ rkk : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hrkk : 0 < rkk) :
    HasDerivAt (fun r ↦ rhoRB M p (lambdaStar M p σ) σ r)
      (rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ)))))
        (rkk / (Real.sqrt 2 * σ)) / (Real.sqrt 2 * σ)) rkk := by
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  have hcomp := (hasDerivAt_rhoRBGamma hM hp0 hpM (div_pos hrkk hscale)).comp rkk
    ((hasDerivAt_id rkk).div_const (Real.sqrt 2 * σ))
  rw [one_div, ← div_eq_mul_inv] at hcomp; refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hrkk] with r hr
  dsimp only [Function.comp_apply]
  rw [rhoRB_eq_rhoRBGamma hM p (lambdaStar M p σ) hσ.ne' (ne_of_gt hr),
    lambdaStar_div_sq M p hσ.ne']; rfl

/-! ### 3. Continuity in `λ` and `p` (Lemma 3) -/

private lemma rhoRBBranch_eq_at_blamThreshold {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i) (p : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    rhoRBBranch M (i + 1) p (blamThreshold γ i) γ = rhoRBBranch M i p (blamThreshold γ i) γ := by
  have hir : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hd1 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have hd2 : 2 * ((i : ℝ) + 1) - 1 ≠ 0 := by linarith
  have hu1 : (1 / (2 * (2 * (i : ℝ) - 1))) * (blamThreshold γ i / γ) -
      (1 / 2) * (2 * (i : ℝ) - 1) * γ = γ := by
    rw [blamThreshold_def]; field_simp [hγ.ne', hd1]; ring
  have hv1 : (1 / (2 * (2 * (i : ℝ) - 1))) * (blamThreshold γ i / γ) +
      (1 / 2) * (2 * (i : ℝ) - 1) * γ = 2 * (i : ℝ) * γ := by
    rw [blamThreshold_def]; field_simp [hγ.ne', hd1]; ring
  have hu2 : (1 / (2 * (2 * ((i + 1 : ℕ) : ℝ) - 1))) * (blamThreshold γ i / γ) -
      (1 / 2) * (2 * ((i + 1 : ℕ) : ℝ) - 1) * γ = -γ := by
    rw [blamThreshold_def]; push_cast; field_simp [hγ.ne', hd2]; ring
  have hv2 : (1 / (2 * (2 * ((i + 1 : ℕ) : ℝ) - 1))) * (blamThreshold γ i / γ) +
      (1 / 2) * (2 * ((i + 1 : ℕ) : ℝ) - 1) * γ = 2 * (i : ℝ) * γ := by
    rw [blamThreshold_def]; push_cast; field_simp [hγ.ne', hd2]; ring
  dsimp only [rhoRBBranch]; rw [hu1, hv1, hu2, hv2, TauCeti.Real.erf_neg]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hM0]; ring
private lemma continuousOn_rhoRBBranch_blam (M j : ℕ) (p γ : ℝ) :
    ContinuousOn (fun blam ↦ rhoRBBranch M j p blam γ) (Set.Ici 0) := by
  intro blam _; unfold rhoRBBranch; fun_prop
private lemma blamThreshold_split_pieces {M i : ℕ} (hM : 1 ≤ M) (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {γ : ℝ} (hγ : 0 < γ) :
    jIndexGamma M (blamThreshold γ i) γ = i + 1 ∧
    (∀ᶠ x in 𝓝[Set.Icc 0 (blamThreshold γ i)] (blamThreshold γ i),
      x < blamThreshold γ i → jIndexGamma M x γ = i) ∧
    (∀ᶠ x in 𝓝[Set.Ici (blamThreshold γ i)] (blamThreshold γ i),
      jIndexGamma M x γ = i + 1) := by
  set b := blamThreshold γ i; have hb_pos : 0 < b := blamThreshold_pos hi1 hγ
  have hub : ∀ {x : ℝ}, 0 ≤ x → (∀ h : i < M - 1, x < blamThreshold γ (i + 1)) →
      jIndexGamma M x γ ≤ i + 1 := by
    intro x hx hlt; by_cases htop : i < M - 1
    · by_contra hgt; push Not at hgt
      have := (le_jIndexGamma_iff_blamThreshold (by omega : 1 ≤ i + 1)
        (by omega : i + 1 ≤ M - 1) hx hγ).mp (by omega)
      linarith [hlt htop]
    · have := jIndexGamma_le M x γ; omega
  refine ⟨le_antisymm (hub hb_pos.le fun _ ↦ blamThreshold_strictMono hi1 (Nat.lt_succ_self i) hγ)
    ((le_jIndexGamma_iff_blamThreshold hi1 hiM hb_pos.le hγ).mpr le_rfl), ?_, ?_⟩
  · let hlo : ℝ := if i = 1 then 0 else blamThreshold γ (i - 1)
    have hlo_lt : hlo < b := by
      dsimp only [hlo]; split_ifs with hi_eq
      · exact hb_pos
      · exact blamThreshold_strictMono (by omega) (by omega) hγ
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlo_lt),
      self_mem_nhdsWithin] with x hx1 hx2 hx3
    rw [Set.mem_Ioi] at hx1; rw [Set.mem_Icc] at hx2
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have := (le_jIndexGamma_iff_blamThreshold hi1 hiM hx2.1 hγ).mp (by omega); linarith
    · by_cases hi_eq : i = 1
      · subst hi_eq; exact one_le_jIndexGamma hM x γ
      · have := (le_jIndexGamma_iff_blamThreshold (by omega : 1 ≤ i - 1)
          (by omega : i - 1 ≤ M - 1) hx2.1 hγ).mpr (by simpa [hlo, hi_eq] using hx1.le)
        omega
  · have hhi_ev : ∀ᶠ x in 𝓝 b, ∀ h : i < M - 1, x < blamThreshold γ (i + 1) := by
      by_cases htop : i < M - 1
      · filter_upwards [Iio_mem_nhds (blamThreshold_strictMono hi1 (Nat.lt_succ_self i) hγ)]
          with x hx _; exact hx
      · exact Eventually.of_forall fun _ h ↦ absurd h htop
    filter_upwards [nhdsWithin_le_nhds hhi_ev, self_mem_nhdsWithin] with x hx_lt hx_ge
    rw [Set.mem_Ici] at hx_ge
    exact le_antisymm (hub (hb_pos.le.trans hx_ge) hx_lt)
      ((le_jIndexGamma_iff_blamThreshold hi1 hiM (hb_pos.le.trans hx_ge) hγ).mpr hx_ge)
private lemma continuousOn_rhoRBGamma_blam {M : ℕ} (hM : 1 ≤ M) (p : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (fun blam ↦ rhoRBGamma M p blam γ) (Set.Ici 0) := by
  intro blam hblam
  by_cases hbreak : ∃ i ∈ Finset.Icc 1 (M - 1), blam = blamThreshold γ i
  · obtain ⟨i, hi_mem, rfl⟩ := hbreak; obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi_mem
    set b := blamThreshold γ i; have hb_pos : 0 < b := blamThreshold_pos hi1 hγ
    obtain ⟨hjb, hevL, hevR⟩ := blamThreshold_split_pieces hM hi1 hiM hγ
    have heq_b : rhoRBGamma M p b γ = rhoRBBranch M i p b γ :=
      (rhoRBGamma_eq_branch p b γ hjb).trans (rhoRBBranch_eq_at_blamThreshold hM hi1 p hγ)
    have hcont_L : ContinuousWithinAt (fun x ↦ rhoRBGamma M p x γ) (Set.Icc 0 b) b := by
      refine ((continuousOn_rhoRBBranch_blam M i p γ b hb_pos.le).mono
        (s := Set.Icc 0 b) Set.Icc_subset_Ici_self).congr_of_eventuallyEq ?_ heq_b
      filter_upwards [hevL, self_mem_nhdsWithin] with x hx1 hx2
      rcases eq_or_lt_of_le hx2.2 with rfl | hlt
      · exact heq_b
      · exact rhoRBGamma_eq_branch p x γ (hx1 hlt)
    have hcont_R := ((continuousOn_rhoRBBranch_blam M (i + 1) p γ b hb_pos.le).mono
      (Set.Ici_subset_Ici.mpr hb_pos.le)).congr_of_eventuallyEq
      (hevR.mono fun x hx ↦ rhoRBGamma_eq_branch p x γ hx) (rhoRBGamma_eq_branch p b γ hjb)
    have hset_eq : Set.Icc 0 b ∪ Set.Ici b = Set.Ici 0 := by
      ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨by rintro (⟨h1, _⟩ | h1); exacts [h1, hb_pos.le.trans h1],
        fun h0 ↦ (le_total x b).imp (fun h ↦ ⟨h0, h⟩) id⟩
    have hunion := hcont_L.union hcont_R; rwa [hset_eq] at hunion
  · push Not at hbreak
    exact (continuousOn_rhoRBBranch_blam M (jIndexGamma M blam γ) p γ blam hblam)
      |>.congr_of_eventuallyEq
        ((jIndexGamma_eventuallyEq_blam_within hM hblam hγ fun i hi ↦ hbreak i hi).mono
          fun x hx ↦ rhoRBGamma_eq_branch p x γ hx) rfl

/-- Lemma 3(1): for fixed `p`, `0 < σ`, and `0 < r_{kk}`, `\rho_k^{RB}` is
continuous with respect to `\lambda \in [0, \infty)`. -/
theorem continuousOn_rhoRB_lam {M : ℕ} (hM : 1 ≤ M) (p : ℝ) {σ rkk : ℝ}
    (hσ : 0 < σ) (hrkk : 0 < rkk) :
    ContinuousOn (fun lam ↦ rhoRB M p lam σ rkk) (Set.Ici 0) := by
  have hγ : 0 < rkk / (Real.sqrt 2 * σ) := by positivity
  have hcomp : ContinuousOn (fun lam ↦ rhoRBGamma M p (lam / σ ^ 2) (rkk / (Real.sqrt 2 * σ)))
      (Set.Ici 0) :=
    (continuousOn_rhoRBGamma_blam hM p hγ).comp (continuous_id.div_const (σ ^ 2)).continuousOn
      (fun lam hlam ↦ div_nonneg hlam (sq_nonneg σ))
  exact hcomp.congr fun lam _ ↦ rhoRB_eq_rhoRBGamma hM p lam hσ.ne' hrkk.ne'

private lemma continuousOn_blamOfP {M : ℕ} (hM : 1 ≤ M) :
    ContinuousOn (blamOfP M) (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  refine ContinuousOn.log (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).div
    (continuousOn_id.div_const _) fun q hq ↦ ne_of_gt (div_pos hq.1 h2M)) fun q hq ↦ ?_
  exact ne_of_gt (div_pos (one_sub_pos_of_le hM hq.2) (div_pos hq.1 h2M))

/-- Lemma 3(2): when `\lambda = \lambda^*`, `\rho_k^{RB}` is continuous with
respect to `p \in (0, 2M / (2M + 1)]`. -/
theorem continuousOn_rhoRB_p {M : ℕ} (hM : 1 ≤ M) {σ rkk : ℝ} (hσ : 0 < σ) (hrkk : 0 < rkk) :
    ContinuousOn (fun q ↦ rhoRB M q (lambdaStar M q σ) σ rkk)
      (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  set I := Set.Ioc (0 : ℝ) (2 * (M : ℝ) / (2 * (M : ℝ) + 1))
  have hγ : 0 < rkk / (Real.sqrt 2 * σ) := by positivity
  have hmap : Set.MapsTo (blamOfP M) I (Set.Ici 0) := fun q hq ↦ blamOfP_nonneg hM hq.1 hq.2
  have hc1 := (continuousOn_rhoRBGamma_blam hM 1 hγ).comp (continuousOn_blamOfP hM) hmap
  have hc0 := (continuousOn_rhoRBGamma_blam hM 0 hγ).comp (continuousOn_blamOfP hM) hmap
  have hcomb := (continuousOn_id.mul hc1).add
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul hc0)
  refine hcomb.congr fun q _ ↦ ?_
  rw [rhoRB_eq_rhoRBGamma hM q (lambdaStar M q σ) hσ.ne' hrkk.ne', lambdaStar_div_sq M q hσ.ne']
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq, rhoRBGamma]
  ring

/-! ### 4. Piecewise monotonicity helper and global optimality of `λ^*` (Theorem 2) -/

private lemma strictMonoOn_of_continuousOn_of_hasDerivAt_pos_off_finite {f : ℝ → ℝ}
    {S : Finset ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ S → ∃ d > 0, HasDerivAt f d x) :
    StrictMonoOn f (Set.Icc a b) := by
  have haux : ∀ k : ℕ, ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (S.filter (fun z ↦ x < z ∧ z < y)).card = k → f x < f y := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y hax hxy hyb hcard
      rcases eq_or_ne k 0 with rfl | hk0
      · have hemp : S.filter (fun z ↦ x < z ∧ z < y) = ∅ := Finset.card_eq_zero.mp hcard
        have hnot : ∀ z ∈ Set.Ioo x y, z ∉ S := fun z hz hzS ↦ by
          have hmem : z ∈ S.filter (fun w ↦ x < w ∧ w < y) :=
            Finset.mem_filter.mpr ⟨hzS, hz.1, hz.2⟩
          rw [hemp] at hmem; exact Finset.notMem_empty z hmem
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x y)
          (hf.mono (Set.Icc_subset_Icc hax hyb)) (f' := deriv f) ?_ ?_
          (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le) hxy
        · intro z hz; rw [interior_Icc] at hz
          obtain ⟨_, _, hd⟩ :=
            hderiv z ⟨lt_of_le_of_lt hax hz.1, lt_of_lt_of_le hz.2 hyb⟩ (hnot z hz)
          rw [hd.deriv]; exact hd.hasDerivWithinAt
        · intro z hz; rw [interior_Icc] at hz
          obtain ⟨_, hp, hd⟩ :=
            hderiv z ⟨lt_of_le_of_lt hax hz.1, lt_of_lt_of_le hz.2 hyb⟩ (hnot z hz)
          rw [hd.deriv]; exact hp
      · obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk0)
        obtain ⟨hcS, hxc, hcy⟩ := Finset.mem_filter.mp hc_mem
        have hlt1 : (S.filter (fun z ↦ x < z ∧ z < c)).card < k := by
          rw [← hcard]; refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨h1, h2, h3.trans hcy⟩
          · have := Finset.mem_filter.mp (hsub hc_mem); linarith
        have hlt2 : (S.filter (fun z ↦ c < z ∧ z < y)).card < k := by
          rw [← hcard]; refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨h1, hxc.trans h2, h3⟩
          · have := Finset.mem_filter.mp (hsub hc_mem); linarith
        exact lt_trans (ih _ hlt1 x c hax hxc (hcy.le.trans hyb) rfl)
          (ih _ hlt2 c y (hax.trans hxc.le) hcy hyb rfl)
  exact fun _ hx _ hy hxy ↦ haux _ _ _ hx.1 hxy hy.2 rfl
private lemma strictAntiOn_of_continuousOn_of_hasDerivAt_neg_off_finite {f : ℝ → ℝ}
    {S : Finset ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ S → ∃ d < 0, HasDerivAt f d x) :
    StrictAntiOn f (Set.Icc a b) := by
  have hmono : StrictMonoOn (fun x ↦ -f x) (Set.Icc a b) :=
    strictMonoOn_of_continuousOn_of_hasDerivAt_pos_off_finite hf.neg fun x hx hxS ↦ by
      obtain ⟨d, hd, hfd⟩ := hderiv x hx hxS; exact ⟨-d, neg_pos.mpr hd, hfd.neg⟩
  exact fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (hmono hx hy hxy)
private lemma hasDerivAt_rhoRBBranch_blam {M j : ℕ} (hj : 1 ≤ j) (p blam : ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    HasDerivAt (fun x ↦ rhoRBBranch M j p x γ)
      ((1 / (Real.sqrt Real.pi * ((2 * (j : ℝ) - 1) * γ))) *
        ((1 - p) * Real.exp (-(blam / (2 * ((2 * (j : ℝ) - 1) * γ)) +
            (1 / 2) * ((2 * (j : ℝ) - 1) * γ)) ^ 2) -
          (p / (2 * (M : ℝ))) * Real.exp (-(blam / (2 * ((2 * (j : ℝ) - 1) * γ)) -
            (1 / 2) * ((2 * (j : ℝ) - 1) * γ)) ^ 2))) blam := by
  set η : ℝ := (2 * (j : ℝ) - 1) * γ
  have hη : 0 < η := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp only [η]; exact mul_pos (by linarith) hγ
  set u : ℝ → ℝ := fun x ↦ x / (2 * η) - (1 / 2) * η
  set v : ℝ → ℝ := fun x ↦ x / (2 * η) + (1 / 2) * η
  have hu_deriv : HasDerivAt u (1 / (2 * η)) blam := by
    simpa [u, one_div] using ((hasDerivAt_id blam).div_const (2 * η)).sub_const ((1 / 2) * η)
  have hv_deriv : HasDerivAt v (1 / (2 * η)) blam := by
    simpa [v, one_div] using ((hasDerivAt_id blam).div_const (2 * η)).add_const ((1 / 2) * η)
  have hall := (((hasDerivAt_const blam (p / (2 * (M : ℝ)))).add
    (hasDerivAt_const blam (((M : ℝ) - (j : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf γ))).sub
    (((TauCeti.Real.hasDerivAt_erf (u blam)).comp blam hu_deriv).const_mul
      (p / (2 * (M : ℝ))))).add
    (((TauCeti.Real.hasDerivAt_erf (v blam)).comp blam hv_deriv).const_mul (1 - p))
  have hfn_eq : (fun x ↦ rhoRBBranch M j p x γ) = fun x ↦
      p / (2 * (M : ℝ)) + ((M : ℝ) - (j : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf γ -
        p / (2 * (M : ℝ)) * TauCeti.Real.erf (u x) + (1 - p) * TauCeti.Real.erf (v x) := by
    ext x; dsimp only [rhoRBBranch, u, v, η]; field_simp [hη.ne']
  rw [hfn_eq]; refine hall.congr_deriv ?_
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  dsimp only [u, v]; field_simp [hπ, hη.ne']; ring
private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
private lemma finset_prod_lt_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i) (hfg' : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, hi, _⟩ := hfg'; exact absurd hi (Finset.notMem_empty _)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have ha_pos := hf0 a (Finset.mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      finset_prod_le_prod s (fun i hi ↦ (hf0 i (Finset.mem_insert_of_mem hi)).le)
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    obtain ⟨k, hk_mem, hk_lt⟩ := hfg'
    rcases Finset.mem_insert.mp hk_mem with rfl | hk_s
    · calc f k * ∏ i ∈ s, f i < g k * ∏ i ∈ s, f i := mul_lt_mul_of_pos_right hk_lt hs_pos
        _ ≤ g k * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hs_le (ha_pos.trans hk_lt).le
    · have hih := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) ⟨k, hk_s, hk_lt⟩
      calc f a * ∏ i ∈ s, f i < f a * ∏ i ∈ s, g i := mul_lt_mul_of_pos_left hih ha_pos
        _ ≤ g a * ∏ i ∈ s, g i :=
          mul_le_mul_of_nonneg_right (hfg a (Finset.mem_insert_self a s)) (hs_pos.trans hih).le

/-- Single-layer regularized success probability `\rho_k^{RB}` is strictly positive for all
`\lambda \ge 0` and `r_{kk} > 0`. -/
theorem rhoRB_pos {M : ℕ} {p lam σ rkk : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hrkk : 0 < rkk) : 0 < rhoRB M p lam σ rkk := by
  rw [rhoRB_def]
  set jk := jIndex M lam rkk; set rbar := rkk / (Real.sqrt 2 * σ); set ak := alphaKj lam rkk jk
  have hrbar : 0 < rbar := by positivity
  have hjk1 : (1 : ℝ) ≤ (jk : ℝ) := by exact_mod_cast one_le_jIndex hM lam rkk
  have hjkM : (jk : ℝ) ≤ (M : ℝ) := by exact_mod_cast jIndex_le M lam rkk
  have hak : -1 ≤ ak := neg_one_le_alphaKj_jIndex hM hlam hrkk
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have h1 : 0 < (p / (2 * (M : ℝ))) * (1 - TauCeti.Real.erf (ak * rbar)) :=
    mul_pos (div_pos hp0 (by positivity)) (sub_pos.mpr (TauCeti.Real.erf_lt_one _))
  have h2 : 0 ≤ ((M : ℝ) - (jk : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf rbar :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) hp0.le) (by positivity))
      (TauCeti.Real.erf_nonneg hrbar.le)
  have h3 : 0 ≤ (1 - p) * TauCeti.Real.erf ((2 * (jk : ℝ) - 1 + ak) * rbar) :=
    mul_nonneg h1p.le (TauCeti.Real.erf_nonneg (mul_nonneg (by linarith) hrbar.le))
  linarith

/-- Single-layer unregularized success probability `\rho_k^{BB}` is strictly positive for all
`r_{kk} > 0`. -/
theorem rhoBB_pos {M : ℕ} {p σ rkk : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hrkk : 0 < rkk) :
    0 < rhoBB M p σ rkk := by
  rw [← rhoRB_zero_eq_rhoBB hM p σ rkk]; exact rhoRB_pos hM hp0 hpM le_rfl hσ hrkk

private lemma rhoRBGamma_blam_deriv_sign {M : ℕ} (hM : 1 ≤ M) {p blam γ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hblam : 0 < blam) (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), blam ≠ blamThreshold γ i) :
    ∃ d : ℝ, HasDerivAt (fun x ↦ rhoRBGamma M p x γ) d blam ∧
      (blam < blamOfP M p → 0 < d) ∧ (blamOfP M p < blam → d < 0) := by
  set j := jIndexGamma M blam γ; have hj1 : 1 ≤ j := one_le_jIndexGamma hM blam γ
  have hderiv := hasDerivAt_rhoRBBranch_blam (M := M) hj1 p blam hγ
  set η : ℝ := (2 * (j : ℝ) - 1) * γ
  have hη : 0 < η := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    dsimp only [η]; exact mul_pos (by linarith) hγ
  have hfac_pos : 0 < ((p / (2 * (M : ℝ))) / (Real.sqrt Real.pi * η)) *
      Real.exp (-(blam / (2 * η) + (1 / 2) * η) ^ 2) := by positivity
  have hexp_diff :
      (1 / (Real.sqrt Real.pi * η)) *
        ((1 - p) * Real.exp (-(blam / (2 * η) + (1 / 2) * η) ^ 2) -
          (p / (2 * (M : ℝ))) * Real.exp (-(blam / (2 * η) - (1 / 2) * η) ^ 2)) =
      (((p / (2 * (M : ℝ))) / (Real.sqrt Real.pi * η)) *
        Real.exp (-(blam / (2 * η) + (1 / 2) * η) ^ 2)) *
        (Real.exp (blamOfP M p) - Real.exp blam) := by
    have hid : -(blam / (2 * η) - (1 / 2) * η) ^ 2 = blam - (blam / (2 * η) + (1 / 2) * η) ^ 2 := by
      field_simp [hη.ne']; ring
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hid, Real.exp_sub, Real.exp_neg, exp_blamOfP hM hp0 hpM]
    field_simp [hM0, hp0.ne', hη.ne', (Real.exp_pos ((blam / (2 * η) + (1 / 2) * η) ^ 2)).ne']
  refine ⟨_, hderiv.congr_of_eventuallyEq ((jIndexGamma_eventuallyEq_blam hM hblam hγ hnot).mono
      fun x hx ↦ rhoRBGamma_eq_branch p x γ hx),
    fun hlt ↦ by rw [hexp_diff]; exact mul_pos hfac_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)),
    fun hgt ↦ by
      rw [hexp_diff]; exact mul_neg_of_pos_of_neg hfac_pos (sub_neg.mpr (Real.exp_lt_exp.mpr hgt))⟩

/-- Theorem 2: `\lambda^*` strictly maximizes `\rho_k^{RB}` over all
`\lambda \ge 0` (`\lambda \ne \lambda^*`). -/
theorem rhoRB_lt_rhoRB_lambdaStar {M : ℕ} {p lam σ rkk : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hrkk : 0 < rkk) (hne : lam ≠ lambdaStar M p σ) :
    rhoRB M p lam σ rkk < rhoRB M p (lambdaStar M p σ) σ rkk := by
  have hγ : 0 < rkk / (Real.sqrt 2 * σ) := by positivity
  set γ := rkk / (Real.sqrt 2 * σ); set blam := lam / σ ^ 2; set blamS := blamOfP M p
  have hblam_nn : 0 ≤ blam := div_nonneg hlam (sq_nonneg σ)
  have hblamS_nn : 0 ≤ blamS := blamOfP_nonneg hM hp0 hpM
  have hne_b : blam ≠ blamS := fun heq ↦ hne (by
    have h1 : lam = blam * σ ^ 2 := by dsimp only [blam]; field_simp [hσ.ne']
    rw [h1, heq, lambdaStar_def]; dsimp only [blamS, blamOfP]; ring)
  rw [rhoRB_eq_rhoRBGamma hM p lam hσ.ne' hrkk.ne',
    rhoRB_eq_rhoRBGamma hM p (lambdaStar M p σ) hσ.ne' hrkk.ne', lambdaStar_div_sq M p hσ.ne']
  let S : Finset ℝ := (Finset.Icc 1 (M - 1)).image (blamThreshold γ)
  rcases lt_or_gt_of_ne hne_b with hlt | hgt
  · exact strictMonoOn_of_continuousOn_of_hasDerivAt_pos_off_finite (S := S)
      ((continuousOn_rhoRBGamma_blam hM p hγ).mono Set.Icc_subset_Ici_self)
      (fun x hx hxS ↦ by
        obtain ⟨d, hd, hpos, _⟩ := rhoRBGamma_blam_deriv_sign hM hp0 hpM hx.1 hγ
          fun i hi heq ↦ hxS (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩)
        exact ⟨d, hpos hx.2, hd⟩)
      ⟨hblam_nn, hlt.le⟩ ⟨hblamS_nn, le_rfl⟩ hlt
  · exact strictAntiOn_of_continuousOn_of_hasDerivAt_neg_off_finite (S := S) (b := blam)
      ((continuousOn_rhoRBGamma_blam hM p hγ).mono (fun x hx ↦ hblamS_nn.trans hx.1))
      (fun x hx hxS ↦ by
        obtain ⟨d, hd, _, hneg⟩ := rhoRBGamma_blam_deriv_sign hM hp0 hpM
          (lt_of_le_of_lt hblamS_nn hx.1) hγ
          fun i hi heq ↦ hxS (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩)
        exact ⟨d, hneg hx.1, hd⟩)
      ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- Theorem 2: `\lambda^*` maximizes `\rho_k^{RB}` over all
`\lambda \ge 0`. -/
theorem rhoRB_le_rhoRB_lambdaStar {M : ℕ} {p lam σ rkk : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hrkk : 0 < rkk) :
    rhoRB M p lam σ rkk ≤ rhoRB M p (lambdaStar M p σ) σ rkk := by
  rcases eq_or_ne lam (lambdaStar M p σ) with rfl | hne
  · exact le_rfl
  · exact (rhoRB_lt_rhoRB_lambdaStar hM hp0 hpM hlam hσ hrkk hne).le

/-- Theorem 2: `\lambda^*` maximizes the joint success probability
`P^{RB}(R)` over all `\lambda \ge 0`. -/
theorem successProbRB_le_lambdaStar {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    successProbRB M p lam σ R ≤ successProbRB M p (lambdaStar M p σ) σ R := by
  rw [successProbRB_def, successProbRB_def]
  exact finset_prod_le_prod Finset.univ
    (fun k _ ↦ (rhoRB_pos hM hp0 hpM hlam hσ (hRdiag k)).le)
    (fun k _ ↦ rhoRB_le_rhoRB_lambdaStar hM hp0 hpM hlam hσ (hRdiag k))

/-- Theorem 2: when `n \ge 1`, `\lambda^*` is the unique global maximizer
of `P^{RB}(R)` over `\lambda \ge 0`. -/
theorem successProbRB_lt_lambdaStar {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {p lam σ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam)
    (hσ : 0 < σ) {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k)
    (hne : lam ≠ lambdaStar M p σ) :
    successProbRB M p lam σ R < successProbRB M p (lambdaStar M p σ) σ R := by
  rw [successProbRB_def, successProbRB_def]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact finset_prod_lt_prod Finset.univ
    (fun k _ ↦ rhoRB_pos hM hp0 hpM hlam hσ (hRdiag k))
    (fun k _ ↦ rhoRB_le_rhoRB_lambdaStar hM hp0 hpM hlam hσ (hRdiag k))
    ⟨Classical.arbitrary (Fin n), Finset.mem_univ _,
      rhoRB_lt_rhoRB_lambdaStar hM hp0 hpM hlam hσ (hRdiag _) hne⟩

/-- Theorem 2 (`\label{th:relation}`, `\eqref{eq:probineq}`): at `\lambda = \lambda^*`,
`P^{RB}(R) \ge P^{BB}(R)`. -/
theorem successProbRB_lambdaStar_ge_successProbBB {n M : ℕ} (hM : 1 ≤ M) {p σ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    successProbBB M p σ R ≤ successProbRB M p (lambdaStar M p σ) σ R := by
  have heq : successProbBB M p σ R = successProbRB M p 0 σ R := by
    rw [successProbBB_def, successProbRB_def]
    exact Finset.prod_congr rfl fun k _ ↦ (rhoRB_zero_eq_rhoBB hM p σ (R k k)).symm
  rw [heq]; exact successProbRB_le_lambdaStar hM hp0 hpM le_rfl hσ hRdiag

/-- Theorem 2: for `n \ge 1`, equality `P^{RB}(R) = P^{BB}(R)` at
`\lambda = \lambda^*` holds iff `p = 2M / (2M + 1)` (equivalently `\lambda^* = 0`). -/
theorem successProbRB_lambdaStar_eq_successProbBB_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {p σ : ℝ} (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    successProbRB M p (lambdaStar M p σ) σ R = successProbBB M p σ R ↔
      p = 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  have heq : successProbBB M p σ R = successProbRB M p 0 σ R := by
    rw [successProbBB_def, successProbRB_def]
    exact Finset.prod_congr rfl fun k _ ↦ (rhoRB_zero_eq_rhoBB hM p σ (R k k)).symm
  rw [heq]; constructor
  · intro h; by_contra hpne
    have hlam_pos : 0 < lambdaStar M p σ :=
      (lambdaStar_pos_iff hM hp0 hpM hσ).mpr (lt_of_le_of_ne hpM hpne)
    exact (successProbRB_lt_lambdaStar hn hM hp0 hpM le_rfl hσ hRdiag hlam_pos.ne).ne' h
  · rintro rfl
    have hlam0 : lambdaStar M (2 * (M : ℝ) / (2 * (M : ℝ) + 1)) σ = 0 := by
      have h1 := lambdaStar_nonneg hM hp0 hpM σ
      have h2 := (lambdaStar_pos_iff hM hp0 hpM hσ).not.mpr (lt_irrefl _)
      linarith
    rw [hlam0]

/-! ### 5. Monotonicity in diagonal entries `r_{kk}` (Theorem 3) -/

/-- Theorem 3: at `\lambda = \lambda^*`, `\rho_k^{RB}` is strictly increasing
for `r_{kk} \in (0, \infty)`. -/
theorem strictMonoOn_rhoRB_rkk {M : ℕ} (hM : 1 ≤ M) {p σ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) :
    StrictMonoOn (fun rkk ↦ rhoRB M p (lambdaStar M p σ) σ rkk) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun r hr ↦ (hasDerivAt_rhoRB_rkk hM hp0 hpM hσ hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ by
      rw [interior_Ioi] at hr; exact (hasDerivAt_rhoRB_rkk hM hp0 hpM hσ hr).hasDerivWithinAt)
    fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  have hγ : 0 < r / (Real.sqrt 2 * σ) := div_pos hr hscale
  set γ := r / (Real.sqrt 2 * σ); set blam := Real.log ((1 - p) / (p / (2 * (M : ℝ))))
  set jk := jIndexGamma M blam γ
  have hjk1 : (1 : ℝ) ≤ (jk : ℝ) := by exact_mod_cast one_le_jIndexGamma hM blam γ
  have hjkM : (jk : ℝ) ≤ (M : ℝ) := by exact_mod_cast jIndexGamma_le M blam γ
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have ht1 : 0 ≤ ((M - jk : ℝ) / M) * p * Real.exp (-γ ^ 2) := by positivity
  have ht2 : 0 < (1 - p) * (2 * (jk : ℝ) - 1) *
      Real.exp (-((1 / (2 * (2 * (jk : ℝ) - 1))) * (blam / γ) +
        (1 / 2) * (2 * (jk : ℝ) - 1) * γ) ^ 2) :=
    mul_pos (mul_pos h1p (by linarith)) (Real.exp_pos _)
  exact div_pos (mul_pos (by positivity) (by linarith)) hscale

/-- Theorem 3: `\rho_k^{BB}` is strictly increasing for
`r_{kk} \in (0, \infty)`. -/
theorem strictMonoOn_rhoBB_rkk {M : ℕ} (hM : 1 ≤ M) {p σ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) :
    StrictMonoOn (fun rkk ↦ rhoBB M p σ rkk) (Set.Ioi 0) := by
  intro r₁ _ r₂ _ hlt; dsimp only
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  have hrbar_lt : r₁ / (Real.sqrt 2 * σ) < r₂ / (Real.sqrt 2 * σ) :=
    div_lt_div_of_pos_right hlt hscale
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have hcoeff2 : 0 < 1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p := by
    have : (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) ≤ 1 := by rw [div_le_one h2M]; linarith
    nlinarith
  have hM1 : (0 : ℝ) ≤ ((M : ℝ) - 1) * p / (M : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hp0.le) (by positivity)
  rw [rhoBB_def, rhoBB_def]
  have ht1 := mul_le_mul_of_nonneg_left (TauCeti.Real.strictMono_erf.monotone hrbar_lt.le) hM1
  have ht2 := mul_lt_mul_of_pos_left
    (TauCeti.Real.strictMono_erf (by linarith : (1 / 2) * (r₁ / (Real.sqrt 2 * σ)) <
      (1 / 2) * (r₂ / (Real.sqrt 2 * σ)))) hcoeff2
  linarith

/-- Theorem 3: at `\lambda = \lambda^*`, `P^{RB}(R)` is strictly increasing
in the positive diagonal entries of `R`. -/
theorem successProbRB_strictMono_diag {n M : ℕ} (hM : 1 ≤ M) {p σ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ} (hR₁ : ∀ i, 0 < R₁ i i)
    (hle : ∀ i, R₁ i i ≤ R₂ i i) (hlt : ∃ k, R₁ k k < R₂ k k) :
    successProbRB M p (lambdaStar M p σ) σ R₁ < successProbRB M p (lambdaStar M p σ) σ R₂ := by
  obtain ⟨k, hk⟩ := hlt
  have hlam := lambdaStar_nonneg hM hp0 hpM σ; rw [successProbRB_def, successProbRB_def]
  exact finset_prod_lt_prod Finset.univ (fun i _ ↦ rhoRB_pos hM hp0 hpM hlam hσ (hR₁ i))
    (fun i _ ↦ (strictMonoOn_rhoRB_rkk hM hp0 hpM hσ).monotoneOn (hR₁ i)
      (lt_of_lt_of_le (hR₁ i) (hle i)) (hle i))
    ⟨k, Finset.mem_univ k, strictMonoOn_rhoRB_rkk hM hp0 hpM hσ (hR₁ k) (lt_trans (hR₁ k) hk) hk⟩

/-- Theorem 3: `P^{BB}(R)` is strictly increasing in the positive diagonal
entries of `R`. -/
theorem successProbBB_strictMono_diag {n M : ℕ} (hM : 1 ≤ M) {p σ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ} (hR₁ : ∀ i, 0 < R₁ i i)
    (hle : ∀ i, R₁ i i ≤ R₂ i i) (hlt : ∃ k, R₁ k k < R₂ k k) :
    successProbBB M p σ R₁ < successProbBB M p σ R₂ := by
  obtain ⟨k, hk⟩ := hlt; rw [successProbBB_def, successProbBB_def]
  exact finset_prod_lt_prod Finset.univ (fun i _ ↦ rhoBB_pos hM hp0 hpM hσ (hR₁ i))
    (fun i _ ↦ (strictMonoOn_rhoBB_rkk hM hp0 hpM hσ).monotoneOn (hR₁ i)
      (lt_of_lt_of_le (hR₁ i) (hle i)) (hle i))
    ⟨k, Finset.mem_univ k, strictMonoOn_rhoBB_rkk hM hp0 hpM hσ (hR₁ k) (lt_trans (hR₁ k) hk) hk⟩

/-! ### 6. Antitonicity and bounds of the success probability ratio (Theorem 4 and Corollary 2) -/

private lemma strictMonoOn_rhoBB_p {M : ℕ} (hM : 1 ≤ M) {σ rkk : ℝ} (hσ : 0 < σ) (hrkk : 0 < rkk) :
    StrictMonoOn (fun p ↦ rhoBB M p σ rkk) (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  set γ := rkk / (Real.sqrt 2 * σ); have hγ : 0 < γ := by positivity
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hslope : 0 < (1 / (2 * (M : ℝ))) * (1 - TauCeti.Real.erf γ) +
      ((2 * (M : ℝ) - 1) / (2 * (M : ℝ))) * (TauCeti.Real.erf γ - TauCeti.Real.erf ((1 / 2) * γ)) :=
    add_pos (mul_pos (by positivity) (sub_pos.mpr (TauCeti.Real.erf_lt_one γ)))
      (mul_pos (div_pos (by linarith) (by positivity))
        (sub_pos.mpr (TauCeti.Real.strictMono_erf (by linarith))))
  have hlin : ∀ p : ℝ, rhoBB M p σ rkk =
      ((1 / (2 * (M : ℝ))) * (1 - TauCeti.Real.erf γ) +
        ((2 * (M : ℝ) - 1) / (2 * (M : ℝ))) *
          (TauCeti.Real.erf γ - TauCeti.Real.erf ((1 / 2) * γ))) * p +
        TauCeti.Real.erf ((1 / 2) * γ) := fun p ↦ by
    dsimp only [γ]; rw [rhoBB_def]; field_simp [hM0.ne']; ring
  intro p₁ _ p₂ _ hlt; dsimp only; rw [hlin p₁, hlin p₂]; nlinarith
private lemma hasDerivAt_blamOfP {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    HasDerivAt (blamOfP M) (-1 / (p * (1 - p))) p := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM.le
  have hnum : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by simp)
  have hden : HasDerivAt (fun q : ℝ ↦ q / (2 * (M : ℝ))) (1 / (2 * (M : ℝ))) p :=
    ((hasDerivAt_id p).div_const (2 * (M : ℝ))).congr_deriv (by simp [one_div])
  refine ((hnum.div hden (div_ne_zero hp0.ne' h2M.ne')).log
    (ne_of_gt (div_pos h1p (div_pos hp0 h2M)))).congr_deriv ?_
  dsimp only [Pi.div_apply]; field_simp [hp0.ne', h1p.ne', h2M.ne']; ring
private lemma rhoRB_sub_rhoBB_p_deriv_neg {M : ℕ} (hM : 1 ≤ M) {p σ rkk : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hrkk : 0 < rkk)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), p ≠ pThreshold M (rkk / (Real.sqrt 2 * σ)) i) :
    ∃ d < 0, HasDerivAt (fun q ↦ rhoRB M q (lambdaStar M q σ) σ rkk - rhoBB M q σ rkk) d p := by
  set γ := rkk / (Real.sqrt 2 * σ); have hγ : 0 < γ := by positivity
  have hblam_pos : 0 < blamOfP M p := (blamOfP_pos_iff hM hp0 hpM.le).mpr hpM
  set j := jIndexGamma M (blamOfP M p) γ; have hj1 : 1 ≤ j := one_le_jIndexGamma hM _ γ
  set η : ℝ := (2 * (j : ℝ) - 1) * γ
  have hη : 0 < η := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    dsimp only [η]; exact mul_pos (by linarith) hγ
  set u : ℝ → ℝ := fun q ↦ blamOfP M q / (2 * η) - (1 / 2) * η
  set v : ℝ → ℝ := fun q ↦ blamOfP M q / (2 * η) + (1 / 2) * η
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM.le; have hblam_d := hasDerivAt_blamOfP hM hp0 hpM
  have hu_d := (hblam_d.div_const (2 * η)).sub_const ((1 / 2) * η)
  have hv_d := (hblam_d.div_const (2 * η)).add_const ((1 / 2) * η)
  have hrb_d := (((((hasDerivAt_id p).div_const (2 * (M : ℝ))).add
    (((hasDerivAt_id p).const_mul (((M : ℝ) - (j : ℝ)) / (M : ℝ))).mul_const
      (TauCeti.Real.erf γ))).sub
    (((hasDerivAt_id p).div_const (2 * (M : ℝ))).mul
      ((TauCeti.Real.hasDerivAt_erf (u p)).comp p hu_d))).add
    (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul
      ((TauCeti.Real.hasDerivAt_erf (v p)).comp p hv_d)))
  have hbb_d := ((((hasDerivAt_id p).div_const (2 * (M : ℝ))).add
    (((hasDerivAt_id p).const_mul (((M : ℝ) - 1) / (M : ℝ))).mul_const
      (TauCeti.Real.erf γ))).add
    (((hasDerivAt_const p (1 : ℝ)).sub
      ((hasDerivAt_id p).const_mul ((2 * (M : ℝ) - 1) / (2 * (M : ℝ))))).mul_const
      (TauCeti.Real.erf ((1 / 2) * γ))))
  have hexp_rel : (p / (2 * (M : ℝ))) * Real.exp (-(u p) ^ 2) =
      (1 - p) * Real.exp (-(v p) ^ 2) := by
    have hid : -(u p) ^ 2 = blamOfP M p - (v p) ^ 2 := by
      dsimp only [u, v]; field_simp [hη.ne']; ring
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hid, Real.exp_sub, exp_blamOfP hM hp0 hpM.le, Real.exp_neg]
    field_simp [hM0, hp0.ne', (Real.exp_pos ((v p) ^ 2)).ne']
  set d : ℝ := ((1 - (j : ℝ)) / (M : ℝ)) * TauCeti.Real.erf γ +
    ((2 * (M : ℝ) - 1) / (2 * (M : ℝ))) *
      (TauCeti.Real.erf ((1 / 2) * γ) - TauCeti.Real.erf (v p)) +
    (1 / (2 * (M : ℝ))) * (TauCeti.Real.erf (-u p) - TauCeti.Real.erf (v p))
  have hd_neg : d < 0 := by
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hbu : 0 < blamOfP M p / (2 * η) := div_pos hblam_pos (by positivity)
    have ht1 : ((1 - (j : ℝ)) / (M : ℝ)) * TauCeti.Real.erf γ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (TauCeti.Real.erf_nonneg hγ.le)
    have ht2 : ((2 * (M : ℝ) - 1) / (2 * (M : ℝ))) *
        (TauCeti.Real.erf ((1 / 2) * γ) - TauCeti.Real.erf (v p)) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by linarith) (by positivity))
        (sub_neg.mpr (TauCeti.Real.strictMono_erf (by
          have : γ ≤ η := by dsimp only [η]; nlinarith
          dsimp only [v]; linarith)))
    have ht3 : (1 / (2 * (M : ℝ))) * (TauCeti.Real.erf (-u p) - TauCeti.Real.erf (v p)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity)
        (sub_neg.mpr (TauCeti.Real.strictMono_erf (by dsimp only [u, v]; linarith)))
    linarith
  refine ⟨d, hd_neg, ?_⟩
  have hsub_d : HasDerivAt (fun q ↦
      (q / (2 * (M : ℝ)) + ((M : ℝ) - (j : ℝ)) / (M : ℝ) * q * TauCeti.Real.erf γ -
        q / (2 * (M : ℝ)) * TauCeti.Real.erf (u q) + (1 - q) * TauCeti.Real.erf (v q)) -
      (q / (2 * (M : ℝ)) + ((M : ℝ) - 1) / (M : ℝ) * q * TauCeti.Real.erf γ +
        (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * q) * TauCeti.Real.erf ((1 / 2) * γ))) d p := by
    refine (hrb_d.sub hbb_d).congr_deriv ?_; have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hexp_eq :
        p / (2 * (M : ℝ)) * (2 / Real.sqrt Real.pi * Real.exp (-(u p) ^ 2) *
          (-1 / (p * (1 - p)) / (2 * η))) =
        (1 - p) * (2 / Real.sqrt Real.pi * Real.exp (-(v p) ^ 2) *
          (-1 / (p * (1 - p)) / (2 * η))) := by
      calc _ = ((p / (2 * (M : ℝ))) * Real.exp (-(u p) ^ 2)) *
              (2 / Real.sqrt Real.pi * (-1 / (p * (1 - p)) / (2 * η))) := by ring
        _ = _ := by rw [hexp_rel]; ring
    dsimp only [d, Pi.sub_apply, Function.comp_apply, id_eq]; rw [TauCeti.Real.erf_neg, hexp_eq]
    field_simp [hM0]; ring
  refine hsub_d.congr_of_eventuallyEq ?_
  have hnot_b : ∀ i ∈ Finset.Icc 1 (M - 1), blamOfP M p ≠ blamThreshold γ i := by
    intro i hi heq; apply hnot i hi
    have hp_i := pThreshold_mem_Ioo hM (Finset.mem_Icc.mp hi).1 hγ
    have hexp_eq := congrArg Real.exp (heq.trans (blamOfP_pThreshold hM γ).symm)
    rw [exp_blamOfP hM hp0 hpM.le, exp_blamOfP hM hp_i.1 hp_i.2.le] at hexp_eq
    have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    field_simp [hp0.ne', hp_i.1.ne', h2M.ne'] at hexp_eq; linarith
  have hev_j := ((continuousOn_blamOfP hM).continuousAt (Ioc_mem_nhds hp0 hpM)).eventually
    (jIndexGamma_eventuallyEq_blam hM hblam_pos hγ hnot_b)
  filter_upwards [hev_j, Ioo_mem_nhds hp0 hpM] with q hq_j _
  rw [rhoRB_eq_rhoRBGamma hM q (lambdaStar M q σ) hσ.ne' hrkk.ne',
    lambdaStar_div_sq M q hσ.ne', rhoRBGamma_def, hq_j, rhoBB_def]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  dsimp only [u, v, η, γ]; field_simp [hM0, hγ.ne', hη.ne']; ring
private lemma strictAntiOn_rhoRB_sub_rhoBB_p {M : ℕ} (hM : 1 ≤ M) {σ rkk : ℝ}
    (hσ : 0 < σ) (hrkk : 0 < rkk) :
    StrictAntiOn (fun p ↦ rhoRB M p (lambdaStar M p σ) σ rkk - rhoBB M p σ rkk)
      (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  set I := Set.Ioc (0 : ℝ) (2 * (M : ℝ) / (2 * (M : ℝ) + 1)); set γ := rkk / (Real.sqrt 2 * σ)
  let S : Finset ℝ := (Finset.Icc 1 (M - 1)).image (pThreshold M γ)
  have hcont : ContinuousOn (fun p ↦ rhoRB M p (lambdaStar M p σ) σ rkk - rhoBB M p σ rkk) I := by
    refine (continuousOn_rhoRB_p hM hσ hrkk).sub ?_; intro p _; simp only [rhoBB_def]; fun_prop
  intro p₁ hp₁ p₂ hp₂ hlt
  have hsub : Set.Icc p₁ p₂ ⊆ I := fun x hx ↦ ⟨lt_of_lt_of_le hp₁.1 hx.1, hx.2.trans hp₂.2⟩
  exact strictAntiOn_of_continuousOn_of_hasDerivAt_neg_off_finite (S := S)
    (hcont.mono hsub) (fun q hq hqS ↦
      rhoRB_sub_rhoBB_p_deriv_neg hM (lt_trans hp₁.1 hq.1) (lt_of_lt_of_le hq.2 hp₂.2) hσ hrkk
        fun i hi heq ↦ hqS (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩))
    ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- Theorem 4: at `\lambda = \lambda^*`, the single-layer ratio
`\rho_k^{RB} / \rho_k^{BB}` is strictly decreasing for `p \in (0, 2M / (2M + 1)]`. -/
theorem strictAntiOn_rhoRB_div_rhoBB_p {M : ℕ} (hM : 1 ≤ M) {σ rkk : ℝ}
    (hσ : 0 < σ) (hrkk : 0 < rkk) :
    StrictAntiOn (fun p ↦ rhoRB M p (lambdaStar M p σ) σ rkk / rhoBB M p σ rkk)
      (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  have hb₁ : 0 < rhoBB M p₁ σ rkk := rhoBB_pos hM hp₁.1 hp₁.2 hσ hrkk
  have hb₂ : 0 < rhoBB M p₂ σ rkk := rhoBB_pos hM hp₂.1 hp₂.2 hσ hrkk
  have hb_lt := strictMonoOn_rhoBB_p hM hσ hrkk hp₁ hp₂ hlt
  have hdiff_lt := strictAntiOn_rhoRB_sub_rhoBB_p hM hσ hrkk hp₁ hp₂ hlt
  have hdiff_nn : 0 ≤ rhoRB M p₂ (lambdaStar M p₂ σ) σ rkk - rhoBB M p₂ σ rkk := by
    have h0 := rhoRB_le_rhoRB_lambdaStar hM hp₂.1 hp₂.2 le_rfl hσ hrkk
    rw [rhoRB_zero_eq_rhoBB hM p₂ σ rkk] at h0; linarith
  have hq_le := div_le_div_of_nonneg_left hdiff_nn hb₁ hb_lt.le
  have hq_lt := div_lt_div_of_pos_right hdiff_lt hb₁
  have hid₁ : rhoRB M p₁ (lambdaStar M p₁ σ) σ rkk / rhoBB M p₁ σ rkk =
      (rhoRB M p₁ (lambdaStar M p₁ σ) σ rkk - rhoBB M p₁ σ rkk) / rhoBB M p₁ σ rkk + 1 := by
    field_simp [hb₁.ne']; ring
  have hid₂ : rhoRB M p₂ (lambdaStar M p₂ σ) σ rkk / rhoBB M p₂ σ rkk =
      (rhoRB M p₂ (lambdaStar M p₂ σ) σ rkk - rhoBB M p₂ σ rkk) / rhoBB M p₂ σ rkk + 1 := by
    field_simp [hb₂.ne']; ring
  linarith

/-- Theorem 4: for `n \ge 1` and `\lambda = \lambda^*`, the success
probability ratio `P^{RB}(R) / P^{BB}(R)` is strictly decreasing for `p \in (0, 2M / (2M + 1)]`. -/
theorem strictAntiOn_successProb_ratio_p {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {σ : ℝ}
    (hσ : 0 < σ) {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    StrictAntiOn (fun p ↦ successProbRB M p (lambdaStar M p σ) σ R / successProbBB M p σ R)
      (Set.Ioc 0 (2 * (M : ℝ) / (2 * (M : ℝ) + 1))) := by
  intro p₁ hp₁ p₂ hp₂ hlt; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; dsimp only
  rw [successProbRB_def, successProbBB_def, ← Finset.prod_div_distrib,
    successProbRB_def, successProbBB_def, ← Finset.prod_div_distrib]
  exact finset_prod_lt_prod Finset.univ
    (fun k _ ↦ div_pos
      (rhoRB_pos hM hp₂.1 hp₂.2 (lambdaStar_nonneg hM hp₂.1 hp₂.2 σ) hσ (hRdiag k))
      (rhoBB_pos hM hp₂.1 hp₂.2 hσ (hRdiag k)))
    (fun k _ ↦ (strictAntiOn_rhoRB_div_rhoBB_p hM hσ (hRdiag k) hp₁ hp₂ hlt).le)
    ⟨Classical.arbitrary (Fin n), Finset.mem_univ _,
      strictAntiOn_rhoRB_div_rhoBB_p hM hσ (hRdiag _) hp₁ hp₂ hlt⟩

/-- Corollary 2 (`\label{eq:rbbbbounds}`, lower bound): for `p \in (0, 2M / (2M + 1)]` and
`\lambda = \lambda^*`, `1 \le P^{RB}(R) / P^{BB}(R)`. -/
theorem one_le_successProb_ratio {n M : ℕ} (hM : 1 ≤ M) {p σ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    1 ≤ successProbRB M p (lambdaStar M p σ) σ R / successProbBB M p σ R := by
  have hpos : 0 < successProbBB M p σ R := by
    rw [successProbBB_def]; exact Finset.prod_pos fun k _ ↦ rhoBB_pos hM hp0 hpM hσ (hRdiag k)
  exact (one_le_div hpos).mpr (successProbRB_lambdaStar_ge_successProbBB hM hp0 hpM hσ hRdiag)

/-- Corollary 2 (`\label{eq:rbbbbounds}`, strict lower bound): for `n \ge 1`,
`p \in (0, 2M / (2M + 1))`, and `\lambda = \lambda^*`, `1 < P^{RB}(R) / P^{BB}(R)`. -/
theorem one_lt_successProb_ratio {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {p σ : ℝ}
    (hp0 : 0 < p) (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    1 < successProbRB M p (lambdaStar M p σ) σ R / successProbBB M p σ R := by
  set pMax := 2 * (M : ℝ) / (2 * (M : ℝ) + 1)
  have hpMax_pos : 0 < pMax := by dsimp only [pMax]; positivity
  have hpMax_eq :
      successProbRB M pMax (lambdaStar M pMax σ) σ R / successProbBB M pMax σ R = 1 := by
    have hbb_pos : 0 < successProbBB M pMax σ R := by
      rw [successProbBB_def]
      exact Finset.prod_pos fun k _ ↦ rhoBB_pos hM hpMax_pos le_rfl hσ (hRdiag k)
    rw [div_eq_one_iff_eq hbb_pos.ne']
    exact (successProbRB_lambdaStar_eq_successProbBB_iff hn hM hpMax_pos le_rfl hσ hRdiag).mpr rfl
  rw [← hpMax_eq]
  exact strictAntiOn_successProb_ratio_p hn hM hσ hRdiag ⟨hp0, hpM.le⟩ ⟨hpMax_pos, le_rfl⟩ hpM

private lemma tendsto_rhoBB_p_zero_right (M : ℕ) (σ rkk : ℝ) :
    Tendsto (fun p ↦ rhoBB M p σ rkk) (𝓝[>] 0)
      (𝓝 (TauCeti.Real.erf (rkk / (2 * Real.sqrt 2 * σ)))) := by
  have hcont : Continuous (fun p : ℝ ↦ rhoBB M p σ rkk) := by simp only [rhoBB_def]; fun_prop
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [show rhoBB M 0 σ rkk = TauCeti.Real.erf (rkk / (2 * Real.sqrt 2 * σ)) by
    rw [rhoBB_def, show (1 / 2) * (rkk / (Real.sqrt 2 * σ)) = rkk / (2 * Real.sqrt 2 * σ) by ring]
    ring] at ht
private lemma tendsto_blamOfP_zero_right {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (blamOfP M) (𝓝[>] 0) Filter.atTop := by
  refine Real.tendsto_log_atTop.comp ?_; rw [Filter.tendsto_atTop]; intro B
  have hinv := Filter.tendsto_atTop.mp tendsto_inv_nhdsGT_zero (max 1 B)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  filter_upwards [hinv, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with p hp_inv hp_half hp_pos
  rw [Set.mem_Iio] at hp_half; rw [Set.mem_Ioi] at hp_pos
  have hquot : p⁻¹ ≤ (1 - p) / (p / (2 * (M : ℝ))) := by
    rw [div_div_eq_mul_div, le_div_iff₀ hp_pos, inv_mul_cancel₀ hp_pos.ne']; nlinarith
  exact (le_max_right 1 B).trans (hp_inv.trans hquot)
private lemma tendsto_rhoRB_lambdaStar_p_zero_right {M : ℕ} (hM : 1 ≤ M) {σ rkk : ℝ}
    (hσ : 0 < σ) (hrkk : 0 < rkk) :
    Tendsto (fun p ↦ rhoRB M p (lambdaStar M p σ) σ rkk) (𝓝[>] 0) (𝓝 1) := by
  set γ := rkk / (Real.sqrt 2 * σ); have hγ : 0 < γ := by positivity
  have hblam_top := tendsto_blamOfP_zero_right hM
  have hj_ev : ∀ᶠ p in 𝓝[>] 0, jIndexGamma M (blamOfP M p) γ = M := by
    by_cases hM1 : M = 1
    · subst hM1
      exact Eventually.of_forall fun p ↦
        le_antisymm (jIndexGamma_le 1 _ _) (one_le_jIndexGamma le_rfl _ _)
    · filter_upwards [hblam_top.eventually_ge_atTop (blamThreshold γ (M - 1)),
        hblam_top.eventually_ge_atTop 0] with p hp_b hp_nn
      have hle := (le_jIndexGamma_iff_blamThreshold (by omega : 1 ≤ M - 1) le_rfl hp_nn hγ).mpr hp_b
      exact le_antisymm (jIndexGamma_le M _ _) (by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < 2 * (M : ℝ) - 1 := by linarith
  set u : ℝ → ℝ := fun p ↦
    (1 / (2 * (2 * (M : ℝ) - 1))) * (blamOfP M p / γ) - (1 / 2) * (2 * (M : ℝ) - 1) * γ
  set v : ℝ → ℝ := fun p ↦
    (1 / (2 * (2 * (M : ℝ) - 1))) * (blamOfP M p / γ) + (1 / 2) * (2 * (M : ℝ) - 1) * γ
  have hv_top : Tendsto v (𝓝[>] 0) Filter.atTop := Filter.Tendsto.atTop_add
    ((hblam_top.atTop_div_const hγ).const_mul_atTop (by positivity)) tendsto_const_nhds
  have hp_zero : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have herf_u_zero : Tendsto (fun p ↦ (p / (2 * (M : ℝ))) * TauCeti.Real.erf (u p))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(hp_zero.div_const (2 * (M : ℝ))).eventually
      (Metric.ball_mem_nhds (0 / (2 * (M : ℝ))) hε)] with p hp
    rw [Real.dist_eq, zero_div, sub_zero] at hp; rw [Real.dist_eq, sub_zero, abs_mul]
    exact (mul_le_mul_of_nonneg_left (TauCeti.Real.abs_erf_lt_one _).le (abs_nonneg _)).trans_lt
      (by simpa using hp)
  have hlim : Tendsto (fun p ↦ p / (2 * (M : ℝ)) -
      (p / (2 * (M : ℝ))) * TauCeti.Real.erf (u p) + (1 - p) * TauCeti.Real.erf (v p))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (((hp_zero.div_const (2 * (M : ℝ))).sub herf_u_zero).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).mul
        (TauCeti.Real.tendsto_erf_atTop.comp hv_top)))
    rwa [show 0 / (2 * (M : ℝ)) - 0 + (1 - 0) * 1 = (1 : ℝ) by ring] at h
  refine hlim.congr' ?_
  filter_upwards [hj_ev, self_mem_nhdsWithin] with p hjp _
  rw [rhoRB_eq_rhoRBGamma hM p (lambdaStar M p σ) hσ.ne' hrkk.ne',
    lambdaStar_div_sq M p hσ.ne', rhoRBGamma_def, hjp]
  dsimp only [u, v, γ]; ring
private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) {α : Type*}
    {l : Filter α} {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Corollary 2 (`\label{eq:rbbbbounds}`, asymptotic upper bound as `p \to 0^+`): for
`\lambda = \lambda^*`,
`P^{RB}(R) / P^{BB}(R) \to (\prod_{k=1}^n \mathrm{erf}(r_{kk} / (2\sqrt{2}\sigma)))⁻¹`. -/
theorem tendsto_successProb_ratio_zero_right {n M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    Tendsto (fun p ↦ successProbRB M p (lambdaStar M p σ) σ R / successProbBB M p σ R)
      (𝓝[>] 0) (𝓝 (∏ k : Fin n, TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ)))⁻¹) := by
  have hprod : Tendsto (fun p ↦
      ∏ k : Fin n, (rhoRB M p (lambdaStar M p σ) σ (R k k) / rhoBB M p σ (R k k)))
      (𝓝[>] 0) (𝓝 (∏ k : Fin n, (1 / TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ))))) := by
    refine tendsto_finset_prod_nhds Finset.univ fun k _ ↦ ?_
    have herf_pos : 0 < TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ)) :=
      TauCeti.Real.erf_pos (div_pos (hRdiag k) (by positivity))
    exact (tendsto_rhoRB_lambdaStar_p_zero_right hM hσ (hRdiag k)).div
      (tendsto_rhoBB_p_zero_right M σ (R k k)) herf_pos.ne'
  rw [← (by simp [Finset.prod_inv_distrib] :
    (∏ k : Fin n, (1 / TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ)))) =
      (∏ k : Fin n, TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ)))⁻¹)]
  refine hprod.congr fun p ↦ ?_
  rw [successProbRB_def, successProbBB_def, Finset.prod_div_distrib]

/-- Corollary 2 (`\label{eq:rbbbbounds}`, strict upper bound): for `n \ge 1`,
`p \in (0, 2M / (2M + 1)]`, and `\lambda = \lambda^*`,
`P^{RB}(R) / P^{BB}(R) < (\prod_{k=1}^n \mathrm{erf}(r_{kk} / (2\sqrt{2}\sigma)))⁻¹`. -/
theorem successProb_ratio_lt_inv_prod_erf {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {p σ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hRdiag : ∀ k, 0 < R k k) :
    successProbRB M p (lambdaStar M p σ) σ R / successProbBB M p σ R <
      (∏ k : Fin n, TauCeti.Real.erf (R k k / (2 * Real.sqrt 2 * σ)))⁻¹ := by
  set f : ℝ → ℝ := fun q ↦ successProbRB M q (lambdaStar M q σ) σ R / successProbBB M q σ R
  have hhalf_pos : 0 < p / 2 := half_pos hp0; have hhalf_lt : p / 2 < p := half_lt_self hp0
  refine lt_of_lt_of_le (strictAntiOn_successProb_ratio_p hn hM hσ hRdiag
    ⟨hhalf_pos, hhalf_lt.le.trans hpM⟩ ⟨hp0, hpM⟩ hhalf_lt)
    (ge_of_tendsto (tendsto_successProb_ratio_zero_right hM hσ hRdiag) ?_)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhalf_pos), self_mem_nhdsWithin] with q hq1 hq2
  exact (strictAntiOn_successProb_ratio_p hn hM hσ hRdiag
    ⟨hq2, hq1.le.trans (hhalf_lt.le.trans hpM)⟩ ⟨hhalf_pos, hhalf_lt.le.trans hpM⟩ hq1).le

end Papers.arxiv_2401_15815
