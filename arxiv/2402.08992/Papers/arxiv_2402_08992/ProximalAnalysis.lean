module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.ProximalSubproblemBounds

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Analysis of the Stochastic Proximal Point Method (SPPM) Step 1

This module formalizes Section 4 (`\label{sec:PPM}`, lines 472–668) of Jiaming Liang, *Variance
Reduction and Low Sample Complexity in Stochastic Optimization via Proximal Point Method*
(`arXiv:2402.08992v3`), translating the inner PSS guarantees into proximal-point subproblem
bounds (Proposition 4.1 `\label{prop:step1}`, Lemma 4.2 `\label{lem:translate}`, Lemma 4.3
`\label{lem:error}`, Lemma 4.4 `\label{lem:qk}`, and Lemma 4.5 `\label{lem:exp}`), together with
decoupled-parameter `(M, I)` variants.

## Main declarations

- `Papers.arxiv_2402_08992.ppmTol`, `Papers.arxiv_2402_08992.ppmTol_pos`,
  `Papers.arxiv_2402_08992.ppmTolM`, `Papers.arxiv_2402_08992.ppmTolM_pos`,
  `Papers.arxiv_2402_08992.ppmTol_eq_ppmTolM`: Standard and `(M, I)`-decoupled subproblem
  tolerances `\varepsilon_k = \alpha^I(\sigma D + L D^2 / 2) + \lambda\sigma^2 / I` and
  `\alpha^I(\sigma D + L D^2 / 2) + \lambda\sigma^2 / M`.
- `Papers.arxiv_2402_08992.ppmSubgrad`, `Papers.arxiv_2402_08992.ppmLinError`,
  `Papers.arxiv_2402_08992.ppmAuxQuad`, `Papers.arxiv_2402_08992.ppmGradIterateCov`:
  Inexact proximal subgradient `v_k = (\bar{z}_{k-1} - z_k)/\lambda`, linearization error
  `\eta_k`, auxiliary quadratic model `q_k(x)`, and subgradient-iterate covariance
  `\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`.
- `Papers.arxiv_2402_08992.ppm_translate_relations_of_stepsize`,
  `Papers.arxiv_2402_08992.ppm_translate_relations`: Translation of PSS model and gap
  bounds into outer SPPM notation (Lemma 4.2).
- `Papers.arxiv_2402_08992.ppm_error_bounds_of_stepsize`,
  `Papers.arxiv_2402_08992.ppm_error_bounds`: Linearization error and approximate subgradient
  inequalities (Lemma 4.3).
- `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_stepsize`,
  `Papers.arxiv_2402_08992.ppm_auxQuad_bounds`,
  `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_stepsize_of_cov_nonpos`,
  `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_cov_nonpos`: Upper and lower expectation
  bounds for `q_k` (Lemma 4.4).
- `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_stepsize`,
  `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound`,
  `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_stepsize_of_cov_nonpos`,
  `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_cov_nonpos`: Expected proximal
  subproblem suboptimality and distance bound (Lemma 4.5).
- `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_stepsize`,
  `Papers.arxiv_2402_08992.ppm_step1_low_prob`,
  `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_stepsize_of_cov_nonpos`,
  `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_cov_nonpos`: Constant-probability (`\ge 3/4`)
  proximal suboptimality guarantee via Markov's inequality (Proposition 4.1).

## Source correspondence

- `paper_ver3.tex` (`\label{sec:PPM}`, lines 472–668):
  - `\label{def:Gammak}`: `Papers.arxiv_2402_08992.ppmTol`,
    `Papers.arxiv_2402_08992.ppmTolM`.
  - Lemma 4.2:
    `Papers.arxiv_2402_08992.ppm_translate_relations_of_stepsize`,
    `Papers.arxiv_2402_08992.ppm_translate_relations`.
  - Lemma 4.3:
    `Papers.arxiv_2402_08992.ppmSubgrad`, `Papers.arxiv_2402_08992.ppmLinError`,
    `Papers.arxiv_2402_08992.ppm_error_bounds_of_stepsize`,
    `Papers.arxiv_2402_08992.ppm_error_bounds`.
  - Lemma 4.4: `Papers.arxiv_2402_08992.ppmAuxQuad`,
    `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_stepsize`,
    `Papers.arxiv_2402_08992.ppm_auxQuad_bounds`,
    `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_stepsize_of_cov_nonpos`,
    `Papers.arxiv_2402_08992.ppm_auxQuad_bounds_of_cov_nonpos`.
  - Lemma 4.5:
    `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_stepsize`,
    `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound`,
    `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_stepsize_of_cov_nonpos`,
    `Papers.arxiv_2402_08992.ppm_expected_subproblem_bound_of_cov_nonpos`.
  - Proposition 4.1:
    `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_stepsize`,
    `Papers.arxiv_2402_08992.ppm_step1_low_prob`,
    `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_stepsize_of_cov_nonpos`,
    `Papers.arxiv_2402_08992.ppm_step1_low_prob_of_cov_nonpos`.

## Formalization notes

- Lemma 4.4(a) (`\label{lem:qk}`, `paper_ver3.tex` line 587) states `\mathbb{E}[q_k(x)] \le \phi(x)`
  for all `x \in \mathrm{dom}\, h`. In its proof (line 614), substituting the random iterate
  `x = w_k` into `\eqref{ineq:u}` and taking expectation yields `\langle \mathbb{E}[v_k],
  \mathbb{E}[w_k] - \bar{y} \rangle`, whereas line 614 writes `\mathbb{E}[\langle v_k, w_k -
  \bar{y} \rangle]`, omitting the covariance term `C_k := \mathbb{E}[\langle v_k -
  \mathbb{E}[v_k], w_k \rangle]`. When `\mathrm{dom}\, h` is an asymmetric triangle in
  `\mathbb{R}^2` whose active edge switches between `x_1` and `z_k`, `C_k` can be strictly
  positive and `\mathbb{E}[q_k(x)] > \phi(x)` can occur. `ppm_auxQuad_bounds_of_stepsize` /
  `ppm_auxQuad_bounds`, `ppm_expected_subproblem_bound_of_stepsize` /
  `ppm_expected_subproblem_bound`, and `ppm_step1_low_prob_of_stepsize` / `ppm_step1_low_prob`
  establish the sharp unconditional bounds carrying `C_k`, while the `*_of_cov_nonpos` theorems
  recover the exact paper inequalities whenever `C_k \le 0` (e.g., when `v_k` and `w_k` are
  uncorrelated or negatively correlated).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P
section PPM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (prob : CompositeObjective d Ω)

/-- Subproblem error tolerance
`\varepsilon_k = \alpha^I(\sigma D + L D^2 / 2) + \lambda\sigma^2 / I`. -/
noncomputable def ppmTol (α lam : ℝ) (I : ℕ) : ℝ :=
  α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (I : ℝ)

theorem ppmTol_def (α lam : ℝ) (I : ℕ) :
    ppmTol prob α lam I =
      α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (I : ℝ) := by
  unfold ppmTol; rfl

/-- Decoupled subproblem error tolerance
`\varepsilon(M, I) = \alpha^I(\sigma D + L D^2 / 2) + \lambda\sigma^2 / M`. -/
noncomputable def ppmTolM (α lam : ℝ) (M I : ℕ) : ℝ :=
  α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (M : ℝ)

theorem ppmTolM_def (α lam : ℝ) (M I : ℕ) :
    ppmTolM prob α lam M I =
      α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (M : ℝ) := by
  unfold ppmTolM; rfl

/-- Positivity of `ppmTolM` when `0 < α`, `0 < lam`, `1 ≤ M`, and `1 ≤ I`. -/
theorem ppmTolM_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {M I : ℕ}
    (hM : 1 ≤ M) (_hI : 1 ≤ I) :
    0 < ppmTolM prob α lam M I := by
  rw [ppmTolM_def]
  have hσ := prob.sigma_nonneg
  have hD := prob.D_pos
  have hL := prob.L_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : 0 < α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) := by positivity
  have h2 : 0 ≤ lam * prob.σ ^ 2 / (M : ℝ) := div_nonneg (by positivity) hM_pos.le
  linarith

/-- Specialization of the decoupled tolerance `ppmTolM` at `M = I`. -/
theorem ppmTol_eq_ppmTolM (α lam : ℝ) (I : ℕ) :
    ppmTol prob α lam I = ppmTolM prob α lam I I := by
  rw [ppmTol_def, ppmTolM_def]

/-- Positivity of `ppmTol` when `0 < α`, `0 < lam`, and `1 ≤ I`. -/
theorem ppmTol_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {I : ℕ} (hI : 1 ≤ I) :
    0 < ppmTol prob α lam I := by
  rw [ppmTol_eq_ppmTolM]
  exact ppmTolM_pos prob hα hlam hI hI

/-- Inexact proximal subgradient `v_k = (\bar{z}_{k-1} - z_k) / \lambda`. -/
noncomputable def ppmSubgrad (lam : ℝ)
    (zBar zK : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / lam) • (zBar - zK)

theorem ppmSubgrad_def (lam : ℝ)
    (zBar zK : EuclideanSpace ℝ (Fin d)) :
    ppmSubgrad lam zBar zK = (1 / lam) • (zBar - zK) := by
  unfold ppmSubgrad; rfl

/-- Linearization error
`\eta_k = \phi(w_k) - \Gamma_k(z_k) - \langle v_k, w_k - z_k \rangle`. -/
noncomputable def ppmLinError (zBar : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) (I : ℕ) (ξ : ℕ → Ω) : ℝ :=
  prob.compositeObj (pssIterateY prob zBar α lam ξ (I + 1)) -
    pssModel prob zBar α lam ξ (I + 1) (pssIterateX prob zBar α lam ξ (I + 1)) -
    ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam ξ (I + 1)),
      pssIterateY prob zBar α lam ξ (I + 1) - pssIterateX prob zBar α lam ξ (I + 1)⟫_ℝ

theorem ppmLinError_def (zBar : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) (I : ℕ) (ξ : ℕ → Ω) :
    ppmLinError prob zBar α lam I ξ =
      prob.compositeObj (pssIterateY prob zBar α lam ξ (I + 1)) -
        pssModel prob zBar α lam ξ (I + 1) (pssIterateX prob zBar α lam ξ (I + 1)) -
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam ξ (I + 1)),
          pssIterateY prob zBar α lam ξ (I + 1) - pssIterateX prob zBar α lam ξ (I + 1)⟫_ℝ := by
  unfold ppmLinError; rfl

/-- Auxiliary quadratic lower-model surrogate
`q_k(x) = \phi(w_k) + \langle v_k, x - w_k \rangle + \frac{\mu}{4}\|x - w_k\|^2 - 2\eta_k`. -/
noncomputable def ppmAuxQuad (zBar : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) (I : ℕ) (ξ : ℕ → Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob.compositeObj (pssIterateY prob zBar α lam ξ (I + 1)) +
    ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam ξ (I + 1)),
      x - pssIterateY prob zBar α lam ξ (I + 1)⟫_ℝ +
    (prob.μ / 4) * ‖x - pssIterateY prob zBar α lam ξ (I + 1)‖ ^ 2 -
    2 * ppmLinError prob zBar α lam I ξ

theorem ppmAuxQuad_def (zBar : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) (I : ℕ) (ξ : ℕ → Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ppmAuxQuad prob zBar α lam I ξ x =
      prob.compositeObj (pssIterateY prob zBar α lam ξ (I + 1)) +
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam ξ (I + 1)),
          x - pssIterateY prob zBar α lam ξ (I + 1)⟫_ℝ +
        (prob.μ / 4) * ‖x - pssIterateY prob zBar α lam ξ (I + 1)‖ ^ 2 -
        2 * ppmLinError prob zBar α lam I ξ := by
  unfold ppmAuxQuad; rfl

/-- Covariance `\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]` between the inexact
proximal subgradient `v_k` and averaged iterate `w_k`. -/
noncomputable def ppmGradIterateCov {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (zBar : EuclideanSpace ℝ (Fin d)) (α lam : ℝ) (I : ℕ)
    (ξ : ℕ → Ω₀ → Ω) (ℙ : Measure Ω₀) : ℝ :=
  let vK : Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))
  let vBar : EuclideanSpace ℝ (Fin d) := ∫ ω, vK ω ∂ℙ
  ∫ ω, ⟪vK ω - vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ

theorem ppmGradIterateCov_def {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (zBar : EuclideanSpace ℝ (Fin d)) (α lam : ℝ) (I : ℕ)
    (ξ : ℕ → Ω₀ → Ω) (ℙ : Measure Ω₀) :
    ppmGradIterateCov prob zBar α lam I ξ ℙ =
      ∫ ω, ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        ∫ ω', ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω') (I + 1)) ∂ℙ,
        pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ := by
  unfold ppmGradIterateCov; rfl

/-! ### Private integrability and subgradient helpers -/

private lemma integrable_compositeObj_pssIterateY {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (k : ℕ) :
    Integrable (fun ω ↦ prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) k)) ℙ := by
  have hYk_meas := measurable_pssIterateY prob zBar α hlam hξ_meas k
  have hYk_mem : ∀ ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) k ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hzBar hα0 hα1 hlam _ k).2
  rw [show (fun ω ↦ prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) k)) =
      fun ω ↦ prob.f (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) k) +
        prob.h (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) k) from
    funext fun _ ↦ prob.compositeObj_apply _]
  exact (integrable_f_of_mem_domH prob hYk_meas hYk_mem).add
    (integrable_h_pssIterateY prob hzBar hα0 hα1 hlam hξ_meas hξ_indep hξ_map k)

private lemma measurable_ppmSubgrad_pssIterateX {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (zBar : EuclideanSpace ℝ (Fin d)) (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable (fun ω ↦
      ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k)) := by
  have hXk := measurable_pssIterateX prob zBar α hlam hξ_meas k
  rw [show (fun ω ↦ ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k)) =
      fun ω ↦ (1 / lam) • (zBar - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k) from
    funext fun _ ↦ ppmSubgrad_def lam zBar _]
  exact (measurable_const.sub hXk).const_smul (1 / lam)

private lemma norm_ppmSubgrad_le {zBar zK : EuclideanSpace ℝ (Fin d)}
    (hzBar : zBar ∈ prob.domH) (hzK : zK ∈ prob.domH) {lam : ℝ} (hlam : 0 < lam) :
    ‖ppmSubgrad lam zBar zK‖ ≤ (1 / lam) * prob.D := by
  rw [ppmSubgrad_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (prob.domH_diam zBar hzBar zK hzK) (by positivity)

private lemma ppmSubgrad_inner_eq {lam : ℝ}
    (zBar zK x : EuclideanSpace ℝ (Fin d)) :
    ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ = -(1 / lam) * ⟪zK - zBar, x - zK⟫_ℝ := by
  rw [ppmSubgrad_def, inner_smul_left, conj_trivial]
  have hsub : zBar - zK = -(zK - zBar) := by abel
  rw [hsub, inner_neg_left]
  ring

private lemma integrable_sq_norm_sub_of_mem_domH {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {X Y : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) (hY_meas : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ prob.domH) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) ℙ := by
  have hmeas : Measurable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) :=
    (hX_meas.sub hY_meas).norm.pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (prob.D ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hd := prob.domH_diam (X ω) (hX_mem ω) (Y ω) (hY_mem ω)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr
    (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg prob.D_pos.le]; exact hd)

private lemma integrable_inner_sub_of_bound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {U X Y : Ω₀ → EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C)
    (hU_meas : Measurable U) (hU_bound : ∀ ω, ‖U ω‖ ≤ C)
    (hX_meas : Measurable X) (hX_mem : ∀ ω, X ω ∈ prob.domH)
    (hY_meas : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ prob.domH) :
    Integrable (fun ω ↦ ⟪U ω, X ω - Y ω⟫_ℝ) ℙ := by
  have hmeas : Measurable (fun ω ↦ ⟪U ω, X ω - Y ω⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp (hU_meas.prodMk (hX_meas.sub hY_meas))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * prob.D) (ae_of_all _ fun ω ↦ ?_)
  calc
    ‖⟪U ω, X ω - Y ω⟫_ℝ‖ ≤ ‖U ω‖ * ‖X ω - Y ω‖ := norm_inner_le_norm _ _
    _ ≤ C * prob.D :=
        mul_le_mul (hU_bound ω) (prob.domH_diam _ (hX_mem ω) _ (hY_mem ω)) (norm_nonneg _) hC

private lemma integrable_ppmSubgrad_pssIterateX {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Integrable (fun ω ↦
      ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k)) ℙ := by
  refine Integrable.of_bound
    (measurable_ppmSubgrad_pssIterateX prob zBar α hlam hξ_meas k).aestronglyMeasurable
    ((1 / lam) * prob.D) (ae_of_all _ fun ω ↦ ?_)
  exact norm_ppmSubgrad_le prob hzBar (pssIterate_mem prob hzBar hα0 hα1 hlam _ k).1 hlam

private lemma integrable_ppmSubgrad_inner {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k))
    {Y : Ω₀ → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ prob.domH) (k : ℕ) :
    Integrable (fun ω ↦
      ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k), Y ω⟫_ℝ) ℙ := by
  have hD := prob.D_pos
  have hsub := integrable_inner_sub_of_bound prob (ℙ := ℙ) (by positivity : 0 ≤ (1 / lam) * prob.D)
    (measurable_ppmSubgrad_pssIterateX prob zBar α hlam hξ_meas k)
    (fun ω ↦ norm_ppmSubgrad_le prob hzBar (pssIterate_mem prob hzBar hα0 hα1 hlam _ k).1 hlam)
    hY_meas hY_mem measurable_const (fun _ ↦ hzBar)
  have hconst : Integrable (fun ω ↦
      ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k), zBar⟫_ℝ) ℙ := by
    rw [show (fun ω ↦ ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k),
          zBar⟫_ℝ) =
        fun ω ↦ (innerSL ℝ zBar)
          (ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k)) from
      funext fun _ ↦ by simp only [innerSL_apply_apply]; exact real_inner_comm _ _]
    exact (innerSL ℝ zBar).integrable_comp
      (integrable_ppmSubgrad_pssIterateX prob hzBar hα0 hα1 hlam hξ_meas k)
  rw [show (fun ω ↦ ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k),
        Y ω⟫_ℝ) =
      fun ω ↦ ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k),
        Y ω - zBar⟫_ℝ +
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) k), zBar⟫_ℝ from
    funext fun _ ↦ by rw [inner_sub_right]; ring]
  exact hsub.add hconst

private lemma integrable_ppmLinError {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) (I : ℕ)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) :
    Integrable (fun ω ↦ ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) ℙ := by
  have hXk_meas := measurable_pssIterateX prob zBar α hlam hξ_meas (I + 1)
  have hXk_mem : ∀ ω, pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hzBar hα0 hα1 hlam _ (I + 1)).1
  have hYk_meas := measurable_pssIterateY prob zBar α hlam hξ_meas (I + 1)
  have hYk_mem : ∀ ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hzBar hα0 hα1 hlam _ (I + 1)).2
  have hhXk := integrable_h_pssIterateX prob hzBar hα0 hα1 hlam hξ_meas hξ_indep hξ_map (I + 1)
  have hΓ_int := integrable_pssModel_comp prob hzBar hα0 hα1 hlam hξ_meas hξ_indep hξ_map
    hXk_meas hXk_mem hhXk (by omega : 1 ≤ I + 1)
  have hw_int := integrable_compositeObj_pssIterateY prob hzBar hα0 hα1 hlam hξ_meas hξ_indep
    hξ_map (I + 1)
  have hD := prob.D_pos
  have hip_int : Integrable (fun ω ↦
      ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
        pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) ℙ :=
    integrable_inner_sub_of_bound prob (ℙ := ℙ) (by positivity : 0 ≤ (1 / lam) * prob.D)
      (measurable_ppmSubgrad_pssIterateX prob zBar α hlam hξ_meas (I + 1))
      (fun ω ↦ norm_ppmSubgrad_le prob hzBar (hXk_mem ω) hlam)
      hYk_meas hYk_mem hXk_meas hXk_mem
  rw [show (fun ω ↦ ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) =
      fun ω ↦ prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
          pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ from
    funext fun _ ↦ ppmLinError_def prob zBar α lam I _]
  exact (hw_int.sub hΓ_int).sub hip_int

private lemma integrable_ppmAuxQuad_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) (I : ℕ)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Integrable (fun ω ↦ ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) (X ω)) ℙ := by
  have hw_meas := measurable_pssIterateY prob zBar α hlam hξ_meas (I + 1)
  have hw_mem : ∀ ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hzBar hα0 hα1 hlam _ (I + 1)).2
  have hw_int := integrable_compositeObj_pssIterateY prob hzBar hα0 hα1 hlam hξ_meas hξ_indep
    hξ_map (I + 1)
  have hη_int := integrable_ppmLinError prob hzBar hα0 hα1 hlam I hξ_meas hξ_indep hξ_map
  have hD := prob.D_pos
  have hip_int : Integrable (fun ω ↦
      ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
        X ω - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) ℙ :=
    integrable_inner_sub_of_bound prob (ℙ := ℙ) (by positivity : 0 ≤ (1 / lam) * prob.D)
      (measurable_ppmSubgrad_pssIterateX prob zBar α hlam hξ_meas (I + 1))
      (fun ω ↦ norm_ppmSubgrad_le prob hzBar
        (pssIterate_mem prob hzBar hα0 hα1 hlam (fun m ↦ ξ m ω) (I + 1)).1 hlam)
      hX_meas hX_mem hw_meas hw_mem
  have hq_int : Integrable (fun ω ↦
      (prob.μ / 4) * ‖X ω - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ℙ :=
    (integrable_sq_norm_sub_of_mem_domH prob (ℙ := ℙ) hX_meas hX_mem hw_meas hw_mem).const_mul _
  rw [show (fun ω ↦ ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) (X ω)) =
      fun ω ↦ (prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
          X ω - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ +
        (prob.μ / 4) * ‖X ω - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) -
        2 * ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) from
    funext fun ω ↦ ppmAuxQuad_def prob zBar α lam I _ (X ω)]
  exact ((hw_int.add hip_int).add hq_int).sub (hη_int.const_mul 2)

private lemma pssModel_subgrad_ineq {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) (ξ : ℕ → Ω) {i : ℕ} (hi : 1 ≤ i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    let zK := pssIterateX prob zBar α lam ξ i
    pssModel prob zBar α lam ξ i zK + ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ ≤
      pssModel prob zBar α lam ξ i x := by
  intro zK
  obtain ⟨c, hc⟩ := exists_pssModel_const prob zBar α lam ξ hi
  have hzK : pssIterateX prob zBar α lam ξ i ∈ prob.domH :=
    (pssIterate_mem prob hzBar hα0 hα1 hlam ξ i).1
  have hmin : IsMinOn (pssModelProx prob zBar α lam ξ i) prob.domH zK :=
    (pssModelProx_quadratic_ge prob zBar α hlam ξ hi hx).1
  have hΓ_cv : ConvexOn ℝ prob.domH (pssModel prob zBar α lam ξ i) := by
    have heq : pssModel prob zBar α lam ξ i =
        fun z ↦ (prob.h z + ⟪pssGradSeq prob zBar α lam ξ i, z⟫_ℝ) + c := by
      ext z; exact hc z
    rw [heq]
    refine (prob.h_convex.add ⟨prob.domH_convex, fun u _ v _ a b _ _ _ ↦ ?_⟩).add
      (convexOn_const c prob.domH_convex)
    simp [inner_add_right, inner_smul_right, smul_eq_mul]
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ pssModel prob zBar α lam ξ i x - pssModel prob zBar α lam ξ i zK -
        ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ +
        t * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2) := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hconv_eq : zK + t • (x - zK) = (1 - t) • zK + t • x := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hmem : zK + t • (x - zK) ∈ prob.domH := by
      rw [hconv_eq]
      exact prob.domH_convex hzK hx ht1.le ht0.le hsum
    have hle : pssModelProx prob zBar α lam ξ i zK ≤
        pssModelProx prob zBar α lam ξ i (zK + t • (x - zK)) :=
      isMinOn_iff.mp hmin _ hmem
    have hcv := hΓ_cv.2 hzK hx ht1.le ht0.le hsum
    rw [← hconv_eq] at hcv
    simp only [smul_eq_mul] at hcv
    have hquad : (1 / (2 * lam)) * ‖(zK + t • (x - zK)) - zBar‖ ^ 2 =
        (1 / (2 * lam)) * ‖zK - zBar‖ ^ 2 -
          t * ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ +
          t ^ 2 * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2) := by
      have hvec : (zK + t • (x - zK)) - zBar = (zK - zBar) + t • (x - zK) := by abel
      rw [hvec, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, ppmSubgrad_inner_eq]
      field_simp
      ring
    simp only [pssModelProx_def] at hle
    have hpos_mul : 0 ≤ t * (pssModel prob zBar α lam ξ i x -
        pssModel prob zBar α lam ξ i zK - ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ +
        t * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2)) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hpos_mul ht0
  have htend : Tendsto
      (fun t : ℝ ↦ pssModel prob zBar α lam ξ i x - pssModel prob zBar α lam ξ i zK -
        ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ + t * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 (pssModel prob zBar α lam ξ i x - pssModel prob zBar α lam ξ i zK -
        ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ)) := by
    have h0 : Tendsto
        (fun t : ℝ ↦ pssModel prob zBar α lam ξ i x - pssModel prob zBar α lam ξ i zK -
          ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ + t * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2))
        (𝓝 (0 : ℝ))
        (𝓝 (pssModel prob zBar α lam ξ i x - pssModel prob zBar α lam ξ i zK -
          ⟪ppmSubgrad lam zBar zK, x - zK⟫_ℝ + (0 : ℝ) * ((1 / (2 * lam)) * ‖x - zK‖ ^ 2))) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim := ge_of_tendsto htend hslope
  linarith

/-! ### Main Section 4 Lemmas and Propositions -/

/-- Translation of PSS model and expected optimality gap bounds into outer SPPM notation
(Lemma 4.2),
decoupled in `(M, I)`. -/
theorem ppm_translate_relations_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) x ∂ℙ ≤ prob.compositeObj x) ∧
    (∀ ω, IsMinOn (pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) prob.domH
      (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) ∧
    (∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) ∂ℙ ≤
      ppmTolM prob α lam M I) := by
  have hbasic := pss_basic_relations prob hzBar hα0 hα1 hlam hξ_meas hξ_indep hξ_map hint_F1
    (by omega : 1 ≤ I + 1)
  refine ⟨hbasic.2, fun ω ↦ (pssModelProx_quadratic_ge prob zBar α hlam (fun m ↦ ξ m ω)
    (by omega : 1 ≤ I + 1) hzBar).1, ?_⟩
  have hgap := pss_expected_gap_bound_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas
    hξ_indep hξ_map hint_F1
  have hY_meas := measurable_pssIterateY prob zBar α hlam hξ_meas (I + 1)
  have hY_mem : ∀ ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hzBar hα0.le hα1.le hlam _ (I + 1)).2
  have hhY := integrable_h_pssIterateY prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hW_int := integrable_proxObj_of_mem_domH prob hzBar hlam hY_meas hY_mem hhY
  have hU_int := integrable_pssUpperSeq prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    hint_F1 (I + 1)
  have hL_int := integrable_pssModelProx_pssIterateX prob hzBar hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map (by omega : 1 ≤ I + 1)
  rw [integral_sub hW_int hL_int]
  rw [show (fun ω ↦ pssGap prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) =
      fun ω ↦ pssUpperSeq prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
        pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) from
      funext fun _ ↦ pssGap_def prob zBar α lam _ (I + 1),
    integral_sub hU_int hL_int, ← ppmTolM_def] at hgap
  have h1 := hbasic.1
  linarith

/-- Translation of PSS model and expected optimality gap bounds into outer SPPM notation
(Lemma 4.2). -/
theorem ppm_translate_relations {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) x ∂ℙ ≤ prob.compositeObj x) ∧
    (∀ ω, IsMinOn (pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) prob.domH
      (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) ∧
    (∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) ∂ℙ ≤ ppmTol prob α lam I) := by
  rw [ppmTol_eq_ppmTolM]
  exact ppm_translate_relations_of_stepsize prob hzBar hα0 hα1 hlam hI hI htau hξ_meas
    hξ_indep hξ_map hint_F1

private lemma pssIterates_meas_mem {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (K : ℕ) :
    Measurable (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) K) ∧
      (∀ ω, pssIterateX prob zBar α lam (fun m ↦ ξ m ω) K ∈ prob.domH) ∧
      Measurable (fun ω ↦ pssIterateY prob zBar α lam (fun m ↦ ξ m ω) K) ∧
      (∀ ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) K ∈ prob.domH) :=
  ⟨measurable_pssIterateX prob zBar α hlam hξ_meas K,
    fun _ ↦ (pssIterate_mem prob hzBar hα0.le hα1.le hlam _ K).1,
    measurable_pssIterateY prob zBar α hlam hξ_meas K,
    fun _ ↦ (pssIterate_mem prob hzBar hα0.le hα1.le hlam _ K).2⟩

/-- Approximate subgradient inequality and expected linearization error bound
(Lemma 4.3), decoupled in
`(M, I)`. -/
theorem ppm_error_bounds_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, (prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
          x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
        ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) ∂ℙ ≤ prob.compositeObj x) ∧
    (∫ ω, ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ∂ℙ ≤
      ppmTolM prob α lam M I - (1 / (2 * lam)) *
        ∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ) := by
  have htrans := ppm_translate_relations_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas
    hξ_indep hξ_map hint_F1
  obtain ⟨hXk_meas, hXk_mem, hYk_meas, hYk_mem⟩ :=
    pssIterates_meas_mem prob hzBar hα0 hα1 hlam hξ_meas (I + 1)
  have hhXk := integrable_h_pssIterateX prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hΓz_int := integrable_pssModel_comp prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    hXk_meas hXk_mem hhXk (by omega : 1 ≤ I + 1)
  have hη_int := integrable_ppmLinError prob hzBar hα0.le hα1.le hlam I hξ_meas hξ_indep hξ_map
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have halg : ∀ ω,
        prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
          ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
            x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
          ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) =
          pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
            (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
            ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
              x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ := by
      intro ω
      rw [ppmLinError_def]
      have hsplit : x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) =
          (x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
            (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
              pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) := by abel
      rw [hsplit, inner_add_right]
      ring
    have hpt : ∀ ω,
        prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
          ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
            x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
          ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ≤
          pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) x := fun ω ↦ by
      rw [halg ω]
      exact pssModel_subgrad_ineq prob hzBar hα0.le hα1.le hlam (fun m ↦ ξ m ω)
        (by omega : 1 ≤ I + 1) hx
    have hΓx_int := integrable_pssModel prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
      hx (by omega : 1 ≤ I + 1)
    have hD := prob.D_pos
    have hip_int := integrable_inner_sub_of_bound prob (ℙ :=
      ℙ) (by positivity : 0 ≤ (1 / lam) * prob.D)
      (measurable_ppmSubgrad_pssIterateX prob zBar α hlam hξ_meas (I + 1))
      (fun ω ↦ norm_ppmSubgrad_le prob hzBar (hXk_mem ω) hlam)
      measurable_const (fun _ ↦ hx) hXk_meas hXk_mem
    have hlhs_int : Integrable (fun ω ↦
        prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
          ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
            x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
          ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) ℙ := by
      rw [funext halg]
      exact hΓz_int.add hip_int
    exact (integral_mono hlhs_int hΓx_int hpt).trans (htrans.1 x hx)
  · have hpt_eq : ∀ ω,
        ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) +
          (1 / (2 * lam)) * ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 =
        prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
          pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
            (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) := by
      intro ω
      set wK := pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
      set zK := pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
      have hsplit : wK - zBar = (wK - zK) + (zK - zBar) := by abel
      rw [ppmLinError_def, CompositeObjective.proxObj_apply, pssModelProx_def]
      change prob.compositeObj wK -
          pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) zK -
          ⟪ppmSubgrad lam zBar zK, wK - zK⟫_ℝ +
          (1 / (2 * lam)) * ‖wK - zK‖ ^ 2 =
        prob.compositeObj wK + (1 / (2 * lam)) * ‖wK - zBar‖ ^ 2 -
          (pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) zK +
            (1 / (2 * lam)) * ‖zK - zBar‖ ^ 2)
      rw [ppmSubgrad_inner_eq, hsplit, norm_add_sq_real, real_inner_comm (zK - zBar) (wK - zK)]
      field_simp
      ring
    have hnorm_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ :=
      ℙ) hYk_meas hYk_mem hXk_meas hXk_mem
    have h3 := htrans.2.2
    rw [← funext hpt_eq, integral_add hη_int (hnorm_int.const_mul (1 / (2 * lam))),
      integral_const_mul] at h3
    linarith

/-- Approximate subgradient inequality and expected linearization error bound
(Lemma 4.3). -/
theorem ppm_error_bounds {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, (prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
        ⟪ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)),
          x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
        ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) ∂ℙ ≤ prob.compositeObj x) ∧
    (∫ ω, ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ∂ℙ ≤
      ppmTol prob α lam I - (1 / (2 * lam)) *
        ∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ) := by
  rw [ppmTol_eq_ppmTolM]
  exact ppm_error_bounds_of_stepsize prob hzBar hα0 hα1 hlam hI hI htau hξ_meas hξ_indep
    hξ_map hint_F1

/-- Upper and lower expectation bounds for the auxiliary quadratic surrogate `q_k`
(Lemma 4.4), decoupled in `(M, I)`:
(a) `\mathbb{E}[q_k(x)] \le \phi(x) + \mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`;
(b) `\mathbb{E}[q_k(z_k)] \ge \mathbb{E}[\Gamma_k(z_k)] + (\frac{1}{2\lambda} + \frac{\mu}{4})
\mathbb{E}[\|z_k - w_k\|^2] - \varepsilon(M, I)`. -/
theorem ppm_auxQuad_bounds_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ ≤
        prob.compositeObj x + ppmGradIterateCov prob zBar α lam I ξ ℙ) ∧
    (∫ ω, pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ +
      (1 / (2 * lam) + prob.μ / 4) *
        ∫ ω, ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ -
      ppmTolM prob α lam M I ≤
      ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) := by
  have herr := ppm_error_bounds_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas hξ_indep
    hξ_map hint_F1
  obtain ⟨hXk_meas, hXk_mem, hYk_meas, hYk_mem⟩ :=
    pssIterates_meas_mem prob hzBar hα0 hα1 hlam hξ_meas (I + 1)
  have hhXk := integrable_h_pssIterateX prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hΓz_int := integrable_pssModel_comp prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    hXk_meas hXk_mem hhXk (by omega : 1 ≤ I + 1)
  have hw_int := integrable_compositeObj_pssIterateY prob hzBar hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map (I + 1)
  have hη_int := integrable_ppmLinError prob hzBar hα0.le hα1.le hlam I hξ_meas hξ_indep hξ_map
  have hv_int := integrable_ppmSubgrad_pssIterateX prob (ℙ := ℙ) hzBar hα0.le hα1.le hlam
    hξ_meas (I + 1)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · set vK : Ω₀ → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ ppmSubgrad lam zBar (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))
    set vBar : EuclideanSpace ℝ (Fin d) := ∫ ω, vK ω ∂ℙ
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ prob.compositeObj y - ⟪vBar, y⟫_ℝ
    have hψ_lsc : LowerSemicontinuousOn ψ prob.domH := by
      rw [show ψ = fun y ↦ prob.compositeObj y + (-⟪vBar, y⟫_ℝ) from
        funext fun y ↦ sub_eq_add_neg _ _]
      exact prob.compositeObj_lsc.add
        (continuous_const.inner continuous_id).neg.continuousOn.lowerSemicontinuousOn
    obtain ⟨yBar, hyBar, hyBar_min⟩ :=
      hψ_lsc.exists_isMinOn prob.domH_nonempty prob.domH_compact
    have hψ_sc : StrongConvexOn prob.domH prob.μ (fun y ↦ prob.f y - ⟪vBar, y⟫_ℝ) := by
      refine ⟨prob.domH_convex, fun u hu v hv a b ha hb hab ↦ ?_⟩
      have h1 := prob.f_strongConvex.2 hu hv ha hb hab
      simp only [inner_add_right, inner_smul_right, smul_eq_mul] at h1 ⊢
      linarith
    have hψ_min' : IsMinOn (fun z ↦ (prob.f z - ⟪vBar, z⟫_ℝ) + prob.h z) prob.domH yBar := by
      intro z hz
      have h1 := hyBar_min hz
      simp only [Set.mem_ofPred_eq, ψ, CompositeObjective.compositeObj_apply] at h1 ⊢
      linarith
    have hquad_u : ∀ z ∈ prob.domH,
        prob.compositeObj yBar + ⟪vBar, z - yBar⟫_ℝ + (prob.μ / 2) * ‖z - yBar‖ ^ 2 ≤
          prob.compositeObj z := by
      intro z hz
      have hg := CompositeObjective.strongConvex_isMinOn_quadratic_le hψ_sc prob.h_convex
        hyBar hz hψ_min'
      simp only [CompositeObjective.compositeObj_apply, inner_sub_right] at hg ⊢
      linarith
    have hv_const_int : ∀ u : EuclideanSpace ℝ (Fin d),
        ∫ ω, ⟪vK ω, u⟫_ℝ ∂ℙ = ⟪vBar, u⟫_ℝ := by
      intro u
      have hcomm := (innerSL ℝ u).integral_comp_comm hv_int
      simp only [innerSL_apply_apply] at hcomm
      calc
        ∫ ω, ⟪vK ω, u⟫_ℝ ∂ℙ
          = ∫ ω, ⟪u, vK ω⟫_ℝ ∂ℙ := integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_comm _ _)
        _ = ⟪u, vBar⟫_ℝ := hcomm
        _ = ⟪vBar, u⟫_ℝ := real_inner_comm _ _
    have hint_vK_const : ∀ u : EuclideanSpace ℝ (Fin d),
        Integrable (fun ω ↦ ⟪vK ω, u⟫_ℝ) ℙ := by
      intro u
      rw [show (fun ω ↦ ⟪vK ω, u⟫_ℝ) = fun ω ↦ (innerSL ℝ u) (vK ω) from
        funext fun ω ↦ by simp only [innerSL_apply_apply]; exact real_inner_comm _ _]
      exact (innerSL ℝ u).integrable_comp hv_int
    have hvw_int := integrable_ppmSubgrad_inner prob (ℙ := ℙ) hzBar hα0.le hα1.le hlam hξ_meas
      hYk_meas hYk_mem (I + 1)
    have hdist_w_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ :=
      ℙ) hYk_meas hYk_mem measurable_const
      (fun _ ↦ hyBar)
    have hvBar_w_int : Integrable (fun ω ↦
        ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar⟫_ℝ) ℙ :=
      integrable_inner_sub_of_bound prob (ℙ := ℙ) (norm_nonneg vBar) measurable_const
        (fun _ ↦ le_rfl) hYk_meas hYk_mem measurable_const (fun _ ↦ hyBar)
    have hlin_yBar := herr.1 yBar hyBar
    have hlin_yBar_exp :
        (∫ ω, prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) +
          ⟪vBar, yBar⟫_ℝ - (∫ ω, ⟪vK ω,
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ) -
          (∫ ω, ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ∂ℙ) ≤
        prob.compositeObj yBar := by
      have h1 := integral_sub (hw_int.add ((hint_vK_const yBar).sub hvw_int)) hη_int
      have h2 := integral_add hw_int ((hint_vK_const yBar).sub hvw_int)
      have h3 := integral_sub (hint_vK_const yBar) hvw_int
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [show (fun ω ↦
            prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
              ⟪vK ω, yBar - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
              ppmLinError prob zBar α lam I (fun m ↦ ξ m ω)) =
          fun ω ↦ (prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
            (⟪vK ω, yBar⟫_ℝ -
              ⟪vK ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ)) -
            ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) from
        funext fun _ ↦ by rw [inner_sub_right], h1, h2, h3, hv_const_int yBar] at hlin_yBar
      linarith [hlin_yBar]
    have hmono_w := integral_mono
      (((integrable_const (prob.compositeObj yBar)).add hvBar_w_int).add
        (hdist_w_int.const_mul (prob.μ / 2)))
      hw_int (fun ω ↦ hquad_u _ (hYk_mem ω))
    have hw_exp_ge :
        prob.compositeObj yBar +
          (∫ ω, ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar⟫_ℝ ∂ℙ) +
          (prob.μ / 2) * ∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar‖ ^ 2 ∂ℙ ≤
        ∫ ω, prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ := by
      have h1 := integral_add ((integrable_const (prob.compositeObj yBar)).add hvBar_w_int)
        (hdist_w_int.const_mul (prob.μ / 2))
      dsimp only [Pi.add_apply] at h1 hmono_w
      rw [h1, integral_add (integrable_const (prob.compositeObj yBar)) hvBar_w_int,
        integral_const_mul] at hmono_w
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        at hmono_w
      exact hmono_w
    have hcov_eq :
        ppmGradIterateCov prob zBar α lam I ξ ℙ =
          (∫ ω, ⟪vK ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ) -
            (∫ ω, ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar⟫_ℝ ∂ℙ) -
            ⟪vBar, yBar⟫_ℝ := by
      rw [ppmGradIterateCov_def]
      change ∫ ω, ⟪vK ω - vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ = _
      have hvBar_w_int0 : Integrable (fun ω ↦
          ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) ℙ := by
        rw [show (fun ω ↦ ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) =
            fun ω ↦ ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar⟫_ℝ +
              ⟪vBar, yBar⟫_ℝ from funext fun ω ↦ by rw [inner_sub_right]; ring]
        exact hvBar_w_int.add (integrable_const _)
      rw [show (fun ω ↦ ⟪vK ω - vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) =
            fun ω ↦ ⟪vK ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
              ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ from
          funext fun ω ↦ inner_sub_left _ _ _,
        integral_sub hvw_int hvBar_w_int0,
        show (fun ω ↦ ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar⟫_ℝ) =
            fun ω ↦ ⟪vBar, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ -
              ⟪vBar, yBar⟫_ℝ from funext fun ω ↦ inner_sub_right _ _ _,
        integral_sub hvBar_w_int0 (integrable_const _)]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    have hvar_w_bound :
        (prob.μ / 2) * ∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar‖ ^ 2 ∂ℙ ≤
          (∫ ω, ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ∂ℙ) +
            ppmGradIterateCov prob zBar α lam I ξ ℙ := by
      linarith [hlin_yBar_exp, hw_exp_ge, hcov_eq]
    have hpt_par : ∀ ω,
        (prob.μ / 4) * ‖x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
          (prob.μ / 2) * ‖x - yBar‖ ^ 2 +
            (prob.μ / 2) * ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar‖ ^ 2 := by
      intro ω
      set wK := pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
      have hμ := prob.mu_pos
      have hcs : -⟪x - yBar, wK - yBar⟫_ℝ ≤ ‖x - yBar‖ * ‖wK - yBar‖ := by
        linarith [neg_le_of_abs_le (abs_real_inner_le_norm (x - yBar) (wK - yBar))]
      have hsq_sum : ‖x - wK‖ ^ 2 ≤ 2 * ‖x - yBar‖ ^ 2 + 2 * ‖wK - yBar‖ ^ 2 := by
        rw [show x - wK = (x - yBar) - (wK - yBar) by abel, norm_sub_sq_real]
        nlinarith [sq_nonneg (‖x - yBar‖ - ‖wK - yBar‖)]
      nlinarith
    have hxw_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ := ℙ) measurable_const (fun _ ↦ hx)
      hYk_meas hYk_mem
    have hquad_exp :
        (prob.μ / 4) * ∫ ω, ‖x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ ≤
          (prob.μ / 2) * ‖x - yBar‖ ^ 2 +
            (prob.μ / 2) *
              ∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - yBar‖ ^ 2 ∂ℙ := by
      have hmono := integral_mono (hxw_int.const_mul (prob.μ / 4))
        ((integrable_const ((prob.μ / 2) * ‖x - yBar‖ ^ 2)).add
          (hdist_w_int.const_mul (prob.μ / 2))) hpt_par
      dsimp only [Pi.add_apply] at hmono
      rw [integral_const_mul, integral_add (integrable_const ((prob.μ / 2) * ‖x - yBar‖ ^ 2))
        (hdist_w_int.const_mul (prob.μ / 2))] at hmono
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        at hmono
      rw [integral_const_mul] at hmono
      exact hmono
    have hq_exp :
        ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ =
          (∫ ω, prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) +
            ⟪vBar, x⟫_ℝ - (∫ ω, ⟪vK ω,
              pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ) +
            (prob.μ / 4) * ∫ ω, ‖x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ -
            2 * ∫ ω, ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) ∂ℙ := by
      have heq : (fun ω ↦ ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x) =
          fun ω ↦ (prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
            (⟪vK ω, x⟫_ℝ - ⟪vK ω, pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ) +
            (prob.μ / 4) * ‖x - pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) -
            2 * ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) :=
        funext fun ω ↦ by rw [ppmAuxQuad_def, inner_sub_right]
      have h1 := integral_sub
        ((hw_int.add ((hint_vK_const x).sub hvw_int)).add (hxw_int.const_mul (prob.μ / 4)))
        (hη_int.const_mul 2)
      have h2 := integral_add (hw_int.add ((hint_vK_const x).sub hvw_int))
        (hxw_int.const_mul (prob.μ / 4))
      have h3 := integral_add hw_int ((hint_vK_const x).sub hvw_int)
      have h4 := integral_sub (hint_vK_const x) hvw_int
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
      rw [heq, h1, h2, h3, h4, integral_const_mul, integral_const_mul, hv_const_int x]
      ring
    have hux := hquad_u x hx
    rw [inner_sub_right] at hux
    linarith [hq_exp, hlin_yBar_exp, hux, hquad_exp, hvar_w_bound]
  · have hpt_eq : ∀ ω,
        ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) =
        pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
        (prob.μ / 4) * ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 -
        ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) := by
      intro ω
      rw [ppmAuxQuad_def, ppmLinError_def]
      set zK := pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
      set wK := pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
      have hneg : ⟪ppmSubgrad lam zBar zK, zK - wK⟫_ℝ =
          -⟪ppmSubgrad lam zBar zK, wK - zK⟫_ℝ := by
        rw [show zK - wK = -(wK - zK) by abel, inner_neg_right]
      change prob.compositeObj wK + ⟪ppmSubgrad lam zBar zK, zK - wK⟫_ℝ +
          (prob.μ / 4) * ‖zK - wK‖ ^ 2 -
          2 * (prob.compositeObj wK - pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) zK -
            ⟪ppmSubgrad lam zBar zK, wK - zK⟫_ℝ) =
        pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) zK +
          (prob.μ / 4) * ‖zK - wK‖ ^ 2 -
          (prob.compositeObj wK - pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1) zK -
            ⟪ppmSubgrad lam zBar zK, wK - zK⟫_ℝ)
      rw [hneg]
      ring
    have hnorm_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ :=
      ℙ) hXk_meas hXk_mem hYk_meas hYk_mem
    have hnorm_symm :
        (∫ ω, ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ) =
        ∫ ω, ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [norm_sub_rev])
    have h1 := integral_sub (hΓz_int.add (hnorm_int.const_mul (prob.μ / 4))) hη_int
    have h2 := integral_add hΓz_int (hnorm_int.const_mul (prob.μ / 4))
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    rw [funext hpt_eq, h1, h2, integral_const_mul]
    have hη_bound := herr.2
    rw [hnorm_symm] at hη_bound
    linarith

/-- Upper and lower expectation bounds for the auxiliary quadratic surrogate `q_k`
(Lemma 4.4):
(a) `\mathbb{E}[q_k(x)] \le \phi(x) + \mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`;
(b) `\mathbb{E}[q_k(z_k)] \ge \mathbb{E}[\Gamma_k(z_k)] + (\frac{1}{2\lambda} + \frac{\mu}{4})
\mathbb{E}[\|z_k - w_k\|^2] - \varepsilon_k`. -/
theorem ppm_auxQuad_bounds {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ x ∈ prob.domH,
      ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ ≤
        prob.compositeObj x + ppmGradIterateCov prob zBar α lam I ξ ℙ) ∧
    (∫ ω, pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ +
      (1 / (2 * lam) + prob.μ / 4) *
        ∫ ω, ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
          pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ -
      ppmTol prob α lam I ≤
      ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) := by
  rw [ppmTol_eq_ppmTolM]
  exact ppm_auxQuad_bounds_of_stepsize prob hzBar hα0 hα1 hlam hI hI htau hξ_meas hξ_indep
    hξ_map hint_F1

/-- Literal Lemma 4.4(a) when
`\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle] \le 0`, decoupled in `(M, I)`. -/
theorem ppm_auxQuad_bounds_of_stepsize_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ ≤ prob.compositeObj x := by
  have h := (ppm_auxQuad_bounds_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas hξ_indep
    hξ_map hint_F1).1 x hx
  linarith

/-- Literal Lemma 4.4(a) when `\mathbb{E}[\langle v_k - \mathbb{E}[v_k],
w_k \rangle] \le 0`. -/
theorem ppm_auxQuad_bounds_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ ≤ prob.compositeObj x :=
  ppm_auxQuad_bounds_of_stepsize_of_cov_nonpos prob hzBar hα0 hα1 hlam hI hI htau hξ_meas
    hξ_indep hξ_map hint_F1 hcov hx

/-- Expected proximal subproblem bound (Lemma 4.5), decoupled in `(M, I)`:
for every `x \in \mathrm{dom}\, h`, `\mathbb{E}[\phi^\lambda(w_k) - \phi^\lambda(x) +
\frac{1+\lambda\mu}{\lambda(2+\lambda\mu)}\|x - z_k\|^2] \le 2\varepsilon(M, I) +
\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`. -/
theorem ppm_expected_subproblem_bound_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      prob.proxObj lam zBar x +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ∂ℙ ≤
      2 * ppmTolM prob α lam M I + ppmGradIterateCov prob zBar α lam I ξ ℙ := by
  have htrans := ppm_translate_relations_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas
    hξ_indep hξ_map hint_F1
  have hqk := ppm_auxQuad_bounds_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas hξ_indep
    hξ_map hint_F1
  obtain ⟨hXk_meas, hXk_mem, hYk_meas, hYk_mem⟩ :=
    pssIterates_meas_mem prob hzBar hα0 hα1 hlam hξ_meas (I + 1)
  have hhXk := integrable_h_pssIterateX prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hhYk := integrable_h_pssIterateY prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hΓz_int := integrable_pssModel_comp prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    hXk_meas hXk_mem hhXk (by omega : 1 ≤ I + 1)
  have hW_int := integrable_proxObj_of_mem_domH prob hzBar hlam hYk_meas hYk_mem hhYk
  have hL_int := integrable_pssModelProx_pssIterateX prob hzBar hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map (by omega : 1 ≤ I + 1)
  have hqx_int := integrable_ppmAuxQuad_comp prob hzBar hα0.le hα1.le hlam I hξ_meas hξ_indep
    hξ_map measurable_const (fun _ ↦ hx)
  have hqz_int := integrable_ppmAuxQuad_comp prob hzBar hα0.le hα1.le hlam I hξ_meas hξ_indep
    hξ_map hXk_meas hXk_mem
  have hxz_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ := ℙ) measurable_const (fun _ ↦ hx)
    hXk_meas hXk_mem
  have hzw_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ := ℙ) hXk_meas hXk_mem hYk_meas hYk_mem
  have hq_zBar_int := integrable_quad_of_mem_domH prob (ℙ := ℙ) hzBar hlam hXk_meas hXk_mem
  have hip_zw_int := integrable_inner_sub_of_bound prob (ℙ :=
    ℙ) prob.D_pos.le (hXk_meas.sub hYk_meas)
    (fun ω ↦ prob.domH_diam _ (hXk_mem ω) _ (hYk_mem ω))
    measurable_const (fun _ ↦ hx) hXk_meas hXk_mem
  have hid_pt : ∀ ω,
      ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x +
        (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 -
        (1 / (2 * lam) + prob.μ / 4) *
          ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 =
      ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
        (1 / (2 * lam)) *
          ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - zBar‖ ^ 2 +
        (prob.μ / 2) *
          ⟪pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1),
            x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ := by
    intro ω
    set zK := pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
    set wK := pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
    rw [ppmAuxQuad_def, ppmAuxQuad_def]
    change prob.compositeObj wK + ⟪ppmSubgrad lam zBar zK, x - wK⟫_ℝ +
        (prob.μ / 4) * ‖x - wK‖ ^ 2 - 2 * ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) +
        (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 - (1 / (2 * lam) + prob.μ / 4) * ‖x - zK‖ ^ 2 =
      prob.compositeObj wK + ⟪ppmSubgrad lam zBar zK, zK - wK⟫_ℝ +
        (prob.μ / 4) * ‖zK - wK‖ ^ 2 - 2 * ppmLinError prob zBar α lam I (fun m ↦ ξ m ω) +
        (1 / (2 * lam)) * ‖zK - zBar‖ ^ 2 + (prob.μ / 2) * ⟪zK - wK, x - zK⟫_ℝ
    rw [show x - wK = (x - zK) + (zK - wK) by abel, inner_add_right, ppmSubgrad_inner_eq,
      norm_add_sq_real, show x - zBar = (x - zK) + (zK - zBar) by abel, norm_add_sq_real,
      real_inner_comm (x - zK) (zK - wK), real_inner_comm (x - zK) (zK - zBar)]
    field_simp
    ring
  have hμ := prob.mu_pos
  have hamgm_pt : ∀ ω,
      -(lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ))) *
          ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
        (1 / (2 * lam) + prob.μ / 4) *
          ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 +
        (prob.μ / 2) *
          ⟪pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1),
            x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ := by
    intro ω
    set zK := pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
    set wK := pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
    set A := ‖zK - wK‖
    set B := ‖x - zK‖
    have hsq : 0 ≤ ((2 + lam * prob.μ) * A - lam * prob.μ * B) ^ 2 /
        (4 * lam * (2 + lam * prob.μ)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hexp : ((2 + lam * prob.μ) * A - lam * prob.μ * B) ^ 2 /
        (4 * lam * (2 + lam * prob.μ)) =
        (1 / (2 * lam) + prob.μ / 4) * A ^ 2 - (prob.μ / 2) * (A * B) +
          (lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ))) * B ^ 2 := by
      field_simp
      ring
    have hcs : -(A * B) ≤ ⟪zK - wK, x - zK⟫_ℝ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm (zK - wK) (x - zK))]
    nlinarith
  have hid_exp :
      (∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω) x ∂ℙ) +
        (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 -
        (1 / (2 * lam) + prob.μ / 4) *
          ∫ ω, ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ =
      (∫ ω, ppmAuxQuad prob zBar α lam I (fun m ↦ ξ m ω)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) +
        (∫ ω, (1 / (2 * lam)) *
          ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - zBar‖ ^ 2 ∂ℙ) +
        (prob.μ / 2) *
          ∫ ω, ⟪pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1),
            x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ := by
    have hlhs := integral_sub
      (hqx_int.add (integrable_const ((1 / (2 * lam)) * ‖x - zBar‖ ^ 2)))
      (hxz_int.const_mul (1 / (2 * lam) + prob.μ / 4))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hlhs
    rw [integral_add hqx_int (integrable_const ((1 / (2 * lam)) * ‖x - zBar‖ ^ 2))] at hlhs
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hlhs
    rw [integral_const_mul] at hlhs
    have hrhs := integral_add (hqz_int.add hq_zBar_int) (hip_zw_int.const_mul (prob.μ / 2))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hrhs
    rw [integral_add hqz_int hq_zBar_int, integral_const_mul (μ := ℙ) (prob.μ / 2)] at hrhs
    rw [← hlhs, funext hid_pt, hrhs]
  have hamgm_exp :
      -(lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ))) *
          ∫ ω, ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ ≤
        (1 / (2 * lam) + prob.μ / 4) *
          ∫ ω, ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ +
        (prob.μ / 2) *
          ∫ ω, ⟪pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) -
            pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1),
            x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)⟫_ℝ ∂ℙ := by
    have hmono := integral_mono
      (hxz_int.const_mul (-(lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ)))))
      ((hzw_int.const_mul (1 / (2 * lam) + prob.μ / 4)).add
        (hip_zw_int.const_mul (prob.μ / 2)))
      hamgm_pt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hzw_int.const_mul (1 / (2 * lam) + prob.μ / 4))
      (hip_zw_int.const_mul (prob.μ / 2)), integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hL_split :
      ∫ ω, pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ =
      (∫ ω, pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
          (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) +
        ∫ ω, (1 / (2 * lam)) *
          ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - zBar‖ ^ 2 ∂ℙ := by
    rw [show (fun ω ↦ pssModelProx prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
        (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) =
        fun ω ↦ pssModel prob zBar α lam (fun m ↦ ξ m ω) (I + 1)
            (pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
          (1 / (2 * lam)) *
            ‖pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - zBar‖ ^ 2 from
      funext fun ω ↦ pssModelProx_def prob zBar α lam _ (I + 1) _,
      integral_add hΓz_int hq_zBar_int]
  have hW_sub := htrans.2.2
  rw [integral_sub hW_int hL_int, hL_split] at hW_sub
  have hcoeff :
      (1 / (2 * lam) + prob.μ / 4) - lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ)) =
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) := by
    field_simp
    ring
  have hgoal_eq :
      ∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        prob.proxObj lam zBar x +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ∂ℙ =
      (∫ ω, prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) ∂ℙ) -
        (prob.compositeObj x + (1 / (2 * lam)) * ‖x - zBar‖ ^ 2) +
        ((1 / (2 * lam) + prob.μ / 4) - lam * prob.μ ^ 2 / (4 * (2 + lam * prob.μ))) *
          ∫ ω, ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ∂ℙ := by
    have hadd1 := integral_add (hW_int.sub (integrable_const (prob.proxObj lam zBar x)))
      (hxz_int.const_mul ((1 + lam * prob.μ) / (lam * (2 + lam * prob.μ))))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1
    rw [hadd1, integral_sub hW_int (integrable_const (prob.proxObj lam zBar x)),
      integral_const_mul, hcoeff, CompositeObjective.proxObj_apply]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hgoal_eq]
  have hqxa := hqk.1 x hx
  have hqzb := hqk.2
  linarith [hid_exp, hamgm_exp, hW_sub, hqxa, hqzb]

/-- Expected proximal subproblem bound (Lemma 4.5): for every
`x \in \mathrm{dom}\, h`, `\mathbb{E}[\phi^\lambda(w_k) - \phi^\lambda(x) +
\frac{1+\lambda\mu}{\lambda(2+\lambda\mu)}\|x - z_k\|^2] \le 2\varepsilon_k +
\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`. -/
theorem ppm_expected_subproblem_bound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      prob.proxObj lam zBar x +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ∂ℙ ≤
      2 * ppmTol prob α lam I + ppmGradIterateCov prob zBar α lam I ξ ℙ := by
  rw [ppmTol_eq_ppmTolM]
  exact ppm_expected_subproblem_bound_of_stepsize prob hzBar hα0 hα1 hlam hI hI htau hξ_meas
    hξ_indep hξ_map hint_F1 hx

/-- Literal Lemma 4.5 when
`\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle] \le 0`, decoupled in `(M, I)`. -/
theorem ppm_expected_subproblem_bound_of_stepsize_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      prob.proxObj lam zBar x +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ∂ℙ ≤
      2 * ppmTolM prob α lam M I := by
  have h := ppm_expected_subproblem_bound_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas
    hξ_indep hξ_map hint_F1 hx
  linarith

/-- Literal Lemma 4.5 when
`\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle] \le 0`. -/
theorem ppm_expected_subproblem_bound_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    ∫ ω, (prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      prob.proxObj lam zBar x +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖x - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) ∂ℙ ≤
      2 * ppmTol prob α lam I := by
  rw [ppmTol_eq_ppmTolM]
  exact ppm_expected_subproblem_bound_of_stepsize_of_cov_nonpos prob hzBar hα0 hα1 hlam hI hI htau
    hξ_meas hξ_indep hξ_map hint_F1 hcov hx

/-- Constant-probability (`\ge 3/4`) proximal suboptimality and iterate proximity guarantee for
Step 1 of SPPM (Proposition 4.1), decoupled in
`(M, I)`. -/
theorem ppm_step1_low_prob_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (3 / 4 : ℝ) ≤ ℙ.real {ω |
      prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        prob.proxObj lam zBar (prob.proxPoint lam zBar) +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖prob.proxPoint lam zBar - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
        8 * ppmTolM prob α lam M I + 4 * ppmGradIterateCov prob zBar α lam I ξ ℙ} := by
  let zHat := prob.proxPoint lam zBar
  have hzHat : zHat ∈ prob.domH := prob.proxPoint_mem hlam zBar
  have hzHat_min : IsMinOn (prob.proxObj lam zBar) prob.domH zHat :=
    prob.proxPoint_isMinOn hlam zBar
  have hexp := ppm_expected_subproblem_bound_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas
    hξ_indep hξ_map hint_F1 hzHat
  let Y : Ω₀ → ℝ := fun ω ↦
    prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
      prob.proxObj lam zBar zHat +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖zHat - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2
  have hμ := prob.mu_pos
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
    have hobj_ge := isMinOn_iff.mp hzHat_min _
      (pssIterate_mem prob hzBar hα0.le hα1.le hlam (fun m ↦ ξ m ω) (I + 1)).2
    have hq_nn : 0 ≤ (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
        ‖zHat - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 := by positivity
    dsimp only [Y]
    linarith
  obtain ⟨hXk_meas, hXk_mem, hYk_meas, hYk_mem⟩ :=
    pssIterates_meas_mem prob hzBar hα0 hα1 hlam hξ_meas (I + 1)
  have hhYk := integrable_h_pssIterateY prob hzBar hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
    (I + 1)
  have hW_int := integrable_proxObj_of_mem_domH prob hzBar hlam hYk_meas hYk_mem hhYk
  have hxz_meas : Measurable (fun ω ↦
      ‖zHat - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2) :=
    (measurable_const.sub hXk_meas).norm.pow_const 2
  have hxz_int := integrable_sq_norm_sub_of_mem_domH prob (ℙ := ℙ) measurable_const (fun _ ↦ hzHat)
    hXk_meas hXk_mem
  have hY_meas : Measurable Y := by
    have hW_meas : Measurable (fun ω ↦
        prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) := by
      rw [show (fun ω ↦
            prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1))) =
          fun ω ↦ prob.compositeObj (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) +
            (1 / (2 * lam)) *
              ‖pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1) - zBar‖ ^ 2 from
        funext fun _ ↦ prob.proxObj_apply lam zBar _]
      exact (prob.measurable_compositeObj_comp hYk_meas hYk_mem).add
        (measurable_const.mul ((hYk_meas.sub measurable_const).norm.pow_const 2))
    exact (hW_meas.sub measurable_const).add (measurable_const.mul hxz_meas)
  have hY_int : Integrable Y ℙ :=
    (hW_int.sub (integrable_const _)).add
      (hxz_int.const_mul ((1 + lam * prob.μ) / (lam * (2 + lam * prob.μ))))
  have hint_nonneg : 0 ≤ ∫ ω, Y ω ∂ℙ := integral_nonneg hY_nonneg
  set B : ℝ := 8 * ppmTolM prob α lam M I + 4 * ppmGradIterateCov prob zBar α lam I ξ ℙ
  have hmeas_gt : MeasurableSet {ω | B < Y ω} := measurableSet_lt measurable_const hY_meas
  have hcompl : {ω | Y ω ≤ B} = {ω | B < Y ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  by_cases hB_pos : 0 < B
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY_nonneg) hY_int B
    have hge_le : ℙ.real {ω | B ≤ Y ω} ≤ 1 / 4 := by
      have hmul : B * ℙ.real {ω | B ≤ Y ω} ≤ B * (1 / 4) := by
        have hB_eq : 2 * ppmTolM prob α lam M I + ppmGradIterateCov prob zBar α lam I ξ ℙ =
            B * (1 / 4) := by
          dsimp only [B]; ring
        linarith [hmarkov, hexp]
      exact (mul_le_mul_iff_of_pos_left hB_pos).mp hmul
    have hgt_le : ℙ.real {ω | B < Y ω} ≤ ℙ.real {ω | B ≤ Y ω} :=
      measureReal_mono fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)
    have hprob_compl : ℙ.real {ω | B < Y ω}ᶜ = 1 - ℙ.real {ω | B < Y ω} := by
      simp only [Measure.real, measure_compl hmeas_gt (measure_ne_top ℙ _), measure_univ]
      rw [ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    rw [hcompl, hprob_compl]
    linarith
  · push Not at hB_pos
    have hB_zero : B = 0 := by dsimp only [B] at hB_pos ⊢; linarith [hint_nonneg, hexp]
    have hint_zero : ∫ ω, Y ω ∂ℙ = 0 := by
      dsimp only [B] at hB_zero; linarith [hint_nonneg, hexp]
    have hae_zero : ∀ᵐ ω ∂ℙ, Y ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hY_nonneg) hY_int).mp hint_zero
    have hnull_gt : ℙ {ω | B < Y ω} = 0 := by
      rw [ae_iff] at hae_zero
      refine measure_mono_null (fun ω hω ↦ ?_) hae_zero
      have hgt : 0 < Y ω := by have := Set.mem_ofPred_eq.mp hω; linarith [hB_zero]
      exact Set.mem_ofPred_eq.mpr (ne_of_gt hgt)
    have hprob_one : ℙ.real {ω | Y ω ≤ B} = 1 := by
      rw [hcompl]
      simp [Measure.real, measure_compl hmeas_gt (measure_ne_top ℙ _), hnull_gt]
    change (3 / 4 : ℝ) ≤ ℙ.real {ω | Y ω ≤ B}
    linarith

/-- Constant-probability (`\ge 3/4`) proximal suboptimality and iterate proximity guarantee for
Step 1 of SPPM (Proposition 4.1). -/
theorem ppm_step1_low_prob {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    let zHat := prob.proxPoint lam zBar
    (3 / 4 : ℝ) ≤ ℙ.real {ω |
      prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        prob.proxObj lam zBar zHat +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖zHat - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
        8 * ppmTol prob α lam I + 4 * ppmGradIterateCov prob zBar α lam I ξ ℙ} := by
  intro zHat
  rw [ppmTol_eq_ppmTolM]
  exact ppm_step1_low_prob_of_stepsize prob hzBar hα0 hα1 hlam hI hI htau hξ_meas hξ_indep
    hξ_map hint_F1

/-- Literal Proposition 4.1 when
`\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle] \le 0`, decoupled in `(M, I)`. -/
theorem ppm_step1_low_prob_of_stepsize_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0) :
    (3 / 4 : ℝ) ≤ ℙ.real {ω |
      prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        prob.proxObj lam zBar (prob.proxPoint lam zBar) +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖prob.proxPoint lam zBar - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
        8 * ppmTolM prob α lam M I} := by
  refine (ppm_step1_low_prob_of_stepsize prob hzBar hα0 hα1 hlam hM hI htau hξ_meas hξ_indep
    hξ_map hint_F1).trans (measureReal_mono fun ω hω ↦ ?_)
  have hω' := Set.mem_ofPred_eq.mp hω
  exact Set.mem_ofPred_eq.mpr (by linarith)

/-- Literal Proposition 4.1 when
`\mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle] \le 0`. -/
theorem ppm_step1_low_prob_of_cov_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob zBar α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (hcov : ppmGradIterateCov prob zBar α lam I ξ ℙ ≤ 0) :
    let zHat := prob.proxPoint lam zBar
    (3 / 4 : ℝ) ≤ ℙ.real {ω |
      prob.proxObj lam zBar (pssIterateY prob zBar α lam (fun m ↦ ξ m ω) (I + 1)) -
        prob.proxObj lam zBar zHat +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖zHat - pssIterateX prob zBar α lam (fun m ↦ ξ m ω) (I + 1)‖ ^ 2 ≤
        8 * ppmTol prob α lam I} := by
  intro zHat
  rw [ppmTol_eq_ppmTolM]
  exact ppm_step1_low_prob_of_stepsize_of_cov_nonpos prob hzBar hα0 hα1 hlam hI hI htau hξ_meas
    hξ_indep hξ_map hint_F1 hcov

end PPM

end Papers.arxiv_2402_08992
