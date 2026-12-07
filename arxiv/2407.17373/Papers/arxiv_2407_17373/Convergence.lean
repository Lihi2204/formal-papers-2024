module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.PositiveMass
public import Papers.arxiv_2407_17373.Variance

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Global Convergence of Mean-Field Min-Max CBO (Theorem 3.4)

Proves the global exponential variance contraction and finite-time convergence to prescribed
accuracy $\varepsilon > 0$ for the mean-field McKean--Vlasov consensus-based min-max optimization
dynamics (Theorem 3.4 of Borghi--Huang--Qiu), combining the repaired variance evolution
inequality (Lemma 3.1), the inner and dynamic outer quantitative Laplace principles
(Propositions 3.1 and 3.2), and the repaired positive-mass propagation lower bound
(Proposition 3.3).

## Main declarations

- **Convergence constants and target radii**:
  - `Papers.«arxiv-2407.17373».c3Const`, `c3Const_def`, `c3Const_pos`
  - `Papers.«arxiv-2407.17373».convergenceHorizon`, `convergenceHorizon_def`,
    `convergenceHorizon_pos`, `mul_exp_convergenceHorizon`
  - `Papers.«arxiv-2407.17373».innerTargetQ`, `innerTargetQ_def`, `innerTargetQ_pos`,
    `innerTargetQ_le_half_EInf`
  - `Papers.«arxiv-2407.17373».outerTargetQ`, `outerTargetQ_def`, `outerTargetQ_pos`,
    `outerTargetQ_le_half_EInfStar`
- **Variance contraction and Theorem 3.4**:
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.variance_contraction_of_consensus_bound`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.global_convergence_of_thresholds`
  - `Papers.«arxiv-2407.17373».global_convergence_minmax_cbo`

## Source correspondence

- `theorem:main` (`CBO_for_MinMax_Problems.tex`, Theorem 3.4, lines 712--940):
  `c3Const`, `convergenceHorizon`, `innerTargetQ`, `outerTargetQ`,
  `IsMeanFieldCBO.variance_contraction_of_consensus_bound`,
  `IsMeanFieldCBO.global_convergence_of_thresholds`, `global_convergence_minmax_cbo`.

## Formalization notes

The proof incorporates the repaired $L^2$ consensus error term from Lemma 3.1 (`Variance.lean`)
and the uniform ball-control stopping condition for Proposition 3.3 (`PositiveMass.lean`) with no
additional external hypotheses for Theorem 3.4 itself.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2407_17373

/-! ### Convergence Constants and Target Radii -/

section Constants

/-- Dimensionless damping constant `c_3`:
`min ((2λ - σ²) / (16 (λ + σ²))) (√((2λ - σ²) / (16 σ²)))`. -/
@[expose] noncomputable def c3Const (lam sig : ℝ) : ℝ :=
  min ((2 * lam - sig ^ 2) / (16 * (lam + sig ^ 2)))
    (Real.sqrt ((2 * lam - sig ^ 2) / (16 * sig ^ 2)))

lemma c3Const_def (lam sig : ℝ) :
    c3Const lam sig =
      min ((2 * lam - sig ^ 2) / (16 * (lam + sig ^ 2)))
        (Real.sqrt ((2 * lam - sig ^ 2) / (16 * sig ^ 2))) := rfl

/-- Positivity of `c3Const` whenever `λ > 0`, `σ > 0`, and `2λ > σ²`. -/
theorem c3Const_pos {lam sig : ℝ} (hlam : 0 < lam) (hsig : 0 < sig)
    (hgap : sig ^ 2 < 2 * lam) : 0 < c3Const lam sig := by
  rw [c3Const_def]
  have h1 : 0 < (2 * lam - sig ^ 2) / (16 * (lam + sig ^ 2)) :=
    div_pos (sub_pos.mpr hgap) (by positivity)
  have h2 : 0 < Real.sqrt ((2 * lam - sig ^ 2) / (16 * sig ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hgap) (by positivity))
  exact lt_min h1 h2

/-- Target convergence time horizon `T_ε = 2 / (2λ - σ²) * log (V(0) / ε)`. -/
@[expose] noncomputable def convergenceHorizon (lam sig V0 ε : ℝ) : ℝ :=
  2 / (2 * lam - sig ^ 2) * Real.log (V0 / ε)

lemma convergenceHorizon_def (lam sig V0 ε : ℝ) :
    convergenceHorizon lam sig V0 ε = 2 / (2 * lam - sig ^ 2) * Real.log (V0 / ε) := rfl

/-- Positivity of `convergenceHorizon` when `2λ > σ²`, `ε > 0`, and `V0 ≥ 2ε`. -/
theorem convergenceHorizon_pos {lam sig V0 ε : ℝ} (hgap : sig ^ 2 < 2 * lam)
    (hε : 0 < ε) (hV0 : 2 * ε ≤ V0) : 0 < convergenceHorizon lam sig V0 ε := by
  rw [convergenceHorizon_def]
  have hdiv : 1 < V0 / ε := (one_lt_div hε).mpr (by linarith)
  exact mul_pos (div_pos two_pos (sub_pos.mpr hgap)) (Real.log_pos hdiv)

/-- Exact identity `V0 * exp (-(2λ - σ²) / 2 * T_ε) = ε`. -/
theorem mul_exp_convergenceHorizon {lam sig V0 ε : ℝ} (hgap : sig ^ 2 < 2 * lam)
    (hε : 0 < ε) (hV0 : 0 < V0) :
    V0 * Real.exp (-((2 * lam - sig ^ 2) / 2) * convergenceHorizon lam sig V0 ε) = ε := by
  have hne : 2 * lam - sig ^ 2 ≠ 0 := (sub_pos.mpr hgap).ne'
  have hexp : -((2 * lam - sig ^ 2) / 2) * convergenceHorizon lam sig V0 ε =
      Real.log (ε / V0) := by
    rw [convergenceHorizon_def, Real.log_div hε.ne' hV0.ne', Real.log_div hV0.ne' hε.ne']
    field_simp [hne]; ring
  rw [hexp, Real.exp_log (div_pos hε hV0), mul_div_cancel₀ ε hV0.ne']

/-- Inner Laplace accuracy parameter `q_1` depending on `α` through `C1` (independent of `β`). -/
@[expose] noncomputable def innerTargetQ (eta nu c3 ε C1 EInf : ℝ) : ℝ :=
  (1 / 2) * min ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu))
    (min ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) EInf)

lemma innerTargetQ_def (eta nu c3 ε C1 EInf : ℝ) :
    innerTargetQ eta nu c3 ε C1 EInf =
      (1 / 2) * min ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu))
        (min ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) EInf) := rfl

/-- Positivity of `innerTargetQ` under positive landscape and damping parameters. -/
theorem innerTargetQ_pos {eta nu c3 ε C1 EInf : ℝ}
    (heta : 0 < eta) (hc3 : 0 < c3) (hε : 0 < ε) (hC1 : 0 < C1) (hEInf : 0 < EInf) :
    0 < innerTargetQ eta nu c3 ε C1 EInf := by
  rw [innerTargetQ_def]
  have h1 : 0 < (eta * c3 * Real.sqrt ε / 2) ^ (1 / nu) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (by norm_num) (lt_min h1 (lt_min h2 hEInf))

/-- Upper bound `innerTargetQ ≤ EInf / 2`. -/
theorem innerTargetQ_le_half_EInf (eta nu c3 ε C1 EInf : ℝ) :
    innerTargetQ eta nu c3 ε C1 EInf ≤ EInf / 2 := by
  rw [innerTargetQ_def]
  have hle : min ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu))
      (min ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) EInf) ≤ EInf :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith

private lemma innerTargetQ_rpow_le_half {eta nu c3 ε C1 EInf : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (hc3 : 0 < c3) (hε : 0 < ε) (hC1 : 0 < C1) (hEInf : 0 < EInf) :
    (2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu / eta ≤ c3 * Real.sqrt ε / 2 := by
  have hq := innerTargetQ_pos heta hc3 hε hC1 hEInf (nu := nu)
  have h2q : 2 * innerTargetQ eta nu c3 ε C1 EInf ≤
      (eta * c3 * Real.sqrt ε / 2) ^ (1 / nu) := by
    rw [innerTargetQ_def]; linarith [min_le_left ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu))
      (min ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) EInf)]
  have hrpow : (2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu ≤ eta * c3 * Real.sqrt ε / 2 := by
    calc (2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu
        ≤ ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu)) ^ nu :=
          Real.rpow_le_rpow (by positivity) h2q hnu.le
      _ = eta * c3 * Real.sqrt ε / 2 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hnu.ne', Real.rpow_one]
  rw [div_le_iff₀ heta]
  linarith

private lemma innerTargetQ_rpow_mul_le_quarter {eta nu c3 ε C1 EInf : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (hc3 : 0 < c3) (hε : 0 < ε) (hC1 : 0 < C1) (hEInf : 0 < EInf) :
    C1 * ((2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu / eta) ≤ c3 * Real.sqrt ε / 4 := by
  have hq := innerTargetQ_pos heta hc3 hε hC1 hEInf (nu := nu)
  have h2q : 2 * innerTargetQ eta nu c3 ε C1 EInf ≤
      (eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu) := by
    rw [innerTargetQ_def]
    have hm : min ((eta * c3 * Real.sqrt ε / 2) ^ (1 / nu))
        (min ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) EInf) ≤
        (eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu) :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrpow : (2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu ≤
      eta * c3 * Real.sqrt ε / (4 * C1) := by
    calc (2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu
        ≤ ((eta * c3 * Real.sqrt ε / (4 * C1)) ^ (1 / nu)) ^ nu :=
          Real.rpow_le_rpow (by positivity) h2q hnu.le
      _ = eta * c3 * Real.sqrt ε / (4 * C1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hnu.ne', Real.rpow_one]
  calc C1 * ((2 * innerTargetQ eta nu c3 ε C1 EInf) ^ nu / eta)
      ≤ C1 * ((eta * c3 * Real.sqrt ε / (4 * C1)) / eta) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow heta.le) hC1.le
    _ = c3 * Real.sqrt ε / 4 := by field_simp [heta.ne', hC1.ne']

/-- Outer Laplace accuracy parameter `q_1^*` (independent of both `α` and `β`). -/
@[expose] noncomputable def outerTargetQ (etaStar nu c3 ε EInfStar : ℝ) : ℝ :=
  (1 / 2) * min ((etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu)) EInfStar

lemma outerTargetQ_def (etaStar nu c3 ε EInfStar : ℝ) :
    outerTargetQ etaStar nu c3 ε EInfStar =
      (1 / 2) * min ((etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu)) EInfStar := rfl

/-- Positivity of `outerTargetQ` under positive landscape and damping parameters. -/
theorem outerTargetQ_pos {etaStar nu c3 ε EInfStar : ℝ}
    (hetaStar : 0 < etaStar) (hc3 : 0 < c3) (hε : 0 < ε) (hEInfStar : 0 < EInfStar) :
    0 < outerTargetQ etaStar nu c3 ε EInfStar := by
  rw [outerTargetQ_def]
  have h1 : 0 < (etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (by norm_num) (lt_min h1 hEInfStar)

/-- Upper bound `outerTargetQ ≤ EInfStar / 2`. -/
theorem outerTargetQ_le_half_EInfStar (etaStar nu c3 ε EInfStar : ℝ) :
    outerTargetQ etaStar nu c3 ε EInfStar ≤ EInfStar / 2 := by
  rw [outerTargetQ_def]
  linarith [min_le_right ((etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu)) EInfStar]

private lemma outerTargetQ_rpow_le_quarter {etaStar nu c3 ε EInfStar : ℝ}
    (hetaStar : 0 < etaStar) (hnu : 0 < nu) (hc3 : 0 < c3) (hε : 0 < ε)
    (hEInfStar : 0 < EInfStar) :
    (2 * outerTargetQ etaStar nu c3 ε EInfStar) ^ nu / etaStar ≤ c3 * Real.sqrt ε / 4 := by
  have hq := outerTargetQ_pos hetaStar hc3 hε hEInfStar (nu := nu)
  have h2q : 2 * outerTargetQ etaStar nu c3 ε EInfStar ≤
      (etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu) := by
    rw [outerTargetQ_def]
    linarith [min_le_left ((etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu)) EInfStar]
  have hrpow : (2 * outerTargetQ etaStar nu c3 ε EInfStar) ^ nu ≤
      etaStar * c3 * Real.sqrt ε / 4 := by
    calc (2 * outerTargetQ etaStar nu c3 ε EInfStar) ^ nu
        ≤ ((etaStar * c3 * Real.sqrt ε / 4) ^ (1 / nu)) ^ nu :=
          Real.rpow_le_rpow (by positivity) h2q hnu.le
      _ = etaStar * c3 * Real.sqrt ε / 4 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hnu.ne', Real.rpow_one]
  rw [div_le_iff₀ hetaStar]
  linarith

end Constants

/-! ### Variance Contraction and Compactness Helpers -/

section VarianceContraction

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma varIntegrand_le_half_decay {lam sig V A D : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hgap : sig ^ 2 < 2 * lam)
    (hV : 0 ≤ V) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hAD : A + D ≤ 2 * c3Const lam sig * Real.sqrt V) :
    -(2 * lam - sig ^ 2) * V + 2 * (lam + sig ^ 2) * Real.sqrt V * (A + D) +
        sig ^ 2 * (A ^ 2 + D ^ 2) ≤
      -((2 * lam - sig ^ 2) / 2) * V := by
  have hc3_nn : 0 ≤ c3Const lam sig := (c3Const_pos hlam hsig hgap).le
  have hc3_1 : c3Const lam sig ≤ (2 * lam - sig ^ 2) / (16 * (lam + sig ^ 2)) :=
    min_le_left _ _
  have hc3_2 : c3Const lam sig ≤ Real.sqrt ((2 * lam - sig ^ 2) / (16 * sig ^ 2)) :=
    min_le_right _ _
  have hlin : 2 * (lam + sig ^ 2) * Real.sqrt V * (A + D) ≤
      ((2 * lam - sig ^ 2) / 4) * V := by
    have h1 : 2 * (lam + sig ^ 2) * Real.sqrt V * (A + D) ≤
        2 * (lam + sig ^ 2) * Real.sqrt V * (2 * c3Const lam sig * Real.sqrt V) :=
      mul_le_mul_of_nonneg_left hAD (by positivity)
    have h2 : 2 * (lam + sig ^ 2) * Real.sqrt V * (2 * c3Const lam sig * Real.sqrt V) =
        4 * (lam + sig ^ 2) * c3Const lam sig * V := by
      have hsq : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV
      calc 2 * (lam + sig ^ 2) * Real.sqrt V * (2 * c3Const lam sig * Real.sqrt V)
          = 4 * (lam + sig ^ 2) * c3Const lam sig * (Real.sqrt V * Real.sqrt V) := by ring
        _ = 4 * (lam + sig ^ 2) * c3Const lam sig * V := by rw [hsq]
    have h3 : 4 * (lam + sig ^ 2) * c3Const lam sig ≤ (2 * lam - sig ^ 2) / 4 := by
      calc 4 * (lam + sig ^ 2) * c3Const lam sig
          ≤ 4 * (lam + sig ^ 2) * ((2 * lam - sig ^ 2) / (16 * (lam + sig ^ 2))) :=
            mul_le_mul_of_nonneg_left hc3_1 (by positivity)
        _ = (2 * lam - sig ^ 2) / 4 := by
            have hne : lam + sig ^ 2 ≠ 0 := by positivity
            field_simp [hne]; ring
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 hV)
  have hquad : sig ^ 2 * (A ^ 2 + D ^ 2) ≤ ((2 * lam - sig ^ 2) / 4) * V := by
    have hsq_add : A ^ 2 + D ^ 2 ≤ (A + D) ^ 2 := by nlinarith
    have hAD2 : (A + D) ^ 2 ≤ 4 * c3Const lam sig ^ 2 * V := by
      have h := pow_le_pow_left₀ (add_nonneg hA hD) hAD 2
      have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
      calc (A + D) ^ 2 ≤ (2 * c3Const lam sig * Real.sqrt V) ^ 2 := h
        _ = 4 * c3Const lam sig ^ 2 * Real.sqrt V ^ 2 := by ring
        _ = 4 * c3Const lam sig ^ 2 * V := by rw [hsqV]
    have hc3_sq : c3Const lam sig ^ 2 ≤ (2 * lam - sig ^ 2) / (16 * sig ^ 2) := by
      have h := pow_le_pow_left₀ hc3_nn hc3_2 2
      rwa [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hgap.le) (by positivity))] at h
    have hcoef : 4 * sig ^ 2 * c3Const lam sig ^ 2 ≤ (2 * lam - sig ^ 2) / 4 := by
      calc 4 * sig ^ 2 * c3Const lam sig ^ 2
          ≤ 4 * sig ^ 2 * ((2 * lam - sig ^ 2) / (16 * sig ^ 2)) :=
            mul_le_mul_of_nonneg_left hc3_sq (by positivity)
        _ = (2 * lam - sig ^ 2) / 4 := by
            have hne : sig ^ 2 ≠ 0 := (sq_pos_of_pos hsig).ne'
            field_simp [hne]; ring
    calc sig ^ 2 * (A ^ 2 + D ^ 2)
        ≤ sig ^ 2 * (4 * c3Const lam sig ^ 2 * V) :=
          mul_le_mul_of_nonneg_left (hsq_add.trans hAD2) (sq_nonneg sig)
      _ = (4 * sig ^ 2 * c3Const lam sig ^ 2) * V := by ring
      _ ≤ ((2 * lam - sig ^ 2) / 4) * V := mul_le_mul_of_nonneg_right hcoef hV
  linarith

/-- Exponential variance contraction on `[0, T]` whenever the combined outer and inner `L²`
consensus errors remain bounded by `2 c_3 √V(s)` throughout `[0, T]`. -/
theorem IsMeanFieldCBO.variance_contraction_of_consensus_bound
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 < lam) (hsig : 0 < sig) (hgap : sig ^ 2 < 2 * lam)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) {T : ℝ≥0}
    (hbound : ∀ s ≤ T,
      ‖xStar - mfOuterConsensus P E α β X Y s‖ +
        Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) ≤
        2 * c3Const lam sig * Real.sqrt (variance P xStar yStar X Y s)) :
    ∀ t ≤ T, variance P xStar yStar X Y t ≤
      variance P xStar yStar X Y 0 * Real.exp (-((2 * lam - sig ^ 2) / 2) * (t : ℝ)) := by
  let g (r : ℝ) : ℝ := variance P xStar yStar X Y r.toNNReal
  have hg_cont : Continuous g :=
    (hMF.continuous_variance xStar yStar).comp continuous_real_toNNReal
  have hR_cont : Continuous (fun s : ℝ≥0 ↦
      -(2 * lam - sig ^ 2) * variance P xStar yStar X Y s +
      2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y s) *
        (‖xStar - mfOuterConsensus P E α β X Y s‖ +
         Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) +
      sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 +
        ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) := by
    have hcV := hMF.continuous_variance xStar yStar
    have hcX : Continuous (fun s : ℝ≥0 ↦ ‖xStar - mfOuterConsensus P E α β X Y s‖) :=
      (continuous_const.sub (hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ)).norm
    have hcY := hMF.continuous_innerConsensus_err_sq hE_cont hLow hHigh hβ yStar
    exact ((continuous_const.mul hcV).add
      ((continuous_const.mul (Real.continuous_sqrt.comp hcV)).mul
        (hcX.add (Real.continuous_sqrt.comp hcY)))).add
      (continuous_const.mul ((hcX.pow 2).add hcY))
  have hV_cont := hMF.continuous_variance xStar yStar
  have hsub : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ (T : ℝ) →
      g v - g u ≤ -((2 * lam - sig ^ 2) / 2) * ∫ r in u..v, g r := by
    intro u v hu huv hvT
    have huv_nn : u.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal huv
    have hvT_nn : v.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).mpr hvT
    have hstep := hMF.variance_sub_le hE_cont hLow hHigh hα hβ hlam.le xStar yStar huv_nn
    have hIoc_int1 : IntegrableOn (fun s : ℝ≥0 ↦
        -(2 * lam - sig ^ 2) * variance P xStar yStar X Y s +
        2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y s) *
          (‖xStar - mfOuterConsensus P E α β X Y s‖ +
           Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) +
        sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 +
          ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P))
        (Set.Ioc u.toNNReal v.toNNReal) nnvolume :=
      (integrableOn_Iic_of_continuous hR_cont v.toNNReal).mono_set
        (fun _ hs ↦ hs.2)
    have hIoc_int2 : IntegrableOn (fun s : ℝ≥0 ↦
        -((2 * lam - sig ^ 2) / 2) * variance P xStar yStar X Y s)
        (Set.Ioc u.toNNReal v.toNNReal) nnvolume :=
      (integrableOn_Iic_of_continuous (continuous_const.mul hV_cont) v.toNNReal).mono_set
        (fun _ hs ↦ hs.2)
    have hmono : ∫ s in Set.Ioc u.toNNReal v.toNNReal,
        (-(2 * lam - sig ^ 2) * variance P xStar yStar X Y s +
         2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y s) *
           (‖xStar - mfOuterConsensus P E α β X Y s‖ +
            Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) +
         sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 +
           ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) ∂nnvolume ≤
        ∫ s in Set.Ioc u.toNNReal v.toNNReal,
          (-((2 * lam - sig ^ 2) / 2) * variance P xStar yStar X Y s) ∂nnvolume := by
      refine setIntegral_mono_on hIoc_int1 hIoc_int2 measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans hvT_nn
      have hsqY : Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) ^ 2 =
          ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hle := varIntegrand_le_half_decay hlam hsig hgap
        (variance_nonneg P xStar yStar X Y s)
        (norm_nonneg (xStar - mfOuterConsensus P E α β X Y s))
        (Real.sqrt_nonneg _) (hbound s hsT)
      rwa [hsqY] at hle
    have hrew : ∫ s in Set.Ioc u.toNNReal v.toNNReal,
        (-((2 * lam - sig ^ 2) / 2) * variance P xStar yStar X Y s) ∂nnvolume =
        -((2 * lam - sig ^ 2) / 2) * ∫ r in u..v, g r := by
      rw [integral_const_mul, integral_Ioc_eq_intervalIntegral huv_nn,
        Real.coe_toNNReal u hu, Real.coe_toNNReal v (hu.trans huv)]
    exact (hstep.trans hmono).trans_eq hrew
  have hgr := le_mul_exp_neg_of_sub_le_neg_mul_integral (g := g) (γ := (2 * lam - sig ^ 2) / 2)
    (T := (T : ℝ)) hg_cont.continuousOn hsub
  intro t ht
  have hres := hgr (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [g, Real.toNNReal_coe, Real.toNNReal_zero] using hres

private lemma isClosed_exists_ball_ge
    {F : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Continuous (Function.uncurry F))
    (xStar yStar : EuclideanSpace ℝ (Fin d)) (R0 C : ℝ) :
    IsClosed {t : ℝ≥0 | ∃ x ∈ linfClosedBall xStar R0, C ≤ ‖yStar - F t x‖} := by
  have : CompactSpace (linfClosedBall xStar R0) :=
    isCompact_iff_compactSpace.mp (isCompact_linfClosedBall xStar R0)
  have hc_sub : IsClosed {p : ℝ≥0 × linfClosedBall xStar R0 | C ≤ ‖yStar - F p.1 p.2.1‖} :=
    isClosed_le continuous_const
      (continuous_const.sub (hF.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))).norm
  have himg : Prod.fst '' {p : ℝ≥0 × linfClosedBall xStar R0 | C ≤ ‖yStar - F p.1 p.2.1‖} =
      {t : ℝ≥0 | ∃ x ∈ linfClosedBall xStar R0, C ≤ ‖yStar - F t x‖} := by
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists]
    exact ⟨fun ⟨_, x, hx, hle, ht⟩ ↦ ⟨x, hx, ht ▸ hle⟩,
      fun ⟨x, hx, hle⟩ ↦ ⟨t, x, hx, hle, rfl⟩⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace _ hc_sub

private lemma memLp_norm_map_of_fourthMoment [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ_m : Measurable Z)
    (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) 2 (P.map Z) := by
  refine (memLp_map_measure_iff continuous_norm.aestronglyMeasurable hZ_m.aemeasurable).mpr ?_
  refine (memLp_two_iff_integrable_sq hZ_m.norm.aestronglyMeasurable).mpr ?_
  have hdom : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) P := (integrable_const (1 : ℝ)).add hZ4
  exact hdom.mono' (hZ_m.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1)])

private lemma integral_norm_sub_le_sqrt_varianceX [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_m : Measurable Z) (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    ∫ ω, ‖Z ω - zStar‖ ∂P ≤ Real.sqrt (∫ ω, ‖Z ω - zStar‖ ^ 2 ∂P) := by
  have hm : AEStronglyMeasurable (fun ω ↦ ‖Z ω - zStar‖) P :=
    (hZ_m.sub measurable_const).norm.aestronglyMeasurable
  have h1Z : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) P := (integrable_const (1 : ℝ)).add hZ4
  have hZ2 : MemLp (fun ω ↦ ‖Z ω - zStar‖) 2 P :=
    (memLp_two_iff_integrable_sq hm).mpr
      ((h1Z.const_mul (4 * (1 + ‖zStar‖ ^ 2))).mono' (hm.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖Z ω - zStar‖ ^ 2 ≤ (‖Z ω‖ + ‖zStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        have h2 : ‖Z ω - zStar‖ ^ 2 ≤ 2 * (1 + ‖zStar‖ ^ 2) * (1 + ‖Z ω‖ ^ 2) := by
          nlinarith [sq_nonneg (‖Z ω‖ - ‖zStar‖), sq_nonneg ‖zStar‖, sq_nonneg ‖Z ω‖]
        have h4 : 1 + ‖Z ω‖ ^ 2 ≤ 2 * (1 + ‖Z ω‖ ^ 4) := by nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1)]
        exact h2.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))))
  have hcs := integral_mul_le_sqrt_mul_sqrt hZ2 (memLp_const (1 : ℝ))
  simpa only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] using hcs

end VarianceContraction

/-! ### Global Convergence Theorem (Theorem 3.4) -/

section MainTheorem

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Main global convergence theorem for mean-field min-max CBO in explicit-threshold form: under
full landscape regularity (`IsMinMaxLandscape`), `2λ > σ²`, `cBar1 ≤ c_3 / 4`, initial variance
`V(0) ≥ 2ε`, positive initial mollifier mass at the outer and inner target radii `r_1^*` and
`r_1`, and explicit large-parameter thresholds on `α` and `β`, there exists `0 < T_* ≤ T_ε` such
that `V(t)` decays exponentially on `[0, T_*]` and hits `V(T_*) = ε`. -/
theorem IsMeanFieldCBO.global_convergence_of_thresholds
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar ε mφ1Star mφ1 : ℝ}
    (hL : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
      EInfStar etaStar)
    (hlam : 0 < lam) (hsig : 0 < sig) (hgap : sig ^ 2 < 2 * lam)
    (hcBar1 : cBar1 ≤ c3Const lam sig / 4)
    (hε : 0 < ε) (hV0 : 2 * ε ≤ variance P xStar yStar X Y 0)
    (hα : 0 < α) (hβ : 0 < β)
    (hmφ1Star_pos : 0 < mφ1Star)
    (hmφ1Star : mφ1Star ≤ ∫ ω, mollifier
      (outerRadius E yBar xStar R0 (outerTargetQ etaStar nu (c3Const lam sig) ε EInfStar))
      xStar yStar (X 0 ω) (Y 0 ω) ∂P)
    (hmφ1_pos : 0 < mφ1)
    (hmφ1 : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 → mφ1 ≤ ∫ ω, mollifier
      (innerRadius E yBar R0 (innerTargetQ eta nu (c3Const lam sig) ε
        (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
          (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf))
      xStar yB (X 0 ω) (Y 0 ω) ∂P)
    (hα_large :
      Real.exp (-α * outerTargetQ etaStar nu (c3Const lam sig) ε EInfStar) *
        Real.exp (mollifierDecayRate d lam sig
          (outerRadius E yBar xStar R0 (outerTargetQ etaStar nu (c3Const lam sig) ε EInfStar))
          ‖yStar‖ cBar2
          (2 * (cBar1 * Real.sqrt d * R0 +
            4 * (c3Const lam sig * Real.sqrt (variance P xStar yStar X Y 0)))) *
          convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) /
        mφ1Star ≤ c3Const lam sig / 4)
    (hβ_large1 :
      Real.exp (-β * innerTargetQ eta nu (c3Const lam sig) ε
        (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
          (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf) *
        Real.exp (mollifierDecayRate d lam sig
          (innerRadius E yBar R0 (innerTargetQ eta nu (c3Const lam sig) ε
            (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
              (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf))
          ‖yStar‖ cBar2
          (2 * (cBar1 * Real.sqrt d * R0 +
            4 * (c3Const lam sig * Real.sqrt (variance P xStar yStar X Y 0)))) *
          convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) /
        mφ1 * (1 + cBar1) ≤ c3Const lam sig / 4)
    (hβ_large2 :
      outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
        (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig *
        (Real.exp (-β * innerTargetQ eta nu (c3Const lam sig) ε
          (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
            (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf) *
          Real.exp (mollifierDecayRate d lam sig
            (innerRadius E yBar R0 (innerTargetQ eta nu (c3Const lam sig) ε
              (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
                (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf))
            ‖yStar‖ cBar2
            (2 * (cBar1 * Real.sqrt d * R0 +
              4 * (c3Const lam sig * Real.sqrt (variance P xStar yStar X Y 0)))) *
            convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) /
          mφ1 * (1 + cBar1)) ≤ c3Const lam sig / 4)
    (hβ_large3 :
      Real.exp (-β * innerTargetQ eta nu (c3Const lam sig) ε
        (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
          (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf) *
        Real.exp (mollifierDecayRate d lam sig
          (innerRadius E yBar R0 (innerTargetQ eta nu (c3Const lam sig) ε
            (outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P)
              (convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) lam sig) EInf))
          ‖yStar‖ cBar2
          (2 * (cBar1 * Real.sqrt d * R0 +
            4 * (c3Const lam sig * Real.sqrt (variance P xStar yStar X Y 0)))) *
          convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε) /
        mφ1 * (Real.sqrt (2 * variance P xStar yStar X Y 0) + cBar1 * Real.sqrt d * R0) ≤
        c3Const lam sig * Real.sqrt (variance P xStar yStar X Y 0) / 2) :
    ∃ TStar : ℝ≥0, 0 < TStar ∧
      (TStar : ℝ) ≤ convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε ∧
      (∀ t ≤ TStar, variance P xStar yStar X Y t ≤
        variance P xStar yStar X Y 0 * Real.exp (-((2 * lam - sig ^ 2) / 2) * (t : ℝ))) ∧
      variance P xStar yStar X Y TStar = ε := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  set V0 : ℝ := variance P xStar yStar X Y 0
  set M40 : ℝ := ∫ ω, ‖X 0 ω‖ ^ 4 ∂P
  set c3 : ℝ := c3Const lam sig
  set C0 : ℝ := c3 * Real.sqrt V0
  set Tε : ℝ := convergenceHorizon lam sig V0 ε
  set Tε_nn : ℝ≥0 := Tε.toNNReal
  set B0 : ℝ := cBar1 * Real.sqrt d * R0 + 4 * C0
  set C1α : ℝ := outerPerturbConstDyn α cLow cHigh L cBar2 M40 Tε lam sig
  set q1Star : ℝ := outerTargetQ etaStar nu c3 ε EInfStar
  set r1Star : ℝ := outerRadius E yBar xStar R0 q1Star
  set q1 : ℝ := innerTargetQ eta nu c3 ε C1α EInf
  set r1 : ℝ := innerRadius E yBar R0 q1
  set ϑ1Star : ℝ := mollifierDecayRate d lam sig r1Star ‖yStar‖ cBar2 (2 * B0)
  set ϑ1 : ℝ := mollifierDecayRate d lam sig r1 ‖yStar‖ cBar2 (2 * B0)
  have hV0_pos : 0 < V0 := by linarith
  have hc3_pos : 0 < c3 := c3Const_pos hlam hsig hgap
  have hC0_pos : 0 < C0 := mul_pos hc3_pos (Real.sqrt_pos.mpr hV0_pos)
  have hTε_pos : 0 < Tε := convergenceHorizon_pos hgap hε hV0
  have hTε_coe : (Tε_nn : ℝ) = Tε := Real.coe_toNNReal Tε hTε_pos.le
  have hB0_pos : 0 < B0 := by
    have : 0 ≤ cBar1 * Real.sqrt d * R0 := mul_nonneg (mul_nonneg hL.cBar1_pos.le
      (Real.sqrt_nonneg _)) hL.R0_pos.le
    linarith
  have hM40_nn : 0 ≤ M40 := integral_nonneg fun _ ↦ by positivity
  have hC1α_pos : 0 < C1α :=
    outerPerturbConstDyn_pos hα (hL.cLow_le 0 0 |>.trans (hL.le_cHigh 0 0)) hL.L_pos
      hL.cBar2_pos.le hM40_nn
  have hq1Star_pos : 0 < q1Star := outerTargetQ_pos hL.etaStar_pos hc3_pos hε hL.EInfStar_pos
  have hq1Star_le : q1Star ≤ EInfStar / 2 := outerTargetQ_le_half_EInfStar _ _ _ _ _
  have hr1Star_pos : 0 < r1Star := outerRadius_pos hL hq1Star_pos
  have hr1Star_le : r1Star ≤ R0 := outerRadius_le_R0 hL hq1Star_pos
  have hq1_pos : 0 < q1 := innerTargetQ_pos hL.eta_pos hc3_pos hε hC1α_pos hL.EInf_pos
  have hq1_le : q1 ≤ EInf / 2 := innerTargetQ_le_half_EInf _ _ _ _ _ _
  have hr1_pos : 0 < r1 := innerRadius_pos hL.toIsInnerMinMaxLandscape hq1_pos
  have hr1_le : r1 ≤ R0 := innerRadius_le_R0 hL.toIsInnerMinMaxLandscape hq1_pos
  have hϑ1Star_nn : 0 ≤ ϑ1Star :=
    mollifierDecayRate_nonneg d hlam hsig hr1Star_pos (norm_nonneg _) hL.cBar2_pos.le
      (by linarith)
  have hϑ1_nn : 0 ≤ ϑ1 :=
    mollifierDecayRate_nonneg d hlam hsig hr1_pos (norm_nonneg _) hL.cBar2_pos.le (by linarith)
  have hyStar_le : ‖yStar‖ ≤ cBar2 := by rw [← hL.yBar_xStar]; exact hL.norm_yBar_le xStar
  let mX : ℝ := mφ1Star * Real.exp (-ϑ1Star * Tε)
  let mY : ℝ := mφ1 * Real.exp (-ϑ1 * Tε)
  have hmX_pos : 0 < mX := mul_pos hmφ1Star_pos (Real.exp_pos _)
  have hmY_pos : 0 < mY := mul_pos hmφ1_pos (Real.exp_pos _)
  have hdiv_mX : Real.exp (-α * q1Star) / mX =
      Real.exp (-α * q1Star) * Real.exp (ϑ1Star * Tε) / mφ1Star := by
    dsimp only [mX]
    rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg,
      show -(-ϑ1Star * Tε) = ϑ1Star * Tε by ring]
    ring
  have hdiv_mY : Real.exp (-β * q1) / mY =
      Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 := by
    dsimp only [mY]
    rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg,
      show -(-ϑ1 * Tε) = ϑ1 * Tε by ring]
    ring
  let errSum (t : ℝ≥0) : ℝ :=
    ‖xStar - mfOuterConsensus P E α β X Y t‖ +
      Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y t (X t ω)‖ ^ 2 ∂P)
  have hstep_of_mass (s : ℝ≥0) (hs : s ≤ Tε_nn)
      (hVs_lo : ε ≤ variance P xStar yStar X Y s)
      (hVs_hi : variance P xStar yStar X Y s ≤ 2 * V0)
      (hρX_s : mX ≤ ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal)
      (hρY_s : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
        mY ≤ ((P.map (Y s)) (linfClosedBall yB r1)).toReal) :
      errSum s ≤ 2 * c3 * Real.sqrt (variance P xStar yStar X Y s) ∧
        ∀ x ∈ linfClosedBall xStar R0,
          ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ cBar1 * Real.sqrt d * R0 + C0 := by
    have hPX : IsProbabilityMeasure (P.map (X s)) :=
      (Measure.isProbabilityMeasure_map_iff (hMF.measurable_X s).aemeasurable).mpr inferInstance
    have hPY : IsProbabilityMeasure (P.map (Y s)) :=
      (Measure.isProbabilityMeasure_map_iff (hMF.measurable_Y s).aemeasurable).mpr inferInstance
    have hX2 := memLp_norm_map_of_fourthMoment (hMF.measurable_X s)
      (hMF.integrable_norm_pow_four_X s)
    have hY2 := memLp_norm_map_of_fourthMoment (hMF.measurable_Y s)
      (hMF.integrable_norm_pow_four_Y s)
    have hY_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (P.map (Y s)) :=
      hY2.integrable one_le_two
    have hc_yBar : Continuous yBar :=
      (LipschitzWith.of_dist_le_mul (K := ⟨cBar1, hL.cBar1_pos.le⟩) fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖yBar x₁ - yBar x₂‖ ≤ cBar1 * ‖x₁ - x₂‖
        exact hL.lip_yBar x₁ x₂).continuous
    have hc_ic : Continuous (fun x ↦ mfInnerConsensus P E β Y s x) :=
      (hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le hL.le_cHigh hβ.le).comp
        (continuous_const.prodMk continuous_id)
    have hmap_VX : ∫ x, ‖x - xStar‖ ^ 2 ∂(P.map (X s)) = varianceX P xStar X s :=
      integral_map (hMF.measurable_X s).aemeasurable
        ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    have hmap_VY : ∫ y, ‖y - yStar‖ ^ 2 ∂(P.map (Y s)) = varianceY P yStar Y s :=
      integral_map (hMF.measurable_Y s).aemeasurable
        ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    have hmap_Dbar :
        ∫ x, ‖yBar x - innerConsensus E β (P.map (Y s)) x‖ ^ 2 ∂(P.map (X s)) =
          ∫ ω, ‖yBar (X s ω) - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P :=
      integral_map (hMF.measurable_X s).aemeasurable
        ((hc_yBar.sub hc_ic).norm.pow 2).aestronglyMeasurable
    have hmap_Dy :
        ∫ x, ‖yStar - innerConsensus E β (P.map (Y s)) x‖ ^ 2 ∂(P.map (X s)) =
          ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P :=
      integral_map (hMF.measurable_X s).aemeasurable
        ((continuous_const.sub hc_ic).norm.pow 2).aestronglyMeasurable
    have hVX_le : varianceX P xStar X s ≤ variance P xStar yStar X Y s :=
      le_add_of_nonneg_right (varianceY_nonneg P yStar Y s)
    have hVY_le : varianceY P yStar Y s ≤ variance P xStar yStar X Y s :=
      le_add_of_nonneg_left (varianceX_nonneg P xStar X s)
    have hsqrt_VX : Real.sqrt (varianceX P xStar X s) ≤
        Real.sqrt (variance P xStar yStar X Y s) := Real.sqrt_le_sqrt hVX_le
    have hsqrt_VY : Real.sqrt (varianceY P yStar Y s) ≤
        Real.sqrt (variance P xStar yStar X Y s) := Real.sqrt_le_sqrt hVY_le
    have hsqrt_ε : Real.sqrt ε ≤ Real.sqrt (variance P xStar yStar X Y s) :=
      Real.sqrt_le_sqrt hVs_lo
    have hsqrt_V0 : Real.sqrt ε ≤ Real.sqrt V0 := Real.sqrt_le_sqrt (by linarith only [hV0, hε])
    set Dbar : ℝ := Real.sqrt (∫ ω, ‖yBar (X s ω) - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)
    have hDbar_raw := integral_sq_yBar_sub_innerConsensus_le hL hX2 hY2 hq1_pos hq1_le hβ
      hmY_pos hρY_s
    rw [hmap_Dbar, hmap_VX, hmap_VY] at hDbar_raw
    have hcomb_V : Real.sqrt (varianceY P yStar Y s) + cBar1 * Real.sqrt (varianceX P xStar X s) ≤
        (1 + cBar1) * Real.sqrt (variance P xStar yStar X Y s) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_VX hL.cBar1_pos.le
      linarith only [hsqrt_VY, h1]
    have hDbar_mid : Dbar ≤ (2 * q1) ^ nu / eta +
        Real.exp (-β * q1) / mY * (1 + cBar1) * Real.sqrt (variance P xStar yStar X Y s) := by
      have h1 := mul_le_mul_of_nonneg_left hcomb_V
        (div_nonneg (Real.exp_pos (-β * q1)).le hmY_pos.le)
      linarith only [hDbar_raw, h1]
    have hq1_t1 : (2 * q1) ^ nu / eta ≤ c3 * Real.sqrt (variance P xStar yStar X Y s) / 2 :=
      (innerTargetQ_rpow_le_half hL.eta_pos hL.nu_pos hc3_pos hε hC1α_pos hL.EInf_pos).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ε hc3_pos.le) zero_le_two)
    have hq1_t2 : C1α * ((2 * q1) ^ nu / eta) ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 :=
      (innerTargetQ_rpow_mul_le_quarter hL.eta_pos hL.nu_pos hc3_pos hε hC1α_pos hL.EInf_pos).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ε hc3_pos.le) (by norm_num))
    have hβ_t1 : Real.exp (-β * q1) / mY * (1 + cBar1) *
        Real.sqrt (variance P xStar yStar X Y s) ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 := by
      rw [hdiv_mY]
      exact (mul_le_mul_of_nonneg_right hβ_large1 (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hβ_t2 : C1α * (Real.exp (-β * q1) / mY * (1 + cBar1) *
        Real.sqrt (variance P xStar yStar X Y s)) ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 := by
      rw [hdiv_mY, show C1α * (Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1) *
          Real.sqrt (variance P xStar yStar X Y s)) =
          (C1α * (Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1))) *
          Real.sqrt (variance P xStar yStar X Y s) by ring]
      exact (mul_le_mul_of_nonneg_right hβ_large2 (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hDbar_le : Dbar ≤ 3 * c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 := by
      linarith only [hDbar_mid, hq1_t1, hβ_t1]
    have hC1Dbar_le : C1α * Dbar ≤ c3 * Real.sqrt (variance P xStar yStar X Y s) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hDbar_mid hC1α_pos.le
      linarith only [hmul, hq1_t2, hβ_t2]
    have hDy_raw := integral_sq_yStar_sub_innerConsensus_le hL hX2 hY_int hβ.le
    rw [hmap_Dy, hmap_VX, hmap_Dbar] at hDy_raw
    have hDy_le : Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) := by
      have hlip : cBar1 * Real.sqrt (varianceX P xStar X s) ≤
          c3 / 4 * Real.sqrt (variance P xStar yStar X Y s) :=
        (mul_le_mul_of_nonneg_left hsqrt_VX hL.cBar1_pos.le).trans
          (mul_le_mul_of_nonneg_right hcBar1 (Real.sqrt_nonneg _))
      linarith only [hDy_raw, hlip, hDbar_le]
    have hDx_raw := hMF.norm_xStar_sub_outerConsensus_le hL (T := Tε_nn) hlam.le hq1Star_pos
      hq1Star_le hα hβ.le hs (hmX_pos.trans_le hρX_s)
    rw [hTε_coe] at hDx_raw
    have hq1S_t : (2 * q1Star) ^ nu / etaStar ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 :=
      (outerTargetQ_rpow_le_quarter hL.etaStar_pos hL.nu_pos hc3_pos hε hL.EInfStar_pos).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ε hc3_pos.le) (by norm_num))
    have hα_t : Real.exp (-α * q1Star) /
        ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal * ∫ ω, ‖X s ω - xStar‖ ∂P ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 := by
      have hint_X : ∫ ω, ‖X s ω - xStar‖ ∂P ≤ Real.sqrt (variance P xStar yStar X Y s) :=
        (integral_norm_sub_le_sqrt_varianceX xStar (hMF.measurable_X s)
          (hMF.integrable_norm_pow_four_X s)).trans hsqrt_VX
      have hdiv_le : Real.exp (-α * q1Star) /
          ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal ≤ c3 / 4 := by
        calc Real.exp (-α * q1Star) / ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal
            ≤ Real.exp (-α * q1Star) / mX :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hmX_pos hρX_s
          _ = Real.exp (-α * q1Star) * Real.exp (ϑ1Star * Tε) / mφ1Star := hdiv_mX
          _ ≤ c3 / 4 := hα_large
      calc Real.exp (-α * q1Star) / ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal *
              ∫ ω, ‖X s ω - xStar‖ ∂P
          ≤ (c3 / 4) * Real.sqrt (variance P xStar yStar X Y s) :=
            mul_le_mul hdiv_le hint_X (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
        _ = c3 * Real.sqrt (variance P xStar yStar X Y s) / 4 := by ring
    have hDx_le : ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤
        c3 * Real.sqrt (variance P xStar yStar X Y s) := by
      linarith only [hDx_raw, hq1S_t, hα_t, hC1Dbar_le]
    refine ⟨by dsimp only [errSum]; linarith only [hDx_le, hDy_le], fun x hx ↦ ?_⟩
    have hball := norm_yStar_sub_innerConsensus_le_on_ball hL hY2 hq1_pos hq1_le hβ hmY_pos
      hρY_s x hx
    rw [hmap_VY] at hball
    have hVY_2V0 : Real.sqrt (varianceY P yStar Y s) ≤ Real.sqrt (2 * V0) :=
      Real.sqrt_le_sqrt (hVY_le.trans hVs_hi)
    have hq1_C0 : (2 * q1) ^ nu / eta ≤ C0 / 2 :=
      (innerTargetQ_rpow_le_half hL.eta_pos hL.nu_pos hc3_pos hε hC1α_pos hL.EInf_pos).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_V0 hc3_pos.le) zero_le_two)
    have htail_C0 : Real.exp (-β * q1) / mY *
        (Real.sqrt (varianceY P yStar Y s) + cBar1 * Real.sqrt d * R0) ≤ C0 / 2 := by
      rw [hdiv_mY]
      have hsum_le : Real.sqrt (varianceY P yStar Y s) + cBar1 * Real.sqrt d * R0 ≤
          Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0 := add_le_add hVY_2V0 le_rfl
      have hcoef_nn : 0 ≤ Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 := by positivity
      exact (mul_le_mul_of_nonneg_left hsum_le hcoef_nn).trans hβ_large3
    rw [mfInnerConsensus_apply]
    linarith only [hball, hq1_C0, htail_C0]
  have hboot (T : ℝ≥0) (hT : T ≤ Tε_nn)
      (hVlo : ∀ s ≤ T, ε ≤ variance P xStar yStar X Y s)
      (hVhi : ∀ s ≤ T, variance P xStar yStar X Y s ≤ 2 * V0)
      (herr : ∀ s ≤ T, errSum s ≤ 4 * C0)
      (hball : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar R0,
        ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ 2 * B0) :
      (∀ s ≤ T, errSum s ≤ 2 * c3 * Real.sqrt (variance P xStar yStar X Y s) ∧
        ∀ x ∈ linfClosedBall xStar R0,
          ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ cBar1 * Real.sqrt d * R0 + C0) ∧
      ∀ s ≤ T, variance P xStar yStar X Y s ≤
        V0 * Real.exp (-((2 * lam - sig ^ 2) / 2) * (s : ℝ)) := by
    have hBX : ∀ s ≤ T, ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ 2 * B0 := fun s hs ↦ by
      have h1 : ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ errSum s :=
        le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have h2 : 4 * C0 ≤ B0 := by
        have hnn : 0 ≤ cBar1 * Real.sqrt d * R0 :=
          mul_nonneg (mul_nonneg hL.cBar1_pos.le (Real.sqrt_nonneg d)) hL.R0_pos.le
        linarith only [hnn]
      linarith only [h1, herr s hs, h2, hB0_pos]
    have hBY_r1Star : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r1Star,
        ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ 2 * B0 := fun s hs x hx ↦
      hball s hs x fun k ↦ (hx k).trans hr1Star_le
    have hBY_r1 : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r1,
        ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ 2 * B0 := fun s hs x hx ↦
      hball s hs x fun k ↦ (hx k).trans hr1_le
    have hstep_all : ∀ s ≤ T,
        errSum s ≤ 2 * c3 * Real.sqrt (variance P xStar yStar X Y s) ∧
        ∀ x ∈ linfClosedBall xStar R0,
          ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ cBar1 * Real.sqrt d * R0 + C0 := by
      intro s hs
      have hs_Tε : (s : ℝ) ≤ Tε := hTε_coe ▸ NNReal.coe_le_coe.mpr (hs.trans hT)
      have hρX_s : mX ≤ ((P.map (X s)) (linfClosedBall xStar r1Star)).toReal := by
        have h1 := hMF.prob_X_linfClosedBall_ge hL.continuous_E hL.cLow_le hL.le_cHigh hlam hsig
          hr1Star_pos hα.le hβ.le hL.cBar2_pos.le (by linarith only [hB0_pos]) hyStar_le hBX
          hBY_r1Star hs
        have hexp_le : -ϑ1Star * Tε ≤ -ϑ1Star * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hs_Tε hϑ1Star_nn; linarith only [this]
        have h2 : mX ≤ mφ1Star * Real.exp (-ϑ1Star * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hmφ1Star_pos.le
        exact h2.trans ((mul_le_mul_of_nonneg_right hmφ1Star (Real.exp_pos _).le).trans h1)
      have hρY_s : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
          mY ≤ ((P.map (Y s)) (linfClosedBall yB r1)).toReal := by
        intro yB hyB
        have h1 := hMF.prob_Y_linfClosedBall_ge hL.continuous_E hL.cLow_le hL.le_cHigh hlam hsig
          hr1_pos hα.le hβ.le hL.cBar2_pos.le (by linarith only [hB0_pos]) hyB hBX hBY_r1 hs
        have hexp_le : -ϑ1 * Tε ≤ -ϑ1 * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hs_Tε hϑ1_nn; linarith only [this]
        have h2 : mY ≤ mφ1 * Real.exp (-ϑ1 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hmφ1_pos.le
        exact h2.trans ((mul_le_mul_of_nonneg_right (hmφ1 yB hyB) (Real.exp_pos _).le).trans h1)
      exact hstep_of_mass s (hs.trans hT) (hVlo s hs) (hVhi s hs) hρX_s hρY_s
    exact ⟨hstep_all, hMF.variance_contraction_of_consensus_bound hL.continuous_E hL.cLow_le
      hL.le_cHigh hα.le hβ.le hlam hsig hgap xStar yStar fun s hs ↦ (hstep_all s hs).1⟩
  let S : Set ℝ≥0 :=
    {t : ℝ≥0 | variance P xStar yStar X Y t ≤ ε ∨
      2 * V0 ≤ variance P xStar yStar X Y t ∨
      4 * C0 ≤ errSum t ∨
      ∃ x ∈ linfClosedBall xStar R0, 2 * B0 ≤ ‖yStar - mfInnerConsensus P E β Y t x‖}
  have hS_closed : IsClosed S := by
    have hc1 : IsClosed {t : ℝ≥0 | variance P xStar yStar X Y t ≤ ε} :=
      isClosed_le (hMF.continuous_variance xStar yStar) continuous_const
    have hc2 : IsClosed {t : ℝ≥0 | 2 * V0 ≤ variance P xStar yStar X Y t} :=
      isClosed_le continuous_const (hMF.continuous_variance xStar yStar)
    have hc3 : IsClosed {t : ℝ≥0 | 4 * C0 ≤ errSum t} :=
      isClosed_le continuous_const
        (((continuous_const.sub (hMF.continuous_mfOuterConsensus hL.continuous_E hL.cLow_le
          hL.le_cHigh hα.le hβ.le)).norm).add
          (Real.continuous_sqrt.comp (hMF.continuous_innerConsensus_err_sq hL.continuous_E
            hL.cLow_le hL.le_cHigh hβ.le yStar)))
    have hc4 : IsClosed {t : ℝ≥0 |
        ∃ x ∈ linfClosedBall xStar R0, 2 * B0 ≤ ‖yStar - mfInnerConsensus P E β Y t x‖} :=
      isClosed_exists_ball_ge
        (hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le hL.le_cHigh hβ.le)
        xStar yStar R0 (2 * B0)
    exact hc1.union (hc2.union (hc3.union hc4))
  have h0_not_mem : (0 : ℝ≥0) ∉ S := by
    have hρX0 : mX ≤ ((P.map (X 0)) (linfClosedBall xStar r1Star)).toReal := by
      have hexp1 : Real.exp (-ϑ1Star * Tε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg hϑ1Star_nn hTε_pos.le; linarith only [this])
      have h1 : mX ≤ mφ1Star := mul_le_of_le_one_right hmφ1Star_pos.le hexp1
      exact h1.trans (hmφ1Star.trans (integral_mollifier_le_map_X_linfClosedBall
        (hMF.measurable_X 0) (hMF.measurable_Y 0) hr1Star_pos xStar yStar))
    have hρY0 : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
        mY ≤ ((P.map (Y 0)) (linfClosedBall yB r1)).toReal := fun yB hyB ↦ by
      have hexp1 : Real.exp (-ϑ1 * Tε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg hϑ1_nn hTε_pos.le; linarith only [this])
      have h1 : mY ≤ mφ1 := mul_le_of_le_one_right hmφ1_pos.le hexp1
      exact h1.trans ((hmφ1 yB hyB).trans (integral_mollifier_le_map_Y_linfClosedBall
        (hMF.measurable_X 0) (hMF.measurable_Y 0) hr1_pos xStar yB))
    have hV0_ge_ε : ε ≤ V0 := by linarith only [hV0, hε]
    have hV0_le_2 : V0 ≤ 2 * V0 := by linarith only [hV0_pos]
    obtain ⟨herr0, hball0⟩ := hstep_of_mass 0 zero_le hV0_ge_ε hV0_le_2 hρX0 hρY0
    have herr0' : errSum 0 ≤ 2 * C0 := herr0.trans_eq (by dsimp only [C0, V0]; ring)
    intro hmem
    rcases hmem with h1 | h2 | h3 | ⟨x, hx, h4⟩
    · linarith only [h1, hV0, hε]
    · linarith only [h2, hV0_pos]
    · linarith only [h3, herr0', hC0_pos]
    · have hbx := hball0 x hx
      have hB0_eq : B0 = cBar1 * Real.sqrt d * R0 + 4 * C0 := rfl
      linarith only [h4, hbx, hB0_eq, hB0_pos, hC0_pos]
  by_cases hcase : S.Nonempty ∧ sInf S ≤ Tε_nn
  · obtain ⟨hSne, hinf_le⟩ := hcase
    set TStar : ℝ≥0 := sInf S
    have hTStar_mem : TStar ∈ S := hS_closed.csInf_mem hSne (OrderBot.bddBelow S)
    have hTStar_pos : 0 < TStar := pos_iff_ne_zero.mpr fun h0 ↦ h0_not_mem (h0 ▸ hTStar_mem)
    have hnot_lt (s : ℝ≥0) (hs : s < TStar) : s ∉ S := notMem_of_lt_csInf hs (OrderBot.bddBelow S)
    have hseq_lt (n : ℕ) :
        ((1 - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ)).toNNReal < TStar := by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnn : 0 ≤ (1 - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hn1)) (NNReal.coe_nonneg TStar)
      have h1 : (1 - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ) < (TStar : ℝ) := by
        have hlt1 : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hn]
        nlinarith [NNReal.coe_pos.mpr hTStar_pos]
      exact (Real.toNNReal_lt_iff_lt_coe hnn).mpr h1
    have hseq_tendsto : Tendsto (fun n : ℕ ↦
        ((1 - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ)).toNNReal) atTop (𝓝 TStar) := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ))
          atTop (𝓝 (TStar : ℝ)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2))
            atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hdiv
        have hmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2)) * (TStar : ℝ))
            atTop (𝓝 (((1 : ℝ) - 0) * (TStar : ℝ))) := hsub.mul tendsto_const_nhds
        simpa only [sub_zero, one_mul] using hmul
      have hcomp :=
        (continuous_real_toNNReal.continuousAt (x := (TStar : ℝ))).tendsto.comp hlim
      simpa only [Function.comp_def, Real.toNNReal_coe] using hcomp
    have hVlo : ∀ s ≤ TStar, ε ≤ variance P xStar yStar X Y s := by
      intro s hs
      rcases hs.eq_or_lt with rfl | hlt
      · exact ge_of_tendsto ((hMF.continuous_variance xStar yStar).continuousAt.tendsto.comp
          hseq_tendsto) (.of_forall fun n ↦
            le_of_not_ge fun h ↦ hnot_lt _ (hseq_lt n) (Or.inl h))
      · exact le_of_not_ge fun h ↦ hnot_lt s hlt (Or.inl h)
    have hVhi : ∀ s ≤ TStar, variance P xStar yStar X Y s ≤ 2 * V0 := by
      intro s hs
      rcases hs.eq_or_lt with rfl | hlt
      · exact le_of_tendsto ((hMF.continuous_variance xStar yStar).continuousAt.tendsto.comp
          hseq_tendsto) (.of_forall fun n ↦
            le_of_not_ge fun h ↦ hnot_lt _ (hseq_lt n) (Or.inr (Or.inl h)))
      · exact le_of_not_ge fun h ↦ hnot_lt s hlt (Or.inr (Or.inl h))
    have herr : ∀ s ≤ TStar, errSum s ≤ 4 * C0 := by
      have hcerr : Continuous errSum :=
        ((continuous_const.sub (hMF.continuous_mfOuterConsensus hL.continuous_E hL.cLow_le
          hL.le_cHigh hα.le hβ.le)).norm).add
          (Real.continuous_sqrt.comp (hMF.continuous_innerConsensus_err_sq hL.continuous_E
            hL.cLow_le hL.le_cHigh hβ.le yStar))
      intro s hs
      rcases hs.eq_or_lt with rfl | hlt
      · exact le_of_tendsto (hcerr.continuousAt.tendsto.comp hseq_tendsto) (.of_forall fun n ↦
          le_of_not_ge fun h ↦ hnot_lt _ (hseq_lt n) (Or.inr (Or.inr (Or.inl h))))
      · exact le_of_not_ge fun h ↦ hnot_lt s hlt (Or.inr (Or.inr (Or.inl h)))
    have hball : ∀ s ≤ TStar, ∀ x ∈ linfClosedBall xStar R0,
        ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ 2 * B0 := by
      intro s hs x hx
      rcases hs.eq_or_lt with rfl | hlt
      · have hc : Continuous (fun t : ℝ≥0 ↦ ‖yStar - mfInnerConsensus P E β Y t x‖) :=
          (continuous_const.sub ((hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le
            hL.le_cHigh hβ.le).comp (continuous_id.prodMk continuous_const))).norm
        exact le_of_tendsto (hc.continuousAt.tendsto.comp hseq_tendsto) (.of_forall fun n ↦
          le_of_not_ge fun h ↦ hnot_lt _ (hseq_lt n) (Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩))))
      · exact le_of_not_ge fun h ↦ hnot_lt s hlt (Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩)))
    obtain ⟨hstep_T, hdecay_T⟩ := hboot TStar hinf_le hVlo hVhi herr hball
    have hVT_le_V0 : variance P xStar yStar X Y TStar ≤ V0 :=
      (hdecay_T TStar le_rfl).trans (mul_le_of_le_one_right hV0_pos.le
        (Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ (2 * lam - sig ^ 2) / 2 := by linarith only [hgap]
          have h2 := mul_nonneg h1 (NNReal.coe_nonneg TStar)
          linarith only [h2])))
    have hVT_le_ε : variance P xStar yStar X Y TStar ≤ ε := by
      rcases hTStar_mem with h1 | h2 | h3 | ⟨x, hx, h4⟩
      · exact h1
      · linarith only [h2, hVT_le_V0, hV0_pos]
      · have hsqrt_le : Real.sqrt (variance P xStar yStar X Y TStar) ≤ Real.sqrt V0 :=
          Real.sqrt_le_sqrt hVT_le_V0
        have hstep1 := (hstep_T TStar le_rfl).1
        have hmul : 2 * c3 * Real.sqrt (variance P xStar yStar X Y TStar) ≤ 2 * C0 := by
          have h2c3 : 0 ≤ 2 * c3 := by linarith only [hc3_pos]
          calc 2 * c3 * Real.sqrt (variance P xStar yStar X Y TStar)
              ≤ 2 * c3 * Real.sqrt V0 := mul_le_mul_of_nonneg_left hsqrt_le h2c3
            _ = 2 * C0 := by dsimp only [C0]; ring
        linarith only [h3, hstep1, hmul, hC0_pos]
      · have hbx := (hstep_T TStar le_rfl).2 x hx
        have hB0_eq : B0 = cBar1 * Real.sqrt d * R0 + 4 * C0 := rfl
        linarith only [h4, hbx, hB0_eq, hB0_pos, hC0_pos]
    exact ⟨TStar, hTStar_pos, hTε_coe ▸ NNReal.coe_le_coe.mpr hinf_le, hdecay_T,
      le_antisymm hVT_le_ε (hVlo TStar le_rfl)⟩
  · exfalso
    have hnot_le (s : ℝ≥0) (hs : s ≤ Tε_nn) : s ∉ S := by
      intro hmem
      exact hcase ⟨⟨s, hmem⟩, (csInf_le (OrderBot.bddBelow S) hmem).trans hs⟩
    have hVlo : ∀ s ≤ Tε_nn, ε ≤ variance P xStar yStar X Y s := fun s hs ↦
      le_of_not_ge fun h ↦ hnot_le s hs (Or.inl h)
    have hVhi : ∀ s ≤ Tε_nn, variance P xStar yStar X Y s ≤ 2 * V0 := fun s hs ↦
      le_of_not_ge fun h ↦ hnot_le s hs (Or.inr (Or.inl h))
    have herr : ∀ s ≤ Tε_nn, errSum s ≤ 4 * C0 := fun s hs ↦
      le_of_not_ge fun h ↦ hnot_le s hs (Or.inr (Or.inr (Or.inl h)))
    have hball : ∀ s ≤ Tε_nn, ∀ x ∈ linfClosedBall xStar R0,
        ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ 2 * B0 := fun s hs x hx ↦
      le_of_not_ge fun h ↦ hnot_le s hs (Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩)))
    obtain ⟨_, hdecay⟩ := hboot Tε_nn le_rfl hVlo hVhi herr hball
    have hVTε : variance P xStar yStar X Y Tε_nn ≤ ε := by
      have h1 := hdecay Tε_nn le_rfl
      rw [hTε_coe, mul_exp_convergenceHorizon hgap hε hV0_pos] at h1
      exact h1
    exact hnot_le Tε_nn le_rfl (Or.inl hVTε)

/-- Main global convergence theorem for mean-field min-max CBO in quantified large-parameter
form: for any objective satisfying full landscape regularity (`IsMinMaxLandscape`), parameters
satisfying `2λ > σ²` and `cBar1 ≤ c_3 / 4`, prescribed accuracy `ε > 0`, and initial joint
probability law `μ0` with initial variance `V(0) ≥ 2ε` and positive initial mollifier mass across
`{‖yB‖ ≤ cBar2}`, there exist thresholds `α₀ > 0` and `β₀(α) > 0` such that every mean-field
CBO solution `(X, Y)` starting from `μ0` contracts exponentially and attains `V(T_*) = ε` at
some `0 < T_* ≤ T_ε`. -/
theorem global_convergence_minmax_cbo.{u} {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar lam sig ε : ℝ}
    (hL : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
      EInfStar etaStar)
    (hlam : 0 < lam) (hsig : 0 < sig) (hgap : sig ^ 2 < 2 * lam)
    (hcBar1 : cBar1 ≤ c3Const lam sig / 4) (hε : 0 < ε)
    (μ0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ0]
    (hV0 : 2 * ε ≤ (∫ p, ‖p.1 - xStar‖ ^ 2 ∂μ0) + ∫ p, ‖p.2 - yStar‖ ^ 2 ∂μ0)
    (hstar : ∀ r : ℝ, 0 < r → ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
      0 < ∫ p, mollifier r xStar yB p.1 p.2 ∂μ0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {P : Measure Ω} {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
        {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        IsMeanFieldCBO ℱ P B E lam sig α β X Y →
        P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = μ0 →
        ∃ TStar : ℝ≥0, 0 < TStar ∧
          (TStar : ℝ) ≤ convergenceHorizon lam sig (variance P xStar yStar X Y 0) ε ∧
          (∀ t ≤ TStar, variance P xStar yStar X Y t ≤
            variance P xStar yStar X Y 0 * Real.exp (-((2 * lam - sig ^ 2) / 2) * (t : ℝ))) ∧
          variance P xStar yStar X Y TStar = ε := by
  set V0 : ℝ := (∫ p, ‖p.1 - xStar‖ ^ 2 ∂μ0) + ∫ p, ‖p.2 - yStar‖ ^ 2 ∂μ0
  set M40 : ℝ := ∫ p, ‖p.1‖ ^ 4 ∂μ0
  set c3 : ℝ := c3Const lam sig
  set C0 : ℝ := c3 * Real.sqrt V0
  set Tε : ℝ := convergenceHorizon lam sig V0 ε
  set B0 : ℝ := cBar1 * Real.sqrt d * R0 + 4 * C0
  set q1Star : ℝ := outerTargetQ etaStar nu c3 ε EInfStar
  set r1Star : ℝ := outerRadius E yBar xStar R0 q1Star
  set ϑ1Star : ℝ := mollifierDecayRate d lam sig r1Star ‖yStar‖ cBar2 (2 * B0)
  have hV0_pos : 0 < V0 := by linarith
  have hc3_pos : 0 < c3 := c3Const_pos hlam hsig hgap
  have hC0_pos : 0 < C0 := mul_pos hc3_pos (Real.sqrt_pos.mpr hV0_pos)
  have hM40_nn : 0 ≤ M40 := integral_nonneg fun _ ↦ by positivity
  have hq1Star_pos : 0 < q1Star := outerTargetQ_pos hL.etaStar_pos hc3_pos hε hL.EInfStar_pos
  have hr1Star_pos : 0 < r1Star := outerRadius_pos hL hq1Star_pos
  have hyStar_le : ‖yStar‖ ≤ cBar2 := by rw [← hL.yBar_xStar]; exact hL.norm_yBar_le xStar
  set mφ1Star : ℝ := ∫ p, mollifier r1Star xStar yStar p.1 p.2 ∂μ0
  have hmφ1Star_pos : 0 < mφ1Star := hstar r1Star hr1Star_pos yStar hyStar_le
  let Kα : ℝ := Real.exp (ϑ1Star * Tε) / mφ1Star / (c3 / 4)
  have hKα_pos : 0 < Kα := by positivity
  refine ⟨max 1 (Real.log Kα / q1Star), lt_of_lt_of_le one_pos (le_max_left _ _), fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hα)
  have hα_exp : Real.exp (-α * q1Star) * Real.exp (ϑ1Star * Tε) / mφ1Star ≤ c3 / 4 := by
    have hlog : Real.log Kα ≤ α * q1Star :=
      (div_le_iff₀ hq1Star_pos).mp ((le_max_right _ _).trans hα)
    have hexp : Real.exp (-α * q1Star) ≤ Kα⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hKα_pos]
      exact (Real.exp_log hKα_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
    calc Real.exp (-α * q1Star) * Real.exp (ϑ1Star * Tε) / mφ1Star
        = Real.exp (-α * q1Star) * (Real.exp (ϑ1Star * Tε) / mφ1Star) := by ring
      _ ≤ Kα⁻¹ * (Real.exp (ϑ1Star * Tε) / mφ1Star) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = c3 / 4 := by
          dsimp only [Kα]; field_simp [hmφ1Star_pos.ne', hc3_pos.ne', (Real.exp_pos _).ne']
  set C1α : ℝ := outerPerturbConstDyn α cLow cHigh L cBar2 M40 Tε lam sig
  have hC1α_pos : 0 < C1α :=
    outerPerturbConstDyn_pos hα_pos (hL.cLow_le 0 0 |>.trans (hL.le_cHigh 0 0)) hL.L_pos
      hL.cBar2_pos.le hM40_nn
  set q1 : ℝ := innerTargetQ eta nu c3 ε C1α EInf
  set r1 : ℝ := innerRadius E yBar R0 q1
  set ϑ1 : ℝ := mollifierDecayRate d lam sig r1 ‖yStar‖ cBar2 (2 * B0)
  have hq1_pos : 0 < q1 := innerTargetQ_pos hL.eta_pos hc3_pos hε hC1α_pos hL.EInf_pos
  have hr1_pos : 0 < r1 := innerRadius_pos hL.toIsInnerMinMaxLandscape hq1_pos
  obtain ⟨mφ1, hmφ1_pos, hmφ1⟩ := exists_pos_le_integral_mollifier_of_pos (P := μ0)
    (X0 := Prod.fst) (Y0 := Prod.snd) measurable_fst measurable_snd hr1_pos hL.cBar2_pos.le
    xStar (hstar r1 hr1_pos)
  let Kβ1 : ℝ := Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1) / (c3 / 4)
  let Kβ2 : ℝ := C1α * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)) / (c3 / 4)
  let Kβ3 : ℝ :=
    Real.exp (ϑ1 * Tε) / mφ1 * (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0) / (C0 / 2)
  let Kβ : ℝ := max Kβ1 (max Kβ2 Kβ3)
  have hKβ1_pos : 0 < Kβ1 := by
    have : 0 < 1 + cBar1 := by linarith [hL.cBar1_pos]
    positivity
  have hKβ_pos : 0 < Kβ := lt_of_lt_of_le hKβ1_pos (le_max_left _ _)
  refine ⟨max 1 (Real.log Kβ / q1), lt_of_lt_of_le one_pos (le_max_left _ _), fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hβ)
  have hβ_exp : Real.exp (-β * q1) ≤ Kβ⁻¹ := by
    have hlog : Real.log Kβ ≤ β * q1 :=
      (div_le_iff₀ hq1_pos).mp ((le_max_right _ _).trans hβ)
    rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hKβ_pos]
    exact (Real.exp_log hKβ_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
  have hβ1 : Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1) ≤ c3 / 4 := by
    have h1 : Real.exp (-β * q1) ≤ Kβ1⁻¹ :=
      hβ_exp.trans (inv_anti₀ hKβ1_pos (le_max_left _ _))
    have hnn : 0 ≤ Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1) := by
      have : 0 ≤ 1 + cBar1 := by linarith [hL.cBar1_pos]
      positivity
    calc Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)
        = Real.exp (-β * q1) * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)) := by ring
      _ ≤ Kβ1⁻¹ * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)) :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ = c3 / 4 := by
          have h1c : 1 + cBar1 ≠ 0 := by linarith [hL.cBar1_pos]
          dsimp only [Kβ1]; field_simp [hmφ1_pos.ne', hc3_pos.ne', (Real.exp_pos _).ne', h1c]
  have hβ2 : C1α * (Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)) ≤ c3 / 4 := by
    have hKβ2_pos : 0 < Kβ2 := by
      have : 0 < 1 + cBar1 := by linarith [hL.cBar1_pos]
      positivity
    have h1 : Real.exp (-β * q1) ≤ Kβ2⁻¹ :=
      hβ_exp.trans (inv_anti₀ hKβ2_pos ((le_max_left _ _).trans (le_max_right _ _)))
    have hnn : 0 ≤ C1α * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1)) := by
      have : 0 ≤ 1 + cBar1 := by linarith [hL.cBar1_pos]
      positivity
    calc C1α * (Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1))
        = Real.exp (-β * q1) * (C1α * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1))) := by ring
      _ ≤ Kβ2⁻¹ * (C1α * (Real.exp (ϑ1 * Tε) / mφ1 * (1 + cBar1))) :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ = c3 / 4 := by
          have h1c : 1 + cBar1 ≠ 0 := by linarith [hL.cBar1_pos]
          dsimp only [Kβ2]
          field_simp [hC1α_pos.ne', hmφ1_pos.ne', hc3_pos.ne', (Real.exp_pos _).ne', h1c]
  have hβ3 : Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 *
      (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0) ≤ C0 / 2 := by
    have hsum_pos : 0 < Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0 := by
      have h1 : 0 < Real.sqrt (2 * V0) := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 ≤ cBar1 * Real.sqrt d * R0 :=
        mul_nonneg (mul_nonneg hL.cBar1_pos.le (Real.sqrt_nonneg _)) hL.R0_pos.le
      linarith
    have hKβ3_pos : 0 < Kβ3 := by positivity
    have h1 : Real.exp (-β * q1) ≤ Kβ3⁻¹ :=
      hβ_exp.trans (inv_anti₀ hKβ3_pos ((le_max_right _ _).trans (le_max_right _ _)))
    have hnn : 0 ≤ Real.exp (ϑ1 * Tε) / mφ1 *
        (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0) := by positivity
    calc Real.exp (-β * q1) * Real.exp (ϑ1 * Tε) / mφ1 *
            (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0)
        = Real.exp (-β * q1) *
            (Real.exp (ϑ1 * Tε) / mφ1 * (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0)) := by
          ring
      _ ≤ Kβ3⁻¹ *
            (Real.exp (ϑ1 * Tε) / mφ1 * (Real.sqrt (2 * V0) + cBar1 * Real.sqrt d * R0)) :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ = C0 / 2 := by
          dsimp only [Kβ3]
          field_simp [hmφ1_pos.ne', hC0_pos.ne', (Real.exp_pos _).ne', hsum_pos.ne']
  intro Ω mΩ ℱ P B X Y hMF hlaw
  have hpair_m : Measurable (fun ω ↦ (X 0 ω, Y 0 ω)) :=
    (hMF.measurable_X 0).prodMk (hMF.measurable_Y 0)
  have hV0_eq : variance P xStar yStar X Y 0 = V0 := by
    have h1 : ∫ p, ‖p.1 - xStar‖ ^ 2 ∂μ0 = ∫ ω, ‖X 0 ω - xStar‖ ^ 2 ∂P := by
      rw [← hlaw]
      exact integral_map hpair_m.aemeasurable
        ((continuous_fst.sub continuous_const).norm.pow 2).aestronglyMeasurable
    have h2 : ∫ p, ‖p.2 - yStar‖ ^ 2 ∂μ0 = ∫ ω, ‖Y 0 ω - yStar‖ ^ 2 ∂P := by
      rw [← hlaw]
      exact integral_map hpair_m.aemeasurable
        ((continuous_snd.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [variance_apply, varianceX_apply, varianceY_apply, ← h1, ← h2]
  have hM40_eq : ∫ ω, ‖X 0 ω‖ ^ 4 ∂P = M40 := by
    dsimp only [M40]; rw [← hlaw]
    exact (integral_map hpair_m.aemeasurable
      (show Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ 4) from (continuous_fst.norm).pow 4).aestronglyMeasurable).symm
  have hmol_eq (r : ℝ) (yB : EuclideanSpace ℝ (Fin d)) :
      ∫ ω, mollifier r xStar yB (X 0 ω) (Y 0 ω) ∂P =
        ∫ p, mollifier r xStar yB p.1 p.2 ∂μ0 := by
    rw [← hlaw]
    exact (integral_map hpair_m.aemeasurable
      (continuous_mollifier r xStar yB).aestronglyMeasurable).symm
  have hV0_mf : 2 * ε ≤ variance P xStar yStar X Y 0 := hV0_eq.symm ▸ hV0
  have hmφ1Star_mf : mφ1Star ≤ ∫ ω, mollifier r1Star xStar yStar (X 0 ω) (Y 0 ω) ∂P := by
    rw [hmol_eq r1Star yStar]
  have hmφ1_mf : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
      mφ1 ≤ ∫ ω, mollifier r1 xStar yB (X 0 ω) (Y 0 ω) ∂P := fun yB hyB ↦ by
    rw [hmol_eq r1 yB]; exact hmφ1 yB hyB
  refine hMF.global_convergence_of_thresholds hL hlam hsig hgap hcBar1 hε hV0_mf hα_pos hβ_pos
    hmφ1Star_pos hmφ1Star_mf hmφ1_pos ?_ ?_ ?_ ?_ ?_
  · rw [hV0_eq, hM40_eq]; exact hmφ1_mf
  · rw [hV0_eq]; exact hα_exp
  · rw [hV0_eq, hM40_eq]; exact hβ1
  · rw [hV0_eq, hM40_eq]; exact hβ2
  · rw [hV0_eq, hM40_eq]; exact hβ3

end MainTheorem

end Papers.arxiv_2407_17373

end
