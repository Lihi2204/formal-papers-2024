module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v1),
   https://arxiv.org/abs/2412.05906v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Papers.arxiv_2412_05906.ParamDerivatives

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Repaired Bellman Loss Gradient Equations (`\label{eq:dtheta1}`--`\label{eq:dtheta5}`)

This module formalizes the five repaired sample and expected partial derivatives
`\partial L / \partial \theta_1, \dots, \partial L / \partial \theta_5` of the squared Bellman
temporal-difference loss `paramBellmanSampleLoss` and `paramBellmanExpectedLoss` in Section 4.2
(`\label{eq:dtheta1}`--`\label{eq:dtheta5}`, `LQMVL20250202.tex:540–556`, `arXiv:2412.05906v1`),
together with an intended-domain market witness (`section5MarketMVALM_expectedGradient_witness`)
on `(StdGaussianPair, volume)` jointly satisfying all moment and parameter hypotheses.

## Main declarations

* `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanSampleLoss_theta1`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanSampleLoss_theta2`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanSampleLoss_theta3`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanSampleLoss_theta4`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanSampleLoss_theta5`: repaired sample Bellman-loss
  gradient equations (`\label{eq:dtheta1}`--`\label{eq:dtheta5}`).
* `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanExpectedLoss_theta1`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanExpectedLoss_theta2`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanExpectedLoss_theta3`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanExpectedLoss_theta4`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramBellmanExpectedLoss_theta5`: repaired expected
  Bellman-loss gradient equations (`\label{eq:dtheta1}`--`\label{eq:dtheta5}`).
* `Papers.arxiv_2412_05906.section5MarketMVALM_expectedGradient_witness`: joint non-vacuity
  witness on `section5MarketMVALM` and `(StdGaussianPair, volume)`.

## Source correspondence

* Section 4.2 of
  `LQMVL20250202.tex` (`arXiv:2412.05906v1`).

## Formalization Notes

* In `\label{eq:dtheta1}`--`\label{eq:dtheta5}` (`LQMVL20250202.tex:549–556`, `arXiv:2412.05906v1`),
  `\label{eq:dtheta3}`--`\label{eq:dtheta5}` write `x_{t+1}^2, x_t^2` instead of `l_{t+1}^2, l_t^2`,
  and `\label{eq:dtheta1}` and `\label{eq:dtheta4}` omit the derivatives of the logarithmic
  constant terms in `J^\theta` (`-(\lambda / 2)\theta_1^{-1}(T - t - 1)` and
  `+(\lambda / 2)\theta_4^{-1}`, respectively). See `param_derivatives_paper_counterexample` in
  `Papers.arxiv_2412_05906.ParamDerivatives`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. Bilinear `L^4`/`L^2` Integral Differentiation Helpers -/

private def tdBasisPt (t : ℕ) (xPath lPath negEnt : ℕ → ℝ) : Fin 8 → ℝ
  | 0 => (xPath (t + 1)) ^ 2
  | 1 => xPath (t + 1) * lPath (t + 1)
  | 2 => (lPath (t + 1)) ^ 2
  | 3 => (xPath t) ^ 2
  | 4 => xPath t * lPath t
  | 5 => (lPath t) ^ 2
  | 6 => 1
  | 7 => negEnt t

private def tdCoeff (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 0 => (θ1 ^ (T - (t + 1)))
  | 1 => -(2 * θ2 ^ (T - (t + 1)))
  | 2 => repairedParamValueMatrix T (t + 1) θ1 θ2 θ3 θ4 θ5 1 1
  | 3 => -(θ1 ^ (T - t))
  | 4 => 2 * θ2 ^ (T - t)
  | 5 => -(repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5 1 1)
  | 6 => paramValueConst T (t + 1) lam θ1 θ4 - paramValueConst T t lam θ1 θ4
  | 7 => lam

private lemma paramBellmanTDError_eq_tdBasis (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt =
      ∑ i : Fin 8, tdCoeff T t lam θ1 θ2 θ3 θ4 θ5 i * tdBasisPt t xPath lPath negEnt i := by
  rw [paramBellmanTDError_def, repairedParamValueFunction_def, repairedParamValueFunction_def,
    inner_matrix_stateVec, inner_matrix_stateVec]
  simp only [Fin.sum_univ_eight, tdCoeff, tdBasisPt, repairedParamValueMatrix_00,
    repairedParamValueMatrix_01, repairedParamValueMatrix_10]
  ring

private lemma hasDerivAt_half_sum_sq (T : ℕ) (δ : ℝ → ℕ → ℝ) (δ' : ℕ → ℝ) (θ : ℝ)
    (hδ : ∀ t ∈ Finset.range T, HasDerivAt (fun x ↦ δ x t) (δ' t) θ) :
    HasDerivAt (fun x ↦ (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (δ x t) ^ 2)
      (∑ t ∈ Finset.range T, δ θ t * δ' t) θ := by
  have hterm : ∀ t ∈ Finset.range T,
      HasDerivAt (fun x ↦ (δ x t) ^ 2) (2 * δ θ t * δ' t) θ := fun t ht ↦ by
    have hp : HasDerivAt (fun x ↦ (δ x t) ^ 2) (δ' t * δ θ t + δ θ t * δ' t) θ :=
      ((hδ t ht).mul (hδ t ht)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ sq (δ x t))
    exact hp.congr_deriv (by ring)
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma integrable_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    (∫ ω, (∑ i ∈ s, g i ω) ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (hg a (Finset.mem_cons_self a s))
          (integrable_sum_aux s fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
        ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 :=
    ⟨by
      rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
        show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_add]
      congr 1; norm_num⟩
  exact hf.mul hg

private lemma memLp_tdBasisPt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T t : ℕ} (ht : t < T) {xPath lPath negEnt : Ω → ℕ → ℝ}
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ r < T, MemLp (fun ω ↦ negEnt ω r) 2 P) (i : Fin 8) :
    MemLp (fun ω ↦ tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i) 2 P := by
  have ht1 : t + 1 ≤ T := ht
  have htle : t ≤ T := ht.le
  fin_cases i
  · simpa only [tdBasisPt, sq] using memLp_two_mul_of_memLp_four (hx (t + 1) ht1) (hx (t + 1) ht1)
  · exact memLp_two_mul_of_memLp_four (hx (t + 1) ht1) (hl (t + 1) ht1)
  · simpa only [tdBasisPt, sq] using memLp_two_mul_of_memLp_four (hl (t + 1) ht1) (hl (t + 1) ht1)
  · simpa only [tdBasisPt, sq] using memLp_two_mul_of_memLp_four (hx t htle) (hx t htle)
  · exact memLp_two_mul_of_memLp_four (hx t htle) (hl t htle)
  · simpa only [tdBasisPt, sq] using memLp_two_mul_of_memLp_four (hl t htle) (hl t htle)
  · exact memLp_const 1
  · exact hEnt t ht

private lemma hasDerivAt_integral_half_sum_sq_fin8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℕ) (f : ℕ → Fin 8 → ℝ → ℝ) (f' : ℕ → Fin 8 → ℝ)
    (xPath lPath negEnt : Ω → ℕ → ℝ) (θ : ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P)
    (hf : ∀ t ∈ Finset.range T, ∀ i : Fin 8, HasDerivAt (f t i) (f' t i) θ) :
    HasDerivAt
      (fun x ↦ ∫ ω, (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
        (∑ i : Fin 8, f t i x * tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i) ^ 2 ∂P)
      (∫ ω, ∑ t ∈ Finset.range T,
        (∑ i : Fin 8, f t i θ * tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i) *
          (∑ i : Fin 8, f' t i * tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i) ∂P) θ := by
  have : ENNReal.HolderTriple 2 2 1 :=
    ⟨by
      rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
        show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_add]
      congr 1; norm_num⟩
  set Z : ℕ → Fin 8 → Ω → ℝ := fun t i ω ↦ tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i
  have hint_prod : ∀ t ∈ Finset.range T, ∀ i j : Fin 8,
      Integrable (fun ω ↦ Z t i ω * Z t j ω) P := fun t ht i j ↦
    (memLp_tdBasisPt (Finset.mem_range.mp ht) hx hl hEnt i).integrable_mul
      (memLp_tdBasisPt (Finset.mem_range.mp ht) hx hl hEnt j)
  have hexpand_sq : ∀ (x : ℝ) (t : ℕ) (ω : Ω),
      (1 / 2 : ℝ) * (∑ i : Fin 8, f t i x * Z t i ω) ^ 2 =
        ∑ i : Fin 8, ∑ j : Fin 8,
          ((1 / 2 : ℝ) * f t i x * f t j x) * (Z t i ω * Z t j ω) := fun x t ω ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_t : ∀ (x : ℝ) {t : ℕ}, t ∈ Finset.range T →
      Integrable (fun ω ↦ (1 / 2 : ℝ) * (∑ i : Fin 8, f t i x * Z t i ω) ^ 2) P :=
    fun x t ht ↦ by
      simp_rw [hexpand_sq x t]
      exact integrable_sum_aux _ fun i _ ↦
        integrable_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _
  have hfn_eq : (fun x ↦ ∫ ω, (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
        (∑ i : Fin 8, f t i x * Z t i ω) ^ 2 ∂P) =
      fun x ↦ ∑ t ∈ Finset.range T, ∑ i : Fin 8, ∑ j : Fin 8,
        ((1 / 2 : ℝ) * f t i x * f t j x) * (∫ ω, Z t i ω * Z t j ω ∂P) := funext fun x ↦ by
    have hmul_sum : ∀ ω, (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (∑ i : Fin 8, f t i x * Z t i ω) ^ 2 =
        ∑ t ∈ Finset.range T, (1 / 2 : ℝ) * (∑ i : Fin 8, f t i x * Z t i ω) ^ 2 :=
      fun ω ↦ Finset.mul_sum _ _ _
    simp_rw [hmul_sum]
    rw [integral_sum_aux _ fun t ht ↦ hint_t x ht]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp_rw [hexpand_sq x t]
    rw [integral_sum_aux _ fun i _ ↦
      integrable_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hderiv_sum : HasDerivAt
      (fun x ↦ ∑ t ∈ Finset.range T, ∑ i : Fin 8, ∑ j : Fin 8,
        ((1 / 2 : ℝ) * f t i x * f t j x) * (∫ ω, Z t i ω * Z t j ω ∂P))
      (∑ t ∈ Finset.range T, ∑ i : Fin 8, ∑ j : Fin 8,
        ((1 / 2 : ℝ) * (f' t i * f t j θ + f t i θ * f' t j)) *
          (∫ ω, Z t i ω * Z t j ω ∂P)) θ := by
    refine HasDerivAt.fun_sum fun t ht ↦ HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ ?_
    have hij := (((hf t ht i).const_mul (1 / 2 : ℝ)).mul (hf t ht j)).mul_const
      (∫ ω, Z t i ω * Z t j ω ∂P)
    exact hij.congr_deriv (by ring)
  rw [hfn_eq]
  refine hderiv_sum.congr_deriv ?_
  have hexpand_deriv : ∀ (t : ℕ) (ω : Ω),
      (∑ i : Fin 8, f t i θ * Z t i ω) * (∑ j : Fin 8, f' t j * Z t j ω) =
        ∑ i : Fin 8, ∑ j : Fin 8,
          ((1 / 2 : ℝ) * (f' t i * f t j θ + f t i θ * f' t j)) * (Z t i ω * Z t j ω) :=
    fun t ω ↦ by
      have h1 : (∑ i : Fin 8, f t i θ * Z t i ω) * (∑ j : Fin 8, f' t j * Z t j ω) =
          ∑ i : Fin 8, ∑ j : Fin 8, (f t i θ * f' t j) * (Z t i ω * Z t j ω) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ j : Fin 8, f' t j * Z t j ω) * (∑ i : Fin 8, f t i θ * Z t i ω) =
          ∑ i : Fin 8, ∑ j : Fin 8, (f' t i * f t j θ) * (Z t i ω * Z t j ω) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hhalf : (∑ i : Fin 8, f t i θ * Z t i ω) * (∑ j : Fin 8, f' t j * Z t j ω) =
          (1 / 2 : ℝ) * ((∑ j : Fin 8, f' t j * Z t j ω) * (∑ i : Fin 8, f t i θ * Z t i ω) +
            (∑ i : Fin 8, f t i θ * Z t i ω) * (∑ j : Fin 8, f' t j * Z t j ω)) := by ring
      rw [hhalf, h2, h1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_dt : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦
        (∑ i : Fin 8, f t i θ * Z t i ω) * (∑ j : Fin 8, f' t j * Z t j ω)) P := fun t ht ↦ by
    simp_rw [hexpand_deriv t]
    exact integrable_sum_aux _ fun i _ ↦
      integrable_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _
  rw [integral_sum_aux _ hint_dt]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  simp_rw [hexpand_deriv t]
  rw [integral_sum_aux _ fun i _ ↦
    integrable_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_aux _ fun j _ ↦ (hint_prod t ht i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

private def tdDeriv1 (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 0 => repairedParamP00Deriv1 T (t + 1) θ1
  | 2 => repairedParamP11Deriv1 T (t + 1) θ1 θ2 θ3 θ4 θ5
  | 3 => -repairedParamP00Deriv1 T t θ1
  | 5 => -repairedParamP11Deriv1 T t θ1 θ2 θ3 θ4 θ5
  | 6 => -((lam / 2) * θ1⁻¹ * ((T - t - 1 : ℕ) : ℝ))
  | _ => 0

private def tdDeriv2 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 1 => 2 * repairedParamP01Deriv2 T (t + 1) θ2
  | 2 => repairedParamP11Deriv2 T (t + 1) θ1 θ2 θ3 θ4 θ5
  | 4 => -(2 * repairedParamP01Deriv2 T t θ2)
  | 5 => -repairedParamP11Deriv2 T t θ1 θ2 θ3 θ4 θ5
  | _ => 0

private def tdDeriv3 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 2 => repairedParamP11Deriv3 T (t + 1) θ1 θ2 θ3 θ4 θ5
  | 5 => -repairedParamP11Deriv3 T t θ1 θ2 θ3 θ4 θ5
  | _ => 0

private def tdDeriv4 (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 2 => repairedParamP11Deriv4 T (t + 1) θ1 θ2 θ3 θ5
  | 5 => -repairedParamP11Deriv4 T t θ1 θ2 θ3 θ5
  | 6 => (lam / 2) * θ4⁻¹
  | _ => 0

private def tdDeriv5 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : Fin 8 → ℝ
  | 2 => repairedParamP11Deriv5 T (t + 1) θ1 θ2 θ3 θ4 θ5
  | 5 => -repairedParamP11Deriv5 T t θ1 θ2 θ3 θ4 θ5
  | _ => 0

private lemma hasDerivAt_tdCoeff_theta1 (T : ℕ) {t : ℕ} (ht : t ∈ Finset.range T) (lam : ℝ)
    {θ1 : ℝ} (hθ1 : θ1 ≠ 0) (θ2 θ3 θ4 θ5 : ℝ) (i : Fin 8) :
    HasDerivAt (fun x ↦ tdCoeff T t lam x θ2 θ3 θ4 θ5 i)
      (tdDeriv1 T t lam θ1 θ2 θ3 θ4 θ5 i) θ1 := by
  fin_cases i
  · exact hasDerivAt_paramP00 T (t + 1) θ1
  · exact hasDerivAt_const θ1 _
  · exact hasDerivAt_paramP11_theta1 T (t + 1) hθ1 θ2 θ3 θ4 θ5
  · exact (hasDerivAt_paramP00 T t θ1).neg
  · exact hasDerivAt_const θ1 _
  · exact (hasDerivAt_paramP11_theta1 T t hθ1 θ2 θ3 θ4 θ5).neg
  · refine ((hasDerivAt_paramValueConst_theta1 T (t + 1) lam hθ1 θ4).sub
      (hasDerivAt_paramValueConst_theta1 T t lam hθ1 θ4)).congr_deriv ?_
    change _ = -((lam / 2) * θ1⁻¹ * ((T - t - 1 : ℕ) : ℝ))
    have hcast : ((T - t - 1 : ℕ) : ℝ) = (T : ℝ) - t - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub (Finset.mem_range.mp ht)]; push_cast; ring
    rw [hcast]; push_cast; ring
  · exact hasDerivAt_const θ1 _

private lemma hasDerivAt_tdCoeff_theta2 (T t : ℕ) (lam θ1 : ℝ) {θ2 : ℝ} (hθ2 : θ2 ≠ 0)
    (θ3 θ4 θ5 : ℝ) (i : Fin 8) :
    HasDerivAt (fun x ↦ tdCoeff T t lam θ1 x θ3 θ4 θ5 i)
      (tdDeriv2 T t θ1 θ2 θ3 θ4 θ5 i) θ2 := by
  fin_cases i
  · exact hasDerivAt_const θ2 _
  · refine (((hasDerivAt_pow (T - (t + 1)) θ2).const_mul 2).neg).congr_deriv ?_
    change _ = 2 * repairedParamP01Deriv2 T (t + 1) θ2
    rw [repairedParamP01Deriv2_def]; ring
  · exact hasDerivAt_paramP11_theta2 T (t + 1) θ1 hθ2 θ3 θ4 θ5
  · exact hasDerivAt_const θ2 _
  · refine ((hasDerivAt_pow (T - t) θ2).const_mul 2).congr_deriv ?_
    change _ = -(2 * repairedParamP01Deriv2 T t θ2)
    rw [repairedParamP01Deriv2_def]; ring
  · exact (hasDerivAt_paramP11_theta2 T t θ1 hθ2 θ3 θ4 θ5).neg
  · exact hasDerivAt_const θ2 _
  · exact hasDerivAt_const θ2 _

private lemma hasDerivAt_tdCoeff_theta3 (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) (i : Fin 8) :
    HasDerivAt (fun x ↦ tdCoeff T t lam θ1 θ2 x θ4 θ5 i)
      (tdDeriv3 T t θ1 θ2 θ3 θ4 θ5 i) θ3 := by
  fin_cases i
  · exact hasDerivAt_const θ3 _
  · exact hasDerivAt_const θ3 _
  · exact hasDerivAt_paramP11_theta3 T (t + 1) θ1 θ2 θ3 θ4 θ5
  · exact hasDerivAt_const θ3 _
  · exact hasDerivAt_const θ3 _
  · exact (hasDerivAt_paramP11_theta3 T t θ1 θ2 θ3 θ4 θ5).neg
  · exact hasDerivAt_const θ3 _
  · exact hasDerivAt_const θ3 _

private lemma hasDerivAt_tdCoeff_theta4 (T t : ℕ) (lam θ1 θ2 θ3 : ℝ) {θ4 : ℝ} (hθ4 : θ4 ≠ 0)
    (θ5 : ℝ) (i : Fin 8) :
    HasDerivAt (fun x ↦ tdCoeff T t lam θ1 θ2 θ3 x θ5 i)
      (tdDeriv4 T t lam θ1 θ2 θ3 θ4 θ5 i) θ4 := by
  fin_cases i
  · exact hasDerivAt_const θ4 _
  · exact hasDerivAt_const θ4 _
  · exact hasDerivAt_paramP11_theta4 T (t + 1) θ1 θ2 θ3 θ4 θ5
  · exact hasDerivAt_const θ4 _
  · exact hasDerivAt_const θ4 _
  · exact (hasDerivAt_paramP11_theta4 T t θ1 θ2 θ3 θ4 θ5).neg
  · refine ((hasDerivAt_paramValueConst_theta4 T (t + 1) lam θ1 hθ4).sub
      (hasDerivAt_paramValueConst_theta4 T t lam θ1 hθ4)).congr_deriv ?_
    dsimp [tdDeriv4]; push_cast; ring
  · exact hasDerivAt_const θ4 _

private lemma hasDerivAt_tdCoeff_theta5 (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) (i : Fin 8) :
    HasDerivAt (fun x ↦ tdCoeff T t lam θ1 θ2 θ3 θ4 x i)
      (tdDeriv5 T t θ1 θ2 θ3 θ4 θ5 i) θ5 := by
  fin_cases i
  · exact hasDerivAt_const θ5 _
  · exact hasDerivAt_const θ5 _
  · exact hasDerivAt_paramP11_theta5 T (t + 1) θ1 θ2 θ3 θ4 θ5
  · exact hasDerivAt_const θ5 _
  · exact hasDerivAt_const θ5 _
  · exact (hasDerivAt_paramP11_theta5 T t θ1 θ2 θ3 θ4 θ5).neg
  · exact hasDerivAt_const θ5 _
  · exact hasDerivAt_const θ5 _

private lemma hasDerivAt_sample_of_tdCoeff (T : ℕ) (lam : ℝ)
    (θ1f θ2f θ3f θ4f θ5f : ℝ → ℝ) (d : ℕ → Fin 8 → ℝ) (g : ℕ → ℝ)
    (xPath lPath negEnt : ℕ → ℝ) (θ : ℝ)
    (hd : ∀ t ∈ Finset.range T, ∀ i : Fin 8,
      HasDerivAt (fun x ↦ tdCoeff T t lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x) i) (d t i) θ)
    (hg : ∀ t ∈ Finset.range T, ∑ i : Fin 8, d t i * tdBasisPt t xPath lPath negEnt i = g t) :
    HasDerivAt
      (fun x ↦ paramBellmanSampleLoss T lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x)
        xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam (θ1f θ) (θ2f θ) (θ3f θ) (θ4f θ) (θ5f θ)
          xPath lPath negEnt * g t) θ := by
  simp_rw [paramBellmanSampleLoss_def]
  refine hasDerivAt_half_sum_sq T
    (fun x t ↦ paramBellmanTDError T t lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x)
      xPath lPath negEnt) g θ fun t ht ↦ ?_
  simp_rw [paramBellmanTDError_eq_tdBasis]
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hd t ht i).mul_const (tdBasisPt t xPath lPath negEnt i)).congr_deriv (hg t ht)

private lemma hasDerivAt_expected_of_tdCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℕ) (lam : ℝ)
    (θ1f θ2f θ3f θ4f θ5f : ℝ → ℝ) (d : ℕ → Fin 8 → ℝ) (g : Ω → ℕ → ℝ)
    (xPath lPath negEnt : Ω → ℕ → ℝ) (θ : ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P)
    (hd : ∀ t ∈ Finset.range T, ∀ i : Fin 8,
      HasDerivAt (fun x ↦ tdCoeff T t lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x) i) (d t i) θ)
    (hg : ∀ ω, ∀ t ∈ Finset.range T,
      ∑ i : Fin 8, d t i * tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i = g ω t) :
    HasDerivAt
      (fun x ↦ paramBellmanExpectedLoss P T lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x)
        xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam (θ1f θ) (θ2f θ) (θ3f θ) (θ4f θ) (θ5f θ)
          (xPath ω) (lPath ω) (negEnt ω) * g ω t ∂P) θ := by
  have hfn : (fun x ↦ paramBellmanExpectedLoss P T lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x)
        xPath lPath negEnt) =
      fun x ↦ ∫ ω, (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
        (∑ i : Fin 8, tdCoeff T t lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x) i *
          tdBasisPt t (xPath ω) (lPath ω) (negEnt ω) i) ^ 2 ∂P :=
    funext fun x ↦ by
      simp_rw [paramBellmanExpectedLoss_def, paramBellmanSampleLoss_def,
        paramBellmanTDError_eq_tdBasis]
  rw [hfn]
  have hmain := hasDerivAt_integral_half_sum_sq_fin8 T
    (fun t i x ↦ tdCoeff T t lam (θ1f x) (θ2f x) (θ3f x) (θ4f x) (θ5f x) i) d
    xPath lPath negEnt θ hx hl hEnt hd
  refine hmain.congr_deriv (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← paramBellmanTDError_eq_tdBasis, hg ω t ht]

/-! ### 2. Concrete Repaired Sample and Expected Bellman-Loss Gradients -/

/-- **Repaired sample gradient of `paramBellmanSampleLoss` with respect to `\theta_1`
(`\theta_1 \neq 0`)**: includes both the quadratic state/liability partial derivatives and the
logarithmic-constant derivative `-(\lambda / 2) \theta_1^{-1} (T - t - 1)`. -/
theorem hasDerivAt_paramBellmanSampleLoss_theta1 (T : ℕ) (lam : ℝ) {θ1 : ℝ} (hθ1 : θ1 ≠ 0)
    (θ2 θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : ℕ → ℝ) :
    HasDerivAt (fun x ↦ paramBellmanSampleLoss T lam x θ2 θ3 θ4 θ5 xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt *
          (repairedParamP00Deriv1 T (t + 1) θ1 * (xPath (t + 1)) ^ 2 +
            repairedParamP11Deriv1 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath (t + 1)) ^ 2 -
            repairedParamP00Deriv1 T t θ1 * (xPath t) ^ 2 -
            repairedParamP11Deriv1 T t θ1 θ2 θ3 θ4 θ5 * (lPath t) ^ 2 -
            (lam / 2) * θ1⁻¹ * ((T - t - 1 : ℕ) : ℝ))) θ1 :=
  hasDerivAt_sample_of_tdCoeff T lam id (fun _ ↦ θ2) (fun _ ↦ θ3) (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv1 T t lam θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ1
    (fun t ht i ↦ hasDerivAt_tdCoeff_theta1 T ht lam hθ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv1]; ring)

/-- **Repaired sample gradient of `paramBellmanSampleLoss` with respect to `\theta_2`
(`\theta_2 \neq 0`)**. -/
theorem hasDerivAt_paramBellmanSampleLoss_theta2 (T : ℕ) (lam θ1 : ℝ) {θ2 : ℝ} (hθ2 : θ2 ≠ 0)
    (θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : ℕ → ℝ) :
    HasDerivAt (fun x ↦ paramBellmanSampleLoss T lam θ1 x θ3 θ4 θ5 xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt *
          (2 * repairedParamP01Deriv2 T (t + 1) θ2 * xPath (t + 1) * lPath (t + 1) +
            repairedParamP11Deriv2 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath (t + 1)) ^ 2 -
            2 * repairedParamP01Deriv2 T t θ2 * xPath t * lPath t -
            repairedParamP11Deriv2 T t θ1 θ2 θ3 θ4 θ5 * (lPath t) ^ 2)) θ2 :=
  hasDerivAt_sample_of_tdCoeff T lam (fun _ ↦ θ1) id (fun _ ↦ θ3) (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv2 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ2
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta2 T t lam θ1 hθ2 θ3 θ4 θ5 i)
    (fun _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv2]; ring)

/-- **Repaired sample gradient of `paramBellmanSampleLoss` with respect to `\theta_3`**
(multiplying `\partial P_{t,11} / \partial \theta_3` by `l_{t+1}^2, l_t^2` rather than
`x_{t+1}^2, x_t^2`). -/
theorem hasDerivAt_paramBellmanSampleLoss_theta3 (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    HasDerivAt (fun x ↦ paramBellmanSampleLoss T lam θ1 θ2 x θ4 θ5 xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt *
          (repairedParamP11Deriv3 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath (t + 1)) ^ 2 -
            repairedParamP11Deriv3 T t θ1 θ2 θ3 θ4 θ5 * (lPath t) ^ 2)) θ3 :=
  hasDerivAt_sample_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) id (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv3 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ3
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta3 T t lam θ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv3]; ring)

/-- **Repaired sample gradient of `paramBellmanSampleLoss` with respect to `\theta_4`
(`\theta_4 \neq 0`)** (multiplying `\partial P_{t,11} / \partial \theta_4` by `l_{t+1}^2, l_t^2`,
keeping `\theta_3^2`, and restoring `+(\lambda / 2) \theta_4^{-1}`). -/
theorem hasDerivAt_paramBellmanSampleLoss_theta4 (T : ℕ) (lam θ1 θ2 θ3 : ℝ) {θ4 : ℝ}
    (hθ4 : θ4 ≠ 0) (θ5 : ℝ) (xPath lPath negEnt : ℕ → ℝ) :
    HasDerivAt (fun x ↦ paramBellmanSampleLoss T lam θ1 θ2 θ3 x θ5 xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt *
          (repairedParamP11Deriv4 T (t + 1) θ1 θ2 θ3 θ5 * (lPath (t + 1)) ^ 2 -
            repairedParamP11Deriv4 T t θ1 θ2 θ3 θ5 * (lPath t) ^ 2 +
            (lam / 2) * θ4⁻¹)) θ4 :=
  hasDerivAt_sample_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) (fun _ ↦ θ3) id (fun _ ↦ θ5)
    (fun t ↦ tdDeriv4 T t lam θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ4
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta4 T t lam θ1 θ2 θ3 hθ4 θ5 i)
    (fun _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv4]; ring)

/-- **Repaired sample gradient of `paramBellmanSampleLoss` with respect to `\theta_5`**
(multiplying `\partial P_{t,11} / \partial \theta_5` by `l_{t+1}^2, l_t^2` rather than
`x_{t+1}^2, x_t^2`). -/
theorem hasDerivAt_paramBellmanSampleLoss_theta5 (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    HasDerivAt (fun x ↦ paramBellmanSampleLoss T lam θ1 θ2 θ3 θ4 x xPath lPath negEnt)
      (∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt *
          (repairedParamP11Deriv5 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath (t + 1)) ^ 2 -
            repairedParamP11Deriv5 T t θ1 θ2 θ3 θ4 θ5 * (lPath t) ^ 2)) θ5 :=
  hasDerivAt_sample_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) (fun _ ↦ θ3) (fun _ ↦ θ4) id
    (fun t ↦ tdDeriv5 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ5
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta5 T t lam θ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv5]; ring)

/-- **Repaired expected Bellman loss gradient with respect to `\theta_1` (`\theta_1 \neq 0`)**:
differentiation under the expectation `\mathbb{E}[\cdot]` for any `L^4(P)` state trajectory
`(xPath, lPath)` and `L^2(P)` negative-entropy process `negEnt`. -/
theorem hasDerivAt_paramBellmanExpectedLoss_theta1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (lam : ℝ) {θ1 : ℝ} (hθ1 : θ1 ≠ 0)
    (θ2 θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P) :
    HasDerivAt (fun x ↦ paramBellmanExpectedLoss P T lam x θ2 θ3 θ4 θ5 xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) *
          (repairedParamP00Deriv1 T (t + 1) θ1 * (xPath ω (t + 1)) ^ 2 +
            repairedParamP11Deriv1 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath ω (t + 1)) ^ 2 -
            repairedParamP00Deriv1 T t θ1 * (xPath ω t) ^ 2 -
            repairedParamP11Deriv1 T t θ1 θ2 θ3 θ4 θ5 * (lPath ω t) ^ 2 -
            (lam / 2) * θ1⁻¹ * ((T - t - 1 : ℕ) : ℝ)) ∂P) θ1 :=
  hasDerivAt_expected_of_tdCoeff T lam id (fun _ ↦ θ2) (fun _ ↦ θ3) (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv1 T t lam θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ1 hx hl hEnt
    (fun t ht i ↦ hasDerivAt_tdCoeff_theta1 T ht lam hθ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv1]; ring)

/-- **Repaired expected Bellman loss gradient with respect to `\theta_2` (`\theta_2 \neq 0`)**. -/
theorem hasDerivAt_paramBellmanExpectedLoss_theta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (lam θ1 : ℝ) {θ2 : ℝ} (hθ2 : θ2 ≠ 0)
    (θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P) :
    HasDerivAt (fun x ↦ paramBellmanExpectedLoss P T lam θ1 x θ3 θ4 θ5 xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) *
          (2 * repairedParamP01Deriv2 T (t + 1) θ2 * xPath ω (t + 1) * lPath ω (t + 1) +
            repairedParamP11Deriv2 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath ω (t + 1)) ^ 2 -
            2 * repairedParamP01Deriv2 T t θ2 * xPath ω t * lPath ω t -
            repairedParamP11Deriv2 T t θ1 θ2 θ3 θ4 θ5 * (lPath ω t) ^ 2) ∂P) θ2 :=
  hasDerivAt_expected_of_tdCoeff T lam (fun _ ↦ θ1) id (fun _ ↦ θ3) (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv2 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ2 hx hl hEnt
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta2 T t lam θ1 hθ2 θ3 θ4 θ5 i)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv2]; ring)

/-- **Repaired expected Bellman loss gradient with respect to `\theta_3`**. -/
theorem hasDerivAt_paramBellmanExpectedLoss_theta3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : Ω → ℕ → ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P) :
    HasDerivAt (fun x ↦ paramBellmanExpectedLoss P T lam θ1 θ2 x θ4 θ5 xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) *
          (repairedParamP11Deriv3 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath ω (t + 1)) ^ 2 -
            repairedParamP11Deriv3 T t θ1 θ2 θ3 θ4 θ5 * (lPath ω t) ^ 2) ∂P) θ3 :=
  hasDerivAt_expected_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) id (fun _ ↦ θ4) (fun _ ↦ θ5)
    (fun t ↦ tdDeriv3 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ3 hx hl hEnt
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta3 T t lam θ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv3]; ring)

/-- **Repaired expected Bellman loss gradient with respect to `\theta_4` (`\theta_4 \neq 0`)**. -/
theorem hasDerivAt_paramBellmanExpectedLoss_theta4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (lam θ1 θ2 θ3 : ℝ) {θ4 : ℝ} (hθ4 : θ4 ≠ 0)
    (θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P) :
    HasDerivAt (fun x ↦ paramBellmanExpectedLoss P T lam θ1 θ2 θ3 x θ5 xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) *
          (repairedParamP11Deriv4 T (t + 1) θ1 θ2 θ3 θ5 * (lPath ω (t + 1)) ^ 2 -
            repairedParamP11Deriv4 T t θ1 θ2 θ3 θ5 * (lPath ω t) ^ 2 +
            (lam / 2) * θ4⁻¹) ∂P) θ4 :=
  hasDerivAt_expected_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) (fun _ ↦ θ3) id (fun _ ↦ θ5)
    (fun t ↦ tdDeriv4 T t lam θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ4 hx hl hEnt
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta4 T t lam θ1 θ2 θ3 hθ4 θ5 i)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv4]; ring)

/-- **Repaired expected Bellman loss gradient with respect to `\theta_5`**. -/
theorem hasDerivAt_paramBellmanExpectedLoss_theta5 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : Ω → ℕ → ℝ)
    (hx : ∀ s ≤ T, MemLp (fun ω ↦ xPath ω s) 4 P)
    (hl : ∀ s ≤ T, MemLp (fun ω ↦ lPath ω s) 4 P)
    (hEnt : ∀ t < T, MemLp (fun ω ↦ negEnt ω t) 2 P) :
    HasDerivAt (fun x ↦ paramBellmanExpectedLoss P T lam θ1 θ2 θ3 θ4 x xPath lPath negEnt)
      (∫ ω, ∑ t ∈ Finset.range T,
        paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) *
          (repairedParamP11Deriv5 T (t + 1) θ1 θ2 θ3 θ4 θ5 * (lPath ω (t + 1)) ^ 2 -
            repairedParamP11Deriv5 T t θ1 θ2 θ3 θ4 θ5 * (lPath ω t) ^ 2) ∂P) θ5 :=
  hasDerivAt_expected_of_tdCoeff T lam (fun _ ↦ θ1) (fun _ ↦ θ2) (fun _ ↦ θ3) (fun _ ↦ θ4) id
    (fun t ↦ tdDeriv5 T t θ1 θ2 θ3 θ4 θ5) _ xPath lPath negEnt θ5 hx hl hEnt
    (fun t _ i ↦ hasDerivAt_tdCoeff_theta5 T t lam θ1 θ2 θ3 θ4 θ5 i)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_eight, tdBasisPt, tdDeriv5]; ring)

/-! ### 3. Section 5 Market Witness for Expected Bellman-Loss Gradients -/

/-- Joint intended-domain non-vacuity witness on `section5MarketMVALM` (`T = 12`) and
`(StdGaussianPair, volume)`: constructs a correlated Gaussian market trajectory `(xPath, lPath)`
starting at `(1, 0.1)` with negative-entropy process `negEnt` from `mvOptimalPolicy` such that
`(xPath ω 1, lPath ω 1)` follows the exact MV-ALM step under `correlatedWhiteNoiseStd`, all `L^4`
and `L^2` moment hypotheses hold, `θ_1* ≠ 0`, `θ_2* ≠ 0`, `θ_4* ≠ 0`, and all five expected
Bellman-loss `DifferentiableAt` / `HasDerivAt` conclusions hold simultaneously. -/
theorem section5MarketMVALM_expectedGradient_witness :
    let p := section5MarketMVALM
    let sv := p.B ^ 2 + p.D ^ 2
    let θ1 := p.A ^ 2 * p.D ^ 2 / sv
    let θ2 := p.A * (p.aBar * p.D ^ 2 - p.rho * p.B * p.cBar * p.D) / sv
    let θ3 := p.aBar * p.B + p.rho * p.cBar * p.D
    let θ4 := sv⁻¹
    let θ5 := p.aBar ^ 2 + p.cBar ^ 2
    ∃ (hρ : p.rho ^ 2 ≤ 1) (xPath lPath negEnt : StdGaussianPair → ℕ → ℝ),
      θ1 ≠ 0 ∧ θ2 ≠ 0 ∧ θ4 ≠ 0 ∧
      (∀ ω, xPath ω 0 = 1 ∧ lPath ω 0 = 0.1 ∧
        xPath ω 1 = p.A * 1 + p.B * 1 + p.D * 1 * (correlatedWhiteNoiseStd p.rho hρ).wX ω ∧
        lPath ω 1 = p.aBar * 0.1 + p.cBar * 0.1 * (correlatedWhiteNoiseStd p.rho hρ).wY ω) ∧
      (∀ ω t, t < p.T →
        negEnt ω t = (-InformationTheory.diffEntropy
          (mvOptimalPolicy p t (xPath ω t) (lPath ω t))).toReal) ∧
      (∀ s ≤ p.T, MemLp (fun ω ↦ xPath ω s) 4 (volume : Measure StdGaussianPair)) ∧
      (∀ s ≤ p.T, MemLp (fun ω ↦ lPath ω s) 4 (volume : Measure StdGaussianPair)) ∧
      (∀ t < p.T, MemLp (fun ω ↦ negEnt ω t) 2 (volume : Measure StdGaussianPair)) ∧
      DifferentiableAt ℝ
        (fun x ↦ paramBellmanExpectedLoss (volume : Measure StdGaussianPair)
          p.T p.lam x θ2 θ3 θ4 θ5 xPath lPath negEnt) θ1 ∧
      DifferentiableAt ℝ
        (fun x ↦ paramBellmanExpectedLoss (volume : Measure StdGaussianPair)
          p.T p.lam θ1 x θ3 θ4 θ5 xPath lPath negEnt) θ2 ∧
      DifferentiableAt ℝ
        (fun x ↦ paramBellmanExpectedLoss (volume : Measure StdGaussianPair)
          p.T p.lam θ1 θ2 x θ4 θ5 xPath lPath negEnt) θ3 ∧
      DifferentiableAt ℝ
        (fun x ↦ paramBellmanExpectedLoss (volume : Measure StdGaussianPair)
          p.T p.lam θ1 θ2 θ3 x θ5 xPath lPath negEnt) θ4 ∧
      DifferentiableAt ℝ
        (fun x ↦ paramBellmanExpectedLoss (volume : Measure StdGaussianPair)
          p.T p.lam θ1 θ2 θ3 θ4 x xPath lPath negEnt) θ5 := by
  intro p sv θ1 θ2 θ3 θ4 θ5
  have hρ : p.rho ^ 2 ≤ 1 := by simp [p]; norm_num
  set noise := correlatedWhiteNoiseStd p.rho hρ
  let xPath : StdGaussianPair → ℕ → ℝ := fun ω s ↦
    if s = 0 then 1 else p.A ^ s * 1 + p.B * 1 + p.D * 1 * Prod.fst ω
  let lPath : StdGaussianPair → ℕ → ℝ := fun ω s ↦
    if s = 0 then 0.1
    else p.aBar ^ s * 0.1 + p.cBar * 0.1 *
      (p.rho * Prod.fst ω + Real.sqrt (1 - p.rho ^ 2) * Prod.snd ω)
  let negEnt : StdGaussianPair → ℕ → ℝ := fun ω t ↦
    (-InformationTheory.diffEntropy (mvOptimalPolicy p t (xPath ω t) (lPath ω t))).toReal
  have hθ1 : θ1 ≠ 0 := by dsimp [p, sv, θ1]; simp; norm_num
  have hθ2 : θ2 ≠ 0 := by dsimp [p, sv, θ2]; simp; norm_num
  have hθ4 : θ4 ≠ 0 := by dsimp [p, sv, θ4]; simp; norm_num
  set μ₁ : Measure ℝ := gaussianReal 0 1
  have h4_id : MemLp (id : ℝ → ℝ) 4 μ₁ := memLp_id_gaussianReal 4
  have h4_fst : MemLp (fun q : StdGaussianPair ↦ Prod.fst q) 4 volume :=
    h4_id.comp_measurePreserving
      (measurePreserving_fst : MeasurePreserving Prod.fst (μ₁.prod μ₁) μ₁)
  have h4_snd : MemLp (fun q : StdGaussianPair ↦ Prod.snd q) 4 volume :=
    h4_id.comp_measurePreserving
      (measurePreserving_snd : MeasurePreserving Prod.snd (μ₁.prod μ₁) μ₁)
  have hx : ∀ s ≤ p.T, MemLp (fun ω ↦ xPath ω s) 4 (volume : Measure StdGaussianPair) :=
    fun s _ ↦ by
      by_cases hs : s = 0
      · subst hs; simpa [xPath] using memLp_const (1 : ℝ)
      · have hpt : (fun ω : StdGaussianPair ↦ xPath ω s) =
            fun ω ↦ (p.A ^ s * 1 + p.B * 1) + (p.D * 1) * Prod.fst ω :=
          funext fun ω ↦ by simp [xPath, hs, add_assoc]
        rw [hpt]
        exact (memLp_const _).add (h4_fst.const_mul _)
  have hl : ∀ s ≤ p.T, MemLp (fun ω ↦ lPath ω s) 4 (volume : Measure StdGaussianPair) :=
    fun s _ ↦ by
      by_cases hs : s = 0
      · subst hs; simpa [lPath] using memLp_const (0.1 : ℝ)
      · have hpt : (fun ω : StdGaussianPair ↦ lPath ω s) =
            fun ω ↦ (p.aBar ^ s * 0.1) +
              ((p.cBar * 0.1 * p.rho) * Prod.fst ω +
                (p.cBar * 0.1 * Real.sqrt (1 - p.rho ^ 2)) * Prod.snd ω) :=
          funext fun ω ↦ by simp [lPath, hs]; ring
        rw [hpt]
        exact (memLp_const _).add ((h4_fst.const_mul _).add (h4_snd.const_mul _))
  have hEnt : ∀ t < p.T, MemLp (fun ω ↦ negEnt ω t) 2 (volume : Measure StdGaussianPair) :=
    fun t _ ↦ by
      set v : ℝ≥0 := (mvGreedyVar p (mvOptimalMatrix p (t + 1))).toNNReal
      have hv_pos : 0 < mvGreedyVar p (mvOptimalMatrix p (t + 1)) :=
        div_pos p.hlam
          (mul_pos (mul_pos (by norm_num) p.bd_pos) (mvOptimalMatrix_00_pos p (t + 1)))
      have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
      have hpt : (fun ω : StdGaussianPair ↦ negEnt ω t) =
          fun _ ↦ -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ))) :=
        funext fun ω ↦ by
          dsimp only [negEnt]
          rw [mvOptimalPolicy_def, mvGreedyPolicy_def,
            InformationTheory.diffEntropy_gaussianReal _ hv_ne, ← EReal.coe_neg, EReal.toReal_coe]
      rw [hpt]
      exact memLp_const _
  refine ⟨hρ, xPath, lPath, negEnt, hθ1, hθ2, hθ4, ?_, fun _ _ _ ↦ rfl, hx, hl, hEnt,
    (hasDerivAt_paramBellmanExpectedLoss_theta1 p.T p.lam hθ1 θ2 θ3 θ4 θ5
      xPath lPath negEnt hx hl hEnt).differentiableAt,
    (hasDerivAt_paramBellmanExpectedLoss_theta2 p.T p.lam θ1 hθ2 θ3 θ4 θ5
      xPath lPath negEnt hx hl hEnt).differentiableAt,
    (hasDerivAt_paramBellmanExpectedLoss_theta3 p.T p.lam θ1 θ2 θ3 θ4 θ5
      xPath lPath negEnt hx hl hEnt).differentiableAt,
    (hasDerivAt_paramBellmanExpectedLoss_theta4 p.T p.lam θ1 θ2 θ3 hθ4 θ5
      xPath lPath negEnt hx hl hEnt).differentiableAt,
    (hasDerivAt_paramBellmanExpectedLoss_theta5 p.T p.lam θ1 θ2 θ3 θ4 θ5
      xPath lPath negEnt hx hl hEnt).differentiableAt⟩
  intro ω
  exact ⟨by simp [xPath], by simp [lPath], by simp [xPath], by simp [lPath]⟩

end Papers.arxiv_2412_05906
