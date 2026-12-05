module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v1),
   https://arxiv.org/abs/2410.04328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04328.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# KL-Constrained Maximum-Entropy Optimization and Temperature Scaling for OD-Stega

Formalization of the Kullback–Leibler constrained maximum-entropy optimization problem, its
closed-form temperature-scaling solution, monotonicity and intermediate-value solvability, KKT
stationarity certificate, adaptive KL budget selection, and closed-endpoint boundary counterexample
from *OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
(`arXiv:2410.04328v1`).

## Main declarations

- **KL-constrained feasibility**: `IsKLFeasible`, `isKLFeasible_def`, `isKLFeasible_iff`,
  `isKLFeasible_self`, `isKLFeasible_uniformOnSupport`, `isKLFeasible_mono`,
  `isKLFeasible_zero_iff`, `isKLFeasible_iff_klDiv_le`, `isKLFeasible_iff_discreteKLDivBase_le`.
- **Lagrange-multiplier tilting and variational identity**: `klTiltedOfU`, `klTiltedOfU_def`,
  `klTiltedOfU_zero`, `support_klTiltedOfU`, `klTiltedOfU_apply_toReal`,
  `klTiltedOfU_eq_tempScale`, `tempScale_eq_klTiltedOfU`, `expTilted_kl_entropy_identity`,
  `discreteKLDivPMF_expTilted_eq`.
- **Differentiability, monotonicity, limits, and intermediate-value solvability**:
  `hasDerivAt_tiltedPartition`, `hasDerivAt_discreteKLDivPMF_expTilted`,
  `deriv_discreteKLDivPMF_expTilted_nonpos`, `deriv_discreteKLDivPMF_expTilted_neg_of_ne`,
  `continuous_discreteKLDivPMF_expTilted`, `antitoneOn_discreteKLDivPMF_expTilted`,
  `strictAntiOn_discreteKLDivPMF_expTilted_of_ne`, `monotoneOn_discreteKLDivPMF_tempScale`,
  `strictMonoOn_discreteKLDivPMF_tempScale_of_ne`, `antitoneOn_discreteKLDivPMF_klTiltedOfU`,
  `strictAntiOn_discreteKLDivPMF_klTiltedOfU_of_ne`, `tendsto_discreteKLDivPMF_tempScale_atTop`,
  `tendsto_discreteKLDivPMF_klTiltedOfU_atTop`, `monotoneOn_pmfShannonEntropyReal_tempScale`,
  `strictMonoOn_pmfShannonEntropyReal_tempScale_of_ne`, `exists_expTilted_klDiv_eq`,
  `exists_tempScale_klDiv_eq`, `existsUnique_tempScale_klDiv_eq`, `exists_klTiltedOfU_klDiv_eq`,
  `existsUnique_klTiltedOfU_klDiv_eq`, `not_exists_klTiltedOfU_klDiv_eq_zero`.
- **Optimal KL-constrained distribution and global optimality**: `klOptimalTemp`,
  `klOptimalTemp_def`, `one_le_klOptimalTemp`, `klOptimalTemp_pos`,
  `discreteKLDivPMF_tempScale_klOptimalTemp`, `klOptimalTemp_zero`, `klOptimalTemp_eq_of_eq`,
  `klOptimalDist`, `klOptimalDist_def`, `klOptimalDist_of_neg`, `klOptimalDist_eq_tempScale_of_lt`,
  `klOptimalDist_eq_uniformOnSupport_of_ge`, `klOptimalDist_zero`, `support_klOptimalDist`,
  `discreteKLDivPMF_klOptimalDist`, `isKLFeasible_klOptimalDist`,
  `pmfShannonEntropyReal_le_klOptimalDist`, `pmfShannonEntropyReal_eq_klOptimalDist_iff`,
  `klOptimalDist_kkt_stationarity`, `klOptimalDist_kkt_stationarity_of_gt`,
  `pmfShannonEntropyBase_le_klOptimalDist`, `pmfShannonEntropyBase_eq_klOptimalDist_iff`.
- **Adaptive KL threshold selection**: `adaptiveDelta`, `adaptiveDelta_def`,
  `adaptiveDelta_nonneg`, `adaptiveDelta_zero`, `adaptiveDelta_pure`,
  `klOptimalDist_adaptiveDelta_zero`, `isKLFeasible_klOptimalDist_adaptiveDelta`,
  `pmfShannonEntropyReal_le_klOptimalDist_adaptiveDelta`.
- **Boundary and multiplier counterexamples**: `erratum_kl_closed_endpoint_counterexample`,
  `erratum_kl_lagrangian_omega_counterexample`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v1`):
- Section 3.1 (Eq. (1)–(5)): feasible set of the KL-constrained maximum-entropy program
  (`IsKLFeasible`).
- Section 3.2: optimal temperature-scaled distribution (`klOptimalTemp`,
  `klOptimalDist`, `pmfShannonEntropyReal_le_klOptimalDist`,
  `pmfShannonEntropyReal_eq_klOptimalDist_iff`) and monotonicity/solvability in $T \ge 1$
  (`monotoneOn_discreteKLDivPMF_tempScale`, `exists_tempScale_klDiv_eq`,
  `existsUnique_tempScale_klDiv_eq`).
- Section 3.3: entropy-proportional threshold $\delta_i = C H(P^i)$
  (`adaptiveDelta`).
- Appendix C (`\label{pf:KL_solution}`, `\label{eq:lagrangian}`–`\label{eq:KKT-stationarity}`,
  lines 512–580): KKT stationarity and dual certificate (`klTiltedOfU`,
  `klOptimalDist_kkt_stationarity`, `klOptimalDist_kkt_stationarity_of_gt`).
- Appendix D (`\label{sec:pflemma_ulargerthan0}`, lines 581–636): differentiability,
  monotonicity, asymptotic
  limits, and intermediate-value solvability (`hasDerivAt_discreteKLDivPMF_expTilted`,
  `antitoneOn_discreteKLDivPMF_klTiltedOfU`, `tendsto_discreteKLDivPMF_tempScale_atTop`,
  `tendsto_discreteKLDivPMF_klTiltedOfU_atTop`, `exists_klTiltedOfU_klDiv_eq`).

## Formalization Notes

1. **Closed upper endpoint $\delta = \delta_{\max}$ in temperature-scaling parameterization**
   (`ARR2025May_July.tex`, `arXiv:2410.04328v1`, Theorem 1 `\label{thm:Pxvalue_KL}`, line 201,
   and Lemma 1 `\label{lemma:ulargerthan0}`, line 230): the theorem and lemma state that for every
   $\delta \in [0, \delta_{\max}]$, there exists $T \ge 1$ such that the temperature-scaled
   distribution $Q^i(T)$ achieves $D_{\mathrm{KL}}(Q^i(T) \Vert P^i) = \delta$. When $P^i$ is
   non-uniform on its support, $1 / T > 0$ for every finite $T \ge 1$, so
   $D_{\mathrm{KL}}(Q^i(T) \Vert P^i) < \delta_{\max}$ and $H(Q^i(T)) < H(\mathrm{unif}(P^i))$
   strictly; $\delta = \delta_{\max}$ is attained only in the limit $T \to \infty$ (the uniform
   branch). Witnessed by `erratum_kl_closed_endpoint_counterexample` and resolved by restricting
   finite $T \ge 1$ to $[0, \delta_{\max})$ (`exists_tempScale_klDiv_eq`).
2. **Closed lower endpoint $\delta = 0$ and normalization multiplier $\omega$ in Appendix C–D**
   (`ARR2025May_July.tex`, `arXiv:2410.04328v1`, Appendix C KKT `Dual variables` display, line 575,
   and Appendix D, line 599): symmetrically, under $1 / T = u / (1 + u)$, the lower endpoint
   $\delta = 0$ corresponds to $T = 1$ ($u \to \infty$), so for non-uniform $P^i$ no finite
   $u \ge 0$ attains $D_{\mathrm{KL}} = 0$ (`not_exists_klTiltedOfU_klDiv_eq_zero`,
   `erratum_kl_lagrangian_omega_counterexample`) and Slater's condition fails at $\delta = 0$.
   Moreover, differentiating the natural-log Lagrangian `\label{eq:lagrangian}` (lines 514–517)
   via `\label{eq:KKT-stationarity}` (lines 522–525) gives normalization multiplier
   $\omega = (1 + u)(-1 + \log \sum_j {P_j^i}^{u/(1+u)})$ rather than
   $(1 + u)^{-1}(-1 + \log \sum_j {P_j^i}^{u/(1+u)})$
   (`erratum_kl_lagrangian_omega_counterexample`, `klOptimalDist_kkt_stationarity`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory Filter Topology Set

namespace Papers.arxiv_2410_04328

section KLFeasibility

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for the KL-constrained maximum-entropy problem: `Q` has support
contained in `P.support` and satisfies `discreteKLDivPMF Q P ≤ δ`. -/
def IsKLFeasible (P : PMF V) (δ : ℝ) (Q : PMF V) : Prop :=
  Q.support ⊆ P.support ∧ discreteKLDivPMF Q P ≤ δ

/-- Definitional unfolding of `IsKLFeasible`. -/
lemma isKLFeasible_def (P : PMF V) (δ : ℝ) (Q : PMF V) :
    IsKLFeasible P δ Q = (Q.support ⊆ P.support ∧ discreteKLDivPMF Q P ≤ δ) := by rfl

/-- Characterization of `IsKLFeasible P δ Q` by support inclusion and discrete KL bound. -/
@[simp, grind =]
lemma isKLFeasible_iff (P : PMF V) (δ : ℝ) (Q : PMF V) :
    IsKLFeasible P δ Q ↔ Q.support ⊆ P.support ∧ discreteKLDivPMF Q P ≤ δ := Iff.rfl

/-- The reference distribution `P` is KL-feasible for any nonnegative budget `0 ≤ δ`. -/
theorem isKLFeasible_self (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) : IsKLFeasible P δ P :=
  ⟨Set.Subset.rfl, by simpa using hδ⟩

/-- The uniform distribution on `P.support` is KL-feasible whenever `klMaxBudget P ≤ δ`. -/
theorem isKLFeasible_uniformOnSupport (P : PMF V) {δ : ℝ} (hδ : klMaxBudget P ≤ δ) :
    IsKLFeasible P δ (uniformOnSupport P) :=
  ⟨(support_uniformOnSupport P).subset, klMaxBudget_def P ▸ hδ⟩

/-- Monotonicity of `IsKLFeasible` in the KL budget `δ`. -/
theorem isKLFeasible_mono {P Q : PMF V} {δ₁ δ₂ : ℝ} (h : IsKLFeasible P δ₁ Q) (hδ : δ₁ ≤ δ₂) :
    IsKLFeasible P δ₂ Q :=
  ⟨h.1, h.2.trans hδ⟩

/-- At budget `δ = 0`, the only KL-feasible distribution is `P` itself. -/
theorem isKLFeasible_zero_iff (P Q : PMF V) : IsKLFeasible P 0 Q ↔ Q = P := by
  refine ⟨fun ⟨hsub, hle⟩ ↦ ?_, fun h ↦ h ▸ isKLFeasible_self P le_rfl⟩
  exact (discreteKLDivPMF_eq_zero_iff hsub).1 (le_antisymm hle (discreteKLDivPMF_nonneg hsub))

/-- Equivalence between `IsKLFeasible P δ Q` and the measure-theoretic KL divergence bound
`InformationTheory.klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal δ` for `0 ≤ δ`. -/
theorem isKLFeasible_iff_klDiv_le [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) (Q : PMF V) :
    IsKLFeasible P δ Q ↔ InformationTheory.klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal δ :=
  (klDiv_toMeasure_le_ofReal_iff Q P hδ).symm

/-- Equivalence between base-`b` KL feasibility and `IsKLFeasible P (Real.log b * δ) Q`
for `1 < b`. -/
theorem isKLFeasible_iff_discreteKLDivBase_le {b : ℝ} (hb : 1 < b) (P : PMF V) (δ : ℝ)
    (Q : PMF V) :
    IsKLFeasible P (Real.log b * δ) Q ↔
      Q.support ⊆ P.support ∧ discreteKLDivBase b Q P ≤ δ := by
  rw [isKLFeasible_iff, discreteKLDivBase_le_iff_le_mul hb]

end KLFeasibility

section MultiplierTiltingAndIdentity

variable {V : Type*} [Fintype V]

/-- Exponentially tilted distribution `expTilted P (u / (1 + u))` parameterized by the
nonnegative KKT multiplier `u : ℝ`. -/
def klTiltedOfU (P : PMF V) (u : ℝ) : PMF V := expTilted P (u / (1 + u))

/-- Definitional unfolding of `klTiltedOfU`. -/
lemma klTiltedOfU_def (P : PMF V) (u : ℝ) :
    klTiltedOfU P u = expTilted P (u / (1 + u)) := by rfl

/-- At `u = 0`, `klTiltedOfU P 0` reduces to the uniform distribution on `P.support`. -/
@[simp, grind =]
theorem klTiltedOfU_zero (P : PMF V) : klTiltedOfU P 0 = uniformOnSupport P := by
  rw [klTiltedOfU_def, zero_div, expTilted_zero]

/-- Multiplier tilting preserves the support of `P`. -/
@[simp]
theorem support_klTiltedOfU (P : PMF V) (u : ℝ) : (klTiltedOfU P u).support = P.support :=
  support_expTilted P (u / (1 + u))

/-- Real-valued pointwise evaluation of `klTiltedOfU P u`. -/
theorem klTiltedOfU_apply_toReal (P : PMF V) (u : ℝ) (j : V) :
    (klTiltedOfU P u j).toReal =
      (if P j = 0 then 0 else (P j).toReal ^ (u / (1 + u))) / tiltedPartition P (u / (1 + u)) :=
  expTilted_apply_toReal P (u / (1 + u)) j

/-- `klTiltedOfU P u` coincides with `tempScale P ((1 + u) / u)`. -/
theorem klTiltedOfU_eq_tempScale (P : PMF V) (u : ℝ) :
    klTiltedOfU P u = tempScale P ((1 + u) / u) := by
  rw [klTiltedOfU_def, tempScale_def, one_div_div]

/-- For `1 < T`, `tempScale P T` coincides with `klTiltedOfU P (1 / (T - 1))`. -/
theorem tempScale_eq_klTiltedOfU (P : PMF V) {T : ℝ} (hT : 1 < T) :
    tempScale P T = klTiltedOfU P (1 / (T - 1)) := by
  rw [tempScale_def, klTiltedOfU_def]
  congr 1
  have hne : T - 1 ≠ 0 := sub_ne_zero.mpr hT.ne'
  have hne' : T ≠ 0 := by linarith
  field_simp [hne, hne']
  ring

private lemma sum_toReal_mul_log_expTilted (P : PMF V) (α : ℝ) {R : PMF V}
    (hR : R.support ⊆ P.support) :
    ∑ j : V, (R j).toReal * Real.log (expTilted P α j).toReal =
      α * (∑ j : V, (R j).toReal * Real.log (P j).toReal) - Real.log (tiltedPartition P α) := by
  have hZ : 0 < tiltedPartition P α := tiltedPartition_pos P α
  have hterm : ∀ j : V, (R j).toReal * Real.log (expTilted P α j).toReal =
      α * ((R j).toReal * Real.log (P j).toReal) -
        (R j).toReal * Real.log (tiltedPartition P α) := fun j ↦ by
    by_cases hRj : R j = 0
    · simp [hRj]
    · have hjP : j ∈ P.support := hR ((R.mem_support_iff j).2 hRj)
      have hPj : P j ≠ 0 := (P.mem_support_iff j).1 hjP
      have hp : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
      rw [expTilted_apply_toReal, ite_eq_right hPj,
        Real.log_div (Real.rpow_pos_of_pos hp α).ne' hZ.ne', Real.log_rpow hp α]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one R, one_mul]

private lemma sum_toReal_mul_log_eq_neg_entropy_sub_kl {R P : PMF V}
    (hR : R.support ⊆ P.support) :
    ∑ j : V, (R j).toReal * Real.log (P j).toReal =
      -InformationTheory.pmfShannonEntropyReal R - discreteKLDivPMF R P := by
  rw [pmfShannonEntropyReal_def, discreteKLDivPMF_eq_sum]
  have hterm : ∀ j : V, (R j).toReal * Real.log (P j).toReal =
      -Real.negMulLog (R j).toReal - (R j).toReal * Real.log ((R j).toReal / (P j).toReal) := by
    intro j
    by_cases hRj : R j = 0
    · simp [hRj]
    · have hjP : j ∈ P.support := hR ((R.mem_support_iff j).2 hRj)
      have hPj : P j ≠ 0 := (P.mem_support_iff j).1 hjP
      have hr : 0 < (R j).toReal := ENNReal.toReal_pos hRj (R.apply_ne_top j)
      have hp : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
      rw [Real.log_div hr.ne' hp.ne', Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- **Exact exponential-tilting variational identity**: for any exponent `α : ℝ` and any
distribution `Q : PMF V` with `Q.support ⊆ P.support`,
`(1 - α) * (H(expTilted P α) - H(Q)) = α * (D_KL(expTilted P α ‖ P) - D_KL(Q ‖ P)) +
D_KL(Q ‖ expTilted P α)`. -/
theorem expTilted_kl_entropy_identity (P : PMF V) (α : ℝ) {Q : PMF V}
    (hQ : Q.support ⊆ P.support) :
    (1 - α) *
        (InformationTheory.pmfShannonEntropyReal (expTilted P α) -
          InformationTheory.pmfShannonEntropyReal Q) =
      α * (discreteKLDivPMF (expTilted P α) P - discreteKLDivPMF Q P) +
        discreteKLDivPMF Q (expTilted P α) := by
  have hα_sub : (expTilted P α).support ⊆ P.support := (support_expTilted P α).subset
  have hQα : Q.support ⊆ (expTilted P α).support := by rwa [support_expTilted]
  have h1 := sum_toReal_mul_log_expTilted P α hα_sub
  rw [sum_toReal_mul_log_eq_neg_entropy_sub_kl (Set.Subset.rfl), discreteKLDivPMF_self, sub_zero,
    sum_toReal_mul_log_eq_neg_entropy_sub_kl hα_sub] at h1
  have h2 := sum_toReal_mul_log_expTilted P α hQ
  rw [sum_toReal_mul_log_eq_neg_entropy_sub_kl hQα,
    sum_toReal_mul_log_eq_neg_entropy_sub_kl hQ] at h2
  linarith

/-- Closed-form decomposition of `discreteKLDivPMF (expTilted P α) P` in terms of the tilted
log-likelihood expectation and log-partition function. -/
theorem discreteKLDivPMF_expTilted_eq (P : PMF V) (α : ℝ) :
    discreteKLDivPMF (expTilted P α) P =
      (α - 1) *
          ((∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ α) /
            tiltedPartition P α) -
        Real.log (tiltedPartition P α) := by
  have hZ : 0 < tiltedPartition P α := tiltedPartition_pos P α
  rw [discreteKLDivPMF_eq_sum]
  have hterm : ∀ j : V,
      (expTilted P α j).toReal * Real.log ((expTilted P α j).toReal / (P j).toReal) =
        (α - 1) * ((if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ α) /
            tiltedPartition P α) -
          (expTilted P α j).toReal * Real.log (tiltedPartition P α) := fun j ↦ by
    by_cases hPj : P j = 0
    · rw [expTilted_apply_toReal, ite_eq_left hPj, zero_div, zero_mul, ite_eq_left hPj,
        zero_div, mul_zero, zero_mul, sub_zero]
    · have hp : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
      have hq : (expTilted P α j).toReal = (P j).toReal ^ α / tiltedPartition P α := by
        rw [expTilted_apply_toReal, ite_eq_right hPj]
      have hq_pos : 0 < (expTilted P α j).toReal := by
        rw [hq]; exact div_pos (Real.rpow_pos_of_pos hp α) hZ
      rw [ite_eq_right hPj, hq, Real.log_div (div_pos (Real.rpow_pos_of_pos hp α) hZ).ne' hp.ne',
        Real.log_div (Real.rpow_pos_of_pos hp α).ne' hZ.ne', Real.log_rpow hp α]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one (expTilted P α), one_mul]

end MultiplierTiltingAndIdentity

section CalculusAndMonotonicity

variable {V : Type*} [Fintype V]

/-- Derivative of the tilted partition function `tiltedPartition P` on `ℝ`. -/
theorem hasDerivAt_tiltedPartition (P : PMF V) (α : ℝ) :
    HasDerivAt (tiltedPartition P)
      (∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ α) α := by
  have hfun : tiltedPartition P =
      fun t : ℝ ↦ ∑ j : V, if P j = 0 then 0 else (P j).toReal ^ t :=
    funext (tiltedPartition_def P)
  rw [hfun]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  by_cases hj : P j = 0
  · have hconst : (fun t : ℝ ↦ if P j = 0 then (0 : ℝ) else (P j).toReal ^ t) = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_left hj
    rw [hconst, ite_eq_left hj]
    exact hasDerivAt_const α (0 : ℝ)
  · have hpow : (fun t : ℝ ↦ if P j = 0 then (0 : ℝ) else (P j).toReal ^ t) =
        fun t ↦ (P j).toReal ^ t := funext fun _ ↦ ite_eq_right hj
    rw [hpow, ite_eq_right hj]
    have hp : 0 < (P j).toReal := ENNReal.toReal_pos hj (P.apply_ne_top j)
    simpa [mul_one] using HasDerivAt.const_rpow hp (hasDerivAt_id α)

private lemma hasDerivAt_tiltedLogDerivSum (P : PMF V) (α : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ t)
      (∑ j : V, if P j = 0 then 0 else (Real.log (P j).toReal) ^ 2 * (P j).toReal ^ α) α := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  by_cases hj : P j = 0
  · have hconst :
        (fun t : ℝ ↦ if P j = 0 then (0 : ℝ) else Real.log (P j).toReal * (P j).toReal ^ t) =
          fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hj
    rw [hconst, ite_eq_left hj]
    exact hasDerivAt_const α (0 : ℝ)
  · have hpow :
        (fun t : ℝ ↦ if P j = 0 then (0 : ℝ) else Real.log (P j).toReal * (P j).toReal ^ t) =
          fun t ↦ Real.log (P j).toReal * (P j).toReal ^ t := funext fun _ ↦ ite_eq_right hj
    rw [hpow, ite_eq_right hj]
    have hp : 0 < (P j).toReal := ENNReal.toReal_pos hj (P.apply_ne_top j)
    have hd := (HasDerivAt.const_rpow hp (hasDerivAt_id α)).const_mul (Real.log (P j).toReal)
    simpa [sq, mul_left_comm, mul_comm] using hd

private lemma two_mul_tilted_cauchy_defect (P : PMF V) (α : ℝ) :
    2 * ((∑ j : V, if P j = 0 then 0 else (Real.log (P j).toReal) ^ 2 * (P j).toReal ^ α) *
          tiltedPartition P α -
        (∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ α) ^ 2) =
      ∑ j : V, ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 := by
  let w : V → ℝ := fun j ↦ if P j = 0 then 0 else (P j).toReal ^ α
  let ℓ : V → ℝ := fun j ↦ if P j = 0 then 0 else Real.log (P j).toReal
  have hZ : tiltedPartition P α = ∑ j : V, w j := tiltedPartition_def P α
  have hS1 : (∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ α) =
      ∑ j : V, w j * ℓ j := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [w, ℓ, hj, mul_comm]
  have hS2 : (∑ j : V, if P j = 0 then 0 else (Real.log (P j).toReal) ^ 2 * (P j).toReal ^ α) =
      ∑ j : V, w j * (ℓ j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [w, ℓ, hj, mul_comm]
  rw [hZ, hS1, hS2]
  have hpair : ∀ j k : V,
      w j * w k * (ℓ j - ℓ k) ^ 2 =
        (w j * (ℓ j) ^ 2) * w k - 2 * ((w j * ℓ j) * (w k * ℓ k)) + w j * (w k * (ℓ k) ^ 2) :=
    fun j k ↦ by ring
  change _ = ∑ j : V, ∑ k : V, w j * w k * (ℓ j - ℓ k) ^ 2
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private lemma tiltedPairSqSum_nonneg (P : PMF V) (α : ℝ) :
    0 ≤ ∑ j : V, ∑ k : V,
      (if P j = 0 then 0 else (P j).toReal ^ α) *
        (if P k = 0 then 0 else (P k).toReal ^ α) *
        ((if P j = 0 then 0 else Real.log (P j).toReal) -
          (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 := by
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  have hwj : (0 : ℝ) ≤ if P j = 0 then 0 else (P j).toReal ^ α := by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
  have hwk : (0 : ℝ) ≤ if P k = 0 then 0 else (P k).toReal ^ α := by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
  exact mul_nonneg (mul_nonneg hwj hwk) (sq_nonneg _)

private lemma tiltedPairSqSum_pos_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) (α : ℝ) :
    0 < ∑ j : V, ∑ k : V,
      (if P j = 0 then 0 else (P j).toReal ^ α) *
        (if P k = 0 then 0 else (P k).toReal ^ α) *
        ((if P j = 0 then 0 else Real.log (P j).toReal) -
          (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 := by
  refine lt_of_le_of_ne (tiltedPairSqSum_nonneg P α) (Ne.symm fun hzero ↦ hne ?_)
  have hterm_nn : ∀ j : V,
      0 ≤ ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 := fun j ↦
    Finset.sum_nonneg fun k _ ↦ by
      have hwj : (0 : ℝ) ≤ if P j = 0 then 0 else (P j).toReal ^ α := by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
      have hwk : (0 : ℝ) ≤ if P k = 0 then 0 else (P k).toReal ^ α := by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
      exact mul_nonneg (mul_nonneg hwj hwk) (sq_nonneg _)
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nn j)).1 hzero
  have hjk_zero : ∀ j k : V,
      (if P j = 0 then 0 else (P j).toReal ^ α) *
        (if P k = 0 then 0 else (P k).toReal ^ α) *
        ((if P j = 0 then 0 else Real.log (P j).toReal) -
          (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 = 0 := fun j k ↦ by
    have hk_nn : ∀ k : V,
        0 ≤ (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2 := fun k ↦ by
      have hwj : (0 : ℝ) ≤ if P j = 0 then 0 else (P j).toReal ^ α := by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
      have hwk : (0 : ℝ) ≤ if P k = 0 then 0 else (P k).toReal ^ α := by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
      exact mul_nonneg (mul_nonneg hwj hwk) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hk_nn k)).1
      (hj_zero j (Finset.mem_univ j)) k (Finset.mem_univ k)
  obtain ⟨j₀, hj₀⟩ := P.support_nonempty
  have hPj₀ : P j₀ ≠ 0 := (P.mem_support_iff j₀).1 hj₀
  have hpj₀_pos : 0 < (P j₀).toReal := ENNReal.toReal_pos hPj₀ (P.apply_ne_top j₀)
  have hconst_supp : ∀ j : V, P j ≠ 0 → (P j).toReal = (P j₀).toReal := fun j hj ↦ by
    have hpj_pos : 0 < (P j).toReal := ENNReal.toReal_pos hj (P.apply_ne_top j)
    have h0 := hjk_zero j j₀
    rw [ite_eq_right hj, ite_eq_right hPj₀, ite_eq_right hj, ite_eq_right hPj₀] at h0
    have hw_pos : 0 < (P j).toReal ^ α * (P j₀).toReal ^ α :=
      mul_pos (Real.rpow_pos_of_pos hpj_pos α) (Real.rpow_pos_of_pos hpj₀_pos α)
    have hsq : (Real.log (P j).toReal - Real.log (P j₀).toReal) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hw_pos.ne'
    have hlog : Real.log (P j).toReal = Real.log (P j₀).toReal :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Real.log_injOn_pos hpj_pos hpj₀_pos hlog
  have hsc_ne : (supportCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportCard_pos P).ne'
  have hsum_eq : (1 : ℝ) = ((P j₀).toReal * (supportCard P : ℝ)) * 1 := by
    calc (1 : ℝ)
        = ∑ j : V, (P j).toReal := (PMF.sum_toReal_eq_one P).symm
      _ = ∑ j : V, ((P j₀).toReal * (supportCard P : ℝ)) * (uniformOnSupport P j).toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [uniformOnSupport_apply_toReal]
          by_cases hj : P j = 0
          · simp [hj]
          · rw [ite_eq_right hj, hconst_supp j hj]
            field_simp [hsc_ne]
      _ = ((P j₀).toReal * (supportCard P : ℝ)) * ∑ j : V, (uniformOnSupport P j).toReal := by
          rw [← Finset.mul_sum]
      _ = ((P j₀).toReal * (supportCard P : ℝ)) * 1 := by
          rw [PMF.sum_toReal_eq_one (uniformOnSupport P)]
  have hc_val : (P j₀).toReal = (supportCard P : ℝ)⁻¹ := by
    have hmul : (P j₀).toReal * (supportCard P : ℝ) = 1 := by linarith
    exact eq_inv_of_mul_eq_one_left hmul
  ext j
  refine (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top j)
    ((uniformOnSupport P).apply_ne_top j)).1 ?_
  rw [uniformOnSupport_apply_toReal]
  by_cases hj : P j = 0
  · simp [hj]
  · rw [ite_eq_right hj, hconst_supp j hj, hc_val]

/-- Derivative of `α ↦ discreteKLDivPMF (expTilted P α) P` on `ℝ`, expressed as a symmetric
pairwise sum over the support of `P`. -/
theorem hasDerivAt_discreteKLDivPMF_expTilted (P : PMF V) (α : ℝ) :
    HasDerivAt (fun α ↦ discreteKLDivPMF (expTilted P α) P)
      ((α - 1) *
        (∑ j : V, ∑ k : V,
          (if P j = 0 then 0 else (P j).toReal ^ α) *
            (if P k = 0 then 0 else (P k).toReal ^ α) *
            ((if P j = 0 then 0 else Real.log (P j).toReal) -
              (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2) /
        (2 * (tiltedPartition P α) ^ 2)) α := by
  let S₁ : ℝ → ℝ :=
    fun t ↦ ∑ j : V, if P j = 0 then 0 else Real.log (P j).toReal * (P j).toReal ^ t
  let S₂ : ℝ :=
    ∑ j : V, if P j = 0 then 0 else (Real.log (P j).toReal) ^ 2 * (P j).toReal ^ α
  have hZ : HasDerivAt (tiltedPartition P) (S₁ α) α := hasDerivAt_tiltedPartition P α
  have hS₁ : HasDerivAt S₁ S₂ α := hasDerivAt_tiltedLogDerivSum P α
  have hZ_ne : tiltedPartition P α ≠ 0 := (tiltedPartition_pos P α).ne'
  have hdiv : HasDerivAt (fun t ↦ S₁ t / tiltedPartition P t)
      ((S₂ * tiltedPartition P α - S₁ α * S₁ α) / (tiltedPartition P α) ^ 2) α :=
    hS₁.div hZ hZ_ne
  have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 α := (hasDerivAt_id α).sub_const 1
  have hmul : HasDerivAt (fun t ↦ (t - 1) * (S₁ t / tiltedPartition P t))
      (1 * (S₁ α / tiltedPartition P α) +
        (α - 1) * ((S₂ * tiltedPartition P α - S₁ α * S₁ α) / (tiltedPartition P α) ^ 2)) α :=
    hlin.mul hdiv
  have hlog : HasDerivAt (fun t ↦ Real.log (tiltedPartition P t)) (S₁ α / tiltedPartition P α) α :=
    hZ.log hZ_ne
  have hsub := hmul.sub hlog
  have hfun : ((fun t ↦ (t - 1) * (S₁ t / tiltedPartition P t)) -
      fun t ↦ Real.log (tiltedPartition P t)) =
      fun t ↦ discreteKLDivPMF (expTilted P t) P :=
    funext fun t ↦ (discreteKLDivPMF_expTilted_eq P t).symm
  rw [hfun] at hsub
  convert hsub using 1
  rw [← two_mul_tilted_cauchy_defect P α]
  dsimp only [S₁, S₂]
  field_simp [hZ_ne]
  ring

/-- Nonpositivity of the derivative of `α ↦ discreteKLDivPMF (expTilted P α) P` for `α ≤ 1`. -/
theorem deriv_discreteKLDivPMF_expTilted_nonpos (P : PMF V) {α : ℝ} (hα : α ≤ 1) :
    (α - 1) *
      (∑ j : V, ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2) /
      (2 * (tiltedPartition P α) ^ 2) ≤ 0 := by
  have hnum : (α - 1) *
      (∑ j : V, ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) (tiltedPairSqSum_nonneg P α)
  have hden : 0 < 2 * (tiltedPartition P α) ^ 2 := by positivity [tiltedPartition_pos P α]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Strict negativity of the derivative of `α ↦ discreteKLDivPMF (expTilted P α) P` for `α < 1`
when `P` is not uniform on its support. -/
theorem deriv_discreteKLDivPMF_expTilted_neg_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P)
    {α : ℝ} (hα : α < 1) :
    (α - 1) *
      (∑ j : V, ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2) /
      (2 * (tiltedPartition P α) ^ 2) < 0 := by
  have hnum : (α - 1) *
      (∑ j : V, ∑ k : V,
        (if P j = 0 then 0 else (P j).toReal ^ α) *
          (if P k = 0 then 0 else (P k).toReal ^ α) *
          ((if P j = 0 then 0 else Real.log (P j).toReal) -
            (if P k = 0 then 0 else Real.log (P k).toReal)) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hα) (tiltedPairSqSum_pos_of_ne hne α)
  have hden : 0 < 2 * (tiltedPartition P α) ^ 2 := by positivity [tiltedPartition_pos P α]
  exact div_neg_of_neg_of_pos hnum hden

/-- Continuity of `α ↦ discreteKLDivPMF (expTilted P α) P` on `ℝ`. -/
theorem continuous_discreteKLDivPMF_expTilted (P : PMF V) :
    Continuous (fun α ↦ discreteKLDivPMF (expTilted P α) P) :=
  continuous_iff_continuousAt.mpr fun α ↦ (hasDerivAt_discreteKLDivPMF_expTilted P α).continuousAt

/-- Antitonicity of `α ↦ discreteKLDivPMF (expTilted P α) P` on `Set.Icc 0 1`. -/
theorem antitoneOn_discreteKLDivPMF_expTilted (P : PMF V) :
    AntitoneOn (fun α ↦ discreteKLDivPMF (expTilted P α) P) (Set.Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (continuous_discreteKLDivPMF_expTilted P).continuousOn
    (fun α _ ↦ (hasDerivAt_discreteKLDivPMF_expTilted P α).hasDerivWithinAt)
    (fun α hα ↦ ?_)
  rw [interior_Icc] at hα
  exact deriv_discreteKLDivPMF_expTilted_nonpos P hα.2.le

/-- Strict antitonicity of `α ↦ discreteKLDivPMF (expTilted P α) P` on `Set.Icc 0 1` when
`P ≠ uniformOnSupport P`. -/
theorem strictAntiOn_discreteKLDivPMF_expTilted_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    StrictAntiOn (fun α ↦ discreteKLDivPMF (expTilted P α) P) (Set.Icc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
    (continuous_discreteKLDivPMF_expTilted P).continuousOn
    (fun α _ ↦ (hasDerivAt_discreteKLDivPMF_expTilted P α).hasDerivWithinAt)
    (fun α hα ↦ ?_)
  rw [interior_Icc] at hα
  exact deriv_discreteKLDivPMF_expTilted_neg_of_ne hne hα.2

/-- Monotonicity of `T ↦ discreteKLDivPMF (tempScale P T) P` on `Set.Ici 1`. -/
theorem monotoneOn_discreteKLDivPMF_tempScale (P : PMF V) :
    MonotoneOn (fun T ↦ discreteKLDivPMF (tempScale P T) P) (Set.Ici 1) := by
  intro T₁ hT₁ T₂ hT₂ hle
  have h1 : (0 : ℝ) < T₁ := by linarith [show (1 : ℝ) ≤ T₁ from hT₁]
  have h2 : (0 : ℝ) < T₂ := by linarith
  have hm₁ : 1 / T₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h1).2 hT₁⟩
  have hm₂ : 1 / T₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h2).2 hT₂⟩
  have hanti := antitoneOn_discreteKLDivPMF_expTilted P hm₂ hm₁ (one_div_le_one_div_of_le h1 hle)
  dsimp only at hanti ⊢
  rwa [tempScale_def, tempScale_def]

/-- Strict monotonicity of `T ↦ discreteKLDivPMF (tempScale P T) P` on `Set.Ici 1` when
`P ≠ uniformOnSupport P`. -/
theorem strictMonoOn_discreteKLDivPMF_tempScale_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    StrictMonoOn (fun T ↦ discreteKLDivPMF (tempScale P T) P) (Set.Ici 1) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h1 : (0 : ℝ) < T₁ := by linarith [show (1 : ℝ) ≤ T₁ from hT₁]
  have h2 : (0 : ℝ) < T₂ := by linarith
  have hm₁ : 1 / T₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h1).2 hT₁⟩
  have hm₂ : 1 / T₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h2).2 hT₂⟩
  have hanti := strictAntiOn_discreteKLDivPMF_expTilted_of_ne hne hm₂ hm₁
    (one_div_lt_one_div_of_lt h1 hlt)
  dsimp only at hanti ⊢
  rwa [tempScale_def, tempScale_def]

/-- Antitonicity of `u ↦ discreteKLDivPMF (klTiltedOfU P u) P` on `Set.Ici 0`. -/
theorem antitoneOn_discreteKLDivPMF_klTiltedOfU (P : PMF V) :
    AntitoneOn (fun u ↦ discreteKLDivPMF (klTiltedOfU P u) P) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have h1 : (0 : ℝ) < 1 + u₁ := by linarith [show (0 : ℝ) ≤ u₁ from hu₁]
  have h2 : (0 : ℝ) < 1 + u₂ := by linarith [show (0 : ℝ) ≤ u₂ from hu₂]
  have hm₁ : u₁ / (1 + u₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₁ h1.le, (div_le_one h1).2 (by linarith)⟩
  have hm₂ : u₂ / (1 + u₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₂ h2.le, (div_le_one h2).2 (by linarith)⟩
  have hfrac : u₁ / (1 + u₁) ≤ u₂ / (1 + u₂) := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  have hanti := antitoneOn_discreteKLDivPMF_expTilted P hm₁ hm₂ hfrac
  dsimp only at hanti ⊢
  rwa [klTiltedOfU_def, klTiltedOfU_def]

/-- Strict antitonicity of `u ↦ discreteKLDivPMF (klTiltedOfU P u) P` on `Set.Ici 0` when
`P ≠ uniformOnSupport P`. -/
theorem strictAntiOn_discreteKLDivPMF_klTiltedOfU_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    StrictAntiOn (fun u ↦ discreteKLDivPMF (klTiltedOfU P u) P) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have h1 : (0 : ℝ) < 1 + u₁ := by linarith [show (0 : ℝ) ≤ u₁ from hu₁]
  have h2 : (0 : ℝ) < 1 + u₂ := by linarith [show (0 : ℝ) ≤ u₂ from hu₂]
  have hm₁ : u₁ / (1 + u₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₁ h1.le, (div_le_one h1).2 (by linarith)⟩
  have hm₂ : u₂ / (1 + u₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₂ h2.le, (div_le_one h2).2 (by linarith)⟩
  have hfrac : u₁ / (1 + u₁) < u₂ / (1 + u₂) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  have hanti := strictAntiOn_discreteKLDivPMF_expTilted_of_ne hne hm₁ hm₂ hfrac
  dsimp only at hanti ⊢
  rwa [klTiltedOfU_def, klTiltedOfU_def]

/-- High-temperature limit `lim_{T → ∞} discreteKLDivPMF (tempScale P T) P = klMaxBudget P`. -/
theorem tendsto_discreteKLDivPMF_tempScale_atTop (P : PMF V) :
    Filter.Tendsto (fun T ↦ discreteKLDivPMF (tempScale P T) P)
      Filter.atTop (nhds (klMaxBudget P)) := by
  have hinv : Filter.Tendsto (fun T : ℝ ↦ (1 : ℝ) / T) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hcomp := ((continuous_discreteKLDivPMF_expTilted P).tendsto 0).comp hinv
  simpa [Function.comp_def, tempScale_def, expTilted_zero, klMaxBudget_def] using hcomp

/-- Large-multiplier limit `lim_{u → ∞} discreteKLDivPMF (klTiltedOfU P u) P = 0`. -/
theorem tendsto_discreteKLDivPMF_klTiltedOfU_atTop (P : PMF V) :
    Filter.Tendsto (fun u ↦ discreteKLDivPMF (klTiltedOfU P u) P)
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun u : ℝ ↦ 1 + u) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left Filter.atTop 1 tendsto_id
  have hfrac : Filter.Tendsto (fun u : ℝ ↦ u / (1 + u)) Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto (fun u : ℝ ↦ 1 - (1 + u)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hshift)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hne : 1 + u ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hcomp := ((continuous_discreteKLDivPMF_expTilted P).tendsto 1).comp hfrac
  simpa [Function.comp_def, klTiltedOfU_def, expTilted_one, discreteKLDivPMF_self] using hcomp

/-- Monotonicity of Shannon entropy `T ↦ pmfShannonEntropyReal (tempScale P T)` on `Set.Ici 1`. -/
theorem monotoneOn_pmfShannonEntropyReal_tempScale (P : PMF V) :
    MonotoneOn (fun T ↦ InformationTheory.pmfShannonEntropyReal (tempScale P T)) (Set.Ici 1) := by
  intro T₁ hT₁ T₂ hT₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hT₂_gt : (1 : ℝ) < T₂ := lt_of_le_of_lt hT₁ hlt
    have hT₂_pos : (0 : ℝ) < T₂ := by linarith
    have hα₂_pos : 0 < 1 / T₂ := div_pos zero_lt_one hT₂_pos
    have h1_sub : 0 < 1 - 1 / T₂ := sub_pos.mpr ((div_lt_one hT₂_pos).2 hT₂_gt)
    have hid := expTilted_kl_entropy_identity P (1 / T₂) (support_tempScale P T₁).subset
    rw [← tempScale_def P T₂] at hid
    have hkl_mono := monotoneOn_discreteKLDivPMF_tempScale P hT₁ hT₂ hle
    have hkl_nn := discreteKLDivPMF_nonneg
      (Q := tempScale P T₁) (P := tempScale P T₂) (by simp)
    have hprod_nn : 0 ≤ (1 - 1 / T₂) *
        (InformationTheory.pmfShannonEntropyReal (tempScale P T₂) -
          InformationTheory.pmfShannonEntropyReal (tempScale P T₁)) := by
      rw [hid]
      exact add_nonneg (mul_nonneg hα₂_pos.le (sub_nonneg.2 hkl_mono)) hkl_nn
    have hdiff_nn : 0 ≤ InformationTheory.pmfShannonEntropyReal (tempScale P T₂) -
        InformationTheory.pmfShannonEntropyReal (tempScale P T₁) :=
      nonneg_of_mul_nonneg_right hprod_nn h1_sub
    linarith

/-- Strict monotonicity of Shannon entropy `T ↦ pmfShannonEntropyReal (tempScale P T)` on
`Set.Ici 1` when `P ≠ uniformOnSupport P`. -/
theorem strictMonoOn_pmfShannonEntropyReal_tempScale_of_ne {P : PMF V}
    (hne : P ≠ uniformOnSupport P) :
    StrictMonoOn (fun T ↦ InformationTheory.pmfShannonEntropyReal (tempScale P T))
      (Set.Ici 1) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have hT₂_gt : (1 : ℝ) < T₂ := lt_of_le_of_lt hT₁ hlt
  have hT₂_pos : (0 : ℝ) < T₂ := by linarith
  have hα₂_pos : 0 < 1 / T₂ := div_pos zero_lt_one hT₂_pos
  have h1_sub : 0 < 1 - 1 / T₂ := sub_pos.mpr ((div_lt_one hT₂_pos).2 hT₂_gt)
  have hid := expTilted_kl_entropy_identity P (1 / T₂) (support_tempScale P T₁).subset
  rw [← tempScale_def P T₂] at hid
  have hkl_lt := strictMonoOn_discreteKLDivPMF_tempScale_of_ne hne hT₁ hT₂ hlt
  have hkl_nn := discreteKLDivPMF_nonneg
    (Q := tempScale P T₁) (P := tempScale P T₂) (by simp)
  have hprod_pos : 0 < (1 - 1 / T₂) *
      (InformationTheory.pmfShannonEntropyReal (tempScale P T₂) -
        InformationTheory.pmfShannonEntropyReal (tempScale P T₁)) := by
    rw [hid]
    exact add_pos_of_pos_of_nonneg (mul_pos hα₂_pos (sub_pos.2 hkl_lt)) hkl_nn
  have hdiff_pos : 0 < InformationTheory.pmfShannonEntropyReal (tempScale P T₂) -
      InformationTheory.pmfShannonEntropyReal (tempScale P T₁) :=
    pos_of_mul_pos_right hprod_pos h1_sub.le
  linarith

/-- Intermediate-value solvability in the tilting exponent `α ∈ Set.Icc 0 1` across the entire
closed interval `0 ≤ δ ≤ klMaxBudget P`. -/
theorem exists_expTilted_klDiv_eq (P : PMF V) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ klMaxBudget P) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, discreteKLDivPMF (expTilted P α) P = δ := by
  have hcont : ContinuousOn (fun α ↦ discreteKLDivPMF (expTilted P α) P) (Set.Icc 0 1) :=
    (continuous_discreteKLDivPMF_expTilted P).continuousOn
  have hmem : δ ∈ Set.Icc (discreteKLDivPMF (expTilted P 1) P)
      (discreteKLDivPMF (expTilted P 0) P) := by
    rw [expTilted_one, discreteKLDivPMF_self, expTilted_zero, ← klMaxBudget_def]
    exact ⟨hδ₀, hδ₁⟩
  obtain ⟨α, hα, heq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont hmem
  exact ⟨α, hα, heq⟩

/-- Intermediate-value solvability for temperature scaling: for every `0 ≤ δ < klMaxBudget P`,
there exists a temperature `T ≥ 1` with `discreteKLDivPMF (tempScale P T) P = δ`. -/
theorem exists_tempScale_klDiv_eq (P : PMF V) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < klMaxBudget P) :
    ∃ T ≥ 1, discreteKLDivPMF (tempScale P T) P = δ := by
  obtain ⟨α, hα, heq⟩ := exists_expTilted_klDiv_eq P hδ₀ hδ₁.le
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα.1 fun h0 ↦ ?_
    rw [← h0, expTilted_zero, ← klMaxBudget_def] at heq
    linarith
  refine ⟨1 / α, one_le_one_div hα_pos hα.2, ?_⟩
  rw [tempScale_def, one_div_one_div, heq]

/-- Uniqueness and existence of the temperature `T ≥ 1` solving
`discreteKLDivPMF (tempScale P T) P = δ` for `0 ≤ δ < klMaxBudget P` when
`P ≠ uniformOnSupport P`. -/
theorem existsUnique_tempScale_klDiv_eq {P : PMF V} (hne : P ≠ uniformOnSupport P) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < klMaxBudget P) :
    ∃! T : ℝ, 1 ≤ T ∧ discreteKLDivPMF (tempScale P T) P = δ := by
  obtain ⟨T, hT, heq⟩ := exists_tempScale_klDiv_eq P hδ₀ hδ₁
  refine ⟨T, ⟨hT, heq⟩, fun T' ⟨hT', heq'⟩ ↦ ?_⟩
  exact (strictMonoOn_discreteKLDivPMF_tempScale_of_ne hne).injOn hT' hT (heq'.trans heq.symm)

/-- Intermediate-value solvability in the Lagrange multiplier `u ≥ 0` for
`0 < δ ≤ klMaxBudget P`. -/
theorem exists_klTiltedOfU_klDiv_eq (P : PMF V) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ klMaxBudget P) :
    ∃ u ≥ 0, discreteKLDivPMF (klTiltedOfU P u) P = δ := by
  obtain ⟨α, hα, heq⟩ := exists_expTilted_klDiv_eq P hδ₀.le hδ₁
  have hα_lt : α < 1 := by
    refine lt_of_le_of_ne hα.2 fun h1 ↦ ?_
    rw [h1, expTilted_one, discreteKLDivPMF_self] at heq
    linarith
  have h1_sub : 0 < 1 - α := sub_pos.mpr hα_lt
  refine ⟨α / (1 - α), div_nonneg hα.1 h1_sub.le, ?_⟩
  have hfrac : (α / (1 - α)) / (1 + α / (1 - α)) = α := by
    field_simp [h1_sub.ne']
    ring
  rw [klTiltedOfU_def, hfrac, heq]

/-- Uniqueness and existence of the Lagrange multiplier `u ≥ 0` solving
`discreteKLDivPMF (klTiltedOfU P u) P = δ` for `0 < δ ≤ klMaxBudget P`. -/
theorem existsUnique_klTiltedOfU_klDiv_eq (P : PMF V) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ klMaxBudget P) :
    ∃! u : ℝ, 0 ≤ u ∧ discreteKLDivPMF (klTiltedOfU P u) P = δ := by
  have hne : P ≠ uniformOnSupport P := by
    intro heq
    have h0 : klMaxBudget P = 0 := (klMaxBudget_eq_zero_iff P).2 heq
    linarith
  obtain ⟨u, hu, heq⟩ := exists_klTiltedOfU_klDiv_eq P hδ₀ hδ₁
  refine ⟨u, ⟨hu, heq⟩, fun u' ⟨hu', heq'⟩ ↦ ?_⟩
  exact (strictAntiOn_discreteKLDivPMF_klTiltedOfU_of_ne hne).injOn hu' hu (heq'.trans heq.symm)

/-- When `P ≠ uniformOnSupport P`, no finite multiplier `u ≥ 0` achieves
`D_KL(klTiltedOfU P u ‖ P) = 0` (which corresponds to `T = 1` in the `u → ∞` limit). -/
theorem not_exists_klTiltedOfU_klDiv_eq_zero {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    ¬ ∃ u ≥ 0, discreteKLDivPMF (klTiltedOfU P u) P = 0 := by
  rintro ⟨u, hu, heq⟩
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have hm : u / (1 + u) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu h1.le, (div_le_one h1).2 (by linarith)⟩
  have hlt : u / (1 + u) < 1 := (div_lt_one h1).2 (by linarith)
  have hgt := strictAntiOn_discreteKLDivPMF_expTilted_of_ne hne hm ⟨zero_le_one, le_rfl⟩ hlt
  dsimp only at hgt
  rw [expTilted_one, discreteKLDivPMF_self, ← klTiltedOfU_def, heq] at hgt
  exact lt_irrefl 0 hgt

end CalculusAndMonotonicity

section OptimalKLStrategy

variable {V : Type*} [Fintype V]

/-- Optimal temperature `T ≥ 1` achieving `discreteKLDivPMF (tempScale P T) P = δ` when
`0 ≤ δ < klMaxBudget P`, defaulting to `1` outside `[0, klMaxBudget P)`. -/
def klOptimalTemp (P : PMF V) (δ : ℝ) : ℝ :=
  if h : 0 ≤ δ ∧ δ < klMaxBudget P then
    Classical.choose (exists_tempScale_klDiv_eq P h.1 h.2)
  else 1

/-- Definitional unfolding of `klOptimalTemp`. -/
lemma klOptimalTemp_def (P : PMF V) (δ : ℝ) :
    klOptimalTemp P δ =
      if h : 0 ≤ δ ∧ δ < klMaxBudget P then
        Classical.choose (exists_tempScale_klDiv_eq P h.1 h.2)
      else 1 := by rfl

/-- `klOptimalTemp P δ` is always at least `1`. -/
theorem one_le_klOptimalTemp (P : PMF V) (δ : ℝ) : 1 ≤ klOptimalTemp P δ := by
  rw [klOptimalTemp_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_tempScale_klDiv_eq P h.1 h.2)).1
  · exact le_rfl

/-- `klOptimalTemp P δ` is strictly positive. -/
theorem klOptimalTemp_pos (P : PMF V) (δ : ℝ) : 0 < klOptimalTemp P δ := by
  linarith [one_le_klOptimalTemp P δ]

/-- On `0 ≤ δ < klMaxBudget P`, `tempScale P (klOptimalTemp P δ)` attains KL divergence `δ`. -/
theorem discreteKLDivPMF_tempScale_klOptimalTemp (P : PMF V) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < klMaxBudget P) :
    discreteKLDivPMF (tempScale P (klOptimalTemp P δ)) P = δ := by
  rw [klOptimalTemp_def, dite_eq_left ⟨hδ₀, hδ₁⟩]
  exact (Classical.choose_spec (exists_tempScale_klDiv_eq P hδ₀ hδ₁)).2

/-- At budget `δ = 0`, `klOptimalTemp P 0 = 1`. -/
@[simp, grind =]
theorem klOptimalTemp_zero (P : PMF V) : klOptimalTemp P 0 = 1 := by
  by_cases hpos : 0 < klMaxBudget P
  · have hne : P ≠ uniformOnSupport P := fun heq ↦
      hpos.ne' ((klMaxBudget_eq_zero_iff P).2 heq)
    have h1 := one_le_klOptimalTemp P 0
    have heq := discreteKLDivPMF_tempScale_klOptimalTemp P le_rfl hpos
    have hself : discreteKLDivPMF (tempScale P 1) P = 0 := by
      rw [tempScale_one, discreteKLDivPMF_self]
    exact (strictMonoOn_discreteKLDivPMF_tempScale_of_ne hne).injOn h1 le_rfl (heq.trans hself.symm)
  · rw [klOptimalTemp_def, dite_eq_right (by tauto)]

/-- Uniqueness characterization of `klOptimalTemp`: when `P ≠ uniformOnSupport P` and `1 ≤ T`,
evaluating `klOptimalTemp P` at `discreteKLDivPMF (tempScale P T) P` recovers `T`. -/
theorem klOptimalTemp_eq_of_eq {P : PMF V} (hne : P ≠ uniformOnSupport P) {T : ℝ} (hT : 1 ≤ T) :
    klOptimalTemp P (discreteKLDivPMF (tempScale P T) P) = T := by
  have hT_pos : 0 < T := by linarith
  have hnn : 0 ≤ discreteKLDivPMF (tempScale P T) P :=
    discreteKLDivPMF_nonneg (support_tempScale P T).subset
  have hlt : discreteKLDivPMF (tempScale P T) P < klMaxBudget P := by
    have hm : 1 / T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT_pos).2 hT⟩
    have h0_lt : (0 : ℝ) < 1 / T := div_pos zero_lt_one hT_pos
    have hanti := strictAntiOn_discreteKLDivPMF_expTilted_of_ne hne
      ⟨le_rfl, zero_le_one⟩ hm h0_lt
    dsimp only at hanti
    rwa [expTilted_zero, ← klMaxBudget_def, ← tempScale_def] at hanti
  have h1 := one_le_klOptimalTemp P (discreteKLDivPMF (tempScale P T) P)
  have heq := discreteKLDivPMF_tempScale_klOptimalTemp P hnn hlt
  exact (strictMonoOn_discreteKLDivPMF_tempScale_of_ne hne).injOn h1 hT heq

/-- Closed-form optimal distribution solving the KL-constrained maximum-entropy problem for
budget `δ : ℝ`: `tempScale P (klOptimalTemp P δ)` when `0 ≤ δ < klMaxBudget P`,
`uniformOnSupport P` when `klMaxBudget P ≤ δ`, and `P` when `δ < 0`. -/
def klOptimalDist (P : PMF V) (δ : ℝ) : PMF V :=
  if δ < 0 then P
  else if δ < klMaxBudget P then tempScale P (klOptimalTemp P δ)
  else uniformOnSupport P

/-- Definitional unfolding of `klOptimalDist`. -/
lemma klOptimalDist_def (P : PMF V) (δ : ℝ) :
    klOptimalDist P δ =
      if δ < 0 then P
      else if δ < klMaxBudget P then tempScale P (klOptimalTemp P δ)
      else uniformOnSupport P := by rfl

/-- For negative budget `δ < 0`, `klOptimalDist P δ = P`. -/
theorem klOptimalDist_of_neg (P : PMF V) {δ : ℝ} (hδ : δ < 0) : klOptimalDist P δ = P := by
  rw [klOptimalDist_def, ite_eq_left hδ]

/-- For `0 ≤ δ < klMaxBudget P`, `klOptimalDist P δ = tempScale P (klOptimalTemp P δ)`. -/
theorem klOptimalDist_eq_tempScale_of_lt (P : PMF V) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < klMaxBudget P) :
    klOptimalDist P δ = tempScale P (klOptimalTemp P δ) := by
  rw [klOptimalDist_def, ite_eq_right (not_lt.mpr hδ₀), ite_eq_left hδ₁]

/-- For `klMaxBudget P ≤ δ`, `klOptimalDist P δ = uniformOnSupport P`. -/
theorem klOptimalDist_eq_uniformOnSupport_of_ge (P : PMF V) {δ : ℝ} (hδ : klMaxBudget P ≤ δ) :
    klOptimalDist P δ = uniformOnSupport P := by
  have hnn : 0 ≤ δ := (klMaxBudget_nonneg P).trans hδ
  rw [klOptimalDist_def, ite_eq_right (not_lt.mpr hnn), ite_eq_right (not_lt.mpr hδ)]

/-- At zero KL budget `δ = 0`, `klOptimalDist P 0 = P`. -/
@[simp, grind =]
theorem klOptimalDist_zero (P : PMF V) : klOptimalDist P 0 = P := by
  by_cases hlt : 0 < klMaxBudget P
  · rw [klOptimalDist_eq_tempScale_of_lt P le_rfl hlt, klOptimalTemp_zero, tempScale_one]
  · have hle : klMaxBudget P ≤ 0 := not_lt.mp hlt
    rw [klOptimalDist_eq_uniformOnSupport_of_ge P hle]
    exact ((klMaxBudget_eq_zero_iff P).1 (le_antisymm hle (klMaxBudget_nonneg P))).symm

/-- `klOptimalDist P δ` has the same support as `P`. -/
@[simp]
theorem support_klOptimalDist (P : PMF V) (δ : ℝ) : (klOptimalDist P δ).support = P.support := by
  rw [klOptimalDist_def]
  split_ifs
  · rfl
  · exact support_tempScale P _
  · exact support_uniformOnSupport P

/-- For `0 ≤ δ`, the KL divergence from `klOptimalDist P δ` to `P` equals
`min δ (klMaxBudget P)`. -/
theorem discreteKLDivPMF_klOptimalDist (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    discreteKLDivPMF (klOptimalDist P δ) P = min δ (klMaxBudget P) := by
  by_cases hlt : δ < klMaxBudget P
  · rw [klOptimalDist_eq_tempScale_of_lt P hδ hlt,
      discreteKLDivPMF_tempScale_klOptimalTemp P hδ hlt, min_eq_left hlt.le]
  · have hge : klMaxBudget P ≤ δ := not_lt.mp hlt
    rw [klOptimalDist_eq_uniformOnSupport_of_ge P hge, ← klMaxBudget_def, min_eq_right hge]

/-- For `0 ≤ δ`, `klOptimalDist P δ` is KL-feasible for budget `δ`. -/
theorem isKLFeasible_klOptimalDist (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsKLFeasible P δ (klOptimalDist P δ) :=
  ⟨(support_klOptimalDist P δ).subset, by
    rw [discreteKLDivPMF_klOptimalDist P hδ]; exact min_le_left δ (klMaxBudget P)⟩

/-- **Global optimality in the KL-constrained maximum-entropy problem**: for any `0 ≤ δ` and any
KL-feasible distribution `Q`,
`pmfShannonEntropyReal Q ≤ pmfShannonEntropyReal (klOptimalDist P δ)`. -/
theorem pmfShannonEntropyReal_le_klOptimalDist (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) {Q : PMF V}
    (hQ : IsKLFeasible P δ Q) :
    InformationTheory.pmfShannonEntropyReal Q ≤
      InformationTheory.pmfShannonEntropyReal (klOptimalDist P δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [klOptimalDist_zero, (isKLFeasible_zero_iff P Q).1 hQ]
  · by_cases hlt : δ < klMaxBudget P
    · set T := klOptimalTemp P δ
      have hT_ge : 1 ≤ T := one_le_klOptimalTemp P δ
      have hT_gt : 1 < T := by
        refine lt_of_le_of_ne hT_ge fun h1 ↦ ?_
        have heq := discreteKLDivPMF_tempScale_klOptimalTemp P hδ hlt
        change discreteKLDivPMF (tempScale P T) P = δ at heq
        rw [← h1, tempScale_one, discreteKLDivPMF_self] at heq
        linarith
      have hT_pos : 0 < T := by linarith
      set α := 1 / T
      have hα_pos : 0 < α := div_pos zero_lt_one hT_pos
      have h1_sub : 0 < 1 - α := sub_pos.mpr ((div_lt_one hT_pos).2 hT_gt)
      have hopt : klOptimalDist P δ = expTilted P α := by
        rw [klOptimalDist_eq_tempScale_of_lt P hδ hlt, tempScale_def]
      rw [hopt]
      have hid := expTilted_kl_entropy_identity P α hQ.1
      have hkl_opt : discreteKLDivPMF (expTilted P α) P = δ := by
        rw [← tempScale_def]; exact discreteKLDivPMF_tempScale_klOptimalTemp P hδ hlt
      have hQα_sub : Q.support ⊆ (expTilted P α).support := by
        rw [support_expTilted]; exact hQ.1
      have hprod_nn : 0 ≤ (1 - α) *
          (InformationTheory.pmfShannonEntropyReal (expTilted P α) -
            InformationTheory.pmfShannonEntropyReal Q) := by
        rw [hid, hkl_opt]
        exact add_nonneg (mul_nonneg hα_pos.le (sub_nonneg.2 hQ.2))
          (discreteKLDivPMF_nonneg hQα_sub)
      have hdiff_nn : 0 ≤ InformationTheory.pmfShannonEntropyReal (expTilted P α) -
          InformationTheory.pmfShannonEntropyReal Q :=
        nonneg_of_mul_nonneg_right hprod_nn h1_sub
      linarith
    · have hge : klMaxBudget P ≤ δ := not_lt.mp hlt
      rw [klOptimalDist_eq_uniformOnSupport_of_ge P hge, pmfShannonEntropyReal_uniformOnSupport]
      exact pmfShannonEntropyReal_le_log_supportCard hQ.1

/-- **Uniqueness of the global maximizer**: for `0 ≤ δ` and any KL-feasible distribution `Q`,
`pmfShannonEntropyReal Q = pmfShannonEntropyReal (klOptimalDist P δ) ↔ Q = klOptimalDist P δ`. -/
theorem pmfShannonEntropyReal_eq_klOptimalDist_iff (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) {Q : PMF V}
    (hQ : IsKLFeasible P δ Q) :
    InformationTheory.pmfShannonEntropyReal Q =
      InformationTheory.pmfShannonEntropyReal (klOptimalDist P δ) ↔ Q = klOptimalDist P δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [klOptimalDist_zero]; exact (isKLFeasible_zero_iff P Q).1 hQ
  · by_cases hlt : δ < klMaxBudget P
    · set T := klOptimalTemp P δ
      have hT_ge : 1 ≤ T := one_le_klOptimalTemp P δ
      have hT_gt : 1 < T := by
        refine lt_of_le_of_ne hT_ge fun h1 ↦ ?_
        have hkl := discreteKLDivPMF_tempScale_klOptimalTemp P hδ hlt
        change discreteKLDivPMF (tempScale P T) P = δ at hkl
        rw [← h1, tempScale_one, discreteKLDivPMF_self] at hkl
        linarith
      have hT_pos : 0 < T := by linarith
      set α := 1 / T
      have hα_pos : 0 < α := div_pos zero_lt_one hT_pos
      have hopt : klOptimalDist P δ = expTilted P α := by
        rw [klOptimalDist_eq_tempScale_of_lt P hδ hlt, tempScale_def]
      rw [hopt] at heq ⊢
      have hid := expTilted_kl_entropy_identity P α hQ.1
      have hkl_opt : discreteKLDivPMF (expTilted P α) P = δ := by
        rw [← tempScale_def]; exact discreteKLDivPMF_tempScale_klOptimalTemp P hδ hlt
      have hQα_sub : Q.support ⊆ (expTilted P α).support := by
        rw [support_expTilted]; exact hQ.1
      have hsum_zero : α * (δ - discreteKLDivPMF Q P) + discreteKLDivPMF Q (expTilted P α) = 0 := by
        rw [← hkl_opt, ← hid, heq, sub_self, mul_zero]
      have h1_nn : 0 ≤ α * (δ - discreteKLDivPMF Q P) := mul_nonneg hα_pos.le (sub_nonneg.2 hQ.2)
      have h2_nn : 0 ≤ discreteKLDivPMF Q (expTilted P α) := discreteKLDivPMF_nonneg hQα_sub
      have hkl_zero : discreteKLDivPMF Q (expTilted P α) = 0 := by linarith
      exact (discreteKLDivPMF_eq_zero_iff hQα_sub).1 hkl_zero
    · have hge : klMaxBudget P ≤ δ := not_lt.mp hlt
      rw [klOptimalDist_eq_uniformOnSupport_of_ge P hge] at heq ⊢
      rw [pmfShannonEntropyReal_uniformOnSupport] at heq
      exact (pmfShannonEntropyReal_eq_log_supportCard_iff hQ.1).1 heq

private lemma kkt_stationarity_of_klTiltedOfU (P : PMF V) {u : ℝ} (hu : 0 ≤ u) {j : V}
    (hj : j ∈ P.support) :
    let ω := (1 + u) * (-1 + Real.log (tiltedPartition P (u / (1 + u))))
    Real.log (klTiltedOfU P u j).toReal + 1 +
      u * (Real.log ((klTiltedOfU P u j).toReal / (P j).toReal) + 1) - 0 + ω = 0 := by
  intro ω
  have hPj : P j ≠ 0 := (P.mem_support_iff j).1 hj
  have hp : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
  have hZ : 0 < tiltedPartition P (u / (1 + u)) := tiltedPartition_pos P (u / (1 + u))
  have h1u : 1 + u ≠ 0 := by linarith
  have hq : (klTiltedOfU P u j).toReal =
      (P j).toReal ^ (u / (1 + u)) / tiltedPartition P (u / (1 + u)) := by
    rw [klTiltedOfU_apply_toReal, ite_eq_right hPj]
  have hq_pos : 0 < (klTiltedOfU P u j).toReal := by
    rw [hq]; exact div_pos (Real.rpow_pos_of_pos hp _) hZ
  have hlog_q : Real.log (klTiltedOfU P u j).toReal =
      (u / (1 + u)) * Real.log (P j).toReal - Real.log (tiltedPartition P (u / (1 + u))) := by
    rw [hq, Real.log_div (Real.rpow_pos_of_pos hp _).ne' hZ.ne', Real.log_rpow hp]
  have hlog_qp : Real.log ((klTiltedOfU P u j).toReal / (P j).toReal) =
      (u / (1 + u) - 1) * Real.log (P j).toReal - Real.log (tiltedPartition P (u / (1 + u))) := by
    rw [Real.log_div hq_pos.ne' hp.ne', hlog_q]
    ring
  rw [hlog_q, hlog_qp]
  change (u / (1 + u)) * Real.log (P j).toReal - Real.log (tiltedPartition P (u / (1 + u))) + 1 +
      u * ((u / (1 + u) - 1) * Real.log (P j).toReal -
        Real.log (tiltedPartition P (u / (1 + u))) + 1) - 0 +
      (1 + u) * (-1 + Real.log (tiltedPartition P (u / (1 + u)))) = 0
  field_simp [h1u]
  ring

/-- **KKT stationarity and dual certificate** for `0 < δ < klMaxBudget P`: there exists a strictly
positive KL multiplier `u > 0` (with nonnegativity multipliers `λ_j = 0` and normalization
multiplier `ω = (1 + u) * (-1 + Real.log (tiltedPartition P (u / (1 + u))))`) such that
`klOptimalDist P δ = klTiltedOfU P u`, complementary slackness holds, and the Lagrangian
stationarity equation vanishes at every `j ∈ P.support`. -/
theorem klOptimalDist_kkt_stationarity (P : PMF V) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < klMaxBudget P) :
    ∃ u > 0,
      let ω := (1 + u) * (-1 + Real.log (tiltedPartition P (u / (1 + u))))
      klOptimalDist P δ = klTiltedOfU P u ∧
      u * (discreteKLDivPMF (klOptimalDist P δ) P - δ) = 0 ∧
      ∀ j ∈ P.support,
        Real.log (klOptimalDist P δ j).toReal + 1 +
          u * (Real.log ((klOptimalDist P δ j).toReal / (P j).toReal) + 1) - 0 + ω = 0 := by
  set T := klOptimalTemp P δ
  have hT_ge : 1 ≤ T := one_le_klOptimalTemp P δ
  have hT_gt : 1 < T := by
    refine lt_of_le_of_ne hT_ge fun h1 ↦ ?_
    have hkl := discreteKLDivPMF_tempScale_klOptimalTemp P hδ₀.le hδ₁
    change discreteKLDivPMF (tempScale P T) P = δ at hkl
    rw [← h1, tempScale_one, discreteKLDivPMF_self] at hkl
    linarith
  have hT1_pos : 0 < T - 1 := sub_pos.mpr hT_gt
  refine ⟨1 / (T - 1), div_pos zero_lt_one hT1_pos, ?_, ?_, ?_⟩
  · rw [klOptimalDist_eq_tempScale_of_lt P hδ₀.le hδ₁, tempScale_eq_klTiltedOfU P hT_gt]
  · rw [discreteKLDivPMF_klOptimalDist P hδ₀.le, min_eq_left hδ₁.le, sub_self, mul_zero]
  · intro j hj
    have hopt : klOptimalDist P δ = klTiltedOfU P (1 / (T - 1)) := by
      rw [klOptimalDist_eq_tempScale_of_lt P hδ₀.le hδ₁, tempScale_eq_klTiltedOfU P hT_gt]
    rw [hopt]
    exact kkt_stationarity_of_klTiltedOfU P (div_nonneg zero_le_one hT1_pos.le) hj

/-- **KKT stationarity and dual certificate** in the slack regime `klMaxBudget P < δ`, where the
dual multiplier vanishes (`u = 0`) and `klOptimalDist P δ = uniformOnSupport P`. -/
theorem klOptimalDist_kkt_stationarity_of_gt (P : PMF V) {δ : ℝ} (hδ : klMaxBudget P < δ) :
    let u : ℝ := 0
    let ω := (1 + u) * (-1 + Real.log (tiltedPartition P (u / (1 + u))))
    klOptimalDist P δ = klTiltedOfU P u ∧
    u * (discreteKLDivPMF (klOptimalDist P δ) P - δ) = 0 ∧
    ∀ j ∈ P.support,
      Real.log (klOptimalDist P δ j).toReal + 1 +
        u * (Real.log ((klOptimalDist P δ j).toReal / (P j).toReal) + 1) - 0 + ω = 0 := by
  have hopt : klOptimalDist P δ = klTiltedOfU P 0 := by
    rw [klOptimalDist_eq_uniformOnSupport_of_ge P hδ.le, klTiltedOfU_zero]
  refine ⟨hopt, by simp, fun j hj ↦ ?_⟩
  rw [hopt]
  exact kkt_stationarity_of_klTiltedOfU P le_rfl hj

/-- Base-`b` global optimality of `klOptimalDist P δ` for any logarithm base `1 < b`. -/
theorem pmfShannonEntropyBase_le_klOptimalDist (P : PMF V) {b δ : ℝ} (hb : 1 < b) (hδ : 0 ≤ δ)
    {Q : PMF V} (hQ : IsKLFeasible P δ Q) :
    pmfShannonEntropyBase b Q ≤ pmfShannonEntropyBase b (klOptimalDist P δ) :=
  (pmfShannonEntropyBase_le_iff hb Q (klOptimalDist P δ)).2
    (pmfShannonEntropyReal_le_klOptimalDist P hδ hQ)

/-- Base-`b` uniqueness of the global maximizer `klOptimalDist P δ` for `1 < b`. -/
theorem pmfShannonEntropyBase_eq_klOptimalDist_iff (P : PMF V) {b δ : ℝ} (hb : 1 < b) (hδ : 0 ≤ δ)
    {Q : PMF V} (hQ : IsKLFeasible P δ Q) :
    pmfShannonEntropyBase b Q = pmfShannonEntropyBase b (klOptimalDist P δ) ↔
      Q = klOptimalDist P δ :=
  (pmfShannonEntropyBase_eq_iff hb Q (klOptimalDist P δ)).trans
    (pmfShannonEntropyReal_eq_klOptimalDist_iff P hδ hQ)

end OptimalKLStrategy

section AdaptiveThreshold

variable {V : Type*} [Fintype V]

/-- Entropy-proportional adaptive KL divergence budget `δ = C * H(P)`. -/
def adaptiveDelta (C : ℝ) (P : PMF V) : ℝ := C * InformationTheory.pmfShannonEntropyReal P

/-- Definitional unfolding of `adaptiveDelta`. -/
lemma adaptiveDelta_def (C : ℝ) (P : PMF V) :
    adaptiveDelta C P = C * InformationTheory.pmfShannonEntropyReal P := by rfl

/-- For `0 ≤ C`, `adaptiveDelta C P` is nonnegative. -/
theorem adaptiveDelta_nonneg {C : ℝ} (hC : 0 ≤ C) (P : PMF V) : 0 ≤ adaptiveDelta C P :=
  mul_nonneg hC (InformationTheory.pmfShannonEntropyReal_nonneg P)

/-- At `C = 0`, `adaptiveDelta 0 P = 0`. -/
@[simp, grind =]
theorem adaptiveDelta_zero (P : PMF V) : adaptiveDelta 0 P = 0 := by
  simp [adaptiveDelta_def]

/-- For a deterministic distribution `PMF.pure a`, `adaptiveDelta C (PMF.pure a) = 0`. -/
@[simp]
theorem adaptiveDelta_pure (C : ℝ) (a : V) : adaptiveDelta C (PMF.pure a) = 0 := by
  simp [adaptiveDelta_def]

/-- At `C = 0`, `klOptimalDist P (adaptiveDelta 0 P)` recovers the unmodified distribution `P`. -/
theorem klOptimalDist_adaptiveDelta_zero (P : PMF V) :
    klOptimalDist P (adaptiveDelta 0 P) = P := by
  rw [adaptiveDelta_zero, klOptimalDist_zero]

/-- For `0 ≤ C`, `klOptimalDist P (adaptiveDelta C P)` is KL-feasible for budget
`adaptiveDelta C P`. -/
theorem isKLFeasible_klOptimalDist_adaptiveDelta {C : ℝ} (hC : 0 ≤ C) (P : PMF V) :
    IsKLFeasible P (adaptiveDelta C P) (klOptimalDist P (adaptiveDelta C P)) :=
  isKLFeasible_klOptimalDist P (adaptiveDelta_nonneg hC P)

/-- Global optimality of `klOptimalDist P (adaptiveDelta C P)` under the adaptive KL budget
`adaptiveDelta C P` for `0 ≤ C`. -/
theorem pmfShannonEntropyReal_le_klOptimalDist_adaptiveDelta {C : ℝ} (hC : 0 ≤ C) (P : PMF V)
    {Q : PMF V} (hQ : IsKLFeasible P (adaptiveDelta C P) Q) :
    InformationTheory.pmfShannonEntropyReal Q ≤
      InformationTheory.pmfShannonEntropyReal (klOptimalDist P (adaptiveDelta C P)) :=
  pmfShannonEntropyReal_le_klOptimalDist P (adaptiveDelta_nonneg hC P) hQ

end AdaptiveThreshold

section BoundaryCounterexample

/-- **Closed-endpoint boundary counterexample**: on the sorted full-support distribution
`P = (2/3, 1/3)` over `Fin 2`, `0 < klMaxBudget P`, yet at the closed upper endpoint
`δ = klMaxBudget P ∈ Set.Icc 0 (klMaxBudget P)`, no finite temperature `T ≥ 1` attains either
`discreteKLDivPMF (tempScale P T) P = δ` or the maximum entropy `pmfShannonEntropyReal
(uniformOnSupport P)`. -/
theorem erratum_kl_closed_endpoint_counterexample :
    ∃ P : PMF (Fin 2),
      (P 0).toReal = 2 / 3 ∧
      (P 1).toReal = 1 / 3 ∧
      (P 1).toReal ≤ (P 0).toReal ∧
      P.support = Set.univ ∧
      0 < klMaxBudget P ∧
      let δ := klMaxBudget P
      δ ∈ Set.Icc 0 (klMaxBudget P) ∧
      ∀ T : ℝ, 1 ≤ T →
        discreteKLDivPMF (tempScale P T) P < δ ∧
        InformationTheory.pmfShannonEntropyReal (tempScale P T) <
          InformationTheory.pmfShannonEntropyReal (uniformOnSupport P) := by
  let P : PMF (Fin 2) := PMF.ofFintype ![ENNReal.ofReal (2 / 3), ENNReal.ofReal (1 / 3)] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  have hP0 : (P 0).toReal = 2 / 3 := by
    change (ENNReal.ofReal (2 / 3)).toReal = 2 / 3
    exact ENNReal.toReal_ofReal (by norm_num)
  have hP1 : (P 1).toReal = 1 / 3 := by
    change (ENNReal.ofReal (1 / 3)).toReal = 1 / 3
    exact ENNReal.toReal_ofReal (by norm_num)
  have hsort : (P 1).toReal ≤ (P 0).toReal := by linarith
  have hsupp : P.support = Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
    fin_cases i
    · change ENNReal.ofReal (2 / 3) ≠ 0
      exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    · change ENNReal.ofReal (1 / 3) ≠ 0
      exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hne : P ≠ uniformOnSupport P := by
    intro heq
    have h0 := congrArg (fun R : PMF (Fin 2) ↦ (R 0).toReal) heq
    have h1 := congrArg (fun R : PMF (Fin 2) ↦ (R 1).toReal) heq
    have hu0 : (uniformOnSupport P 0).toReal = (supportCard P : ℝ)⁻¹ := by
      rw [uniformOnSupport_apply_mem (by rw [hsupp]; exact Set.mem_univ 0),
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hu1 : (uniformOnSupport P 1).toReal = (supportCard P : ℝ)⁻¹ := by
      rw [uniformOnSupport_apply_mem (by rw [hsupp]; exact Set.mem_univ 1),
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    linarith
  have hmax_pos : 0 < klMaxBudget P := klMaxBudget_pos_of_ne hne
  refine ⟨P, hP0, hP1, hsort, hsupp, hmax_pos, ⟨hmax_pos.le, le_rfl⟩, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hm : 1 / T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT_pos).2 hT⟩
  have h0_lt : (0 : ℝ) < 1 / T := div_pos zero_lt_one hT_pos
  have hkl_lt : discreteKLDivPMF (tempScale P T) P < klMaxBudget P := by
    have hanti := strictAntiOn_discreteKLDivPMF_expTilted_of_ne hne
      ⟨le_rfl, zero_le_one⟩ hm h0_lt
    dsimp only at hanti
    rwa [expTilted_zero, ← klMaxBudget_def, ← tempScale_def] at hanti
  have hent_lt : InformationTheory.pmfShannonEntropyReal (tempScale P T) <
      InformationTheory.pmfShannonEntropyReal (uniformOnSupport P) := by
    rw [pmfShannonEntropyReal_uniformOnSupport]
    refine lt_of_le_of_ne
      (pmfShannonEntropyReal_le_log_supportCard (support_tempScale P T).subset) fun heq ↦ ?_
    have hTeq : tempScale P T = uniformOnSupport P :=
      (pmfShannonEntropyReal_eq_log_supportCard_iff (support_tempScale P T).subset).1 heq
    rw [hTeq, ← klMaxBudget_def] at hkl_lt
    exact lt_irrefl _ hkl_lt
  exact ⟨hkl_lt, hent_lt⟩

/-- **Lower-endpoint finite-$u$ and normalization-multiplier counterexample**: on the sorted
full-support distribution `P = (2/3, 1/3)` over `Fin 2`, no finite multiplier `u ≥ 0` attains
`discreteKLDivPMF (klTiltedOfU P u) P = 0`, and at `u = 1` the reciprocal-prefactor normalization
multiplier `(1 + u)⁻¹ * (-1 + Real.log (tiltedPartition P (u / (1 + u))))` fails the KKT
stationarity equation at token `0`. -/
theorem erratum_kl_lagrangian_omega_counterexample :
    ∃ P : PMF (Fin 2),
      (P 0).toReal = 2 / 3 ∧
      (P 1).toReal = 1 / 3 ∧
      (P 1).toReal ≤ (P 0).toReal ∧
      P.support = Set.univ ∧
      (¬ ∃ u ≥ 0, discreteKLDivPMF (klTiltedOfU P u) P = 0) ∧
      let u : ℝ := 1
      let ω_inv := (1 + u)⁻¹ * (-1 + Real.log (tiltedPartition P (u / (1 + u))))
      Real.log (klTiltedOfU P u 0).toReal + 1 +
        u * (Real.log ((klTiltedOfU P u 0).toReal / (P 0).toReal) + 1) - 0 + ω_inv ≠ 0 := by
  let P : PMF (Fin 2) := PMF.ofFintype ![ENNReal.ofReal (2 / 3), ENNReal.ofReal (1 / 3)] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  have hP0 : (P 0).toReal = 2 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hP1 : (P 1).toReal = 1 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hsupp : P.support = Set.univ := by
    ext i; simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
    fin_cases i <;> exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hne : P ≠ uniformOnSupport P := fun heq ↦ by
    have h0 := congrArg (fun R : PMF (Fin 2) ↦ (R 0).toReal) heq
    have h1 := congrArg (fun R : PMF (Fin 2) ↦ (R 1).toReal) heq
    rw [uniformOnSupport_apply_toReal, ite_eq_right ((P.mem_support_iff 0).1 (by simp [hsupp])),
      hP0] at h0
    rw [uniformOnSupport_apply_toReal, ite_eq_right ((P.mem_support_iff 1).1 (by simp [hsupp])),
      hP1] at h1
    linarith
  refine ⟨P, hP0, hP1, by linarith, hsupp, not_exists_klTiltedOfU_klDiv_eq_zero hne, ?_⟩
  dsimp only
  have hstat := kkt_stationarity_of_klTiltedOfU P (u := 1) zero_le_one
    (j := 0) (by simp [hsupp])
  dsimp only at hstat
  set Γ := tiltedPartition P (1 / (1 + 1))
  have hΓ_le : Γ ≤ 2 := by
    dsimp only [Γ]
    rw [tiltedPartition_def, Fin.sum_univ_two,
      ite_eq_right ((P.mem_support_iff 0).1 (by simp [hsupp])),
      ite_eq_right ((P.mem_support_iff 1).1 (by simp [hsupp])), hP0, hP1]
    have h0_le : (2 / 3 : ℝ) ^ (1 / (1 + 1) : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h1_le : (1 / 3 : ℝ) ^ (1 / (1 + 1) : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hΓ_lt_exp : Γ < Real.exp 1 := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact hΓ_le.trans_lt h2_lt
  have hlog_lt : Real.log Γ < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (tiltedPartition_pos P _) hΓ_lt_exp
  intro hbad
  linarith

end BoundaryCounterexample

end Papers.arxiv_2410_04328

end
