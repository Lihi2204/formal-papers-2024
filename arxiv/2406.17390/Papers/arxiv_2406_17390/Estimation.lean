module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs
public import Papers.arxiv_2406_17390.LinearTiltingERG
public import Papers.arxiv_2406_17390.FunctionalTiltingERG

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Consistent Parameter Estimation for Sparse Exponential Random Graphs

Formalizes Section 4 of `arxiv-2406.17390` (*Tame sparse exponential random graphs*):
1. Theorem 4.1 (`theorem_consistent_estimation_lambda`, `theorem_consistent_estimation_theta`):
   consistent estimation of $(\lambda, \theta)$ in the linear-tilted ERGM with
   $\beta_n = \frac{1}{3} + \frac{\theta}{\log n}$ via the explicit estimators
   $\hat{\lambda}_n = \frac{2 e(G_n)}{n} - \frac{2 V_T(G_n)}{n}$ and
   $\hat{\theta}_n = \{x : \arg\max_{0 \le a \le 1} \Lambda(a, x, \hat{\lambda}_n) = V_T(G_n)/n\}$.
2. Repaired Remark 4.2 (`remark_consistent_estimation_power_beta`,
   `remark_consistent_estimation_power_lambda`): consistent estimation of $(\beta, \lambda)$ in the
   power-tilting model $g(x) = \beta x^\alpha$ with known $\alpha \in (0, 1)$, $\beta > 0$,
   $3\alpha\beta < 1$, and $\lambda > 0$.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped Topology

/-! ### 1. Theorem 4.1: Consistent Estimation in the Linear-Tilted ERGM -/

section LinearEstimation

/-- Explicit plug-in estimator $\hat{\lambda}_n = \frac{2 e(G_n)}{n} - \frac{2 V_T(G_n)}{n}$
for the edge-density parameter $\lambda$. -/
noncomputable def lambdaHat (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  2 * ((edgeCount G : ℝ) / (n : ℝ)) - 2 * ((triangleVertexCount G : ℝ) / (n : ℝ))

/-- Definitional expansion of `lambdaHat`. -/
theorem lambdaHat_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    lambdaHat n G =
      2 * ((edgeCount G : ℝ) / (n : ℝ)) - 2 * ((triangleVertexCount G : ℝ) / (n : ℝ)) := by
  rfl

/-- Explicit plug-in estimator $\hat{\theta}_n$ solving
$\arg\max_{0 \le a \le 1} \Lambda(a, \hat{\theta}_n, \hat{\lambda}_n) = V_T(G_n)/n$
in closed form via `focMap`. -/
noncomputable def thetaHat (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  focMap (lambdaHat n G) ((triangleVertexCount G : ℝ) / (n : ℝ))

/-- Definitional expansion of `thetaHat`. -/
theorem thetaHat_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    thetaHat n G = focMap (lambdaHat n G) ((triangleVertexCount G : ℝ) / (n : ℝ)) := by
  rfl

/-- Exact inversion characterization of the unique maximizer `linearAlphaStar x lam`:
for `a ∈ (0, 1)` and `lam > 0`, `linearAlphaStar x lam = a` holds iff `x = focMap lam a`. -/
theorem linearAlphaStar_eq_iff_eq_focMap {a lam x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) :
    linearAlphaStar x lam = a ↔ x = focMap lam a := by
  constructor
  · intro h
    have hfoc := linearAlphaStar_foc (θ := x) hlam
    rw [h] at hfoc
    rw [focMap_def]
    linarith
  · intro hx
    rw [focMap_def] at hx
    have hfoc : x + Real.log (1 - a) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam = 0 := by
      linarith
    exact (eq_linearAlphaStar_of_foc hlam ha.1 ha.2 hfoc).symm

/-- For every graph `G` whose observed statistics satisfy `0 < V_T(G)/n < 1` and
`0 < lambdaHat n G`, the estimator `thetaHat n G` is the unique real number `x` satisfying
`linearAlphaStar x (lambdaHat n G) = V_T(G)/n`. -/
theorem thetaHat_unique_argmax {n : ℕ} {G : SimpleGraph (Fin n)}
    (hvt : (triangleVertexCount G : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 0 < lambdaHat n G) (x : ℝ) :
    linearAlphaStar x (lambdaHat n G) = (triangleVertexCount G : ℝ) / (n : ℝ) ↔
      x = thetaHat n G := by
  rw [thetaHat_def]
  exact linearAlphaStar_eq_iff_eq_focMap hvt hlam

/-- Consistency of $\hat{\lambda}_n$ (Theorem 4.1, first claim): under the critical linear-tilted
ERGM with $\beta_n = \frac{1}{3} + \frac{\theta}{\log n}$, $\hat{\lambda}_n \to \lambda$ in
probability as $n \to \infty$. -/
theorem theorem_consistent_estimation_lambda {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    TendstoInProb (fun n ↦ linearTiltingMeasure lam (linearTiltingBeta θ n) n)
      lambdaHat lam := by
  have hE := (theorem_linear_tilting_edge_conc hlam θ).const_mul 2
  have hV := (theorem_linear_tilting_vt_conc hlam θ).const_mul 2
  have hsub := hE.sub hV
  have hlim : 2 * (lam / 2 + linearAlphaStar θ lam) - 2 * linearAlphaStar θ lam = lam := by ring
  rw [hlim] at hsub
  simpa [lambdaHat_def] using hsub

/-- Consistency of $\hat{\theta}_n$ (Theorem 4.1, second claim): under the critical linear-tilted
ERGM with $\beta_n = \frac{1}{3} + \frac{\theta}{\log n}$, $\hat{\theta}_n \to \theta$ in
probability as $n \to \infty$. -/
theorem theorem_consistent_estimation_theta {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    TendstoInProb (fun n ↦ linearTiltingMeasure lam (linearTiltingBeta θ n) n)
      thetaHat θ := by
  set aStar := linearAlphaStar θ lam
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  have hV := theorem_linear_tilting_vt_conc hlam θ
  have hL := theorem_consistent_estimation_lambda hlam θ
  have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ focMap z.2 z.1) (aStar, lam) := by
    have hfun : (fun z : ℝ × ℝ ↦ focMap z.2 z.1) =
        fun z : ℝ × ℝ ↦
          -Real.log (1 - z.1) + (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * z.1) +
            (1 / 3 : ℝ) * Real.log 6 - Real.log z.2 := by
      ext z
      exact focMap_def z.2 z.1
    rw [hfun]
    have h1 : ContinuousAt (fun z : ℝ × ℝ ↦ -Real.log (1 - z.1)) (aStar, lam) :=
      ((continuousAt_const.sub continuousAt_fst).log (sub_ne_zero.mpr (ne_of_gt haStar.2))).neg
    have h2 : ContinuousAt (fun z : ℝ × ℝ ↦ (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * z.1))
        (aStar, lam) := by
      have ha3 : (1 / 3 : ℝ) * aStar ≠ 0 := mul_ne_zero (by norm_num) haStar.1.ne'
      exact continuousAt_const.mul ((continuousAt_const.mul continuousAt_fst).log ha3)
    have h3 : ContinuousAt (fun z : ℝ × ℝ ↦ Real.log z.2) (aStar, lam) :=
      continuousAt_snd.log hlam.ne'
    exact ((h1.add h2).add continuousAt_const).sub h3
  have hcomp := hV.continuousAt_comp₂ hL (f := fun a l ↦ focMap l a) hcont
  have hval : focMap lam aStar = θ :=
    ((linearAlphaStar_eq_iff_eq_focMap haStar hlam).mp rfl).symm
  rw [hval] at hcomp
  simpa [thetaHat_def] using hcomp

end LinearEstimation

/-! ### 2. Repaired Remark 4.2: Consistent Estimation in the Power Functional-Tilted ERGM -/

section PowerFunctionalEstimation

/-- Repaired explicit estimator $\hat{\beta}_n = \frac{1}{3\alpha} (V_T(G_n)/n)^{1 - \alpha}$
for $\beta$ in the power functional-tilting model $g(x) = \beta x^\alpha$ with known
$\alpha \in (0, 1)$, $\beta > 0$, and $3\alpha\beta < 1$. -/
noncomputable def powerBetaHat (α : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  ((triangleVertexCount G : ℝ) / (n : ℝ)) ^ (1 - α) / (3 * α)

/-- Definitional expansion of `powerBetaHat`. -/
theorem powerBetaHat_def (α : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    powerBetaHat α n G =
      ((triangleVertexCount G : ℝ) / (n : ℝ)) ^ (1 - α) / (3 * α) := by
  rfl

/-- Repaired explicit estimator $\hat{\lambda}_n = 2 (e(G_n)/n - V_T(G_n)/n)$ for $\lambda$ in the
power functional-tilting model (identical to `lambdaHat`). -/
noncomputable def powerLambdaHat (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  2 * ((edgeCount G : ℝ) / (n : ℝ) - (triangleVertexCount G : ℝ) / (n : ℝ))

/-- Definitional expansion of `powerLambdaHat`. -/
theorem powerLambdaHat_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    powerLambdaHat n G =
      2 * ((edgeCount G : ℝ) / (n : ℝ) - (triangleVertexCount G : ℝ) / (n : ℝ)) := by
  rfl

/-- Exact algebraic inversion: for `α ∈ (0, 1)` and `0 < V_T(G)/n`, the repaired estimators
`(powerBetaHat α n G, powerLambdaHat n G)` satisfy the repaired Remark 4.2 system
`(3 α β̂_n)^{1 / (1 - α)} = V_T(G)/n` and `(3 α β̂_n)^{1 / (1 - α)} + λ̂_n / 2 = e(G)/n`. -/
theorem powerBetaHat_solves_repaired_equations {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    {G : SimpleGraph (Fin n)} (hvt_pos : 0 < (triangleVertexCount G : ℝ) / (n : ℝ)) :
    powerAlphaStar (powerBetaHat α n G) α = (triangleVertexCount G : ℝ) / (n : ℝ) ∧
      powerAlphaStar (powerBetaHat α n G) α + powerLambdaHat n G / 2 =
        (edgeCount G : ℝ) / (n : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα.1.ne'
  have hfirst :
      powerAlphaStar (powerBetaHat α n G) α = (triangleVertexCount G : ℝ) / (n : ℝ) := by
    rw [powerAlphaStar_def, powerBetaHat_def]
    rw [mul_div_cancel₀ _ h3α, ← Real.rpow_mul hvt_pos.le, mul_one_div_cancel h1α.ne',
      Real.rpow_one]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, powerLambdaHat_def]
  ring

/-- Consistency of $\hat{\beta}_n$ (repaired Remark 4.2, first claim): under the power
functional-tilting ERGM with $g(x) = \beta x^\alpha$, known $\alpha \in (0, 1)$, $\beta > 0$,
$3\alpha\beta < 1$, and $\lambda > 0$, $\hat{\beta}_n \to \beta$ in probability. -/
theorem remark_consistent_estimation_power_beta {lam α β : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (h3 : 3 * α * β < 1) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam (powerTiltingFn β α) n)
      (powerBetaHat α) β := by
  have haStar_mem := powerAlphaStar_mem_Ioo hα hβ h3
  have hV := corollary_power_functional_tilting_vt_conc hlam hα hβ h3
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - α) / (3 * α)) (powerAlphaStar β α) := by
    refine ContinuousAt.div_const ?_ (3 * α)
    exact ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl haStar_mem.1.ne')
  have hcomp := hV.continuousAt_comp hcont
  have hval : (powerAlphaStar β α) ^ (1 - α) / (3 * α) = β := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have h3αβ_pos : 0 < 3 * α * β := mul_pos (mul_pos (by norm_num) hα.1) hβ
    have h3α_ne : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα.1.ne'
    rw [powerAlphaStar_def, ← Real.rpow_mul h3αβ_pos.le, one_div_mul_cancel h1α.ne',
      Real.rpow_one, mul_div_cancel_left₀ β h3α_ne]
  rw [hval] at hcomp
  simpa [powerBetaHat_def] using hcomp

/-- Consistency of $\hat{\lambda}_n$ (repaired Remark 4.2, second claim): under the power
functional-tilting ERGM with $g(x) = \beta x^\alpha$, known $\alpha \in (0, 1)$, $\beta > 0$,
$3\alpha\beta < 1$, and $\lambda > 0$, $\hat{\lambda}_n \to \lambda$ in probability. -/
theorem remark_consistent_estimation_power_lambda {lam α β : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (h3 : 3 * α * β < 1) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam (powerTiltingFn β α) n)
      powerLambdaHat lam := by
  have hE := corollary_power_functional_tilting_edge_conc hlam hα hβ h3
  have hV := corollary_power_functional_tilting_vt_conc hlam hα hβ h3
  have hsub := (hE.sub hV).const_mul 2
  have hlim : 2 * (powerAlphaStar β α + lam / 2 - powerAlphaStar β α) = lam := by ring
  rw [hlim] at hsub
  simpa [powerLambdaHat_def] using hsub

end PowerFunctionalEstimation

end Papers.arxiv_2406_17390
