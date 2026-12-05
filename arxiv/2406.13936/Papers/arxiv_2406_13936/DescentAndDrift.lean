module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v1), https://arxiv.org/abs/2406.13936v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2406_13936.TechnicalLemmas

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Descent and Consensus-Drift Lemmas (`arXiv:2406.13936v1`, Appendix B.2)

This module formalizes the filtered $L^2$ regularity of Local SGD, the worker-sum stochastic
second-moment inequality, and Technical Lemmas B.8–B.10 from Appendix B.2
(`main_batch_local.tex:1316-1450`) of Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu, Han Liu, and Mladen
Kolar, *Communication-Efficient Adaptive Batch Size Strategies for Distributed Local Gradient
Methods* (`arXiv:2406.13936v1`).

## Main declarations

* `Papers.arxiv_2406_13936.stronglyMeasurable_localSGDProcess`,
  `Papers.arxiv_2406_13936.memLp_localSGDProcess`,
  `Papers.arxiv_2406_13936.stronglyMeasurable_virtualAvgProcess`,
  `Papers.arxiv_2406_13936.memLp_virtualAvgProcess`,
  `Papers.arxiv_2406_13936.integrable_obj_localSGDProcess`,
  `Papers.arxiv_2406_13936.integrable_obj_virtualAvgProcess`,
  `Papers.arxiv_2406_13936.integrable_norm_grad_sq_localSGDProcess`,
  `Papers.arxiv_2406_13936.integrable_norm_sub_sq_virtualAvgProcess`,
  `Papers.arxiv_2406_13936.integrable_norm_drift_sq_localSGDProcess`:
  filtered measurability and $L^1$/$L^2$ integrability of Local SGD and virtual averaged iterates.
* `Papers.arxiv_2406_13936.localSGDNoise`,
  `Papers.arxiv_2406_13936.memLp_localSGDNoise`,
  `Papers.arxiv_2406_13936.isMartingaleDifference_localSGDNoise`,
  `Papers.arxiv_2406_13936.integral_norm_sum_batchGrad_sq_le`,
  `Papers.arxiv_2406_13936.integral_norm_sum_batchGrad_sq_le_sub`:
  stochastic minibatch gradient noise martingale-difference structure and worker-sum second-moment
  inequalities.
* `Papers.arxiv_2406_13936.descent_strong_convex`,
  `Papers.arxiv_2406_13936.descent_nonconvex`:
  one-step expected descent lemmas for ($\mu$-strongly) convex
  and smooth nonconvex objectives.
* `Papers.arxiv_2406_13936.consensus_drift_pointwise`,
  `Papers.arxiv_2406_13936.consensus_drift_weighted_sum`:
  pointwise and $H$-slow weighted-sum consensus-drift bounds.

## Source correspondence

* Appendix B.2 (`main_batch_local.tex:1337-1346`),
  `\label{eqn:bound_sum_grad_norm_sq_2}`: `localSGDNoise`, `isMartingaleDifference_localSGDNoise`,
  `integral_norm_sum_batchGrad_sq_le`, `integral_norm_sum_batchGrad_sq_le_sub`.
* Appendix B.2 (`main_batch_local.tex:1319-1374`), `\label{lemma:descent_strong_cvx}`:
  `descent_strong_convex`.
* Appendix B.2 (`main_batch_local.tex:1378-1410`), `\label{lemma:descent_noncvx}`:
  `descent_nonconvex`.
* Appendix B.2 (`main_batch_local.tex:1414-1450`),
  `\label{eqn:bound_norm_sq_3}`: `consensus_drift_pointwise`, `consensus_drift_weighted_sum`.

## Formalization Notes

None in this module.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2406_13936

/-! ### Section 1: Filtered regularity, $L^2$ integrability, and martingale-difference noise -/

section RegularityAndNoise

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma IsLocalSGDWithNormTest.meas
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    StronglyMeasurable[ℱ (k + 1)] (g k m) :=
  (isLocalSGDWithNormTest_iff.mp h).1 k m

private lemma IsLocalSGDWithNormTest.memLp
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    MemLp (g k m) 2 P :=
  (isLocalSGDWithNormTest_iff.mp h).2.1 k m

private lemma IsLocalSGDWithNormTest.condExp_eq
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    P[g k m | ℱ k] =ᵐ[P] fun ω ↦ gradient F (localSGDProcess H x₀ α g k m ω) :=
  (isLocalSGDWithNormTest_iff.mp h).2.2.1 k m

private lemma IsLocalSGDWithNormTest.cov_zero
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    P[fun ω ↦ ⟪g k m₁ ω - gradient F (localSGDProcess H x₀ α g k m₁ ω),
      g k m₂ ω - gradient F (localSGDProcess H x₀ α g k m₂ ω)⟫ | ℱ k] =ᵐ[P] 0 :=
  (isLocalSGDWithNormTest_iff.mp h).2.2.2.1 k m₁ m₂ hne

private lemma IsLocalSGDWithNormTest.norm_bound
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    P[fun ω ↦ ‖g k m ω - gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (η m) ^ 2 * ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 :=
  isHeterogeneousLocalNormTest_iff.mp (isLocalSGDWithNormTest_iff.mp h).2.2.2.2 k m

private lemma memLp_finsetSum {ι : Type*} {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact h1.add h2

private lemma integrable_inner_of_memLp {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P := by
  have hfn : (fun ω ↦ ⟪X ω, Y ω⟫) = fun ω ↦ innerSL ℝ (X ω) (Y ω) := by
    ext ω; simp
  rw [hfn]
  exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX hY)

private lemma localSGDProcess_eq_iterate (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (m : Fin M) (ω : Ω) :
    localSGDProcess H x₀ α g k m ω = localSGDIterate H x₀ α (fun j m' ↦ g j m' ω) k m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      rw [localSGDProcess_succ, localSGDIterate_succ]
      split_ifs <;> simp [ih]

private lemma virtualAvgProcess_eq_iterate (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    virtualAvgProcess x₀ α g k ω = virtualAvgIterate x₀ α (fun j m' ↦ g j m' ω) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [virtualAvgProcess_succ, virtualAvgIterate_succ, ih]

/-- Each worker iterate $x_k^m$ is $\mathcal{F}_k$-strongly measurable. -/
theorem stronglyMeasurable_localSGDProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    StronglyMeasurable[ℱ k] (localSGDProcess H x₀ α g k m) := by
  induction k generalizing m with
  | zero =>
      rw [funext (localSGDProcess_zero H x₀ α g m)]
      exact stronglyMeasurable_const
  | succ k ih =>
      have hstep : ∀ m', StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ localSGDProcess H x₀ α g k m' ω - α k • g k m' ω) :=
        fun m' ↦ ((ih m').mono (ℱ.mono (Nat.le_succ k))).sub ((hTest.meas k m').const_smul (α k))
      rw [funext (localSGDProcess_succ H x₀ α g k m)]
      by_cases hdvd : H ∣ (k + 1)
      · simp only [hdvd, ↓reduceIte]
        have hfn : (fun ω ↦ (M : ℝ)⁻¹ •
              ∑ m' : Fin M, (localSGDProcess H x₀ α g k m' ω - α k • g k m' ω)) =
            (M : ℝ)⁻¹ •
              ∑ m' : Fin M, fun ω ↦ localSGDProcess H x₀ α g k m' ω - α k • g k m' ω := by
          ext ω; simp
        rw [hfn]
        exact (Finset.univ.stronglyMeasurable_sum fun m' _ ↦ hstep m').const_smul (M : ℝ)⁻¹
      · simp only [hdvd, ↓reduceIte]
        exact hstep m

/-- Each worker iterate $x_k^m$ belongs to $L^2(\mathbb{P})$. -/
theorem memLp_localSGDProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    MemLp (localSGDProcess H x₀ α g k m) 2 P := by
  induction k generalizing m with
  | zero =>
      rw [funext (localSGDProcess_zero H x₀ α g m)]
      exact memLp_const x₀
  | succ k ih =>
      have hstep : ∀ m', MemLp (fun ω ↦ localSGDProcess H x₀ α g k m' ω - α k • g k m' ω) 2 P :=
        fun m' ↦ (ih m').sub ((hTest.memLp k m').const_smul (α k))
      rw [funext (localSGDProcess_succ H x₀ α g k m)]
      by_cases hdvd : H ∣ (k + 1)
      · simp only [hdvd, ↓reduceIte]
        exact (memLp_finsetSum Finset.univ fun m' _ ↦ hstep m').const_smul (M : ℝ)⁻¹
      · simp only [hdvd, ↓reduceIte]
        exact hstep m

/-- Each virtual averaged iterate $\bar{x}_k$ is $\mathcal{F}_k$-strongly measurable. -/
theorem stronglyMeasurable_virtualAvgProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) :
    StronglyMeasurable[ℱ k] (virtualAvgProcess x₀ α g k) := by
  induction k with
  | zero =>
      rw [funext (virtualAvgProcess_zero x₀ α g)]
      exact stronglyMeasurable_const
  | succ k ih =>
      rw [funext (virtualAvgProcess_succ x₀ α g k)]
      have hsum : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m ω)) := by
        have hfn : (fun ω ↦ α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m ω)) =
            α k • ((M : ℝ)⁻¹ • ∑ m : Fin M, g k m) := by
          ext ω; simp
        rw [hfn]
        exact ((Finset.univ.stronglyMeasurable_sum fun m _ ↦ hTest.meas k m).const_smul
          (M : ℝ)⁻¹).const_smul (α k)
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub hsum

/-- Each virtual averaged iterate $\bar{x}_k$ belongs to $L^2(\mathbb{P})$. -/
theorem memLp_virtualAvgProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) :
    MemLp (virtualAvgProcess x₀ α g k) 2 P := by
  induction k with
  | zero =>
      rw [funext (virtualAvgProcess_zero x₀ α g)]
      exact memLp_const x₀
  | succ k ih =>
      rw [funext (virtualAvgProcess_succ x₀ α g k)]
      exact ih.sub (((memLp_finsetSum Finset.univ fun m _ ↦ hTest.memLp k m).const_smul
        (M : ℝ)⁻¹).const_smul (α k))

private lemma memLp_grad_of_memLp {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hSmooth : IsSmoothObjective L F xStar) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradient F (X ω)) 2 P := by
  have hg0 : gradient F xStar = 0 :=
    hSmooth.hasLipschitzGrad.grad_eq_zero_of_isMin hSmooth.isMinOn
  have hdom : MemLp (fun ω ↦ L * ‖X ω - xStar‖) 2 P :=
    ((hX.sub (memLp_const xStar)).norm).const_mul L
  refine MemLp.mono' hdom
    (hSmooth.hasLipschitzGrad.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := hSmooth.hasLipschitzGrad.lipschitz (X ω) xStar
  rwa [hg0, sub_zero] at hlip

private lemma integrable_obj_of_memLp {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hSmooth : IsSmoothObjective L F xStar) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ F (X ω)) P := by
  have hdom : Integrable (fun ω ↦ L / 2 * ‖X ω - xStar‖ ^ 2) P :=
    ((hX.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul (L / 2)
  have hsub : Integrable (fun ω ↦ F (X ω) - F xStar) P := by
    refine Integrable.mono' hdom
      ((hSmooth.hasLipschitzGrad.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hlo : 0 ≤ F (X ω) - F xStar := sub_nonneg.mpr (hSmooth.fstar_le (X ω))
    rw [Real.norm_of_nonneg hlo]
    exact hSmooth.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hSmooth.isMinOn (X ω)
  have heq : (fun ω ↦ F (X ω)) = (fun ω ↦ F (X ω) - F xStar) + fun _ ↦ F xStar := by
    ext ω; simp
  rw [heq]
  exact hsub.add (integrable_const (F xStar))

/-- Objective evaluations $F(x_k^m)$ are $\mathbb{P}$-integrable for every $k$ and $m$. -/
theorem integrable_obj_localSGDProcess
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    Integrable (fun ω ↦ F (localSGDProcess H x₀ α g k m ω)) P :=
  integrable_obj_of_memLp hSmooth (memLp_localSGDProcess hTest k m)

/-- Objective evaluations $F(\bar{x}_k)$ along the virtual average are $\mathbb{P}$-integrable. -/
theorem integrable_obj_virtualAvgProcess
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) :
    Integrable (fun ω ↦ F (virtualAvgProcess x₀ α g k ω)) P :=
  integrable_obj_of_memLp hSmooth (memLp_virtualAvgProcess hTest k)

/-- Squared gradient norms $\|\nabla F(x_k^m)\|^2$ are $\mathbb{P}$-integrable. -/
theorem integrable_norm_grad_sq_localSGDProcess
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    Integrable (fun ω ↦ ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2) P :=
  (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m)).integrable_norm_pow (by norm_num)

/-- Squared distances $\|\bar{x}_k - x^\star\|^2$ are $\mathbb{P}$-integrable. -/
theorem integrable_norm_sub_sq_virtualAvgProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g)
    (xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦ ‖virtualAvgProcess x₀ α g k ω - xStar‖ ^ 2) P :=
  ((memLp_virtualAvgProcess hTest k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)

/-- Squared consensus-drift norms $\|x_k^m - \bar{x}_k\|^2$ are $\mathbb{P}$-integrable. -/
theorem integrable_norm_drift_sq_localSGDProcess
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    Integrable (fun ω ↦ ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2) P :=
  ((memLp_localSGDProcess hTest k m).sub (memLp_virtualAvgProcess hTest k)).integrable_norm_pow
    (by norm_num)

/-- Per-worker stochastic gradient noise $\xi_k^m = g_k^m - \nabla F(x_k^m)$. -/
noncomputable def localSGDNoise
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (m : Fin M) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  g k m ω - gradient F (localSGDProcess H x₀ α g k m ω)

theorem localSGDNoise_def
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) :
    localSGDNoise H x₀ α F g =
      fun k m ω ↦ g k m ω - gradient F (localSGDProcess H x₀ α g k m ω) := by rfl

@[simp]
theorem localSGDNoise_apply
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (m : Fin M) (ω : Ω) :
    localSGDNoise H x₀ α F g k m ω =
      g k m ω - gradient F (localSGDProcess H x₀ α g k m ω) := by rfl

/-- Each worker's gradient noise $\xi_k^m$ belongs to $L^2(\mathbb{P})$. -/
theorem memLp_localSGDNoise
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (k : ℕ) (m : Fin M) :
    MemLp (localSGDNoise H x₀ α F g k m) 2 P :=
  (hTest.memLp k m).sub (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m))

/-- For every worker $m$, $(\xi_k^m)_{k \in \mathbb{N}}$ is an $(\mathcal{F}_k)$-martingale
difference sequence under $\mathbb{P}$. -/
theorem isMartingaleDifference_localSGDNoise
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) (m : Fin M) :
    IsMartingaleDifference (fun k ω ↦ localSGDNoise H x₀ α F g k m ω) ℱ P := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ (memLp_localSGDNoise hSmooth hTest k m).integrable one_le_two,
    fun k ↦ ?_⟩
  · have hgrad_meas : StronglyMeasurable[ℱ k]
        (fun ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)) :=
      hSmooth.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
        (stronglyMeasurable_localSGDProcess hTest k m)
    exact (hTest.meas k m).sub (hgrad_meas.mono (ℱ.mono (Nat.le_succ k)))
  · set Gkm : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)
    have hG_meas : StronglyMeasurable[ℱ k] Gkm :=
      hSmooth.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
        (stronglyMeasurable_localSGDProcess hTest k m)
    have hg_int : Integrable (g k m) P := (hTest.memLp k m).integrable one_le_two
    have hG_int : Integrable Gkm P :=
      (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m)).integrable one_le_two
    have hG_ce : P[Gkm | ℱ k] = Gkm := condExp_of_stronglyMeasurable (ℱ.le k) hG_meas hG_int
    change P[g k m - Gkm | ℱ k] =ᵐ[P] 0
    filter_upwards [condExp_sub hg_int hG_int (ℱ k), hTest.condExp_eq k m] with ω hsub hunb
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    rw [hsub, hG_ce, hunb, sub_self]

private lemma isMartingaleDifference_sum_workers
    {s : Finset (Fin M)} {d_m : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hd : ∀ m ∈ s, IsMartingaleDifference (d_m m) ℱ P) :
    IsMartingaleDifference (fun k ω ↦ ∑ m ∈ s, d_m m k ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (fun (k : ℕ) (ω : Ω) ↦ ∑ m ∈ (∅ : Finset (Fin M)), d_m m k ω) = 0 := by
        ext k ω; simp
      rw [heq]
      exact isMartingaleDifference_zero (E := EuclideanSpace ℝ (Fin d)) ℱ P
  | @insert a s ha ih =>
      have h1 := hd a (Finset.mem_insert_self a s)
      have h2 := ih (fun m hm ↦ hd m (Finset.mem_insert_of_mem hm))
      have heq : (fun k ω ↦ ∑ m ∈ insert a s, d_m m k ω) =
          d_m a + fun k ω ↦ ∑ m ∈ s, d_m m k ω := by
        ext k ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact h1.add h2

private lemma integral_inner_sum_batchGrad_eq
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g)
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) :
    ∫ ω, ⟪X ω, ∑ m : Fin M, g k m ω⟫ ∂P =
      ∑ m : Fin M, ∫ ω, ⟪X ω, gradient F (localSGDProcess H x₀ α g k m ω)⟫ ∂P := by
  set G : Fin M → Ω → EuclideanSpace ℝ (Fin d) :=
    fun m ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)
  set S_G : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, G m ω
  set S_ξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, localSGDNoise H x₀ α F g k m ω
  have hSG_L2 : MemLp S_G 2 P := memLp_finsetSum Finset.univ fun m _ ↦
    memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m)
  have hSξ_md : IsMartingaleDifference
      (fun j ω ↦ ∑ m : Fin M, localSGDNoise H x₀ α F g j m ω) ℱ P :=
    isMartingaleDifference_sum_workers fun m _ ↦
      isMartingaleDifference_localSGDNoise hSmooth hTest m
  have hSξ_L2 : MemLp S_ξ 2 P :=
    memLp_finsetSum Finset.univ fun m _ ↦ memLp_localSGDNoise hSmooth hTest k m
  have hdecomp : (fun ω ↦ ⟪X ω, ∑ m : Fin M, g k m ω⟫) =
      fun ω ↦ ⟪X ω, S_G ω⟫ + ⟪X ω, S_ξ ω⟫ := by
    ext ω
    have hs : (∑ m : Fin M, g k m ω) = S_G ω + S_ξ ω := by
      dsimp [S_G, S_ξ, localSGDNoise]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (add_sub_cancel _ _).symm
    rw [hs, inner_add_right]
  rw [hdecomp, integral_add (integrable_inner_of_memLp hX_L2 hSG_L2)
      (hSξ_md.integrable_inner_left hX_L2 hSξ_L2),
    hSξ_md.integral_inner_left_eq_zero hX_meas hX_L2 hSξ_L2, add_zero]
  have hsum_in : (fun ω ↦ ⟪X ω, S_G ω⟫) = fun ω ↦ ∑ m : Fin M, ⟪X ω, G m ω⟫ := by
    ext ω; exact inner_sum _ _ _
  rw [hsum_in, integral_finsetSum Finset.univ fun m _ ↦
    integrable_inner_of_memLp hX_L2 (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m))]

private lemma integral_norm_localSGDNoise_sq_le
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g) (k : ℕ) (m : Fin M) :
    ∫ ω, ‖localSGDNoise H x₀ α F g k m ω‖ ^ 2 ∂P ≤
      η ^ 2 * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P := by
  have hgrad_int : Integrable
      (fun ω ↦ η ^ 2 * ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2) P :=
    (integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m).const_mul (η ^ 2)
  rw [← integral_condExp (ℱ.le k) (f := fun ω ↦ ‖localSGDNoise H x₀ α F g k m ω‖ ^ 2)]
  exact (integral_mono_ae integrable_condExp hgrad_int (hTest.norm_bound k m)).trans_eq
    (integral_const_mul (η ^ 2) _)

/-! ### Section 2: Worker-sum second-moment inequalities (`1344-1346`) -/

/-- Worker-sum second-moment bound (`\label{eqn:bound_sum_grad_norm_sq_1}`,
`main_batch_local.tex:1344-1345`):
$\mathbb{E}\|\sum_{m=1}^M g_k^m\|^2 \le
(M + \eta^2) \sum_{m=1}^M \mathbb{E}\|\nabla F(x_k^m)\|^2$. -/
theorem integral_norm_sum_batchGrad_sq_le
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g) (k : ℕ) :
    ∫ ω, ‖∑ m : Fin M, g k m ω‖ ^ 2 ∂P ≤
      ((M : ℝ) + η ^ 2) *
        ∑ m : Fin M, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P := by
  set G : Fin M → Ω → EuclideanSpace ℝ (Fin d) :=
    fun m ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)
  set ξ : Fin M → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ localSGDNoise H x₀ α F g k m ω
  set SG : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, G m ω
  set Sξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, ξ m ω
  have hSG_meas : StronglyMeasurable[ℱ k] SG := by
    have hfn : SG = ∑ m : Fin M, G m := by ext ω; simp [SG]
    rw [hfn]
    exact Finset.univ.stronglyMeasurable_sum fun m _ ↦
      hSmooth.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
        (stronglyMeasurable_localSGDProcess hTest k m)
  have hSG_L2 : MemLp SG 2 P := memLp_finsetSum Finset.univ fun m _ ↦
    memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m)
  have hSξ_md : IsMartingaleDifference
      (fun j ω ↦ ∑ m : Fin M, localSGDNoise H x₀ α F g j m ω) ℱ P :=
    isMartingaleDifference_sum_workers fun m _ ↦
      isMartingaleDifference_localSGDNoise hSmooth hTest m
  have hSξ_L2 : MemLp Sξ 2 P :=
    memLp_finsetSum Finset.univ fun m _ ↦ memLp_localSGDNoise hSmooth hTest k m
  have hSG_int : Integrable (fun ω ↦ ‖SG ω‖ ^ 2) P := hSG_L2.integrable_norm_pow (by norm_num)
  have hSξ_int : Integrable (fun ω ↦ ‖Sξ ω‖ ^ 2) P := hSξ_L2.integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪SG ω, Sξ ω⟫) P :=
    (hSξ_md.integrable_inner_left hSG_L2 hSξ_L2).const_mul 2
  have hsplit : (fun ω ↦ ‖∑ m : Fin M, g k m ω‖ ^ 2) =
      fun ω ↦ (‖SG ω‖ ^ 2 + 2 * ⟪SG ω, Sξ ω⟫) + ‖Sξ ω‖ ^ 2 := by
    ext ω
    have hsum : (∑ m : Fin M, g k m ω) = SG ω + Sξ ω := by
      dsimp [SG, Sξ, ξ, localSGDNoise]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (add_sub_cancel _ _).symm
    rw [hsum, norm_add_sq_real]
  rw [hsplit, integral_add (f := fun ω ↦ ‖SG ω‖ ^ 2 + 2 * ⟪SG ω, Sξ ω⟫)
      (hSG_int.add hcross_int) hSξ_int,
    integral_add (f := fun ω ↦ ‖SG ω‖ ^ 2) hSG_int hcross_int,
    integral_const_mul, hSξ_md.integral_inner_left_eq_zero hSG_meas hSG_L2 hSξ_L2,
    mul_zero, add_zero]
  have hSG_bound : ∫ ω, ‖SG ω‖ ^ 2 ∂P ≤ (M : ℝ) * ∑ m : Fin M, ∫ ω, ‖G m ω‖ ^ 2 ∂P := by
    have hdom : Integrable (fun ω ↦ (M : ℝ) * ∑ m : Fin M, ‖G m ω‖ ^ 2) P :=
      (integrable_finsetSum Finset.univ fun m _ ↦
        integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m).const_mul (M : ℝ)
    refine (integral_mono hSG_int hdom fun ω ↦ norm_sum_workers_sq_le (fun m ↦ G m ω)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦
      integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m]
  have hSξ_bound : ∫ ω, ‖Sξ ω‖ ^ 2 ∂P ≤ η ^ 2 * ∑ m : Fin M, ∫ ω, ‖G m ω‖ ^ 2 ∂P := by
    have hpair_int : ∀ m₁ m₂ : Fin M, Integrable (fun ω ↦ ⟪ξ m₁ ω, ξ m₂ ω⟫) P := fun m₁ m₂ ↦
      integrable_inner_of_memLp (memLp_localSGDNoise hSmooth hTest k m₁)
        (memLp_localSGDNoise hSmooth hTest k m₂)
    have hexp_Sξ : (fun ω ↦ ‖Sξ ω‖ ^ 2) =
        fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, ⟪ξ m₁ ω, ξ m₂ ω⟫ := by
      ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun m₁ _ ↦ inner_sum _ _ _
    rw [hexp_Sξ, integral_finsetSum Finset.univ fun m₁ _ ↦
      integrable_finsetSum Finset.univ fun m₂ _ ↦ hpair_int m₁ m₂]
    have hdiag : ∀ m₁ : Fin M,
        (∫ ω, ∑ m₂ : Fin M, ⟪ξ m₁ ω, ξ m₂ ω⟫ ∂P) = ∫ ω, ‖ξ m₁ ω‖ ^ 2 ∂P := by
      intro m₁
      rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hpair_int m₁ m₂]
      have hterm : ∀ m₂ : Fin M,
          (∫ ω, ⟪ξ m₁ ω, ξ m₂ ω⟫ ∂P) = if m₂ = m₁ then ∫ ω, ‖ξ m₁ ω‖ ^ 2 ∂P else 0 := by
        intro m₂
        by_cases hm : m₂ = m₁
        · subst hm; simp
        · simp only [hm, ↓reduceIte]
          dsimp only [ξ, localSGDNoise]
          rw [← integral_condExp (ℱ.le k), integral_congr_ae (hTest.cov_zero k (Ne.symm hm))]
          simp
      simp_rw [hterm]; simp
    simp_rw [hdiag]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ integral_norm_localSGDNoise_sq_le hSmooth hTest k m
  linarith

/-- Suboptimality specialization of `integral_norm_sum_batchGrad_sq_le`
(`\label{eqn:bound_sum_grad_norm_sq_2}`, `main_batch_local.tex:1346`). -/
theorem integral_norm_sum_batchGrad_sq_le_sub
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g) (k : ℕ) :
    ∫ ω, ‖∑ m : Fin M, g k m ω‖ ^ 2 ∂P ≤
      2 * L * ((M : ℝ) + η ^ 2) *
        ∑ m : Fin M, ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P := by
  refine (integral_norm_sum_batchGrad_sq_le hSmooth hTest k).trans ?_
  have hsum : (∑ m : Fin M, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P) ≤
      2 * L * ∑ m : Fin M, ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hsub_int : Integrable (fun ω ↦ F (localSGDProcess H x₀ α g k m ω) - F xStar) P :=
      (integrable_obj_localSGDProcess hSmooth hTest k m).sub (integrable_const (F xStar))
    exact (integral_mono (integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m)
      (hsub_int.const_mul (2 * L)) fun ω ↦ hSmooth.norm_gradient_sq_le _).trans_eq
      (integral_const_mul (2 * L) _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end RegularityAndNoise

/-! ### Section 3: Technical Lemmas B.8 & B.9 (strongly convex and nonconvex descent) -/

section DescentLemmas

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Technical Lemma B.8 (`\label{lemma:descent_strong_cvx}`, `main_batch_local.tex:1319-1374`):
expected one-step contraction of $\|\bar{x}_{k+1} - x^\star\|^2$ for ($\mu$-strongly) convex
$L$-smooth objectives ($\mu \ge 0$, covering both $\mu > 0$ in Theorem 1 and $\mu = 0$ in
Theorem 2). -/
theorem descent_strong_convex
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η L μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hμ0 : 0 ≤ μ)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ μ F)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g)
    {k : ℕ} (hα0 : 0 ≤ α k) (hα : α k ≤ (M : ℝ) / (4 * L * ((M : ℝ) + η ^ 2))) :
    ∫ ω, ‖virtualAvgProcess x₀ α g (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * α k / 2) * ∫ ω, ‖virtualAvgProcess x₀ α g k ω - xStar‖ ^ 2 ∂P -
        (α k / (2 * (M : ℝ))) *
          ∑ m : Fin M, ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P +
        (3 * L * α k / (M : ℝ)) *
          ∑ m : Fin M,
            ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P := by
  have hL : 0 < L := hSmooth.pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set xBar : Ω → EuclideanSpace ℝ (Fin d) := virtualAvgProcess x₀ α g k
  set xm : Fin M → Ω → EuclideanSpace ℝ (Fin d) := localSGDProcess H x₀ α g k
  set G : Fin M → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ gradient F (xm m ω)
  set S_g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, g k m ω
  have hxBar_meas : StronglyMeasurable[ℱ k] (fun ω ↦ xBar ω - xStar) :=
    (stronglyMeasurable_virtualAvgProcess hTest k).sub stronglyMeasurable_const
  have hxBar_L2 : MemLp (fun ω ↦ xBar ω - xStar) 2 P :=
    (memLp_virtualAvgProcess hTest k).sub (memLp_const xStar)
  have hSg_L2 : MemLp S_g 2 P := memLp_finsetSum Finset.univ fun m _ ↦ hTest.memLp k m
  have hpt : (fun ω ↦ ‖virtualAvgProcess x₀ α g (k + 1) ω - xStar‖ ^ 2) =
      fun ω ↦ (‖xBar ω - xStar‖ ^ 2 - 2 * (α k / (M : ℝ)) * ⟪xBar ω - xStar, S_g ω⟫) +
        (α k / (M : ℝ)) ^ 2 * ‖S_g ω‖ ^ 2 := by
    ext ω
    have hStep_eq : virtualAvgProcess x₀ α g (k + 1) ω - xStar =
        (xBar ω - xStar) - (α k / (M : ℝ)) • S_g ω := by
      rw [virtualAvgProcess_succ, smul_smul, div_eq_mul_inv]; abel
    rw [hStep_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg hα0 hM_pos.le), mul_pow]
    ring
  have h1_int : Integrable (fun ω ↦ ‖xBar ω - xStar‖ ^ 2) P :=
    integrable_norm_sub_sq_virtualAvgProcess hTest xStar k
  have h2_int : Integrable (fun ω ↦ 2 * (α k / (M : ℝ)) * ⟪xBar ω - xStar, S_g ω⟫) P :=
    (integrable_inner_of_memLp hxBar_L2 hSg_L2).const_mul _
  have h3_int : Integrable (fun ω ↦ (α k / (M : ℝ)) ^ 2 * ‖S_g ω‖ ^ 2) P :=
    (hSg_L2.integrable_norm_pow (by norm_num)).const_mul _
  rw [hpt, integral_add (f := fun ω ↦ ‖xBar ω - xStar‖ ^ 2 -
      2 * (α k / (M : ℝ)) * ⟪xBar ω - xStar, S_g ω⟫) (h1_int.sub h2_int) h3_int,
    integral_sub (f := fun ω ↦ ‖xBar ω - xStar‖ ^ 2) h1_int h2_int,
    integral_const_mul, integral_const_mul,
    integral_inner_sum_batchGrad_eq hSmooth hTest hxBar_meas hxBar_L2]
  have hsc_first : ∀ x y, F x - F y + μ / 2 * ‖x - y‖ ^ 2 ≤ ⟪gradient F x, x - y⟫ :=
    (strongConvexOn_univ_iff_first_order (fun x ↦
      (hSmooth.hasLipschitzGrad.hasFDerivAt x).differentiableAt)).mp hStrong
  have hμ_drift : ∀ (m : Fin M) (ω : Ω),
      (μ + 2 * L) * ‖xm m ω - xBar ω‖ ^ 2 ≤ 3 * L * ‖xm m ω - xBar ω‖ ^ 2 := by
    intro m ω
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : xm m ω - xBar ω = 0 := Subsingleton.elim _ _
      simp [h0]
    · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ ?_⟩
        have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
        simp at h0
      have hμL : μ ≤ L := hStrong.le_of_hasLipschitzGrad hSmooth.hasLipschitzGrad
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hinner_m : ∀ m : Fin M,
      -2 * ∫ ω, ⟪xBar ω - xStar, G m ω⟫ ∂P ≤
        -(μ / 2) * ∫ ω, ‖xBar ω - xStar‖ ^ 2 ∂P -
          ∫ ω, (F (xm m ω) - F xStar) ∂P +
          3 * L * ∫ ω, ‖xm m ω - xBar ω‖ ^ 2 ∂P := by
    intro m
    have hF_int : Integrable (fun ω ↦ F (xm m ω) - F xStar) P :=
      (integrable_obj_localSGDProcess hSmooth hTest k m).sub (integrable_const (F xStar))
    have hd_int : Integrable (fun ω ↦ ‖xm m ω - xBar ω‖ ^ 2) P :=
      integrable_norm_drift_sq_localSGDProcess hTest k m
    have hGm_int : Integrable (fun ω ↦ ⟪xBar ω - xStar, G m ω⟫) P :=
      integrable_inner_of_memLp hxBar_L2
        (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m))
    have hRHS_int : Integrable (fun ω ↦ (-(μ / 2) * ‖xBar ω - xStar‖ ^ 2 -
        (F (xm m ω) - F xStar)) + 3 * L * ‖xm m ω - xBar ω‖ ^ 2) P :=
      ((h1_int.const_mul (-(μ / 2))).sub hF_int).add (hd_int.const_mul (3 * L))
    rw [← integral_const_mul (-2)]
    refine (integral_mono (hGm_int.const_mul (-2)) hRHS_int fun ω ↦ ?_).trans_eq ?_
    · dsimp only
      have hsplit_in : -2 * ⟪xBar ω - xStar, G m ω⟫ =
          -2 * ⟪G m ω, xm m ω - xStar⟫ + 2 * ⟪G m ω, xm m ω - xBar ω⟫ := by
        rw [real_inner_comm]
        have hsub : xBar ω - xStar = (xm m ω - xStar) - (xm m ω - xBar ω) := by abel
        rw [hsub, inner_sub_right]; ring
      have hsc_pt := hsc_first (xm m ω) xStar
      have hcs_pt : 2 * ⟪G m ω, xm m ω - xBar ω⟫ ≤
          2 * L * ‖xm m ω - xBar ω‖ ^ 2 + (F (xm m ω) - F xStar) := by
        have h1 := two_mul_inner_le (mul_pos zero_lt_two hL) (xm m ω - xBar ω) (G m ω)
        rw [real_inner_comm] at h1
        have h2 : (2 * L)⁻¹ * ‖G m ω‖ ^ 2 ≤ F (xm m ω) - F xStar :=
          (mul_le_mul_of_nonneg_left (hSmooth.norm_gradient_sq_le (xm m ω))
            (by positivity)).trans_eq (by field_simp)
        linarith
      have hjens := mul_le_mul_of_nonneg_left (norm_sub_sq_ge_half_sub (xm m ω) (xBar ω) xStar) hμ0
      have hdr := hμ_drift m ω
      linarith
    · rw [integral_add (f := fun ω ↦ -(μ / 2) * ‖xBar ω - xStar‖ ^ 2 - (F (xm m ω) - F xStar))
          ((h1_int.const_mul _).sub hF_int) (hd_int.const_mul _),
        integral_sub (f := fun ω ↦ -(μ / 2) * ‖xBar ω - xStar‖ ^ 2) (h1_int.const_mul _) hF_int,
        integral_const_mul, integral_const_mul]
  have hsum_inner : -(2 * (α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, ⟪xBar ω - xStar, G m ω⟫ ∂P) ≤
      -(μ * α k / 2) * ∫ ω, ‖xBar ω - xStar‖ ^ 2 ∂P -
        (α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, (F (xm m ω) - F xStar) ∂P +
        (3 * L * α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, ‖xm m ω - xBar ω‖ ^ 2 ∂P := by
    have hrew : -(2 * (α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, ⟪xBar ω - xStar, G m ω⟫ ∂P) =
        (α k / (M : ℝ)) * ∑ m : Fin M, (-2 * ∫ ω, ⟪xBar ω - xStar, G m ω⟫ ∂P) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hinner_m m)
      (div_nonneg hα0 hM_pos.le)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have : (M : ℝ) ≠ 0 := hM_pos.ne'
    field_simp
  have h2nd := mul_le_mul_of_nonneg_left
    (integral_norm_sum_batchGrad_sq_le_sub hSmooth hTest k) (sq_nonneg (α k / (M : ℝ)))
  set SF : ℝ := ∑ m : Fin M, ∫ ω, (F (xm m ω) - F xStar) ∂P
  have hSF_nonneg : 0 ≤ SF := Finset.sum_nonneg fun m _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hSmooth.fstar_le (xm m ω))
  have hcoeff : -(α k / (M : ℝ)) * SF + (α k / (M : ℝ)) ^ 2 * (2 * L * ((M : ℝ) + η ^ 2) * SF) ≤
      -(α k / (2 * (M : ℝ))) * SF := by
    have hα_mul : α k * (4 * L * ((M : ℝ) + η ^ 2)) ≤ (M : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hα
    have hdiff : 0 ≤ (α k / (2 * (M : ℝ))) *
        (1 - α k * (4 * L * ((M : ℝ) + η ^ 2)) / (M : ℝ)) * SF :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hM_pos).mpr hα_mul)))
        hSF_nonneg
    have hid : -(α k / (2 * (M : ℝ))) * SF -
        (-(α k / (M : ℝ)) * SF + (α k / (M : ℝ)) ^ 2 * (2 * L * ((M : ℝ) + η ^ 2) * SF)) =
        (α k / (2 * (M : ℝ))) * (1 - α k * (4 * L * ((M : ℝ) + η ^ 2)) / (M : ℝ)) * SF := by
      have : (M : ℝ) ≠ 0 := hM_pos.ne'
      field_simp; ring
    linarith
  linarith

/-- Technical Lemma B.9 (`\label{lemma:descent_noncvx}`, `main_batch_local.tex:1378-1410`):
expected one-step function-value descent for general smooth nonconvex objectives. -/
theorem descent_nonconvex
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g)
    {k : ℕ} (hα0 : 0 ≤ α k) (hα : α k ≤ (M : ℝ) / (2 * L * ((M : ℝ) + η ^ 2))) :
    ∫ ω, F (virtualAvgProcess x₀ α g (k + 1) ω) ∂P ≤
      ∫ ω, F (virtualAvgProcess x₀ α g k ω) ∂P -
        (α k / (4 * (M : ℝ))) *
          ∑ m : Fin M, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P +
        (L ^ 2 * α k / (2 * (M : ℝ))) *
          ∑ m : Fin M,
            ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P := by
  have hL : 0 < L := hSmooth.pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set xBar : Ω → EuclideanSpace ℝ (Fin d) := virtualAvgProcess x₀ α g k
  set xm : Fin M → Ω → EuclideanSpace ℝ (Fin d) := localSGDProcess H x₀ α g k
  set GBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradient F (xBar ω)
  set G : Fin M → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ gradient F (xm m ω)
  set S_g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin M, g k m ω
  have hGBar_meas : StronglyMeasurable[ℱ k] GBar :=
    hSmooth.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
      (stronglyMeasurable_virtualAvgProcess hTest k)
  have hGBar_L2 : MemLp GBar 2 P :=
    memLp_grad_of_memLp hSmooth (memLp_virtualAvgProcess hTest k)
  have hSg_L2 : MemLp S_g 2 P := memLp_finsetSum Finset.univ fun m _ ↦ hTest.memLp k m
  have h1_int : Integrable (fun ω ↦ F (xBar ω)) P :=
    integrable_obj_virtualAvgProcess hSmooth hTest k
  have h2_int : Integrable (fun ω ↦ (α k / (M : ℝ)) * ⟪GBar ω, S_g ω⟫) P :=
    (integrable_inner_of_memLp hGBar_L2 hSg_L2).const_mul _
  have h3_int : Integrable (fun ω ↦ (L / 2 * (α k / (M : ℝ)) ^ 2) * ‖S_g ω‖ ^ 2) P :=
    (hSg_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hRHS_quad : Integrable (fun ω ↦ (F (xBar ω) - (α k / (M : ℝ)) * ⟪GBar ω, S_g ω⟫) +
      (L / 2 * (α k / (M : ℝ)) ^ 2) * ‖S_g ω‖ ^ 2) P :=
    (h1_int.sub h2_int).add h3_int
  have hquad : ∫ ω, F (virtualAvgProcess x₀ α g (k + 1) ω) ∂P ≤
      ∫ ω, F (xBar ω) ∂P - (α k / (M : ℝ)) * ∫ ω, ⟪GBar ω, S_g ω⟫ ∂P +
        (L / 2 * (α k / (M : ℝ)) ^ 2) * ∫ ω, ‖S_g ω‖ ^ 2 ∂P := by
    refine (integral_mono (integrable_obj_virtualAvgProcess hSmooth hTest (k + 1))
      hRHS_quad fun ω ↦ ?_).trans_eq ?_
    · dsimp only
      have hdesc := hSmooth.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
        (xBar ω) (virtualAvgProcess x₀ α g (k + 1) ω)
      have hdiff : virtualAvgProcess x₀ α g (k + 1) ω - xBar ω = -((α k / (M : ℝ)) • S_g ω) := by
        rw [virtualAvgProcess_succ, smul_smul, div_eq_mul_inv]; abel
      rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hα0 hM_pos.le), mul_pow] at hdesc
      linarith
    · rw [integral_add (f := fun ω ↦ F (xBar ω) - (α k / (M : ℝ)) * ⟪GBar ω, S_g ω⟫)
          (h1_int.sub h2_int) h3_int,
        integral_sub (f := fun ω ↦ F (xBar ω)) h1_int h2_int,
        integral_const_mul, integral_const_mul]
  rw [integral_inner_sum_batchGrad_eq hSmooth hTest hGBar_meas hGBar_L2] at hquad
  have hinner_m : ∀ m : Fin M,
      -(∫ ω, ⟪GBar ω, G m ω⟫ ∂P) ≤
        -(1 / 2 : ℝ) * ∫ ω, ‖G m ω‖ ^ 2 ∂P + (L ^ 2 / 2) * ∫ ω, ‖xm m ω - xBar ω‖ ^ 2 ∂P := by
    intro m
    have hG_int : Integrable (fun ω ↦ ‖G m ω‖ ^ 2) P :=
      integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m
    have hd_int : Integrable (fun ω ↦ ‖xm m ω - xBar ω‖ ^ 2) P :=
      integrable_norm_drift_sq_localSGDProcess hTest k m
    have hGm_int : Integrable (fun ω ↦ ⟪GBar ω, G m ω⟫) P :=
      integrable_inner_of_memLp hGBar_L2
        (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest k m))
    have hRHS_int : Integrable (fun ω ↦ -(1 / 2 : ℝ) * ‖G m ω‖ ^ 2 +
        (L ^ 2 / 2) * ‖xm m ω - xBar ω‖ ^ 2) P :=
      (hG_int.const_mul (-(1 / 2 : ℝ))).add (hd_int.const_mul (L ^ 2 / 2))
    rw [← integral_neg]
    refine (integral_mono hGm_int.neg hRHS_int fun ω ↦ ?_).trans_eq ?_
    · simp only [Pi.neg_apply]
      have hid : -⟪GBar ω, G m ω⟫ = -‖G m ω‖ ^ 2 + ⟪G m ω - GBar ω, G m ω⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hcs := two_mul_inner_le zero_lt_one (G m ω - GBar ω) (G m ω)
      have hlip_sq : ‖G m ω - GBar ω‖ ^ 2 ≤ L ^ 2 * ‖xm m ω - xBar ω‖ ^ 2 := by
        have hlip := hSmooth.hasLipschitzGrad.lipschitz (xm m ω) (xBar ω)
        exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (mul_pow _ _ _)
      linarith
    · rw [integral_add (f := fun ω ↦ -(1 / 2 : ℝ) * ‖G m ω‖ ^ 2)
          (hG_int.const_mul _) (hd_int.const_mul _),
        integral_const_mul, integral_const_mul]
  have hsum_in_bound : -((α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, ⟪GBar ω, G m ω⟫ ∂P) ≤
      -(α k / (2 * (M : ℝ))) * ∑ m : Fin M, ∫ ω, ‖G m ω‖ ^ 2 ∂P +
        (L ^ 2 * α k / (2 * (M : ℝ))) * ∑ m : Fin M, ∫ ω, ‖xm m ω - xBar ω‖ ^ 2 ∂P := by
    have hrew : -((α k / (M : ℝ)) * ∑ m : Fin M, ∫ ω, ⟪GBar ω, G m ω⟫ ∂P) =
        (α k / (M : ℝ)) * ∑ m : Fin M, -(∫ ω, ⟪GBar ω, G m ω⟫ ∂P) := by
      rw [Finset.sum_neg_distrib, mul_neg]
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hinner_m m)
      (div_nonneg hα0 hM_pos.le)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have h2nd := mul_le_mul_of_nonneg_left (integral_norm_sum_batchGrad_sq_le hSmooth hTest k)
    (show 0 ≤ L / 2 * (α k / (M : ℝ)) ^ 2 by positivity)
  set SG2 : ℝ := ∑ m : Fin M, ∫ ω, ‖G m ω‖ ^ 2 ∂P
  have hSG2_nonneg : 0 ≤ SG2 := Finset.sum_nonneg fun m _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hcoeff : -(α k / (2 * (M : ℝ))) * SG2 +
      (L / 2 * (α k / (M : ℝ)) ^ 2) * (((M : ℝ) + η ^ 2) * SG2) ≤
      -(α k / (4 * (M : ℝ))) * SG2 := by
    have hα_mul : α k * (2 * L * ((M : ℝ) + η ^ 2)) ≤ (M : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hα
    have hdiff : 0 ≤ (α k / (4 * (M : ℝ))) *
        (1 - α k * (2 * L * ((M : ℝ) + η ^ 2)) / (M : ℝ)) * SG2 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hM_pos).mpr hα_mul)))
        hSG2_nonneg
    have hid : -(α k / (4 * (M : ℝ))) * SG2 -
        (-(α k / (2 * (M : ℝ))) * SG2 +
          (L / 2 * (α k / (M : ℝ)) ^ 2) * (((M : ℝ) + η ^ 2) * SG2)) =
        (α k / (4 * (M : ℝ))) * (1 - α k * (2 * L * ((M : ℝ) + η ^ 2)) / (M : ℝ)) * SG2 := by
      have : (M : ℝ) ≠ 0 := hM_pos.ne'
      field_simp; ring
    linarith
  linarith

end DescentLemmas

/-! ### Section 4: Technical Lemma B.10 (pointwise and weighted-sum consensus drift) -/

section ConsensusDrift

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma epoch_upper_lt {H : ℕ} (hH : 0 < H) (k : ℕ) : k < H * (k / H) + H := by
  have h1 := Nat.lt_div_mul_add hH (a := k)
  linarith [mul_comm H (k / H), mul_add H (k / H) 1]

private lemma norm_sum_finset_sq_le {ι : Type*} (I : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ j ∈ I, u j‖ ^ 2 ≤ (#I : ℝ) * ∑ j ∈ I, ‖u j‖ ^ 2 := by
  by_cases hI : I.Nonempty
  · have hcard : (0 : ℝ) < #I := Nat.cast_pos.mpr hI.card_pos
    set S : ℝ := ∑ j ∈ I, ‖u j‖
    have hnonneg : 0 ≤ ∑ j ∈ I, (‖u j‖ - S / #I) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ j ∈ I, (‖u j‖ - S / #I) ^ 2) = (∑ j ∈ I, ‖u j‖ ^ 2) - S ^ 2 / #I := by
      have h1 : ∀ j, (‖u j‖ - S / #I) ^ 2 =
          ‖u j‖ ^ 2 - (2 * (S / #I)) * ‖u j‖ + (S / #I) ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      change (∑ j ∈ I, ‖u j‖ ^ 2) - 2 * (S / #I) * S + (#I : ℝ) * (S / #I) ^ 2 = _
      field_simp; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hcard, mul_comm] at hnonneg
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I u) 2).trans hnonneg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

private lemma consensus_drift_epoch_ico
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g)
    (hα0 : ∀ j, 0 ≤ α j)
    (hα_le : ∀ j, α j ≤ 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hα_slow : IsTauSlowDecreasing (H : ℝ) (fun j ↦ (α j) ^ 2)) (k : ℕ) :
    (3 * L / (M : ℝ)) * ∑ m : Fin M,
        ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P ≤
      (1 / (10 * L * (H : ℝ) * (M : ℝ))) * ∑ m : Fin M,
        ∑ j ∈ Finset.Ico (H * (k / H)) k,
          ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
  have hL : 0 < L := hSmooth.pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  rcases hη with ⟨hη0, hη1⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hH) with hH1 | hH2
  · subst hH1
    have hzero : ∀ (m : Fin M) (ω : Ω),
        localSGDProcess 1 x₀ α g k m ω - virtualAvgProcess x₀ α g k ω = 0 := fun m ω ↦ by
      rw [localSGDProcess_eq_iterate, virtualAvgProcess_eq_iterate]
      exact sub_eq_zero.mpr (localSGDIterate_eq_virtualAvgIterate_of_dvd hM x₀ α
        (fun j m' ↦ g j m' ω) (one_dvd k) m)
    simp_rw [hzero, norm_zero, zero_pow two_ne_zero, integral_zero, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  · set k₀ : ℕ := H * (k / H)
    set I : Finset ℕ := Finset.Ico k₀ k
    have hk₀_le : k₀ ≤ k := Nat.mul_div_le k H
    have hk_lt_upper : k < k₀ + H := epoch_upper_lt hH k
    have hcard_I : (#I : ℝ) ≤ (H : ℝ) - 1 := by
      rw [Nat.card_Ico]
      have hcast : ((k - k₀ : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (Nat.one_le_of_lt hH), Nat.cast_one] at hcast
      exact hcast
    have hvar_red : (∑ m : Fin M,
          ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P) ≤
        ∑ m : Fin M,
          ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k₀ ω‖ ^ 2 ∂P := by
      have hanch_int : ∀ m : Fin M, Integrable
          (fun ω ↦ ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k₀ ω‖ ^ 2) P :=
        fun m ↦ ((memLp_localSGDProcess hTest k m).sub
          (memLp_virtualAvgProcess hTest k₀)).integrable_norm_pow (by norm_num)
      rw [← integral_finsetSum Finset.univ fun m _ ↦
          integrable_norm_drift_sq_localSGDProcess hTest k m,
        ← integral_finsetSum Finset.univ fun m _ ↦ hanch_int m]
      refine integral_mono (integrable_finsetSum Finset.univ fun m _ ↦
          integrable_norm_drift_sq_localSGDProcess hTest k m)
        (integrable_finsetSum Finset.univ fun m _ ↦ hanch_int m) fun ω ↦ ?_
      set v : Fin M → EuclideanSpace ℝ (Fin d) :=
        fun m ↦ localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k₀ ω
      have hv_avg : miniBatchAvg v Finset.univ =
          virtualAvgProcess x₀ α g k ω - virtualAvgProcess x₀ α g k₀ ω := by
        have hne : (Finset.univ : Finset (Fin M)).Nonempty := by
          have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
          exact Finset.univ_nonempty
        rw [miniBatchAvg_sub, miniBatchAvg_const hne, miniBatchAvg_def, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        rw [virtualAvgProcess_eq_iterate,
          virtualAvgIterate_eq_worker_avg hM H x₀ α (fun j m' ↦ g j m' ω) k]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ (localSGDProcess_eq_iterate H x₀ α g k m ω)
      have heq_m : ∀ m : Fin M,
          localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω =
            v m - miniBatchAvg v Finset.univ := fun m ↦ by rw [hv_avg]; dsimp [v]; abel
      simp_rw [heq_m]
      exact ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le Finset.univ v
    set s : ℝ := Real.sqrt ((H : ℝ) - 1)
    have hH2_real : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    have hs_sq : s ^ 2 = (H : ℝ) - 1 := Real.sq_sqrt (by linarith)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    set ρ : ℝ := η / s
    have hρ_pos : 0 < ρ := div_pos hη0 hs_pos
    have hm_bound : ∀ m : Fin M,
        ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k₀ ω‖ ^ 2 ∂P ≤
          3 * ((H : ℝ) + η ^ 2) * (α k) ^ 2 *
            ∑ j ∈ I, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
      intro m
      set A : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ ∑ j ∈ I, α j • gradient F (localSGDProcess H x₀ α g j m ω)
      set B : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ ∑ j ∈ I, α j • localSGDNoise H x₀ α F g j m ω
      have hA_L2 : MemLp A 2 P := memLp_finsetSum I fun j _ ↦
        (memLp_grad_of_memLp hSmooth (memLp_localSGDProcess hTest j m)).const_smul (α j)
      have hB_L2 : MemLp B 2 P := memLp_finsetSum I fun j _ ↦
        (memLp_localSGDNoise hSmooth hTest j m).const_smul (α j)
      have hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_L2.integrable_norm_pow (by norm_num)
      have hB_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := hB_L2.integrable_norm_pow (by norm_num)
      have hpt_eq : (fun ω ↦ ‖localSGDProcess H x₀ α g k m ω -
            virtualAvgProcess x₀ α g k₀ ω‖ ^ 2) = fun ω ↦ ‖A ω + B ω‖ ^ 2 := by
        ext ω
        rw [localSGDProcess_eq_iterate, virtualAvgProcess_eq_iterate,
          localSGDIterate_sub_epochStart_eq hM hH x₀ α (fun j m' ↦ g j m' ω) k m, norm_neg]
        have hvec : (∑ j ∈ Finset.Ico (H * (k / H)) k, α j • g j m ω) = A ω + B ω := by
          dsimp [I, k₀, A, B, localSGDNoise]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← smul_add, add_sub_cancel]
        rw [hvec]
      rw [hpt_eq]
      have hyoung_int : ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P ≤
          (1 + ρ) * ∫ ω, ‖A ω‖ ^ 2 ∂P + (1 + 1 / ρ) * ∫ ω, ‖B ω‖ ^ 2 ∂P := by
        have hRHS : Integrable (fun ω ↦ (1 + ρ) * ‖A ω‖ ^ 2 + (1 + 1 / ρ) * ‖B ω‖ ^ 2) P :=
          (hA_int.const_mul (1 + ρ)).add (hB_int.const_mul (1 + 1 / ρ))
        refine (integral_mono ((hA_L2.add hB_L2).integrable_norm_pow (by norm_num))
          hRHS fun ω ↦ norm_add_sq_le_one_add hρ_pos (A ω) (B ω)).trans_eq ?_
        rw [integral_add (f := fun ω ↦ (1 + ρ) * ‖A ω‖ ^ 2)
            (hA_int.const_mul _) (hB_int.const_mul _),
          integral_const_mul, integral_const_mul]
      have hA_bound : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤
          ((H : ℝ) - 1) * ∑ j ∈ I, (α j) ^ 2 *
            ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
        have hdom_int : Integrable (fun ω ↦ ((H : ℝ) - 1) * ∑ j ∈ I, (α j) ^ 2 *
            ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2) P :=
          (integrable_finsetSum I fun j _ ↦
            (integrable_norm_grad_sq_localSGDProcess hSmooth hTest j m).const_mul _).const_mul _
        refine (integral_mono hA_int hdom_int fun ω ↦ ?_).trans_eq ?_
        · have hcs := norm_sum_finset_sq_le I
            (fun j ↦ α j • gradient F (localSGDProcess H x₀ α g j m ω))
          have hnorm_smul : (∑ j ∈ I, ‖α j • gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2) =
              ∑ j ∈ I, (α j) ^ 2 * ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hnorm_smul] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_right hcard_I
            (Finset.sum_nonneg fun j _ ↦ by positivity))
        · rw [integral_const_mul, integral_finsetSum I fun j _ ↦
            (integrable_norm_grad_sq_localSGDProcess hSmooth hTest j m).const_mul _]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      have hB_bound : ∫ ω, ‖B ω‖ ^ 2 ∂P ≤
          η ^ 2 * ∑ j ∈ I, (α j) ^ 2 *
            ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
        have hB_eq : (fun ω ↦ ‖B ω‖ ^ 2) = fun ω ↦
            ‖weightedNoiseSum (fun j _ ↦ α j) (fun j ω' ↦ localSGDNoise H x₀ α F g j m ω') k ω -
              weightedNoiseSum (fun j _ ↦ α j)
                (fun j ω' ↦ localSGDNoise H x₀ α F g j m ω') k₀ ω‖ ^ 2 := by
          ext ω
          rw [weightedNoiseSum_sub_of_le (fun j _ ↦ α j)
            (fun j ω' ↦ localSGDNoise H x₀ α F g j m ω') hk₀_le ω]
        rw [hB_eq, (isMartingaleDifference_localSGDNoise hSmooth hTest m
          ).integral_norm_weightedNoiseSum_sub_sq_eq (fun _ ↦ stronglyMeasurable_const)
          (fun j ↦ (memLp_localSGDNoise hSmooth hTest j m).const_smul (α j)) hk₀_le]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (integral_norm_localSGDNoise_sq_le hSmooth hTest j m)
          (sq_nonneg (α j))).trans_eq (by ring)
      have hcomb_coeff : (1 + ρ) * ((H : ℝ) - 1) + (1 + 1 / ρ) * η ^ 2 ≤
          (3 / 2 : ℝ) * ((H : ℝ) + η ^ 2) := by
        have hsq_id : (1 + ρ) * ((H : ℝ) - 1) + (1 + 1 / ρ) * η ^ 2 = (s + η) ^ 2 := by
          rw [← hs_sq]; dsimp [ρ]
          have : s ≠ 0 := hs_pos.ne'
          have : η ≠ 0 := hη0.ne'
          field_simp; ring
        have hH_eq : (H : ℝ) = s ^ 2 + 1 := by linarith
        rw [hsq_id, hH_eq]
        nlinarith [sq_nonneg (s - 2 * η), sq_nonneg η]
      have hlag : ∑ j ∈ I, (α j) ^ 2 * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P ≤
          2 * (α k) ^ 2 *
            ∑ j ∈ I, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
        exact mul_le_mul_of_nonneg_right (hα_slow.le_two_mul_of_le hhi.le (by omega))
          (integral_nonneg fun _ ↦ sq_nonneg _)
      set SI : ℝ := ∑ j ∈ I, (α j) ^ 2 *
        ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P
      have hSI_nonneg : 0 ≤ SI := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hstep1 : ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P ≤
          ((1 + ρ) * ((H : ℝ) - 1) + (1 + 1 / ρ) * η ^ 2) * SI := by
        have hA' := mul_le_mul_of_nonneg_left hA_bound (by positivity : 0 ≤ 1 + ρ)
        have hB' := mul_le_mul_of_nonneg_left hB_bound (by positivity : 0 ≤ 1 + 1 / ρ)
        linarith
      have hstep2 : ((1 + ρ) * ((H : ℝ) - 1) + (1 + 1 / ρ) * η ^ 2) * SI ≤
          (3 / 2 : ℝ) * ((H : ℝ) + η ^ 2) * SI :=
        mul_le_mul_of_nonneg_right hcomb_coeff hSI_nonneg
      have hstep3 : (3 / 2 : ℝ) * ((H : ℝ) + η ^ 2) * SI ≤
          3 * ((H : ℝ) + η ^ 2) * (α k) ^ 2 *
            ∑ j ∈ I, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P :=
        (mul_le_mul_of_nonneg_left hlag (by positivity)).trans_eq (by ring)
      exact (hstep1.trans hstep2).trans hstep3
    have hsum_m : (3 * L / (M : ℝ)) * ∑ m : Fin M,
          ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P ≤
        (3 * L / (M : ℝ)) * (3 * ((H : ℝ) + η ^ 2) * (α k) ^ 2) *
          ∑ m : Fin M, ∑ j ∈ I, ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P := by
      have h1 := hvar_red.trans (Finset.sum_le_sum fun m _ ↦ hm_bound m)
      rw [← Finset.mul_sum] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    refine hsum_m.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hαk_sq : (α k) ^ 2 ≤ (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (hα0 k) (hα_le k) 2
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hαk_sq (by positivity : 0 ≤ 3 * ((H : ℝ) + η ^ 2)))
      (by positivity : 0 ≤ 3 * L / (M : ℝ))).trans ?_
    have h1 : (3 * L / (M : ℝ)) *
        (3 * ((H : ℝ) + η ^ 2) * (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))) ^ 2) =
        (9 * ((H : ℝ) + η ^ 2)) / (100 * L * (M : ℝ) * ((H : ℝ) * (M : ℝ) + η ^ 2) ^ 2) := by
      field_simp; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hHM_ge : (H : ℝ) ≤ (H : ℝ) * (M : ℝ) := le_mul_of_one_le_right hH_pos.le hM1
    have hquad_le : 9 * (H : ℝ) * ((H : ℝ) + η ^ 2) ≤ 10 * ((H : ℝ) * (M : ℝ) + η ^ 2) ^ 2 := by
      have hf1 : 9 * (H : ℝ) ≤ 10 * ((H : ℝ) * (M : ℝ) + η ^ 2) := by nlinarith [sq_nonneg η]
      have hf2 : (H : ℝ) + η ^ 2 ≤ (H : ℝ) * (M : ℝ) + η ^ 2 := by linarith
      exact (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans_eq (by ring)
    have hscale := mul_le_mul_of_nonneg_left hquad_le (show 0 ≤ 10 * L * (M : ℝ) by positivity)
    linarith

/-- Technical Lemma B.10, first inequality (`\label{lemma:bound_norm_sq}`,
`main_batch_local.tex:1414-1418`): pointwise consensus-drift bound across $M$ workers over the most
recent $H$ steps. -/
theorem consensus_drift_pointwise
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g)
    (hα0 : ∀ j, 0 ≤ α j)
    (hα_le : ∀ j, α j ≤ 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hα_slow : IsTauSlowDecreasing (H : ℝ) (fun j ↦ (α j) ^ 2)) (k : ℕ) :
    (3 * L / (M : ℝ)) * ∑ m : Fin M,
        ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P ≤
      (1 / (10 * L * (H : ℝ) * (M : ℝ))) * ∑ m : Fin M,
        ∑ h ∈ Finset.range H,
          ∫ ω, ‖gradient F (localSGDProcess H x₀ α g (k - h) m ω)‖ ^ 2 ∂P := by
  refine (consensus_drift_epoch_ico hM hH hη hSmooth hTest hα0 hα_le hα_slow k).trans ?_
  have hL : 0 < L := hSmooth.pos
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  set A : ℕ → ℝ := fun j ↦ ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P
  have hA_nonneg : ∀ j, 0 ≤ A j := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set I : Finset ℕ := Finset.Ico (H * (k / H)) k
  have hinj : Set.InjOn (fun j ↦ k - j) (I : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_Ico.mp hj₁).2
    have h2 := (Finset.mem_Ico.mp hj₂).2
    omega
  have hsub : I.image (fun j ↦ k - j) ⊆ Finset.range H := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨j, hj, rfl⟩
    have hlo := (Finset.mem_Ico.mp hj).1
    have hk_lt := epoch_upper_lt hH k
    exact Finset.mem_range.mpr (by omega)
  have hrew : (∑ j ∈ I, A j) = ∑ h ∈ I.image (fun j ↦ k - j), A (k - h) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Finset.mem_Ico.mp hj).2.le]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ ↦ hA_nonneg (k - h)

private lemma sum_range_sum_Ico_epoch_le {H : ℕ} (hH : 0 < H) (K : ℕ)
    {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) :
    (∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.Ico (H * (k / H)) k, B j) ≤
      (H : ℝ) * ∑ j ∈ Finset.range (K + 1), B j := by
  have hstep1 : ∀ k ∈ Finset.range (K + 1),
      (∑ j ∈ Finset.Ico (H * (k / H)) k, B j) ≤
        ∑ j ∈ Finset.range (K + 1), if k ∈ Finset.Ioc j (j + H) then B j else 0 := by
    intro k hk
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hB j)
    rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
    have hkK : k < K + 1 := Finset.mem_range.mp hk
    have hk_lt := epoch_upper_lt hH k
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_Ioc.mpr ⟨hhi, by omega⟩⟩
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  have hsub : (Finset.range (K + 1)).filter (fun k ↦ k ∈ Finset.Ioc j (j + H)) ⊆
      Finset.Ioc j (j + H) := fun k hk ↦ (Finset.mem_filter.mp hk).2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hB j).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- Technical Lemma B.10, second inequality (`\label{lemma:bound_norm_sq}`,
`main_batch_local.tex:1419-1449`): $H$-slow increasing weighted sum
of consensus drift across $k \in \{0, \dots, K\}$. -/
theorem consensus_drift_weighted_sum
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α w : ℕ → ℝ} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α (fun _ ↦ η) F ℱ P g)
    (hα0 : ∀ j, 0 ≤ α j)
    (hα_le : ∀ j, α j ≤ 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hα_slow : IsTauSlowDecreasing (H : ℝ) (fun j ↦ (α j) ^ 2))
    (hw : IsTauSlowIncreasing (H : ℝ) w) (K : ℕ) :
    (3 * L / (M : ℝ)) * ∑ m : Fin M, ∑ k ∈ Finset.range (K + 1),
        w k * ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P ≤
      (1 / (5 * L * (M : ℝ))) * ∑ m : Fin M, ∑ k ∈ Finset.range (K + 1),
        w k * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P := by
  have hL : 0 < L := hSmooth.pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hswap_L : (3 * L / (M : ℝ)) * ∑ m : Fin M, ∑ k ∈ Finset.range (K + 1),
        w k * ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P =
      ∑ k ∈ Finset.range (K + 1), w k * ((3 * L / (M : ℝ)) * ∑ m : Fin M,
        ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_left_comm (w k)]
  rw [hswap_L]
  have hk_step : ∀ k ∈ Finset.range (K + 1),
      w k * ((3 * L / (M : ℝ)) * ∑ m : Fin M,
          ∫ ω, ‖localSGDProcess H x₀ α g k m ω - virtualAvgProcess x₀ α g k ω‖ ^ 2 ∂P) ≤
        (1 / (10 * L * (H : ℝ) * (M : ℝ))) * ∑ m : Fin M,
          ∑ j ∈ Finset.Ico (H * (k / H)) k,
            2 * (w j * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P) := by
    intro k _
    have hep := mul_le_mul_of_nonneg_left
      (consensus_drift_epoch_ico hM hH hη hSmooth hTest hα0 hα_le hα_slow k) (hw.pos k).le
    refine hep.trans ?_
    rw [← mul_assoc, mul_comm (w k), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
    have hk_lt := epoch_upper_lt hH k
    have hwk := hw.le_two_mul_of_le hhi.le (by omega)
    exact (mul_le_mul_of_nonneg_right hwk (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  refine (Finset.sum_le_sum hk_step).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hm_sum : ∀ m : Fin M,
      (∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.Ico (H * (k / H)) k,
          2 * (w j * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g j m ω)‖ ^ 2 ∂P)) ≤
        (2 * (H : ℝ)) * ∑ k ∈ Finset.range (K + 1),
          w k * ∫ ω, ‖gradient F (localSGDProcess H x₀ α g k m ω)‖ ^ 2 ∂P := by
    intro m
    refine (sum_range_sum_Ico_epoch_le hH K fun j ↦
      mul_nonneg zero_le_two (mul_nonneg (hw.pos j).le
        (integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq ?_
    rw [← Finset.mul_sum]; ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_sum m)
    (by positivity)).trans_eq ?_
  rw [← Finset.mul_sum]
  field_simp; ring

end ConsensusDrift

end Papers.arxiv_2406_13936
