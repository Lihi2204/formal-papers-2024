module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heshan Fernando, Han Shen, Parikshit Ram,
   Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen, "Understanding Forgetting in LLM
   Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective",
   arXiv:2410.15483 (v4), https://arxiv.org/abs/2410.15483. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Problem Formulation, Softmax Policies, and Post-Training Algorithms for Joint DPO and SFT

Core mathematical definitions, stochastic optimization trajectories, probability measures, and
multi-objective scalarization properties for `arXiv:2410.15483v4`.

## Main declarations

- **DPO and SFT objectives and stochastic gradients**: `dpoLogRatio`, `dpoSampleLoss`, `dpoObj`,
  `dpoSampleGrad`, `sftSampleLoss`, `sftObj`, `sftSampleGrad`.
- **Mixture trade-off gap and Pareto optimality**: `mixObj`, `optVal`, `mixGap`,
  `mixGap_eq_zero_iff_isMinOn`, `isEfficient_of_isMinOn_mixObj`,
  `isWeaklyEfficient_of_isMinOn_mixObj`, `isEfficient_of_unique_isMinOn_mixObj`.
- **Softmax policy parameterization and bounded features**: `softmaxPolicy`, `meanFeature`,
  `softmaxDpoObj`, `softmaxDpoGrad`, `softmaxSftObj`, `softmaxSftGrad`, `BoundedFeatureWith`,
  `BoundedFeature`.
- **Post-training algorithms and canonical probability measures**:
  - Sequential DPO and SFT: `seqPhase1Iter`, `seqPhase2Iter`, `seqOutput`, `seqPMF`, `seqMeasure`.
  - Alternating DPO and SFT (`ALRIGHT`): `altObj`, `integral_altObj_eq_mixObj`, `alrightStepPMF`,
    `alrightPMF`, `alrightMeasure`, `alrightIterate`, `alrightOutput`.

## Source correspondence

- `main.tex` (`arXiv:2410.15483v4`):
  - Section 2: Equations (1)–(6) and Pareto optimality of linear scalarization.
  - Section 3.1–3.2: Algorithm 1, softmax policy parameterization, and Assumption 3.2.
  - Section 4.1: Equation (10), Bernoulli expectation identity, Equations (8)–(9), and
    Algorithm 2 (`ALRIGHT`).
-/

public section

open Set Finset BigOperators MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2410_15483

/-! ### 1. General DPO and SFT objectives, stochastic gradients, and trade-off metric -/

section Preliminaries

variable {d N₁ N₂ : ℕ} {X Y : Type*}

/-- DPO log-ratio reward margin
`h_β(θ; x, y_w, y_l, π_ref) = β log(π_θ(y_w | x) / π_ref(y_w | x))
- β log(π_θ(y_l | x) / π_ref(y_l | x))`. -/
noncomputable def dpoLogRatio (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  β * Real.log (π θ x y_w / π_ref x y_w) - β * Real.log (π θ x y_l / π_ref x y_l)

theorem dpoLogRatio_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    dpoLogRatio π π_ref β x y_w y_l θ =
      β * Real.log (π θ x y_w / π_ref x y_w) - β * Real.log (π θ x y_l / π_ref x y_l) := by
  rfl

/-- Single-preference-sample DPO loss `-log(σ(h_β(θ; x, y_w, y_l, π_ref)))`. -/
noncomputable def dpoSampleLoss (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (Real.sigmoid (dpoLogRatio π π_ref β x y_w y_l θ))

theorem dpoSampleLoss_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    dpoSampleLoss π π_ref β x y_w y_l θ =
      -Real.log (Real.sigmoid (dpoLogRatio π π_ref β x y_w y_l θ)) := by
  rfl

/-- Empirical Direct Preference Optimization objective `f_DPO(θ; D_DPO, π_ref, β)` over an
indexed preference dataset `D_DPO : Fin N₁ → X × Y × Y`. -/
noncomputable def dpoObj (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / (N₁ : ℝ)) * ∑ i : Fin N₁,
    Real.log (Real.sigmoid (dpoLogRatio π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ))

theorem dpoObj_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    dpoObj π π_ref β D_DPO θ = -(1 / (N₁ : ℝ)) * ∑ i : Fin N₁,
      Real.log
        (Real.sigmoid (dpoLogRatio π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ)) := by
  rfl

/-- The empirical DPO objective equals the sample average of `dpoSampleLoss`. -/
theorem dpoObj_eq_avg_dpoSampleLoss (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ)
    (π_ref : X → Y → ℝ) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    dpoObj π π_ref β D_DPO θ = (1 / (N₁ : ℝ)) * ∑ i : Fin N₁,
      dpoSampleLoss π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ := by
  simp only [dpoObj_def, dpoSampleLoss_def, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Per-sample DPO stochastic gradient estimator
`g_DPO(θ; x, y_w, y_l, π_ref, β) = -(1 - σ(h_β(θ))) • ∇_θ h_β(θ)`. -/
noncomputable def dpoSampleGrad (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((1 - Real.sigmoid (dpoLogRatio π π_ref β x y_w y_l θ)) •
    gradient (dpoLogRatio π π_ref β x y_w y_l) θ)

theorem dpoSampleGrad_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    dpoSampleGrad π π_ref β x y_w y_l θ =
      -((1 - Real.sigmoid (dpoLogRatio π π_ref β x y_w y_l θ)) •
        gradient (dpoLogRatio π π_ref β x y_w y_l) θ) := by
  rfl

/-- Single-sample Supervised Fine-Tuning negative log-likelihood loss `-log(π_θ(y | x))`. -/
noncomputable def sftSampleLoss (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (π θ x y)

theorem sftSampleLoss_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sftSampleLoss π x y θ = -Real.log (π θ x y) := by rfl

/-- Empirical Supervised Fine-Tuning objective `f_SFT(θ; D_SFT)` over `D_SFT : Fin N₂ → X × Y`. -/
noncomputable def sftObj (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (D_SFT : Fin N₂ → X × Y)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / (N₂ : ℝ)) * ∑ i : Fin N₂, Real.log (π θ (D_SFT i).1 (D_SFT i).2)

theorem sftObj_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (D_SFT : Fin N₂ → X × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sftObj π D_SFT θ = -(1 / (N₂ : ℝ)) * ∑ i : Fin N₂, Real.log (π θ (D_SFT i).1 (D_SFT i).2) := by
  rfl

/-- The empirical SFT objective equals the sample average of `sftSampleLoss`. -/
theorem sftObj_eq_avg_sftSampleLoss (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ)
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    sftObj π D_SFT θ =
      (1 / (N₂ : ℝ)) * ∑ i : Fin N₂, sftSampleLoss π (D_SFT i).1 (D_SFT i).2 θ := by
  simp only [sftObj_def, sftSampleLoss_def, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Per-sample SFT stochastic gradient estimator
`g_SFT(θ; x, y) = -(π_θ(y | x))⁻¹ • ∇_θ π_θ(y | x)`. -/
noncomputable def sftSampleGrad (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((π θ x y)⁻¹ • gradient (fun θ' ↦ π θ' x y) θ)

theorem sftSampleGrad_def (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sftSampleGrad π x y θ = -((π θ x y)⁻¹ • gradient (fun θ' ↦ π θ' x y) θ) := by rfl

/-- Convex-combination scalarized mixture objective `f_{Mix, λ}(θ) = λ f₁(θ) + (1 - λ) f₂(θ)`. -/
def mixObj {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) : ℝ :=
  lam * f₁ θ + (1 - lam) * f₂ θ

theorem mixObj_def {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) :
    mixObj f₁ f₂ lam θ = lam * f₁ θ + (1 - lam) * f₂ θ := by rfl

@[simp]
theorem mixObj_apply {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) :
    mixObj f₁ f₂ lam θ = lam * f₁ θ + (1 - lam) * f₂ θ := by rfl

/-- `mixObj` agrees with the canonical two-objective `Multiobjective.weightedObj` on `Fin 2`. -/
theorem mixObj_eq_weightedObj {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) :
    mixObj f₁ f₂ lam θ =
      Multiobjective.weightedObj ![lam, 1 - lam] (fun u ↦ ![f₁ u, f₂ u]) θ := by
  rw [Multiobjective.weightedObj_fin_two]
  simp

/-- Optimal objective value `f^* = inf_{θ ∈ Θ} f(θ)` over a constraint set `Θ`. -/
noncomputable def optVal {E : Type*} (Θ : Set E) (f : E → ℝ) : ℝ :=
  sInf (f '' Θ)

theorem optVal_def {E : Type*} (Θ : Set E) (f : E → ℝ) : optVal Θ f = sInf (f '' Θ) := by rfl

/-- When `θ_star ∈ Θ` minimizes `f` on `Θ`, `optVal Θ f = f θ_star`. -/
theorem optVal_eq_of_isMinOn {E : Type*} {Θ : Set E} {f : E → ℝ} {θ_star : E}
    (hmem : θ_star ∈ Θ) (hmin : IsMinOn f Θ θ_star) :
    optVal Θ f = f θ_star := by
  rw [optVal_def]
  have hbdd : BddBelow (f '' Θ) := ⟨f θ_star, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  exact le_antisymm (csInf_le hbdd ⟨θ_star, hmem, rfl⟩)
    (le_csInf ⟨f θ_star, θ_star, hmem, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu))

/-- Mixture optimality gap `G_{Mix, λ}(θ) = f_{Mix, λ}(θ) - inf_{θ' ∈ Θ} f_{Mix, λ}(θ')`. -/
noncomputable def mixGap {E : Type*} (Θ : Set E) (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) : ℝ :=
  mixObj f₁ f₂ lam θ - optVal Θ (mixObj f₁ f₂ lam)

theorem mixGap_def {E : Type*} (Θ : Set E) (f₁ f₂ : E → ℝ) (lam : ℝ) (θ : E) :
    mixGap Θ f₁ f₂ lam θ = mixObj f₁ f₂ lam θ - optVal Θ (mixObj f₁ f₂ lam) := by rfl

/-- Explicit difference representation of `mixGap` at any global minimizer `θ_star ∈ Θ`. -/
theorem mixGap_eq_sub_of_isMinOn {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ} {lam : ℝ} {θ_star : E}
    (hmem : θ_star ∈ Θ) (hmin : IsMinOn (mixObj f₁ f₂ lam) Θ θ_star) (θ : E) :
    mixGap Θ f₁ f₂ lam θ = mixObj f₁ f₂ lam θ - mixObj f₁ f₂ lam θ_star := by
  rw [mixGap_def, optVal_eq_of_isMinOn hmem hmin]

/-- Difference of `mixGap` values cancels the optimal constant `f^*_{Mix, λ}`. -/
@[simp]
theorem mixGap_sub_mixGap {E : Type*} (Θ : Set E) (f₁ f₂ : E → ℝ) (lam : ℝ) (θ θ' : E) :
    mixGap Θ f₁ f₂ lam θ - mixGap Θ f₁ f₂ lam θ' =
      mixObj f₁ f₂ lam θ - mixObj f₁ f₂ lam θ' := by
  simp [mixGap_def]

/-- A feasible parameter `θ ∈ Θ` achieves optimal trade-off (`G_{Mix, λ}(θ) = 0`) if and only
if it minimizes `f_{Mix, λ}` on `Θ` (when `f_{Mix, λ}` is bounded below on `Θ`). -/
theorem mixGap_eq_zero_iff_isMinOn {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ} {lam : ℝ}
    (hbdd : BddBelow (mixObj f₁ f₂ lam '' Θ)) {θ : E} (hθ : θ ∈ Θ) :
    mixGap Θ f₁ f₂ lam θ = 0 ↔ IsMinOn (mixObj f₁ f₂ lam) Θ θ := by
  rw [mixGap_def, sub_eq_zero]
  constructor
  · intro heq u hu
    rw [heq, optVal_def]
    exact csInf_le hbdd ⟨u, hu, rfl⟩
  · intro hmin
    exact (optVal_eq_of_isMinOn hθ hmin).symm

/-- For `λ ∈ (0, 1)`, any minimizer of `f_{Mix, λ}` on `Θ` is Pareto optimal
(`Multiobjective.IsEfficient`). -/
theorem isEfficient_of_isMinOn_mixObj {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ} {lam : ℝ}
    {θ_star : E} (hmem : θ_star ∈ Θ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hmin : IsMinOn (mixObj f₁ f₂ lam) Θ θ_star) :
    Multiobjective.IsEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![lam, 1 - lam]) hmem ?_ ?_
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro u hu
    simpa [← mixObj_eq_weightedObj] using hmin hu

/-- For `λ ∈ [0, 1]`, any minimizer of `f_{Mix, λ}` on `Θ` is weakly Pareto optimal
(`Multiobjective.IsWeaklyEfficient`). -/
theorem isWeaklyEfficient_of_isMinOn_mixObj {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ} {lam : ℝ}
    {θ_star : E} (hmem : θ_star ∈ Θ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hmin : IsMinOn (mixObj f₁ f₂ lam) Θ θ_star) :
    Multiobjective.IsWeaklyEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj
    (w := ![lam, 1 - lam]) hmem ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp <;> linarith
  · by_cases h : 0 < lam
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simp; linarith⟩
  · intro u hu
    simpa [← mixObj_eq_weightedObj] using hmin hu

/-- For `λ ∈ [0, 1]`, any unique minimizer of `f_{Mix, λ}` on `Θ` is Pareto optimal
(`Multiobjective.IsEfficient`). -/
theorem isEfficient_of_unique_isMinOn_mixObj {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ}
    {lam : ℝ} {θ_star : E} (hmem : θ_star ∈ Θ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hmin : IsMinOn (mixObj f₁ f₂ lam) Θ θ_star)
    (huniq : ∀ u ∈ Θ, IsMinOn (mixObj f₁ f₂ lam) Θ u → u = θ_star) :
    Multiobjective.IsEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  refine Multiobjective.isEfficient_of_unique_isMinOn_weightedObj
    (w := ![lam, 1 - lam]) hmem ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro u hu
    simpa [← mixObj_eq_weightedObj] using hmin hu
  · intro u hu hminu
    exact huniq u hu (fun v hv ↦ by simpa [mixObj_eq_weightedObj] using hminu hv)

end Preliminaries

/-! ### 3. Softmax policy parameterization and bounded-feature assumption -/

section SoftmaxSetup

variable {d N₁ N₂ : ℕ} {X Y : Type*} [Fintype Y]

/-- Log-linear softmax policy
`π_θ(y | x) = exp(⟪θ, φ_{y, x}⟫) / ∑_{y' ∈ Y} exp(⟪θ, φ_{y', x}⟫)`, defined via
`Finset.softmax`. -/
noncomputable def softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) : ℝ :=
  (Finset.univ : Finset Y).softmax (fun y' ↦ ⟪θ, φ y' x⟫_ℝ) y

theorem softmaxPolicy_def (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    softmaxPolicy φ θ x y =
      (Finset.univ : Finset Y).softmax (fun y' ↦ ⟪θ, φ y' x⟫_ℝ) y := by rfl

theorem softmaxPolicy_eq_div (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    softmaxPolicy φ θ x y = Real.exp ⟪θ, φ y x⟫_ℝ / ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ :=
  Finset.softmax_apply Finset.univ (fun y' ↦ ⟪θ, φ y' x⟫_ℝ) y

/-- Expected feature vector under the softmax policy:
`φ̄_x(θ) = (∑_{y'} exp(⟪θ, φ_{y', x}⟫))⁻¹ • ∑_{y'} exp(⟪θ, φ_{y', x}⟫) • φ_{y', x}`. -/
noncomputable def meanFeature (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) : EuclideanSpace ℝ (Fin d) :=
  (∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ)⁻¹ • ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ • φ y' x

theorem meanFeature_def (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    meanFeature φ θ x =
      (∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ)⁻¹ • ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ • φ y' x := by rfl

/-- Empirical DPO objective under softmax parameterization of both `π_θ` and `π_ref = π_{θ_ref}`. -/
noncomputable def softmaxDpoObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dpoObj (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β D_DPO θ

theorem softmaxDpoObj_def (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxDpoObj φ θ_ref β D_DPO θ =
      dpoObj (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β D_DPO θ := by rfl

/-- Per-sample DPO gradient estimator under softmax parameterization. -/
noncomputable def softmaxDpoGrad (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  dpoSampleGrad (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l θ

theorem softmaxDpoGrad_def (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxDpoGrad φ θ_ref β x y_w y_l θ =
      dpoSampleGrad (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l θ := by rfl

/-- Empirical SFT objective under softmax parameterization. -/
noncomputable def softmaxSftObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sftObj (softmaxPolicy φ) D_SFT θ

theorem softmaxSftObj_def (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxSftObj φ D_SFT θ = sftObj (softmaxPolicy φ) D_SFT θ := by rfl

/-- Per-sample SFT gradient estimator under softmax parameterization. -/
noncomputable def softmaxSftGrad (φ : Y → X → EuclideanSpace ℝ (Fin d)) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sftSampleGrad (softmaxPolicy φ) x y θ

theorem softmaxSftGrad_def (φ : Y → X → EuclideanSpace ℝ (Fin d)) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxSftGrad φ x y θ = sftSampleGrad (softmaxPolicy φ) x y θ := by rfl

end SoftmaxSetup

section FeatureBounds

variable {d : ℕ} {X Y : Type*}

/-- Bounded-feature condition with explicit bound `Φ > 0`: `‖φ_{y, x}‖ ≤ Φ` for all `x, y`. -/
def BoundedFeatureWith (φ : Y → X → EuclideanSpace ℝ (Fin d)) (Φ : ℝ) : Prop :=
  0 < Φ ∧ ∀ x : X, ∀ y : Y, ‖φ y x‖ ≤ Φ

theorem boundedFeatureWith_def (φ : Y → X → EuclideanSpace ℝ (Fin d)) (Φ : ℝ) :
    BoundedFeatureWith φ Φ = (0 < Φ ∧ ∀ x : X, ∀ y : Y, ‖φ y x‖ ≤ Φ) := by rfl

@[simp]
theorem boundedFeatureWith_iff {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ} :
    BoundedFeatureWith φ Φ ↔ 0 < Φ ∧ ∀ x : X, ∀ y : Y, ‖φ y x‖ ≤ Φ := by rfl

/-- Bounded-feature assumption: there exists `Φ > 0` such that `‖φ_{y, x}‖ ≤ Φ` for all `x, y`. -/
def BoundedFeature (φ : Y → X → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ Φ : ℝ, BoundedFeatureWith φ Φ

theorem boundedFeature_def (φ : Y → X → EuclideanSpace ℝ (Fin d)) :
    BoundedFeature φ = ∃ Φ : ℝ, BoundedFeatureWith φ Φ := by rfl

@[simp]
theorem boundedFeature_iff {φ : Y → X → EuclideanSpace ℝ (Fin d)} :
    BoundedFeature φ ↔ ∃ Φ : ℝ, 0 < Φ ∧ ∀ x : X, ∀ y : Y, ‖φ y x‖ ≤ Φ := by rfl

end FeatureBounds

/-! ### 4. Canonical discrete probability measures and post-training algorithms -/

section Algorithms

private lemma sum_bernoulliReal_eq_one (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (∑ b : Bool, if b then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hlam₀ (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- Alternating Bernoulli-indexed objective
`f_{Alt, λ}(θ; i) = 𝕀_{i = 1} f_DPO(θ) + 𝕀_{i = 0} f_SFT(θ)`. -/
def altObj {E : Type*} (f₁ f₂ : E → ℝ) (θ : E) (b : Bool) : ℝ :=
  if b then f₁ θ else f₂ θ

theorem altObj_def {E : Type*} (f₁ f₂ : E → ℝ) (θ : E) (b : Bool) :
    altObj f₁ f₂ θ b = if b then f₁ θ else f₂ θ := by rfl

@[simp]
theorem altObj_true {E : Type*} (f₁ f₂ : E → ℝ) (θ : E) : altObj f₁ f₂ θ true = f₁ θ := by rfl

@[simp]
theorem altObj_false {E : Type*} (f₁ f₂ : E → ℝ) (θ : E) : altObj f₁ f₂ θ false = f₂ θ := by rfl

/-- In expectation under `i ~ Bern(λ)`, `f_{Alt, λ}(θ; i)` equals `f_{Mix, λ}(θ)`. -/
theorem integral_altObj_eq_mixObj {E : Type*} (f₁ f₂ : E → ℝ) (lam : ℝ) (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) (θ : E) :
    ∫ b, altObj f₁ f₂ θ b
      ∂(ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) ⟨lam, hlam₀, hlam₁⟩) =
      mixObj f₁ f₂ lam θ := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- Sample space of a single `ALRIGHT` iteration: Bernoulli task selector together with uniform
dataset indices `(i_t, u_t, v_t) ∈ Bool × Fin N₁ × Fin N₂`. -/
abbrev AlrightStepOutcome (N₁ N₂ : ℕ) : Type :=
  Bool × Fin N₁ × Fin N₂

private lemma sum_alrightStep_eq_one (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    (∑ s : AlrightStepOutcome N₁ N₂,
      (if s.1 then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)) *
        (N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹) = 1 := by
  have hN₁ : (N₁ : ℝ≥0∞) * (N₁ : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N₁)) (ENNReal.natCast_ne_top N₁)
  have hN₂ : (N₂ : ℝ≥0∞) * (N₂ : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N₂)) (ENNReal.natCast_ne_top N₂)
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Bool,
      (∑ x : Fin N₁ × Fin N₂,
        (if b then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)) *
          (N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹) =
        if b then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam) := fun b ↦ by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set c := if b then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)
    calc
      (N₁ : ℝ≥0∞) * ((N₂ : ℝ≥0∞) * (c * (N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹))
        = c * ((N₁ : ℝ≥0∞) * (N₁ : ℝ≥0∞)⁻¹) * ((N₂ : ℝ≥0∞) * (N₂ : ℝ≥0∞)⁻¹) := by ring
      _ = c := by rw [hN₁, hN₂, mul_one, mul_one]
  simp_rw [hinner]
  exact sum_bernoulliReal_eq_one lam hlam₀ hlam₁

/-- Single-step joint `PMF` for `ALRIGHT` (`i_t ~ Bern(λ)`, `u_t ~ Unif(Fin N₁)`,
`v_t ~ Unif(Fin N₂)` independently). -/
noncomputable def alrightStepPMF (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] : PMF (AlrightStepOutcome N₁ N₂) :=
  PMF.ofFintype
    (fun s : AlrightStepOutcome N₁ N₂ ↦
      (if s.1 then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)) *
        (N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹)
    (sum_alrightStep_eq_one lam hlam₀ hlam₁ N₁ N₂)

@[simp]
theorem alrightStepPMF_apply (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (s : AlrightStepOutcome N₁ N₂) :
    alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s =
      (if s.1 then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam)) *
        (N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply (sum_alrightStep_eq_one lam hlam₀ hlam₁ N₁ N₂) s

/-- Pointwise probability mass of `alrightStepPMF` on `(b, u, v)`. -/
theorem toReal_alrightStepPMF_apply (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (s : AlrightStepOutcome N₁ N₂) :
    (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s).toReal =
      (if s.1 then lam else 1 - lam) * (N₁ : ℝ)⁻¹ * (N₂ : ℝ)⁻¹ := by
  rw [alrightStepPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  cases h : s.1
  · simp [ENNReal.toReal_ofReal (show 0 ≤ 1 - lam by linarith)]
  · simp [ENNReal.toReal_ofReal hlam₀]

/-- Trajectory sample space for `T` independent steps of `ALRIGHT`. -/
abbrev AlrightOutcome (N₁ N₂ T : ℕ) : Type :=
  Fin T → AlrightStepOutcome N₁ N₂

/-- Product `PMF` over `T` independent `ALRIGHT` steps. -/
noncomputable def alrightPMF (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] : PMF (AlrightOutcome N₁ N₂ T) :=
  ProbabilityTheory.prodPMF fun _ : Fin T ↦ alrightStepPMF lam hlam₀ hlam₁ N₁ N₂

theorem alrightPMF_def (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    alrightPMF lam hlam₀ hlam₁ N₁ N₂ T =
      ProbabilityTheory.prodPMF fun _ : Fin T ↦ alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ := by rfl

/-- Canonical product probability measure for `T` independent `ALRIGHT` steps. -/
noncomputable def alrightMeasure (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] : Measure (AlrightOutcome N₁ N₂ T) :=
  (alrightPMF lam hlam₀ hlam₁ N₁ N₂ T).toMeasure

theorem alrightMeasure_def (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T = (alrightPMF lam hlam₀ hlam₁ N₁ N₂ T).toMeasure := by
  rfl

/-- `alrightMeasure` is a genuine probability measure. -/
instance instIsProbabilityMeasureAlrightMeasure (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    IsProbabilityMeasure (alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T) := by
  rw [alrightMeasure_def]
  infer_instance

/-- Sample space for Sequential DPO and SFT with `T₁ - 1` DPO steps and `T₂ - 1` SFT steps. -/
abbrev SeqOutcome (N₁ N₂ T₁ T₂ : ℕ) : Type :=
  (Fin (T₁ - 1) → Fin N₁) × (Fin (T₂ - 1) → Fin N₂)

/-- Uniform product `PMF` over `SeqOutcome N₁ N₂ T₁ T₂`. -/
noncomputable def seqPMF (N₁ N₂ T₁ T₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    PMF (SeqOutcome N₁ N₂ T₁ T₂) :=
  (ProbabilityTheory.prodPMF fun _ : Fin (T₁ - 1) ↦ PMF.uniformFintype (Fin N₁)).bind fun u ↦
    (ProbabilityTheory.prodPMF fun _ : Fin (T₂ - 1) ↦ PMF.uniformFintype (Fin N₂)).map fun v ↦
      (u, v)

/-- Canonical uniform probability measure over `SeqOutcome N₁ N₂ T₁ T₂`. -/
noncomputable def seqMeasure (N₁ N₂ T₁ T₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    Measure (SeqOutcome N₁ N₂ T₁ T₂) :=
  (seqPMF N₁ N₂ T₁ T₂).toMeasure

theorem seqMeasure_def (N₁ N₂ T₁ T₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    seqMeasure N₁ N₂ T₁ T₂ = (seqPMF N₁ N₂ T₁ T₂).toMeasure := by rfl

/-- `seqMeasure` is a genuine probability measure. -/
instance instIsProbabilityMeasureSeqMeasure (N₁ N₂ T₁ T₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    IsProbabilityMeasure (seqMeasure N₁ N₂ T₁ T₂) := by
  rw [seqMeasure_def]
  infer_instance

variable {d N₁ N₂ : ℕ} {X Y : Type*}

/-- Phase-1 (DPO) 1-indexed iterate sequence `θ^1_t` (`1 ≤ t ≤ T₁`) of Sequential DPO and SFT,
updating `θ^1_{t+1} = Π_Θ(θ^1_t - α_{1, t} g_DPO(θ^1_t; x^t, y_w^t, y_l^t))` for
`t = 1, ..., T₁ - 1`. -/
noncomputable def seqPhase1Iter (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (α₁ : ℕ → ℝ) (T₁ : ℕ)
    (θ_init : EuclideanSpace ℝ (Fin d)) (u : Fin (T₁ - 1) → Fin N₁) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_init
  | 1 => θ_init
  | t + 2 =>
    let prev := seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init u (t + 1)
    if h : t < T₁ - 1 then
      let s := D_DPO (u ⟨t, h⟩)
      Optimization.projSubgradStep Θ (α₁ (t + 1)) (g₁ s.1 s.2.1 s.2.2 prev) prev
    else prev

@[simp]
theorem seqPhase1Iter_one (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (α₁ : ℕ → ℝ) (T₁ : ℕ)
    (θ_init : EuclideanSpace ℝ (Fin d)) (u : Fin (T₁ - 1) → Fin N₁) :
    seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init u 1 = θ_init := by rfl

theorem seqPhase1Iter_step (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (α₁ : ℕ → ℝ) {T₁ t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T₁ - 1)
    (θ_init : EuclideanSpace ℝ (Fin d)) (u : Fin (T₁ - 1) → Fin N₁) :
    seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init u (t + 1) =
      let prev := seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init u t
      let s := D_DPO (u ⟨t - 1, by omega⟩)
      Optimization.projSubgradStep Θ (α₁ t) (g₁ s.1 s.2.1 s.2.2 prev) prev := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : k < T₁ - 1 := by omega
  simp [seqPhase1Iter, hk]

/-- Phase-2 (SFT) 1-indexed iterate sequence `θ^2_t` (`1 ≤ t ≤ T₂`) of Sequential DPO and SFT,
updating `θ^2_{t+1} = Π_Θ(θ^2_t - α_{2, t} g_SFT(θ^2_t; x^t, y^t))` for `t = 1, ..., T₂ - 1`. -/
noncomputable def seqPhase2Iter (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (α₂ : ℕ → ℝ) (T₂ : ℕ)
    (θ_dpo : EuclideanSpace ℝ (Fin d)) (v : Fin (T₂ - 1) → Fin N₂) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_dpo
  | 1 => θ_dpo
  | t + 2 =>
    let prev := seqPhase2Iter Θ g₂ D_SFT α₂ T₂ θ_dpo v (t + 1)
    if h : t < T₂ - 1 then
      let s := D_SFT (v ⟨t, h⟩)
      Optimization.projSubgradStep Θ (α₂ (t + 1)) (g₂ s.1 s.2 prev) prev
    else prev

@[simp]
theorem seqPhase2Iter_one (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (α₂ : ℕ → ℝ) (T₂ : ℕ)
    (θ_dpo : EuclideanSpace ℝ (Fin d)) (v : Fin (T₂ - 1) → Fin N₂) :
    seqPhase2Iter Θ g₂ D_SFT α₂ T₂ θ_dpo v 1 = θ_dpo := by rfl

theorem seqPhase2Iter_step (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (α₂ : ℕ → ℝ) {T₂ t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T₂ - 1)
    (θ_dpo : EuclideanSpace ℝ (Fin d)) (v : Fin (T₂ - 1) → Fin N₂) :
    seqPhase2Iter Θ g₂ D_SFT α₂ T₂ θ_dpo v (t + 1) =
      let prev := seqPhase2Iter Θ g₂ D_SFT α₂ T₂ θ_dpo v t
      let s := D_SFT (v ⟨t - 1, by omega⟩)
      Optimization.projSubgradStep Θ (α₂ t) (g₂ s.1 s.2 prev) prev := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : k < T₂ - 1 := by omega
  simp [seqPhase2Iter, hk]

/-- Final parameter `θ̂_Seq = θ^2_{T_SFT}` output by Sequential DPO and SFT initialized at
`θ^2_1 = θ^1_{T_DPO}`. -/
noncomputable def seqOutput (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α₁ α₂ : ℕ → ℝ) (T₁ T₂ : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : SeqOutcome N₁ N₂ T₁ T₂) : EuclideanSpace ℝ (Fin d) :=
  let θ_dpo := seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init ω.1 T₁
  seqPhase2Iter Θ g₂ D_SFT α₂ T₂ θ_dpo ω.2 T₂

theorem seqOutput_def (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α₁ α₂ : ℕ → ℝ) (T₁ T₂ : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : SeqOutcome N₁ N₂ T₁ T₂) :
    seqOutput Θ g₁ g₂ D_DPO D_SFT α₁ α₂ T₁ T₂ θ_init ω =
      seqPhase2Iter Θ g₂ D_SFT α₂ T₂
        (seqPhase1Iter Θ g₁ D_DPO α₁ T₁ θ_init ω.1 T₁) ω.2 T₂ := by rfl

/-- Single-step stochastic gradient direction selected by `ALRIGHT` on step outcome `s`:
`g_DPO` when `s.1 = true` (`i_t = 1`) and `g_SFT` when `s.1 = false` (`i_t = 0`). -/
def alrightStepGrad (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (s : AlrightStepOutcome N₁ N₂) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if s.1 then
    let d := D_DPO s.2.1
    g₁ d.1 d.2.1 d.2.2 θ
  else
    let d := D_SFT s.2.2
    g₂ d.1 d.2 θ

theorem alrightStepGrad_def (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (s : AlrightStepOutcome N₁ N₂) (θ : EuclideanSpace ℝ (Fin d)) :
    alrightStepGrad g₁ g₂ D_DPO D_SFT s θ =
      if s.1 then g₁ (D_DPO s.2.1).1 (D_DPO s.2.1).2.1 (D_DPO s.2.1).2.2 θ
      else g₂ (D_SFT s.2.2).1 (D_SFT s.2.2).2 θ := by rfl

/-- 1-indexed iterate sequence `θ_t` (`1 ≤ t ≤ T + 1`) generated by `ALRIGHT`, with `θ_1 = θ_init`
and `θ_{t+1} = Π_Θ(θ_t - α_t g_t)` for `1 ≤ t ≤ T`. -/
noncomputable def alrightIterate (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : AlrightOutcome N₁ N₂ T) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_init
  | 1 => θ_init
  | t + 2 =>
    let prev := alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω (t + 1)
    if h : t < T then
      Optimization.projSubgradStep Θ (α (t + 1))
        (alrightStepGrad g₁ g₂ D_DPO D_SFT (ω ⟨t, h⟩) prev) prev
    else prev

@[simp]
theorem alrightIterate_one (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : AlrightOutcome N₁ N₂ T) :
    alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω 1 = θ_init := by rfl

theorem alrightIterate_step (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : AlrightOutcome N₁ N₂ T) :
    alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω (t + 1) =
      let prev := alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω t
      Optimization.projSubgradStep Θ (α t)
        (alrightStepGrad g₁ g₂ D_DPO D_SFT (ω ⟨t - 1, by omega⟩) prev) prev := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : k < T := by omega
  simp [alrightIterate, hk]

/-- Every `ALRIGHT` iterate `θ_t` (`1 ≤ t`) lies in `Θ` when `θ_init ∈ Θ` and `Θ` is closed and
convex. -/
theorem alrightIterate_mem {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) {θ_init : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    (ω : AlrightOutcome N₁ N₂ T) (t : ℕ) :
    alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω t ∈ Θ := by
  induction t with
  | zero => exact hinit
  | succ n ih =>
    cases n with
    | zero => exact hinit
    | succ k =>
      simp only [alrightIterate]
      split_ifs with hk
      · exact Optimization.projSubgradStep_mem ⟨θ_init, hinit⟩ hclosed hconv _ _ _
      · exact ih

/-- The iterate `θ_t(ω)` depends only on step outcomes at indices strictly less than `t - 1`. -/
theorem alrightIterate_congr_prefix (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    {ω₁ ω₂ : AlrightOutcome N₁ N₂ T} {t : ℕ}
    (h : ∀ j : Fin T, j.1 < t - 1 → ω₁ j = ω₂ j) :
    alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω₁ t =
      alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω₂ t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      have ih' := ih (fun j hj ↦ h j (by omega))
      simp only [alrightIterate, ih']
      split_ifs with hk
      · rw [h ⟨k, hk⟩ (by simp)]
      · rfl

/-- Final parameter `θ̂_AL = θ_T` output by `ALRIGHT` after `T - 1` updates
(`t = 1, ..., T - 1`). -/
noncomputable def alrightOutput (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : AlrightOutcome N₁ N₂ T) : EuclideanSpace ℝ (Fin d) :=
  alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω T

theorem alrightOutput_def (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : AlrightOutcome N₁ N₂ T) :
    alrightOutput Θ g₁ g₂ D_DPO D_SFT α T θ_init ω =
      alrightIterate Θ g₁ g₂ D_DPO D_SFT α T θ_init ω T := by rfl

end Algorithms

end Papers.arxiv_2410_15483
