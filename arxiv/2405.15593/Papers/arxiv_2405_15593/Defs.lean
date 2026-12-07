module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v2), https://arxiv.org/abs/2405.15593v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Trajectory

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Oracle Assumptions, Measurability, and Fubini Orthogonality

Stochastic gradient assumptions (Assumptions 4 and 5), Borel measurability of the Analytical
MicroAdam trajectory, and Fubini conditional expectation identities for `arXiv:2405.15593v2`,
formalized under standard Lean axioms.

## Main declarations

- **Stochastic gradient assumptions**: `IsUnbiasedBoundedGradOn`, `IsUnbiasedBoundedGrad`,
  `HasBoundedGradVarianceOn`, `HasBoundedGradVariance`.
- **Trajectory measurability**: `measurable_microAdamCorePrefix`, `measurable_microAdamTheta`,
  `measurable_microAdamError`, `measurable_microAdamM`, `measurable_microAdamV`,
  `measurable_microAdamVHat`, `measurable_microAdamGrad`, `measurable_microAdamCompGrad`,
  `measurable_microAdamZeta`, `measurable_microAdamDiagDiff`.
- **Fubini conditional orthogonality**: `integral_inner_prefix_grad_eq`,
  `integral_inner_step_zeta_eq_zero`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v2`):
  - `\label{ass:boundgrad}` (Assumption 4, line 494): `IsUnbiasedBoundedGrad`,
    `IsUnbiasedBoundedGradOn`.
  - `\label{ass:var}` (Assumption 5, line 499): `HasBoundedGradVariance`,
    `HasBoundedGradVarianceOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-! ### Stochastic gradient assumptions and Fubini orthogonality -/

section StochasticTrajectory

variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g]

/-- Unbiased stochastic gradient oracle $\mathbb{E}[g_t \mid \theta_t] = \nabla f(\theta_t)$ with
uniform norm bound $\|g_t\| \le G$ along all iterates $1 \le t \le N$. -/
def IsUnbiasedBoundedGradOn
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (N : ℕ) (G : ℝ) : Prop :=
  0 ≤ G ∧
    (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
    (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
      ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
    ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G

/-- Definitional unfolding of `IsUnbiasedBoundedGradOn`. -/
theorem isUnbiasedBoundedGradOn_def
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (N : ℕ) (G : ℝ) :
    IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G =
      (0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t ∈ Finset.Icc 1 N, ∀ ω,
          ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G) := rfl

@[simp, grind =]
theorem isUnbiasedBoundedGradOn_iff
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {N : ℕ} {G : ℝ} :
    IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G ↔
      0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t ∈ Finset.Icc 1 N, ∀ ω,
          ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G := Iff.rfl

/-- Global-in-time unbiased and $G$-bounded stochastic gradient oracle over all iterates
$t \ge 1$. -/
def IsUnbiasedBoundedGrad
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (G : ℝ) : Prop :=
  0 ≤ G ∧
    (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
    (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
      ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
    ∀ t, 1 ≤ t → ∀ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G

/-- Definitional unfolding of `IsUnbiasedBoundedGrad`. -/
theorem isUnbiasedBoundedGrad_def
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (G : ℝ) :
    IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G =
      (0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t, 1 ≤ t → ∀ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G) := rfl

@[simp, grind =]
theorem isUnbiasedBoundedGrad_iff
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {G : ℝ} :
    IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G ↔
      0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t, 1 ≤ t → ∀ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ G := Iff.rfl

/-- Restriction of `IsUnbiasedBoundedGrad` to any finite horizon $N$. -/
theorem IsUnbiasedBoundedGrad.on_horizon
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (h : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G) (N : ℕ) :
    IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G :=
  ⟨h.1, h.2.1, fun t ht _ ↦ h.2.2.1 t ht, fun t ht ↦ h.2.2.2 t (Finset.mem_Icc.mp ht).1⟩

end StochasticTrajectory

section MeasurableTrajectory

variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]

/-- Uniform stochastic-gradient variance bound
$\mathbb{E}[\|g_t - \nabla f(\theta_t)\|^2] \le \sigma^2$ along iterates $1 \le t \le N$. -/
def HasBoundedGradVarianceOn
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (N : ℕ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
    ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
      ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2

/-- Definitional unfolding of `HasBoundedGradVarianceOn`. -/
theorem hasBoundedGradVarianceOn_def
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (N : ℕ) (σ : ℝ) :
    HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ =
      (0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
        ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
            gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2) := rfl

@[simp, grind =]
theorem hasBoundedGradVarianceOn_iff
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {N : ℕ} {σ : ℝ} :
    HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ ↔
      0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
        ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
            gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2 := Iff.rfl

/-- Global-in-time stochastic-gradient variance bound over all iterates $t \ge 1$. -/
def HasBoundedGradVariance
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ t, 1 ≤ t →
    ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
        gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
      ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2

/-- Definitional unfolding of `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_def
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ =
      (0 ≤ σ ∧ ∀ t, 1 ≤ t →
        ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
            gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2) := rfl

@[simp, grind =]
theorem hasBoundedGradVariance_iff
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {σ : ℝ} :
    HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ ↔
      0 ≤ σ ∧ ∀ t, 1 ≤ t →
        ∫ ω, ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
            gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2 := Iff.rfl

/-- Restriction of `HasBoundedGradVariance` to any finite horizon $N$. -/
theorem HasBoundedGradVariance.on_horizon
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (h : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ) (N : ℕ) :
    HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ :=
  ⟨h.1, fun t ht ↦ h.2 t (Finset.mem_Icc.mp ht).1⟩

variable {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}

/-- Borel measurability of `microAdamCorePrefix`. -/
theorem measurable_microAdamCorePrefix
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) :
    ∀ n, Measurable (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_microAdamCorePrefix hC hQ hg n
    have hprojPrev : Measurable (fun h : Finset.range (n + 1) → Ξ_g × Ξ_q ↦
        (fun i : Finset.range n ↦
          h ⟨i.1, Finset.mem_range.mpr ((Finset.mem_range.mp i.2).trans (Nat.lt_succ_self n))⟩)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hstate := ih.comp hprojPrev
    have hθ := hstate.fst
    have he := hstate.snd.fst
    have hm := hstate.snd.snd.fst
    have hv := hstate.snd.snd.snd.fst
    have hvHat := hstate.snd.snd.snd.snd
    have hstep : Measurable (fun h : Finset.range (n + 1) → Ξ_g × Ξ_q ↦
        h ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩) := measurable_pi_apply _
    have hgt := (hg (n + 1)).comp (hstep.fst.prodMk hθ)
    have hgTilde := hC.comp (hgt.add he)
    have heNext := hQ.comp (hstep.snd.prodMk ((he.add hgt).sub hgTilde))
    have hmNext := (hm.const_smul β₁).add (hgTilde.const_smul (1 - β₁))
    have hvNext := (hv.const_smul β₂).add
      ((continuous_vecSq.measurable.comp hgTilde).const_smul (1 - β₂))
    have hvHatNext := continuous_vecMaxEntry.measurable.comp (hvNext.prodMk hvHat)
    have hpre := (measurable_adamPrecond (ε := ε)).comp (hmNext.prodMk hvHatNext)
    have hθNext := hθ.sub (hpre.const_smul η)
    exact hθNext.prodMk (heNext.prodMk (hmNext.prodMk (hvNext.prodMk hvHatNext)))

/-- Borel measurability of $\theta_t$. -/
theorem measurable_microAdamTheta (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  have heq : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t =
      fun ω ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1)
        ((Finset.range (t - 1)).restrict ω)).1 := by
    funext ω; rw [microAdamTheta_def, microAdamCore_eq_prefix]
  rw [heq]
  exact ((measurable_microAdamCorePrefix hC hQ hg (t - 1)).comp
    (Finset.range (t - 1)).measurable_restrict).fst

/-- Borel measurability of $e_t$. -/
theorem measurable_microAdamError (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  have heq : microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t =
      fun ω ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1)
        ((Finset.range (t - 1)).restrict ω)).2.1 := by
    funext ω; rw [microAdamError_def, microAdamCore_eq_prefix]
  rw [heq]
  exact ((measurable_microAdamCorePrefix hC hQ hg (t - 1)).comp
    (Finset.range (t - 1)).measurable_restrict).snd.fst

/-- Borel measurability of $m_t$. -/
theorem measurable_microAdamM (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamM C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  have heq : microAdamM C Q gradOracle β₁ β₂ ε η θ₁ t =
      fun ω ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ t
        ((Finset.range t).restrict ω)).2.2.1 := by
    funext ω; rw [microAdamM_def, microAdamCore_eq_prefix]
  rw [heq]
  exact ((measurable_microAdamCorePrefix hC hQ hg t).comp
    (Finset.range t).measurable_restrict).snd.snd.fst

/-- Borel measurability of $v_t$. -/
theorem measurable_microAdamV (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  have heq : microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t =
      fun ω ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ t
        ((Finset.range t).restrict ω)).2.2.2.1 := by
    funext ω; rw [microAdamV_def, microAdamCore_eq_prefix]
  rw [heq]
  exact ((measurable_microAdamCorePrefix hC hQ hg t).comp
    (Finset.range t).measurable_restrict).snd.snd.snd.fst

/-- Borel measurability of $\hat{v}_t$. -/
theorem measurable_microAdamVHat (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  have heq : microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t =
      fun ω ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ t
        ((Finset.range t).restrict ω)).2.2.2.2 := by
    funext ω; rw [microAdamVHat_def, microAdamCore_eq_prefix]
  rw [heq]
  exact ((measurable_microAdamCorePrefix hC hQ hg t).comp
    (Finset.range t).measurable_restrict).snd.snd.snd.snd

/-- Borel measurability of $g_t$. -/
theorem measurable_microAdamGrad (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ 0 = fun _ ↦ 0 := by
      funext ω; simp
    rw [h0]; exact measurable_const
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    have heq : microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t =
        fun ω ↦ gradOracle t (ω (t - 1)).1 (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
      funext ω; exact microAdamGrad_of_pos hpos ω
    rw [heq]
    exact (hg t).comp (((measurable_pi_apply (t - 1)).fst).prodMk
      (measurable_microAdamTheta hC hQ hg t))

/-- Borel measurability of $\tilde{g}_t$. -/
theorem measurable_microAdamCompGrad (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ 0 = fun _ ↦ 0 := by
      funext ω; simp
    rw [h0]; exact measurable_const
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    have heq : microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t =
        fun ω ↦ C (microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω +
          microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
      funext ω; exact microAdamCompGrad_of_pos hpos ω
    rw [heq]
    exact hC.comp ((measurable_microAdamGrad hC hQ hg t).add
      (measurable_microAdamError hC hQ hg t))

/-- Borel measurability of $\zeta_t$. -/
theorem measurable_microAdamZeta (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ 0 = fun _ ↦ 0 := by
      funext ω; simp
    rw [h0]; exact measurable_const
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    have heq : microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ t =
        fun ω ↦ microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (t + 1) ω -
          (microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω +
            microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
            microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω) := by
      funext ω; exact microAdamZeta_of_pos hpos ω
    rw [heq]
    exact (measurable_microAdamError hC hQ hg (t + 1)).sub
      (((measurable_microAdamError hC hQ hg t).add (measurable_microAdamGrad hC hQ hg t)).sub
        (measurable_microAdamCompGrad hC hQ hg t))

/-- Borel measurability of $D_t$. -/
theorem measurable_microAdamDiagDiff (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁ t) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁ 0 = fun _ ↦ 0 := by
      funext ω; simp
    rw [h0]; exact measurable_const
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    have heq : microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁ t =
        fun ω ↦ adamPrecond (WithLp.toLp 2 fun _ ↦ 1)
            (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) ω) ε -
          adamPrecond (WithLp.toLp 2 fun _ ↦ 1)
            (microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω) ε := by
      funext ω
      ext i
      rw [microAdamDiagDiff_of_pos hpos]
      simp [adamPrecond_apply]
    rw [heq]
    exact ((measurable_adamPrecond (ε := ε)).comp
        (measurable_const.prodMk (measurable_microAdamVHat hC hQ hg (t - 1)))).sub
      ((measurable_adamPrecond (ε := ε)).comp
        (measurable_const.prodMk (measurable_microAdamVHat hC hQ hg t)))

private lemma measurePreserving_prefix_step {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q] (n : ℕ) :
    MeasurePreserving (fun ω : MicroAdamSample Ξ_g Ξ_q ↦ ((Finset.range n).restrict ω, ω n))
      (microAdamMeasure μ_g μ_q)
      ((Measure.pi fun _ : Finset.range n ↦ μ_g.prod μ_q).prod (μ_g.prod μ_q)) := by
  let ν : ℕ → Measure (Ξ_g × Ξ_q) := fun _ ↦ μ_g.prod μ_q
  let s : Finset ℕ := Finset.range n
  have hn : n ∉ s := Finset.notMem_range_self
  have hdj : Disjoint s ({n} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hn
  have h1 : MeasurePreserving (s ∪ {n}).restrict (Measure.infinitePi ν)
      (Measure.pi fun i : ↥(s ∪ {n}) ↦ ν i) :=
    ⟨(s ∪ {n}).measurable_restrict, Measure.infinitePi_map_restrict ν⟩
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Ξ_g × Ξ_q) hdj
  have h2 : MeasurePreserving e.symm (Measure.pi fun i : ↥(s ∪ {n}) ↦ ν i)
      ((Measure.pi fun i : s ↦ ν i).prod (Measure.pi fun i : ({n} : Finset ℕ) ↦ ν i)) :=
    (measurePreserving_piFinsetUnion hdj ν).symm
  have hdef : (default : ({n} : Finset ℕ)).1 = n :=
    Finset.mem_singleton.mp (default : ({n} : Finset ℕ)).2
  have huniq : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : ({n} : Finset ℕ) ↦ Ξ_g × Ξ_q))
      (Measure.pi fun i : ({n} : Finset ℕ) ↦ ν i) (ν n) := by
    have hmp := measurePreserving_piUnique (fun i : ({n} : Finset ℕ) ↦ ν i)
    rwa [hdef] at hmp
  have h3 : MeasurePreserving
      (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({n} : Finset ℕ) ↦ Ξ_g × Ξ_q)))
      ((Measure.pi fun i : s ↦ ν i).prod (Measure.pi fun i : ({n} : Finset ℕ) ↦ ν i))
      ((Measure.pi fun i : s ↦ ν i).prod (ν n)) :=
    (MeasurePreserving.id _).prod huniq
  have hcomp_eq :
      (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({n} : Finset ℕ) ↦ Ξ_g × Ξ_q))) ∘
        e.symm ∘ (s ∪ {n}).restrict =
        fun ω : MicroAdamSample Ξ_g Ξ_q ↦ (s.restrict ω, ω n) := by
    funext ω
    have he : e (s.restrict ω, fun _ : ({n} : Finset ℕ) ↦ ω n) = (s ∪ {n}).restrict ω := by
      funext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with his | hin
      · exact Equiv.piFinsetUnion_left (fun _ : ℕ ↦ Ξ_g × Ξ_q) hdj his hi
      · rw [Finset.mem_singleton] at hin
        subst hin
        exact Equiv.piFinsetUnion_right (fun _ : ℕ ↦ Ξ_g × Ξ_q) hdj
          (Finset.mem_singleton_self i) hi
    have he_symm : e.symm ((s ∪ {n}).restrict ω) =
        (s.restrict ω, fun _ : ({n} : Finset ℕ) ↦ ω n) :=
      e.symm_apply_eq.mpr he.symm
    simp only [Function.comp_apply, Prod.map_apply, id_eq, MeasurableEquiv.piUnique_apply, he_symm]
  rw [microAdamMeasure_def, ← hcomp_eq]
  exact h3.comp (h2.comp h1)

/-- Tower expectation identity for any bounded prefix-measurable random vector $U(\omega_{< t-1})$
against the step-$t$ stochastic gradient $g_t$:
$\mathbb{E}[\langle U, g_t \rangle] = \mathbb{E}[\langle U, \nabla f(\theta_t) \rangle]$. -/
theorem integral_inner_prefix_grad_eq
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {G M : ℝ}
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N)
    (U : (Finset.range (t - 1) → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d))
    (hU_meas : StronglyMeasurable U) {B : ℝ} (hU_bdd : ∀ h, ‖U h‖ ≤ B) :
    ∫ ω, ⟪U ((Finset.range (t - 1)).restrict ω),
        microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω⟫_ℝ ∂(microAdamMeasure μ_g μ_q) =
      ∫ ω, ⟪U ((Finset.range (t - 1)).restrict ω),
        gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)⟫_ℝ
        ∂(microAdamMeasure μ_g μ_q) := by
  revert U hU_meas hU_bdd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [Nat.add_sub_cancel]
  intro U hU_meas hU_bdd
  let P_n : Measure (Finset.range n → Ξ_g × Ξ_q) :=
    Measure.pi fun _ : Finset.range n ↦ μ_g.prod μ_q
  obtain ⟨θPre, hθPre_def⟩ :
      ∃ θPre : (Finset.range n → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d),
        θPre = fun h ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n h).1 := ⟨_, rfl⟩
  have hθPre_meas : Measurable θPre := by
    rw [hθPre_def]
    exact (measurable_microAdamCorePrefix (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
      hC hQ hGrad.2.1 n).fst
  have hgradf_cont : Continuous (gradient f) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hM : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
    refine ⟨δ / max M 1, div_pos hδ hM, fun {y} hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖gradient f y - gradient f x‖ ≤ M * ‖y - x‖ := hLip y x
      _ ≤ max M 1 * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _)
      _ < max M 1 * (δ / max M 1) := mul_lt_mul_of_pos_left hxy hM
      _ = δ := mul_div_cancel₀ δ hM.ne'
  have hmp := measurePreserving_prefix_step (μ_g := μ_g) (μ_q := μ_q) n
  have hne_g : Nonempty Ξ_g := Measure.nonempty_of_neZero μ_g
  have hne_q : Nonempty Ξ_q := Measure.nonempty_of_neZero μ_q
  have hB : 0 ≤ B :=
    (norm_nonneg _).trans (hU_bdd fun _ ↦ (Classical.choice hne_g, Classical.choice hne_q))
  have hG_mem : n + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨ht1, htN⟩
  have hg_bdd : ∀ h ξ, ‖gradOracle (n + 1) ξ (θPre h)‖ ≤ G := by
    intro h ξ
    let q₀ : Ξ_q := Classical.choice hne_q
    let ω₀ : MicroAdamSample Ξ_g Ξ_q := fun k ↦
      if hk : k < n then h ⟨k, Finset.mem_range.mpr hk⟩ else (ξ, q₀)
    have hrest : (Finset.range n).restrict ω₀ = h := by
      funext ⟨k, hk⟩
      simp [ω₀, Finset.mem_range.mp hk]
    have hθeq : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω₀ = θPre h := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω₀).1 = θPre h
      rw [microAdamCore_eq_prefix, hrest, hθPre_def]
    have hgeq : microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω₀ =
        gradOracle (n + 1) ξ (θPre h) := by
      rw [microAdamGrad_of_pos ht1, hθeq]
      have hωn : (ω₀ n).1 = ξ := by simp [ω₀]
      simpa using congrArg (fun z ↦ gradOracle (n + 1) z (θPre h)) hωn
    rw [← hgeq]
    exact hGrad.2.2.2 (n + 1) hG_mem ω₀
  have hgradf_bdd : ∀ h, ‖gradient f (θPre h)‖ ≤ G := by
    intro h
    rw [← (hGrad.2.2.1 (n + 1) ht1 htN (θPre h)).2]
    calc ‖∫ ξ, gradOracle (n + 1) ξ (θPre h) ∂μ_g‖
      _ ≤ ∫ ξ, ‖gradOracle (n + 1) ξ (θPre h)‖ ∂μ_g := norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ, G ∂μ_g :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const G) (ae_of_all _ fun ξ ↦ hg_bdd h ξ)
      _ = G := by simp [integral_const]
  let φL : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) → ℝ :=
    fun p ↦ ⟪U p.1, gradOracle (n + 1) p.2.1 (θPre p.1)⟫_ℝ
  let φR : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) → ℝ :=
    fun p ↦ ⟪U p.1, gradient f (θPre p.1)⟫_ℝ
  have hφL_sm : StronglyMeasurable φL := by
    have hg_sm : StronglyMeasurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) ↦
        gradOracle (n + 1) p.2.1 (θPre p.1)) :=
      ((hGrad.2.1 (n + 1)).comp
        (measurable_snd.fst.prodMk (hθPre_meas.comp measurable_fst))).stronglyMeasurable
    exact (hU_meas.comp_measurable measurable_fst).inner hg_sm
  have hφR_sm : StronglyMeasurable φR := by
    have hgf_sm : StronglyMeasurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) ↦
        gradient f (θPre p.1)) :=
      (hgradf_cont.measurable.comp (hθPre_meas.comp measurable_fst)).stronglyMeasurable
    exact (hU_meas.comp_measurable measurable_fst).inner hgf_sm
  have hφL_int : Integrable φL (P_n.prod (μ_g.prod μ_q)) := by
    refine Integrable.of_bound hφL_sm.aestronglyMeasurable (B * G) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hU_bdd p.1) (hg_bdd p.1 p.2.1) (norm_nonneg _) hB)
  have hφR_int : Integrable φR (P_n.prod (μ_g.prod μ_q)) := by
    refine Integrable.of_bound hφR_sm.aestronglyMeasurable (B * G) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hU_bdd p.1) (hgradf_bdd p.1) (norm_nonneg _) hB)
  have heqL : ∀ ω : MicroAdamSample Ξ_g Ξ_q,
      ⟪U ((Finset.range n).restrict ω),
        microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω⟫_ℝ =
        φL ((Finset.range n).restrict ω, ω n) := by
    intro ω
    have hθw : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω =
        θPre ((Finset.range n).restrict ω) := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω).1 = _
      rw [microAdamCore_eq_prefix, hθPre_def]
    rw [microAdamGrad_of_pos ht1, hθw]
    rfl
  have heqR : ∀ ω : MicroAdamSample Ξ_g Ξ_q,
      ⟪U ((Finset.range n).restrict ω),
        gradient f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω)⟫_ℝ =
        φR ((Finset.range n).restrict ω, ω n) := by
    intro ω
    have hθw : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω =
        θPre ((Finset.range n).restrict ω) := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω).1 = _
      rw [microAdamCore_eq_prefix, hθPre_def]
    rw [hθw]
  simp_rw [heqL, heqR]
  have hcompL :
      ∫ ω, φL ((Finset.range n).restrict ω, ω n) ∂(microAdamMeasure μ_g μ_q) =
        ∫ p, φL p ∂(P_n.prod (μ_g.prod μ_q)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hφL_sm.aestronglyMeasurable]
  have hcompR :
      ∫ ω, φR ((Finset.range n).restrict ω, ω n) ∂(microAdamMeasure μ_g μ_q) =
        ∫ p, φR p ∂(P_n.prod (μ_g.prod μ_q)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hφR_sm.aestronglyMeasurable]
  rw [hcompL, hcompR, integral_prod _ hφL_int, integral_prod _ hφR_int]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  have hinner_prod : Integrable (fun pq : Ξ_g × Ξ_q ↦
      ⟪U h, gradOracle (n + 1) pq.1 (θPre h)⟫_ℝ) (μ_g.prod μ_q) := by
    have hg_pq : StronglyMeasurable (fun pq : Ξ_g × Ξ_q ↦ gradOracle (n + 1) pq.1 (θPre h)) :=
      ((hGrad.2.1 (n + 1)).comp (measurable_fst.prodMk measurable_const)).stronglyMeasurable
    refine Integrable.of_bound
      (stronglyMeasurable_const.inner hg_pq).aestronglyMeasurable
      (B * G) (ae_of_all _ fun pq ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hU_bdd h) (hg_bdd h pq.1) (norm_nonneg _) hB)
  change ∫ pq : Ξ_g × Ξ_q, ⟪U h, gradOracle (n + 1) pq.1 (θPre h)⟫_ℝ ∂(μ_g.prod μ_q) =
    ∫ _pq : Ξ_g × Ξ_q, ⟪U h, gradient f (θPre h)⟫_ℝ ∂(μ_g.prod μ_q)
  rw [integral_prod _ hinner_prod]
  simp only [integral_const, probReal_univ, one_smul]
  have hint_g := (hGrad.2.2.1 (n + 1) ht1 htN (θPre h)).1
  have heq_inner : ∫ ξ, ⟪U h, gradOracle (n + 1) ξ (θPre h)⟫_ℝ ∂μ_g =
      ⟪U h, ∫ ξ, gradOracle (n + 1) ξ (θPre h) ∂μ_g⟫_ℝ := by
    simpa [innerSL_apply_apply] using (innerSL ℝ (U h)).integral_comp_comm hint_g
  rw [heq_inner, (hGrad.2.2.1 (n + 1) ht1 htN (θPre h)).2]

/-- Conditional orthogonality for any bounded $(t-1, \xi_g)$-measurable vector $W$ against
the step-$t$ error-quantizer noise $\zeta_t$: $\mathbb{E}[\langle W, \zeta_t \rangle] = 0$. -/
theorem integral_inner_step_zeta_eq_zero
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) {E_bound : ℝ}
    (he_bdd : ∀ ω, ‖microAdamError C Q gradOracle β₁ β₂ ε η θ₁ t ω‖ ≤ E_bound)
    (W : (Finset.range (t - 1) → Ξ_g × Ξ_q) → Ξ_g → EuclideanSpace ℝ (Fin d))
    (hW_meas : StronglyMeasurable (Function.uncurry W)) {B : ℝ}
    (hW_bdd : ∀ h ξ, ‖W h ξ‖ ≤ B) :
    ∫ ω, ⟪W ((Finset.range (t - 1)).restrict ω) (ω (t - 1)).1,
        microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ t ω⟫_ℝ ∂(microAdamMeasure μ_g μ_q) = 0 := by
  revert W hW_meas hW_bdd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [Nat.add_sub_cancel]
  intro W hW_meas hW_bdd
  let P_n : Measure (Finset.range n → Ξ_g × Ξ_q) :=
    Measure.pi fun _ : Finset.range n ↦ μ_g.prod μ_q
  obtain ⟨θPre, hθPre_def⟩ :
      ∃ θPre : (Finset.range n → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d),
        θPre = fun h ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n h).1 := ⟨_, rfl⟩
  obtain ⟨ePre, hePre_def⟩ :
      ∃ ePre : (Finset.range n → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d),
        ePre = fun h ↦ (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n h).2.1 := ⟨_, rfl⟩
  obtain ⟨rVec, hrVec_def⟩ :
      ∃ rVec : (Finset.range n → Ξ_g × Ξ_q) → Ξ_g → EuclideanSpace ℝ (Fin d),
        rVec = fun h ξ_g ↦
          ePre h + gradOracle (n + 1) ξ_g (θPre h) -
            C (gradOracle (n + 1) ξ_g (θPre h) + ePre h) := ⟨_, rfl⟩
  have hne_g : Nonempty Ξ_g := Measure.nonempty_of_neZero μ_g
  have hne_q : Nonempty Ξ_q := Measure.nonempty_of_neZero μ_q
  have hcore_m :=
    measurable_microAdamCorePrefix (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
      hC.1 hQ.2.1.measurable hGrad.2.1 n
  have hθPre_m : Measurable θPre := by rw [hθPre_def]; exact hcore_m.fst
  have hePre_m : Measurable ePre := by rw [hePre_def]; exact hcore_m.snd.fst
  have hr_meas : Measurable (Function.uncurry rVec) := by
    rw [hrVec_def]
    have he_m : Measurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × Ξ_g ↦ ePre p.1) :=
      hePre_m.comp measurable_fst
    have hθ_m : Measurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × Ξ_g ↦ θPre p.1) :=
      hθPre_m.comp measurable_fst
    have hg_m := (hGrad.2.1 (n + 1)).comp (measurable_snd.prodMk hθ_m)
    exact (he_m.add hg_m).sub (hC.1.comp (hg_m.add he_m))
  have hG_mem : n + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨ht1, htN⟩
  have hr_bdd : ∀ h ξ_g, ‖rVec h ξ_g‖ ≤ q * (G + max E_bound 0) := by
    intro h ξ_g
    let q₀ : Ξ_q := Classical.choice hne_q
    let ω₀ : MicroAdamSample Ξ_g Ξ_q := fun k ↦
      if hk : k < n then h ⟨k, Finset.mem_range.mpr hk⟩ else (ξ_g, q₀)
    have hrest : (Finset.range n).restrict ω₀ = h := by
      funext ⟨k, hk⟩
      simp [ω₀, Finset.mem_range.mp hk]
    have hωn : (ω₀ n).1 = ξ_g := by simp [ω₀]
    have hθeq : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω₀ = θPre h := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω₀).1 = θPre h
      rw [microAdamCore_eq_prefix, hrest, hθPre_def]
    have heeq : microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω₀ = ePre h := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω₀).2.1 = ePre h
      rw [microAdamCore_eq_prefix, hrest, hePre_def]
    have hgeq : microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω₀ =
        gradOracle (n + 1) ξ_g (θPre h) := by
      rw [microAdamGrad_of_pos ht1, hθeq]
      simpa using congrArg (fun z ↦ gradOracle (n + 1) z (θPre h)) hωn
    have hsub : rVec h ξ_g = -(C (gradOracle (n + 1) ξ_g (θPre h) + ePre h) -
        (gradOracle (n + 1) ξ_g (θPre h) + ePre h)) := by
      rw [hrVec_def, neg_sub]
      dsimp only
      rw [add_comm (ePre h)]
    rw [hsub, norm_neg]
    calc ‖C (gradOracle (n + 1) ξ_g (θPre h) + ePre h) -
          (gradOracle (n + 1) ξ_g (θPre h) + ePre h)‖
      _ ≤ q * ‖gradOracle (n + 1) ξ_g (θPre h) + ePre h‖ := hC.2.2.2 _
      _ ≤ q * (‖gradOracle (n + 1) ξ_g (θPre h)‖ + ‖ePre h‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.2.1
      _ ≤ q * (G + max E_bound 0) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC.2.1
          · rw [← hgeq]; exact hGrad.2.2.2 (n + 1) hG_mem ω₀
          · rw [← heeq]; exact (he_bdd ω₀).trans (le_max_left E_bound 0)
  let ψ : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) → ℝ :=
    fun p ↦ ⟪W p.1 p.2.1, Q p.2.2 (rVec p.1 p.2.1) - rVec p.1 p.2.1⟫_ℝ
  have hψ_sm : StronglyMeasurable ψ := by
    have hW1 : StronglyMeasurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) ↦
        W p.1 p.2.1) := hW_meas.comp_measurable (measurable_fst.prodMk measurable_snd.fst)
    have hr1 : Measurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) ↦
        rVec p.1 p.2.1) := hr_meas.comp (measurable_fst.prodMk measurable_snd.fst)
    have hQ1 : StronglyMeasurable (fun p : (Finset.range n → Ξ_g × Ξ_q) × (Ξ_g × Ξ_q) ↦
        Q p.2.2 (rVec p.1 p.2.1)) := hQ.2.1.comp_measurable (measurable_snd.snd.prodMk hr1)
    exact hW1.inner (hQ1.sub hr1.stronglyMeasurable)
  have hB : 0 ≤ B :=
    (norm_nonneg _).trans
      (hW_bdd (fun _ ↦ (Classical.choice hne_g, Classical.choice hne_q)) (Classical.choice hne_g))
  have hψ_int : Integrable ψ (P_n.prod (μ_g.prod μ_q)) := by
    refine Integrable.of_bound hψ_sm.aestronglyMeasurable
      (B * (ω_q * (q * (G + max E_bound 0)))) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hW_bdd p.1 p.2.1)
      ((hQ.2.2.2 p.2.2 _).trans (mul_le_mul_of_nonneg_left (hr_bdd p.1 p.2.1) hQ.1))
      (norm_nonneg _) hB)
  have hmp := measurePreserving_prefix_step (μ_g := μ_g) (μ_q := μ_q) n
  have heq : ∀ ω : MicroAdamSample Ξ_g Ξ_q,
      ⟪W ((Finset.range n).restrict ω) (ω n).1,
        microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω⟫_ℝ =
        ψ ((Finset.range n).restrict ω, ω n) := by
    intro ω
    have hθw : microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω =
        θPre ((Finset.range n).restrict ω) := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω).1 = _
      rw [microAdamCore_eq_prefix, hθPre_def]
    have hew : microAdamError C Q gradOracle β₁ β₂ ε η θ₁ (n + 1) ω =
        ePre ((Finset.range n).restrict ω) := by
      change (microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ n ω).2.1 = _
      rw [microAdamCore_eq_prefix, hePre_def]
    have hrw : ePre ((Finset.range n).restrict ω) +
          gradOracle (n + 1) (ω n).1 (θPre ((Finset.range n).restrict ω)) -
          C (gradOracle (n + 1) (ω n).1 (θPre ((Finset.range n).restrict ω)) +
            ePre ((Finset.range n).restrict ω)) =
        rVec ((Finset.range n).restrict ω) (ω n).1 := by
      rw [hrVec_def]
    rw [microAdamZeta_of_pos ht1, microAdamError_succ ht1, microAdamCompGrad_of_pos ht1,
      microAdamGrad_of_pos ht1]
    simp only [Nat.add_sub_cancel, hθw, hew, hrw, ψ]
  simp_rw [heq]
  have hcomp :
      ∫ ω, ψ ((Finset.range n).restrict ω, ω n) ∂(microAdamMeasure μ_g μ_q) =
        ∫ p, ψ p ∂(P_n.prod (μ_g.prod μ_q)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hψ_sm.aestronglyMeasurable]
  rw [hcomp, integral_prod _ hψ_int]
  have hzero : ∀ h, ∫ pq : Ξ_g × Ξ_q, ψ (h, pq) ∂(μ_g.prod μ_q) = 0 := by
    intro h
    have hint_pq : Integrable (fun pq : Ξ_g × Ξ_q ↦ ψ (h, pq)) (μ_g.prod μ_q) := by
      have hW_h : StronglyMeasurable (fun pq : Ξ_g × Ξ_q ↦ W h pq.1) :=
        hW_meas.comp_measurable (measurable_const.prodMk measurable_fst)
      have hr_h : Measurable (fun pq : Ξ_g × Ξ_q ↦ rVec h pq.1) :=
        hr_meas.comp (measurable_const.prodMk measurable_fst)
      have hQ_h : StronglyMeasurable (fun pq : Ξ_g × Ξ_q ↦ Q pq.2 (rVec h pq.1)) :=
        hQ.2.1.comp_measurable (measurable_snd.prodMk hr_h)
      have hsm_h : StronglyMeasurable (fun pq : Ξ_g × Ξ_q ↦ ψ (h, pq)) :=
        hW_h.inner (hQ_h.sub hr_h.stronglyMeasurable)
      refine Integrable.of_bound hsm_h.aestronglyMeasurable
        (B * (ω_q * (q * (G + max E_bound 0)))) (ae_of_all _ fun pq ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hW_bdd h pq.1)
        ((hQ.2.2.2 pq.2 _).trans (mul_le_mul_of_nonneg_left (hr_bdd h pq.1) hQ.1))
        (norm_nonneg _) hB)
    rw [integral_prod _ hint_pq]
    have hzero_q : ∀ ξ_g, ∫ ξ_q, ψ (h, (ξ_g, ξ_q)) ∂μ_q = 0 := by
      intro ξ_g
      exact hQ.isUnbiasedCompressor.integral_inner_sub_eq_zero (W h ξ_g) (rVec h ξ_g)
    simp_rw [hzero_q, integral_zero]
  simp_rw [hzero, integral_zero]

end MeasurableTrajectory

end Papers.arxiv_2405_15593
