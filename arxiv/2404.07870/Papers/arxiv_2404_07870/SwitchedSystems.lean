module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Fürnsinn, Christian Ebenbauer, and
   Bahman Gharesifard, "Flexible-step MPC for Switched Linear Systems with No Quadratic Common
   Lyapunov Function", arXiv:2404.07870v2, https://arxiv.org/abs/2404.07870v2 (2025). Original
   paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_07870.LinearLMI

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Switched Linear Systems, Common Lyapunov Functions, and Flexible-Step MPC

This module formalizes Section 4 of Annika Fürnsinn, Christian Ebenbauer, and Bahman Gharesifard,
*Flexible-step MPC for Switched Linear Systems with No Quadratic Common Lyapunov Function*
(`arXiv:2404.07870v2`), studying switched discrete-time control systems, common control Lyapunov
functions, nonexistence of quadratic common CLFs for the planar switched linear system in
Equation (18), existence of quadratic common and arbitrary-switching generalized DCLFs via coupled
LMIs, and feasibility of the switched MPC simulation problem (Problem 4.6).

## Main declarations (`Papers.arxiv_2404_07870.*`)

- **Switched rollouts and stability**: `switchedRollout`, `IsUniformLyapunovStable`,
  `IsUniformAsymptoticallyStable`, `IsUniformAsymptoticallyStable.isUniformLyapunovStable`,
  `IsUniformAsymptoticallyStable.tendsto_zero`, `IsFeedbackUniformLyapunovStable`,
  `IsFeedbackUniformAsymptoticallyStable`.
- **Common CLFs and common g-DCLFs**: `IsCommonCLF`, `IsWeakCommonCLF`,
  `IsCommonCLF.isWeakCommonCLF`, `IsQuadraticCommonCLF`, `IsWeakQuadraticCommonCLF`,
  `IsQuadraticCommonCLF.isWeakQuadraticCommonCLF`,
  `quadForm_posDef_isContinuous_radiallyUnbounded_posDef`,
  `isUniformAsymptoticallyStable_of_isCommonCLF`,
  `isFeedbackUniformAsymptoticallyStable_of_isCommonCLF`, `IsCommonGeneralizedDCLFZero`,
  `IsCommonGeneralizedDCLFZero.isGeneralizedDCLFZero`,
  `isCommonGeneralizedDCLFZero_of_coupled_isADCLMISolution`, `IsSwitchedGeneralizedDCLFZero`,
  `IsSwitchedGeneralizedDCLFZero.isCommonGeneralizedDCLFZero`,
  `IsSwitchedGeneralizedDCLFZero.exists_descentIndex`.
- **Switched linear system and nonexistence**: `switchedThetaSet`, `switchedSysA`, `switchedSysB`,
  `switchedLinearDynamics`, `no_quadratic_common_clf_switchedSys_general`,
  `no_weakQuadraticCommonCLF_switchedSys`, `no_quadraticCommonCLF_switchedSys`.
- **Coupled LMI and g-DCLFs**: `ex4K1`, `ex4Km1`, `ex4PrintedWeights`, `ex4ScaledWeights`,
  `ex4_isSchurStable_pos`, `ex4_isSchurStable_neg`, `ex4PrintedWeights_sum_eq`,
  `ex4PrintedWeights_not_isADCWeightVec`, `ex4PrintedWeights_trace_lt`,
  `ex4PrintedWeights_not_isADCLMISolution`, `ex4PrintedWeights_not_isADCLMISolution_neg`,
  `ex4ScaledWeights_isADCWeightVec`, `ex4ScaledWeights_coupled_LMI`,
  `switchedSys_admits_quadratic_common_gdclf`,
  `switchedSys_admits_arbitrary_switching_gdclf_m10`,
  `switchedSys_admits_arbitrary_switching_gdclf_m2`, `theorem_4_1_switchedSys`.
- **Simulation problem**: `ex4Cost`, `ex4Cost_isPosDefFun`, `ex4InitState`,
  `ex4AlternatingTheta`, `ex4_problem_feasible_switched`,
  `ex4_problem_feasible_switched_at_init`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2404.07870v2`, Section 4).
- Equations (15)–(16): `switchedRollout`.
- Definition 4.1 (see `README.md` `## Formalization Notes`): `IsUniformLyapunovStable` (literal
  condition in Definition 4.1), `IsUniformAsymptoticallyStable` (with uniform attractivity),
  `IsFeedbackUniformLyapunovStable`, `IsFeedbackUniformAsymptoticallyStable`.
- Definition 4.2 and Equation (17): `IsCommonCLF`, `IsWeakCommonCLF`, `IsQuadraticCommonCLF`,
  `IsWeakQuadraticCommonCLF`, `isUniformAsymptoticallyStable_of_isCommonCLF`,
  `IsCommonGeneralizedDCLFZero`, `IsSwitchedGeneralizedDCLFZero`.
- Equation (18) and Lemma 4.4: `switchedThetaSet`, `switchedSysA`, `switchedSysB`,
  `switchedLinearDynamics`, `no_quadratic_common_clf_switchedSys_general`,
  `no_weakQuadraticCommonCLF_switchedSys`, `no_quadraticCommonCLF_switchedSys`.
- Lemma 4.5 and Equation (20) (see `README.md` `## Formalization Notes`): `ex4K1`, `ex4Km1`,
  `ex4PrintedWeights`, `ex4ScaledWeights`, `ex4_isSchurStable_pos`, `ex4_isSchurStable_neg`,
  `ex4ScaledWeights_coupled_LMI`, `switchedSys_admits_quadratic_common_gdclf`,
  `switchedSys_admits_arbitrary_switching_gdclf_m10`,
  `switchedSys_admits_arbitrary_switching_gdclf_m2`.
- Theorem 4.3: `theorem_4_1_switchedSys`.
- Problem 4.6 (see `README.md` `## Formalization Notes`): `ex4Cost`, `ex4InitState`,
  `ex4AlternatingTheta`, `ex4_problem_feasible_switched`,
  `ex4_problem_feasible_switched_at_init`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07870

open scoped Matrix Topology
open PaperLib

/-! ### Switched rollouts, stability predicates, and common Lyapunov definitions -/

section SwitchedDefinitions

private lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma abs_le_sqrt_dotProduct {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ √(x ⬝ᵥ x) := by
  have hi : (x i) ^ 2 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, sq] using Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j))
      (Finset.mem_univ i)
  have hsq : (x i) ^ 2 ≤ (√(x ⬝ᵥ x)) ^ 2 := by rwa [Real.sq_sqrt (dotProduct_self_nonneg x)]
  have hsqrt_nn : 0 ≤ √(x ⬝ᵥ x) := Real.sqrt_nonneg _
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

private lemma continuous_sqrt_dotProduct {n : ℕ} :
    Continuous (fun x : Fin n → ℝ ↦ √(x ⬝ᵥ x)) := by fun_prop

private lemma isCompact_annulus_dotProduct {n : ℕ} (r R : ℝ) :
    IsCompact {x : Fin n → ℝ | r ≤ √(x ⬝ᵥ x) ∧ √(x ⬝ᵥ x) ≤ R} := by
  have hclosed : IsClosed {x : Fin n → ℝ | r ≤ √(x ⬝ᵥ x) ∧ √(x ⬝ᵥ x) ≤ R} :=
    (isClosed_le continuous_const continuous_sqrt_dotProduct).inter
      (isClosed_le continuous_sqrt_dotProduct continuous_const)
  have hsub : {x : Fin n → ℝ | r ≤ √(x ⬝ᵥ x) ∧ √(x ⬝ᵥ x) ≤ R} ⊆
      Set.univ.pi fun _ ↦ Set.Icc (-R) R := fun x hx i _ ↦
    abs_le.mp ((abs_le_sqrt_dotProduct x i).trans hx.2)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

variable {Θ : Type*} {n p : ℕ}

/-- Switched discrete-time state trajectory starting at `x₀` under subsystem family `f`,
switching signal `θ : ℕ → Θ`, and control sequence `u : ℕ → Fin p → ℝ`. -/
def switchedRollout (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (θ : ℕ → Θ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout (fun k ↦ f (θ k)) x₀ u

/-- Definitional equality for `switchedRollout`. -/
theorem switchedRollout_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (θ : ℕ → Θ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) :
    switchedRollout f θ x₀ u = Dynamics.stateRollout (fun k ↦ f (θ k)) x₀ u := rfl

@[simp, grind =]
lemma switchedRollout_zero (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (θ : ℕ → Θ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) : switchedRollout f θ x₀ u 0 = x₀ := rfl

@[simp, grind =]
lemma switchedRollout_succ (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (θ : ℕ → Θ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (k : ℕ) :
    switchedRollout f θ x₀ u (k + 1) = f (θ k) (switchedRollout f θ x₀ u k) (u k) := rfl

private lemma switchedRollout_add_auto (g : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (θ : ℕ → Θ)
    (x₀ : Fin n → ℝ) (t s : ℕ) :
    switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 (t + s) =
      switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) (fun k ↦ θ (t + k))
        (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 t) 0 s := by
  simp_rw [switchedRollout_def]
  exact Dynamics.stateRollout_add (fun k x _ ↦ g (θ k) x) x₀ (0 : ℕ → Fin 0 → ℝ) t s

/-- Uniform Lyapunov stability of an autonomous switched system `g : Θ → (Fin n → ℝ) → (Fin n → ℝ)`
with mode set `Θset`. -/
def IsUniformLyapunovStable (g : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (Θset : Set Θ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
    ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ → ∀ k : ℕ,
      √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
        (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < ε

/-- Definitional equality for `IsUniformLyapunovStable`. -/
theorem isUniformLyapunovStable_def (g : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (Θset : Set Θ) :
    IsUniformLyapunovStable g Θset =
      (∀ ε > 0, ∃ δ > 0, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
        ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ → ∀ k : ℕ,
          √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
            (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < ε) := rfl

@[simp, grind =]
lemma isUniformLyapunovStable_iff {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {Θset : Set Θ} :
    IsUniformLyapunovStable g Θset ↔ ∀ ε > 0, ∃ δ > 0, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
      ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ → ∀ k : ℕ,
        √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
          (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < ε := Iff.rfl

/-- Uniform asymptotic stability of an autonomous switched system `g` with mode set `Θset`:
requires `IsUniformLyapunovStable` together with uniform attractivity on a punctured
neighborhood `0 < √(x₀ ⬝ᵥ x₀) < δ₀`. -/
def IsUniformAsymptoticallyStable (g : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (Θset : Set Θ) : Prop :=
  IsUniformLyapunovStable g Θset ∧ ∃ δ₀ > 0, ∀ η > 0, ∃ K : ℕ, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
    ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ₀ → ∀ k ≥ K,
      √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
        (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < η

/-- Definitional equality for `IsUniformAsymptoticallyStable`. -/
theorem isUniformAsymptoticallyStable_def (g : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (Θset : Set Θ) :
    IsUniformAsymptoticallyStable g Θset =
      (IsUniformLyapunovStable g Θset ∧ ∃ δ₀ > 0, ∀ η > 0, ∃ K : ℕ, ∀ (θ : ℕ → Θ),
        (∀ k, θ k ∈ Θset) → ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ₀ → ∀ k ≥ K,
          √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
            (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < η) := rfl

@[simp, grind =]
lemma isUniformAsymptoticallyStable_iff {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {Θset : Set Θ} :
    IsUniformAsymptoticallyStable g Θset ↔ IsUniformLyapunovStable g Θset ∧
      ∃ δ₀ > 0, ∀ η > 0, ∃ K : ℕ, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
        ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ₀ → ∀ k ≥ K,
          √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
            (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < η := Iff.rfl

/-- Uniform asymptotic stability implies uniform Lyapunov stability. -/
theorem IsUniformAsymptoticallyStable.isUniformLyapunovStable
    {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    (h : IsUniformAsymptoticallyStable g Θset) : IsUniformLyapunovStable g Θset := h.1

/-- Uniform asymptotic stability yields convergence to `0` along every trajectory initialized inside
the uniform basin `0 < √(x₀ ⬝ᵥ x₀) < δ₀`. -/
theorem IsUniformAsymptoticallyStable.tendsto_zero {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} (h : IsUniformAsymptoticallyStable g Θset) :
    ∃ δ₀ > 0, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
      ∀ x₀ : Fin n → ℝ, 0 < √(x₀ ⬝ᵥ x₀) → √(x₀ ⬝ᵥ x₀) < δ₀ → Filter.Tendsto
        (fun k ↦ switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)
        Filter.atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hattr⟩ := h.2
  refine ⟨δ₀, hδ₀, fun θ hθ x₀ hx₀_pos hx₀_lt ↦ tendsto_pi_nhds.mpr fun i ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun η hη ↦ ?_)⟩
  obtain ⟨K, hK⟩ := hattr η hη
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.dist_eq, sub_zero, abs_abs]
  exact (abs_le_sqrt_dotProduct _ i).trans_lt (hK θ hθ x₀ hx₀_pos hx₀_lt k hk)

/-- Feedback uniform Lyapunov stability of a switched control system `f` over mode set `Θset`. -/
def IsFeedbackUniformLyapunovStable (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) : Prop :=
  ∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
    IsUniformLyapunovStable (fun th x ↦ f th x (u_fb th x)) Θset

/-- Definitional equality for `IsFeedbackUniformLyapunovStable`. -/
theorem isFeedbackUniformLyapunovStable_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) : IsFeedbackUniformLyapunovStable f Θset =
      (∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
        IsUniformLyapunovStable (fun th x ↦ f th x (u_fb th x)) Θset) := rfl

@[simp, grind =]
lemma isFeedbackUniformLyapunovStable_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} : IsFeedbackUniformLyapunovStable f Θset ↔
      ∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
        IsUniformLyapunovStable (fun th x ↦ f th x (u_fb th x)) Θset := Iff.rfl

/-- Feedback uniform asymptotic stability of a switched control system `f` over mode set `Θset`. -/
def IsFeedbackUniformAsymptoticallyStable (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) : Prop :=
  ∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
    IsUniformAsymptoticallyStable (fun th x ↦ f th x (u_fb th x)) Θset

/-- Definitional equality for `IsFeedbackUniformAsymptoticallyStable`. -/
theorem isFeedbackUniformAsymptoticallyStable_def
    (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ) :
    IsFeedbackUniformAsymptoticallyStable f Θset =
      (∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
        IsUniformAsymptoticallyStable (fun th x ↦ f th x (u_fb th x)) Θset) := rfl

@[simp, grind =]
lemma isFeedbackUniformAsymptoticallyStable_iff
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ} :
    IsFeedbackUniformAsymptoticallyStable f Θset ↔
      ∃ u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ),
        IsUniformAsymptoticallyStable (fun th x ↦ f th x (u_fb th x)) Θset := Iff.rfl

/-- Common control Lyapunov function predicate for `f` over `Θset`. -/
def IsCommonCLF (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (V : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
    ∃ W : (Fin n → ℝ) → ℝ, Continuous W ∧ IsPosDefFun W ∧ (∀ x, 0 ≤ W x) ∧
      ∀ x : Fin n → ℝ, ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x ≤ -W x

/-- Definitional equality for `IsCommonCLF`. -/
theorem isCommonCLF_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (V : (Fin n → ℝ) → ℝ) : IsCommonCLF f Θset V =
      (Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
        ∃ W : (Fin n → ℝ) → ℝ, Continuous W ∧ IsPosDefFun W ∧ (∀ x, 0 ≤ W x) ∧
          ∀ x : Fin n → ℝ, ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x ≤ -W x) := rfl

@[simp, grind =]
lemma isCommonCLF_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {V : (Fin n → ℝ) → ℝ} : IsCommonCLF f Θset V ↔
      Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
        ∃ W : (Fin n → ℝ) → ℝ, Continuous W ∧ IsPosDefFun W ∧ (∀ x, 0 ≤ W x) ∧
          ∀ x : Fin n → ℝ, ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x ≤ -W x := Iff.rfl

/-- Weak common control Lyapunov function predicate requiring `V (f θ x u) - V x < 0` on nonzero
states `x ≠ 0` and all `θ ∈ Θset`. -/
def IsWeakCommonCLF (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (V : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
    ∀ x : Fin n → ℝ, x ≠ 0 → ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x < 0

/-- Definitional equality for `IsWeakCommonCLF`. -/
theorem isWeakCommonCLF_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (V : (Fin n → ℝ) → ℝ) : IsWeakCommonCLF f Θset V =
      (Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
        ∀ x : Fin n → ℝ, x ≠ 0 → ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x < 0) := rfl

@[simp, grind =]
lemma isWeakCommonCLF_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {V : (Fin n → ℝ) → ℝ} : IsWeakCommonCLF f Θset V ↔
      Continuous V ∧ IsRadiallyUnbounded V ∧ IsPosDefFun V ∧ (∀ x, 0 ≤ V x) ∧
        ∀ x : Fin n → ℝ, x ≠ 0 → ∀ θ ∈ Θset, ∃ u : Fin p → ℝ, V (f θ x u) - V x < 0 := Iff.rfl

/-- Every common CLF satisfies the weak strict-decrease condition on nonzero states. -/
theorem IsCommonCLF.isWeakCommonCLF {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} {V : (Fin n → ℝ) → ℝ} (hV : IsCommonCLF f Θset V) :
    IsWeakCommonCLF f Θset V := by
  obtain ⟨hcont, hru, hpd, hnn, W, _, hWpd, _, hdec⟩ := hV
  refine ⟨hcont, hru, hpd, hnn, fun x hx θ hθ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hdec x θ hθ
  exact ⟨u, lt_of_le_of_lt hu (neg_lt_zero.mpr (hWpd.pos hx))⟩

/-- Quadratic common control Lyapunov function predicate for `P.PosDef` via `x ↦ x ⬝ᵥ (P *ᵥ x)`. -/
def IsQuadraticCommonCLF (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ IsCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x))

/-- Definitional equality for `IsQuadraticCommonCLF`. -/
theorem isQuadraticCommonCLF_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (P : Matrix (Fin n) (Fin n) ℝ) : IsQuadraticCommonCLF f Θset P =
      (P.PosDef ∧ IsCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x))) := rfl

@[simp, grind =]
lemma isQuadraticCommonCLF_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {P : Matrix (Fin n) (Fin n) ℝ} : IsQuadraticCommonCLF f Θset P ↔
      P.PosDef ∧ IsCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x)) := Iff.rfl

/-- Weak quadratic common control Lyapunov function predicate for `P.PosDef`. -/
def IsWeakQuadraticCommonCLF (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ IsWeakCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x))

/-- Definitional equality for `IsWeakQuadraticCommonCLF`. -/
theorem isWeakQuadraticCommonCLF_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) (P : Matrix (Fin n) (Fin n) ℝ) : IsWeakQuadraticCommonCLF f Θset P =
      (P.PosDef ∧ IsWeakCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x))) := rfl

@[simp, grind =]
lemma isWeakQuadraticCommonCLF_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} {P : Matrix (Fin n) (Fin n) ℝ} : IsWeakQuadraticCommonCLF f Θset P ↔
      P.PosDef ∧ IsWeakCommonCLF f Θset (fun x ↦ x ⬝ᵥ (P *ᵥ x)) := Iff.rfl

/-- Every quadratic common CLF is a weak quadratic common CLF. -/
theorem IsQuadraticCommonCLF.isWeakQuadraticCommonCLF
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {P : Matrix (Fin n) (Fin n) ℝ} (h : IsQuadraticCommonCLF f Θset P) :
    IsWeakQuadraticCommonCLF f Θset P := ⟨h.1, h.2.isWeakCommonCLF⟩

/-- Any positive-definite matrix `P : Matrix (Fin n) (Fin n) ℝ` defines a continuous, radially
unbounded, positive-definite, and everywhere nonnegative quadratic form `x ↦ x ⬝ᵥ (P *ᵥ x)`. -/
theorem quadForm_posDef_isContinuous_radiallyUnbounded_posDef {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) ∧
      IsRadiallyUnbounded (fun x : Fin n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) ∧
      IsPosDefFun (fun x : Fin n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) ∧
      (∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x)) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) := by fun_prop
  have hpd : IsPosDefFun (fun x : Fin n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) :=
    ⟨by simp, fun x hx ↦ by simpa [star_trivial] using hP.dotProduct_mulVec_pos hx⟩
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x
  refine ⟨hcont, ?_, hpd, hnn⟩
  obtain ⟨a, _, ha, _, hbds⟩ := TauCeti.exists_uniform_quadratic_bounds
    (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  have hnorm_sq : ∀ x : Fin n → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = x ⬝ᵥ x :=
    fun x ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlow : ∀ x : Fin n → ℝ, epsQuadDecay a x ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
    rw [epsQuadDecay_apply, ← hnorm_sq x]
    simpa [Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  rw [isRadiallyUnbounded_vec_iff]
  intro R
  obtain ⟨B, hB⟩ := (isRadiallyUnbounded_vec_iff (epsQuadDecay a)).mp
    (isRadiallyUnbounded_epsQuadDecay ha) R
  exact ⟨B, fun x hx ↦ (hB x hx).trans (hlow x)⟩

private lemma exists_pos_level_of_radiallyUnbounded {V : (Fin n → ℝ) → ℝ}
    (hV_cont : Continuous V) (hV_ru : IsRadiallyUnbounded V) (hV_pd : IsPosDefFun V)
    {ε : ℝ} (hε : 0 < ε) : ∃ c > 0, ∀ x : Fin n → ℝ, V x < c → √(x ⬝ᵥ x) < ε := by
  obtain ⟨B, hB⟩ := (isRadiallyUnbounded_vec_iff V).mp hV_ru 1
  let R : ℝ := max B ε
  let K : Set (Fin n → ℝ) := {x | ε ≤ √(x ⬝ᵥ x) ∧ √(x ⬝ᵥ x) ≤ R}
  by_cases hKne : K.Nonempty
  · obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
      (isCompact_annulus_dotProduct ε R).exists_isMinOn hKne hV_cont.continuousOn
    have hxmin_ne : xmin ≠ 0 := fun h0 ↦ by
      have hle : ε ≤ √(xmin ⬝ᵥ xmin) := hxmin_mem.1
      rw [h0, dotProduct_zero, Real.sqrt_zero] at hle; linarith
    refine ⟨min (V xmin) 1, lt_min (hV_pd.pos hxmin_ne) zero_lt_one, fun x hx ↦ ?_⟩
    by_contra! hge
    by_cases hleR : √(x ⬝ᵥ x) ≤ R
    · have hmin_le : V xmin ≤ V x := hxmin_min ⟨hge, hleR⟩; linarith [min_le_left (V xmin) 1]
    · have h1_le : 1 ≤ V x := hB x ((le_max_left B ε).trans (lt_of_not_ge hleR).le)
      linarith [min_le_right (V xmin) 1]
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    by_contra! hge
    have hgtR : R < √(x ⬝ᵥ x) := by by_contra! hleR; exact hKne ⟨x, hge, hleR⟩
    linarith [hB x ((le_max_left B ε).trans hgtR.le)]

private lemma commonCLF_stability_delta {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {V W : (Fin n → ℝ) → ℝ} (hV_cont : Continuous V) (hV_ru : IsRadiallyUnbounded V)
    (hV_pd : IsPosDefFun V) (hW_pd : IsPosDefFun W)
    (hdec : ∀ x : Fin n → ℝ, ∀ θ ∈ Θset, V (g θ x) - V x ≤ -W x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) →
      ∀ x₀ : Fin n → ℝ, √(x₀ ⬝ᵥ x₀) < δ → ∀ k : ℕ,
        √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k) ⬝ᵥ
          (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 k)) < ε := by
  obtain ⟨c, hc, hc_imp⟩ := exists_pos_level_of_radiallyUnbounded hV_cont hV_ru hV_pd hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hV_cont.continuousAt.preimage_mem_nhds (by rw [hV_pd.zero]; exact Iio_mem_nhds hc))
  refine ⟨δ, hδ_pos, fun θ hθ x₀ hx₀ k ↦ ?_⟩
  have hx₀_dist : dist x₀ 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
    exact fun i ↦ (abs_le_sqrt_dotProduct x₀ i).trans_lt hx₀
  have hVmono : ∀ m : ℕ,
      V (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 m) ≤ V x₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [switchedRollout_succ]
      let xm := switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 m
      have hd := hdec xm (θ m) (hθ m); have hWnn := hW_pd.nonneg xm; linarith
  exact hc_imp _ ((hVmono k).trans_lt (hδ hx₀_dist))

/-- Every autonomous switched system admitting a common CLF (`IsCommonCLF` with no
control inputs) is uniformly asymptotically stable (`IsUniformAsymptoticallyStable`). -/
theorem isUniformAsymptoticallyStable_of_isCommonCLF {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} {V : (Fin n → ℝ) → ℝ}
    (hV : IsCommonCLF (fun th x (_ : Fin 0 → ℝ) ↦ g th x) Θset V) :
    IsUniformAsymptoticallyStable g Θset := by
  obtain ⟨hV_cont, hV_ru, hV_pd, _, W, hW_cont, hW_pd, _, hdec_u⟩ := hV
  have hdec : ∀ x : Fin n → ℝ, ∀ θ ∈ Θset, V (g θ x) - V x ≤ -W x := fun x θ hθ ↦
    (hdec_u x θ hθ).elim fun _ hu ↦ hu
  refine ⟨fun ε hε ↦ (commonCLF_stability_delta hV_cont hV_ru hV_pd hW_pd hdec hε).elim
    fun δ ⟨hδ, h⟩ ↦ ⟨δ, hδ, fun θ hθ x₀ _ hx₀ k ↦ h θ hθ x₀ hx₀ k⟩, ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := commonCLF_stability_delta hV_cont hV_ru hV_pd hW_pd hdec zero_lt_one
  obtain ⟨xmax, _, hxmax⟩ := (isCompact_annulus_dotProduct (n := n) 0 1).exists_isMaxOn
    ⟨0, by simp⟩ hV_cont.continuousOn
  let MV : ℝ := max (V xmax) 0
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun η hη ↦ ?_⟩
  obtain ⟨δη, hδη_pos, hδη⟩ := commonCLF_stability_delta hV_cont hV_ru hV_pd hW_pd hdec hη
  let r₀ : ℝ := min δη 1
  let ann : Set (Fin n → ℝ) := {x | r₀ ≤ √(x ⬝ᵥ x) ∧ √(x ⬝ᵥ x) ≤ 1}
  obtain ⟨wmin, hwmin_pos, hwmin_le⟩ : ∃ wmin > 0, ∀ x ∈ ann, wmin ≤ W x := by
    by_cases hanne : ann.Nonempty
    · obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
        (isCompact_annulus_dotProduct r₀ 1).exists_isMinOn hanne hW_cont.continuousOn
      have hxmin_ne : xmin ≠ 0 := fun h0 ↦ by
        have hle : r₀ ≤ √(xmin ⬝ᵥ xmin) := hxmin_mem.1
        rw [h0, dotProduct_zero, Real.sqrt_zero] at hle; linarith [lt_min hδη_pos zero_lt_one]
      exact ⟨W xmin, hW_pd.pos hxmin_ne, fun x hx ↦ hxmin_min hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hanne⟩
  let K : ℕ := Nat.ceil (MV / wmin) + 1
  refine ⟨K, fun θ hθ x₀ _ hx₀_lt k hk ↦ ?_⟩
  by_contra! hge_eta
  have hVx₀_le : V x₀ ≤ MV :=
    (hxmax ⟨Real.sqrt_nonneg _, (hx₀_lt.trans_le (min_le_right _ _)).le⟩).trans (le_max_left _ _)
  have ht_ge : ∀ t ≤ k,
      r₀ ≤ √((switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 t) ⬝ᵥ
        (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 t)) := fun t ht ↦ by
    by_contra! hlt_r₀
    have hshift := hδη (fun s ↦ θ (t + s)) (fun s ↦ hθ (t + s)) _
      (hlt_r₀.trans_le (min_le_left _ _)) (k - t)
    rw [← switchedRollout_add_auto, Nat.add_sub_cancel' ht] at hshift; linarith
  have hdrop : ∀ m ≤ k,
      V (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 m) ≤
        V x₀ - (m : ℝ) * wmin := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      let xm := switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 m
      have hW_ge : wmin ≤ W xm :=
        hwmin_le xm ⟨ht_ge m hm_le, (hδ₁ θ hθ x₀ (hx₀_lt.trans_le (min_le_left _ _)) m).le⟩
      have hd := hdec xm (θ m) (hθ m); have ihm := ih hm_le
      rw [switchedRollout_succ]
      change V (g (θ m) xm) ≤ V x₀ - ((m + 1 : ℕ) : ℝ) * wmin; push_cast; linarith
  have hVK_nonneg := hV_pd.nonneg (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 K)
  have hVK_le : V (switchedRollout (fun th x (_ : Fin 0 → ℝ) ↦ g th x) θ x₀ 0 K) ≤
      MV - (K : ℝ) * wmin := (hdrop K hk).trans (by linarith)
  have hK_gt : MV / wmin < (K : ℝ) := by
    have hceil : MV / wmin ≤ (Nat.ceil (MV / wmin) : ℝ) := Nat.le_ceil _
    dsimp only [K]; push_cast; linarith
  linarith [(div_lt_iff₀ hwmin_pos).mp hK_gt]

/-- Any controlled switched system admitting a common CLF (`IsCommonCLF`) is feedback
uniformly asymptotically stable (`IsFeedbackUniformAsymptoticallyStable`). -/
theorem isFeedbackUniformAsymptoticallyStable_of_isCommonCLF
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ} {V : (Fin n → ℝ) → ℝ}
    (hV : IsCommonCLF f Θset V) : IsFeedbackUniformAsymptoticallyStable f Θset := by
  classical
  obtain ⟨hV_cont, hV_ru, hV_pd, hV_nn, W, hW_cont, hW_pd, hW_nn, hdec⟩ := hV
  let u_fb : Θ → (Fin n → ℝ) → (Fin p → ℝ) := fun th x ↦
    if hth : th ∈ Θset then Classical.choose (hdec x th hth) else 0
  refine ⟨u_fb, isUniformAsymptoticallyStable_of_isCommonCLF (V := V) ?_⟩
  refine ⟨hV_cont, hV_ru, hV_pd, hV_nn, W, hW_cont, hW_pd, hW_nn, fun x th hth ↦ ⟨0, ?_⟩⟩
  dsimp only [u_fb]; simp only [hth, ↓reduceDIte]; exact Classical.choose_spec (hdec x th hth)

/-- Common `q = 0` generalized DCLF of order `m` across a family `f : Θ → ...` over `Θset`. -/
def IsCommonGeneralizedDCLFZero (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (Θset : Set Θ)
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
    ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
      (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧
      (∀ θ ∈ Θset, ∀ x₀ ∈ X, ∃ ν ∈ feasibleControls (f θ) X U m x₀,
        (∑ j : Fin m, σ j * V (controlMatRollout (f θ) x₀ ν (j.1 + 1))) / m - V x₀ ≤ -α x₀)

/-- Definitional equality for `IsCommonGeneralizedDCLFZero`. -/
theorem isCommonGeneralizedDCLFZero_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) → ℝ) : IsCommonGeneralizedDCLFZero f Θset X U m σ V =
      (Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
        ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
          (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧
          (∀ θ ∈ Θset, ∀ x₀ ∈ X, ∃ ν ∈ feasibleControls (f θ) X U m x₀,
            (∑ j : Fin m, σ j * V (controlMatRollout (f θ) x₀ ν (j.1 + 1))) / m -
              V x₀ ≤ -α x₀)) := rfl

@[simp, grind =]
lemma isCommonGeneralizedDCLFZero_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m : ℕ} {σ : Fin m → ℝ}
    {V : (Fin n → ℝ) → ℝ} : IsCommonGeneralizedDCLFZero f Θset X U m σ V ↔
      Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
        ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
          (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧
          (∀ θ ∈ Θset, ∀ x₀ ∈ X, ∃ ν ∈ feasibleControls (f θ) X U m x₀,
            (∑ j : Fin m, σ j * V (controlMatRollout (f θ) x₀ ν (j.1 + 1))) / m -
              V x₀ ≤ -α x₀) := Iff.rfl

/-- A common `q = 0` generalized DCLF specializes to `IsGeneralizedDCLFZero` for each
`θ ∈ Θset`. -/
theorem IsCommonGeneralizedDCLFZero.isGeneralizedDCLFZero
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m : ℕ} {σ : Fin m → ℝ} {V : (Fin n → ℝ) → ℝ}
    (hV : IsCommonGeneralizedDCLFZero f Θset X U m σ V) {θ : Θ} (hθ : θ ∈ Θset) :
    IsGeneralizedDCLFZero (f θ) X U m σ V := by
  obtain ⟨hVc, hVp, hσ, α, hαc, hαr, hαp, hVα, hdesc⟩ := hV
  rw [isGeneralizedDCLFZero_iff]
  exact ⟨hVc, hVp, hσ, α, hαc, hαr, hαp, hVα, hdesc θ hθ⟩

/-- A family of linear systems `(A θ, B θ)` sharing `m`, `ε`, and ADC weight vector `σ` solving
`IsADCLMISolution` for every `θ ∈ Θset` admits `quadLyapunov` as a common `q = 0` generalized
DCLF. -/
theorem isCommonGeneralizedDCLFZero_of_coupled_isADCLMISolution
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin p) ℝ)
    (Θset : Set Θ) {m : ℕ} {ε : ℝ} {σ : Fin m → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : IsADCWeightVec m σ)
    (hcoupled : ∀ θ ∈ Θset, ∃ K : Matrix (Fin p) (Fin n) ℝ,
      IsADCLMISolution (A θ) (B θ) K m ε σ) :
    IsCommonGeneralizedDCLFZero (fun θ ↦ linearDynamics (A θ) (B θ))
      Θset Set.univ Set.univ m σ quadLyapunov := by
  refine ⟨continuous_quadLyapunov, isPosDefFun_quadLyapunov, hσ, epsQuadDecay ε,
    continuous_epsQuadDecay ε, isRadiallyUnbounded_epsQuadDecay hε0,
    isPosDefFun_epsQuadDecay hε0, quadLyapunov_sub_epsQuadDecay_nonneg hε1.le,
    fun θ hθ x₀ _ ↦ ?_⟩
  obtain ⟨K, hsol⟩ := hcoupled θ hθ
  have hnonneg := hsol.2.2.2.2.1.dotProduct_mulVec_nonneg x₀
  rw [star_trivial, dotProduct_adcLMI_eq] at hnonneg
  refine ⟨feedbackControlMat (A θ) (B θ) K m x₀, by simp, ?_⟩
  have hsum : (∑ j : Fin m, σ j * quadLyapunov (controlMatRollout (linearDynamics (A θ) (B θ)) x₀
        (feedbackControlMat (A θ) (B θ) K m x₀) (j.1 + 1))) =
      ∑ j : Fin m, σ j * ((((A θ + B θ * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
        (((A θ + B θ * K) ^ (j.1 + 1)) *ᵥ x₀)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [controlMatRollout_linearDynamics_feedback (A θ) (B θ) K m x₀ (by omega),
        quadLyapunov_apply]
  rw [hsum, quadLyapunov_apply, epsQuadDecay_apply]; linarith

/-- Arbitrary-switching `q = 0` generalized DCLF condition at quadratic decay rate `ε`. -/
def IsSwitchedGeneralizedDCLFZero (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) (m : ℕ) (σ : Fin m → ℝ) (ε : ℝ) (V : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧ 0 < ε ∧
    (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - epsQuadDecay ε x₀) ∧
    ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) → ∀ x₀ : Fin n → ℝ,
      ∃ ν : Matrix (Fin p) (Fin m) ℝ,
        (∑ j : Fin m, σ j * V (switchedRollout f θ x₀
          (fun k ↦ if hk : k < m then controlMatCol ν ⟨k, hk⟩ else 0) (j.1 + 1))) / m -
            V x₀ ≤ -epsQuadDecay ε x₀

/-- Definitional equality for `IsSwitchedGeneralizedDCLFZero`. -/
theorem isSwitchedGeneralizedDCLFZero_def (f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (Θset : Set Θ) (m : ℕ) (σ : Fin m → ℝ) (ε : ℝ) (V : (Fin n → ℝ) → ℝ) :
    IsSwitchedGeneralizedDCLFZero f Θset m σ ε V =
      (Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧ 0 < ε ∧
        (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - epsQuadDecay ε x₀) ∧
        ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) → ∀ x₀ : Fin n → ℝ,
          ∃ ν : Matrix (Fin p) (Fin m) ℝ,
            (∑ j : Fin m, σ j * V (switchedRollout f θ x₀
              (fun k ↦ if hk : k < m then controlMatCol ν ⟨k, hk⟩ else 0) (j.1 + 1))) / m -
                V x₀ ≤ -epsQuadDecay ε x₀) := rfl

@[simp, grind =]
lemma isSwitchedGeneralizedDCLFZero_iff {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {Θset : Set Θ} {m : ℕ} {σ : Fin m → ℝ} {ε : ℝ} {V : (Fin n → ℝ) → ℝ} :
    IsSwitchedGeneralizedDCLFZero f Θset m σ ε V ↔
      Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧ 0 < ε ∧
        (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - epsQuadDecay ε x₀) ∧
        ∀ (θ : ℕ → Θ), (∀ k, θ k ∈ Θset) → ∀ x₀ : Fin n → ℝ,
          ∃ ν : Matrix (Fin p) (Fin m) ℝ,
            (∑ j : Fin m, σ j * V (switchedRollout f θ x₀
              (fun k ↦ if hk : k < m then controlMatCol ν ⟨k, hk⟩ else 0) (j.1 + 1))) / m -
                V x₀ ≤ -epsQuadDecay ε x₀ := Iff.rfl

/-- An arbitrary-switching generalized DCLF restricts via constant switching signals to a
common `q = 0` generalized DCLF on `Set.univ`. -/
theorem IsSwitchedGeneralizedDCLFZero.isCommonGeneralizedDCLFZero
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {m : ℕ} {σ : Fin m → ℝ} {ε : ℝ} {V : (Fin n → ℝ) → ℝ}
    (h : IsSwitchedGeneralizedDCLFZero f Θset m σ ε V) :
    IsCommonGeneralizedDCLFZero f Θset Set.univ Set.univ m σ V := by
  obtain ⟨hVc, hVp, hσ, hε, hVα, hsw⟩ := h
  refine ⟨hVc, hVp, hσ, epsQuadDecay ε, continuous_epsQuadDecay ε,
    isRadiallyUnbounded_epsQuadDecay hε, isPosDefFun_epsQuadDecay hε, hVα, fun θ hθ x₀ _ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := hsw (fun _ ↦ θ) (fun _ ↦ hθ) x₀
  exact ⟨ν, by simp, by simpa only [switchedRollout_def, controlMatRollout_def] using hν⟩

/-- From an arbitrary-switching generalized DCLF, every switching signal and initial state admit
a step index `l : Fin m` achieving one-shot descent `V (x^{l+1}) - V x₀ ≤ -epsQuadDecay ε x₀`. -/
theorem IsSwitchedGeneralizedDCLFZero.exists_descentIndex
    {f : Θ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {Θset : Set Θ}
    {m : ℕ} {σ : Fin m → ℝ} {ε : ℝ} {V : (Fin n → ℝ) → ℝ}
    (h : IsSwitchedGeneralizedDCLFZero f Θset m σ ε V)
    {θ : ℕ → Θ} (hθ : ∀ k, θ k ∈ Θset) (x₀ : Fin n → ℝ) :
    ∃ ν : Matrix (Fin p) (Fin m) ℝ, ∃ l : Fin m,
      V (switchedRollout f θ x₀
        (fun k ↦ if hk : k < m then controlMatCol ν ⟨k, hk⟩ else 0) (l.1 + 1)) -
        V x₀ ≤ -epsQuadDecay ε x₀ := by
  obtain ⟨_, _, hσ, _, hVα, hsw⟩ := h
  obtain ⟨ν, hν⟩ := hsw θ hθ x₀
  obtain ⟨l, hl⟩ := exists_descentIndex_of_adc hσ.pos hσ (hVα x₀) hν
  exact ⟨ν, l, hl⟩

end SwitchedDefinitions

/-! ### Planar switched linear system and nonexistence of quadratic common CLFs -/

section SwitchedSystemAndNoQuadraticCLF

/-- Mode index set `{-1, 1} ⊆ ℝ` for the planar switched linear system. -/
def switchedThetaSet : Set ℝ := {-1, 1}

/-- Definitional equality for `switchedThetaSet`. -/
theorem switchedThetaSet_def : switchedThetaSet = {-1, 1} := rfl

@[simp, grind =]
lemma mem_switchedThetaSet_iff {θ : ℝ} : θ ∈ switchedThetaSet ↔ θ = -1 ∨ θ = 1 :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- State matrix `A_θ(h, α) = I + θ * h * [[0, 1], [-(1 + α), 0]]` for the planar switched linear
system. -/
def switchedSysA (h α θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then θ * h
    else if i = 1 ∧ j = 0 then -(1 + α) * (θ * h)
    else 0

/-- Definitional equality for `switchedSysA`. -/
theorem switchedSysA_def (h α θ : ℝ) :
    switchedSysA h α θ = Matrix.of fun i j ↦
      if i = j then 1
      else if i = 0 ∧ j = 1 then θ * h
      else if i = 1 ∧ j = 0 then -(1 + α) * (θ * h)
      else 0 := rfl

@[simp, grind =]
lemma switchedSysA_apply (h α θ : ℝ) (i j : Fin 2) :
    switchedSysA h α θ i j =
      if i = j then 1
      else if i = 0 ∧ j = 1 then θ * h
      else if i = 1 ∧ j = 0 then -(1 + α) * (θ * h)
      else 0 := rfl

/-- Input matrix `B(h) = [[0], [h]]` for the planar switched linear system. -/
def switchedSysB (h : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else h

/-- Definitional equality for `switchedSysB`. -/
theorem switchedSysB_def (h : ℝ) :
    switchedSysB h = Matrix.of fun i _ ↦ if i = 0 then 0 else h := rfl

@[simp, grind =]
lemma switchedSysB_apply (h : ℝ) (i : Fin 2) (j : Fin 1) :
    switchedSysB h i j = if i = 0 then 0 else h := rfl

/-- Controlled transition map `(θ, x, u) ↦ A_θ(h, α) *ᵥ x + B(h) *ᵥ u` for the planar switched
linear system. -/
def switchedLinearDynamics (h α θ : ℝ) : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
  linearDynamics (switchedSysA h α θ) (switchedSysB h)

/-- Definitional equality for `switchedLinearDynamics`. -/
theorem switchedLinearDynamics_def (h α θ : ℝ) :
    switchedLinearDynamics h α θ = linearDynamics (switchedSysA h α θ) (switchedSysB h) := rfl

@[simp, grind =]
lemma switchedLinearDynamics_apply (h α θ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    switchedLinearDynamics h α θ x u = switchedSysA h α θ *ᵥ x + switchedSysB h *ᵥ u := rfl

private lemma switchedLinearDynamics_zero (h α θ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    switchedLinearDynamics h α θ x u 0 = x 0 + θ * h * x 1 := by
  simp only [switchedLinearDynamics_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, switchedSysA_apply, switchedSysB_apply]
  norm_num

private lemma switchedLinearDynamics_one (h α θ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    switchedLinearDynamics h α θ x u 1 = -(1 + α) * (θ * h) * x 0 + x 1 + h * u 0 := by
  simp only [switchedLinearDynamics_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, switchedSysA_apply, switchedSysB_apply]
  norm_num

/-- For arbitrary step size `h : ℝ`, parameter `α : ℝ`, and `2 × 2` matrix `P` whose quadratic
form is strictly positive on nonzero vectors, there is no common strict decrease across both modes
`θ ∈ {-1, 1}` of `switchedLinearDynamics h α`. -/
theorem no_quadratic_common_clf_switchedSys_general (h α : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) :
    ¬ ∀ x : Fin 2 → ℝ, x ≠ 0 → ∀ θ ∈ switchedThetaSet, ∃ u : Fin 1 → ℝ,
      (switchedLinearDynamics h α θ x u) ⬝ᵥ
        (P *ᵥ (switchedLinearDynamics h α θ x u)) - x ⬝ᵥ (P *ᵥ x) < 0 := by
  intro hall
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have he₁ : e₁ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [e₁] using congr_fun h0 (1 : Fin 2))
  have hP11 : 0 < P 1 1 := by
    simpa [e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hP e₁ he₁
  let y : Fin 2 → ℝ := ![-(P 1 1), (P 0 1 + P 1 0) / 2]
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hy0 := congr_fun h0 (0 : Fin 2)
    simp only [y, Matrix.cons_val_zero, Pi.zero_apply] at hy0; linarith
  obtain ⟨u₁, hu₁⟩ := hall y hy_ne 1 (by simp)
  obtain ⟨um1, hum1⟩ := hall y hy_ne (-1) (by simp)
  let x₁ := switchedLinearDynamics h α 1 y u₁
  let xm1 := switchedLinearDynamics h α (-1) y um1
  have hPnn : ∀ z : Fin 2 → ℝ, 0 ≤ z ⬝ᵥ (P *ᵥ z) := fun z ↦
    if hz : z = 0 then by simp [hz] else (hP z hz).le
  have hid : (x₁ ⬝ᵥ (P *ᵥ x₁) - y ⬝ᵥ (P *ᵥ y)) + (xm1 ⬝ᵥ (P *ᵥ xm1) - y ⬝ᵥ (P *ᵥ y)) =
      (x₁ - y) ⬝ᵥ (P *ᵥ (x₁ - y)) + (xm1 - y) ⬝ᵥ (P *ᵥ (xm1 - y)) := by
    simp only [x₁, xm1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply,
      switchedLinearDynamics_zero, switchedLinearDynamics_one, y, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hnonneg : 0 ≤ (x₁ ⬝ᵥ (P *ᵥ x₁) - y ⬝ᵥ (P *ᵥ y)) +
      (xm1 ⬝ᵥ (P *ᵥ xm1) - y ⬝ᵥ (P *ᵥ y)) :=
    hid ▸ add_nonneg (hPnn (x₁ - y)) (hPnn (xm1 - y))
  linarith

/-- For any `h : ℝ` and `α = 1 / 2`, no positive-definite matrix `P` defines a weak common CLF
for `switchedLinearDynamics h (1 / 2)` over `switchedThetaSet`. -/
theorem no_weakQuadraticCommonCLF_switchedSys (h : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) :
    ¬ IsWeakCommonCLF (switchedLinearDynamics h (1 / 2)) switchedThetaSet
      (fun x ↦ x ⬝ᵥ (P *ᵥ x)) := fun hweak ↦
  no_quadratic_common_clf_switchedSys_general h (1 / 2) P
    (fun x hx ↦ by simpa [star_trivial] using hP.dotProduct_mulVec_pos hx) hweak.2.2.2.2

/-- For any `h : ℝ` and `α = 1 / 2`, no matrix `P` satisfies `IsQuadraticCommonCLF` for
`switchedLinearDynamics h (1 / 2)` over `switchedThetaSet`. -/
theorem no_quadraticCommonCLF_switchedSys (h : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsQuadraticCommonCLF (switchedLinearDynamics h (1 / 2)) switchedThetaSet P := fun hq ↦
  no_weakQuadraticCommonCLF_switchedSys h P hq.1 hq.isWeakQuadraticCommonCLF.2

end SwitchedSystemAndNoQuadraticCLF

/-! ### Coupled LMI, printed-weights discrepancy, and arbitrary-switching g-DCLFs -/

section CoupledLMIAndArbitrarySwitching

/-- Stabilizing state-feedback gain `K₁ = [-5.4017, -7.0985]` for mode `θ = 1` at `h = 0.1`,
`α = 0.5`. -/
noncomputable def ex4K1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![-54017 / 10000, -70985 / 10000]

/-- Definitional equality for `ex4K1`. -/
theorem ex4K1_def : ex4K1 = Matrix.of fun _ ↦ ![-54017 / 10000, -70985 / 10000] := rfl

@[simp, grind =]
lemma ex4K1_apply (i : Fin 1) (j : Fin 2) :
    ex4K1 i j = (![-54017 / 10000, -70985 / 10000] : Fin 2 → ℝ) j := rfl

/-- Stabilizing state-feedback gain `K_{-1} = [5.4017, -7.0985]` for mode `θ = -1` at `h = 0.1`,
`α = 0.5`. -/
noncomputable def ex4Km1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![54017 / 10000, -70985 / 10000]

/-- Definitional equality for `ex4Km1`. -/
theorem ex4Km1_def : ex4Km1 = Matrix.of fun _ ↦ ![54017 / 10000, -70985 / 10000] := rfl

@[simp, grind =]
lemma ex4Km1_apply (i : Fin 1) (j : Fin 2) :
    ex4Km1 i j = (![54017 / 10000, -70985 / 10000] : Fin 2 → ℝ) j := rfl

/-- The 10 numerical weights as literally printed in Section 4 (`[0.0644, ..., 0.5447]`). -/
noncomputable def ex4PrintedWeights : Fin 10 → ℝ :=
  ![644 / 10000, 570 / 10000, 589 / 10000, 655 / 10000, 775 / 10000,
    959 / 10000, 1227 / 10000, 1646 / 10000, 2488 / 10000, 5447 / 10000]

/-- Definitional equality for `ex4PrintedWeights`. -/
theorem ex4PrintedWeights_def :
    ex4PrintedWeights =
      ![644 / 10000, 570 / 10000, 589 / 10000, 655 / 10000, 775 / 10000,
        959 / 10000, 1227 / 10000, 1646 / 10000, 2488 / 10000, 5447 / 10000] := rfl

@[simp, grind =]
lemma ex4PrintedWeights_apply (j : Fin 10) :
    ex4PrintedWeights j =
      (![644 / 10000, 570 / 10000, 589 / 10000, 655 / 10000, 775 / 10000,
        959 / 10000, 1227 / 10000, 1646 / 10000, 2488 / 10000, 5447 / 10000] : Fin 10 → ℝ) j :=
  rfl

/-- Rescaled ADC weight vector `10 • ex4PrintedWeights`, restoring the average-weight bound
`1 ≤ (∑ j, σ j) / 10` (`trace(Λ) = 3 ≥ 2`). -/
noncomputable def ex4ScaledWeights : Fin 10 → ℝ := (10 : ℝ) • ex4PrintedWeights

/-- Definitional equality for `ex4ScaledWeights`. -/
theorem ex4ScaledWeights_def : ex4ScaledWeights = (10 : ℝ) • ex4PrintedWeights := rfl

@[simp, grind =]
lemma ex4ScaledWeights_apply (j : Fin 10) :
    ex4ScaledWeights j = 10 * ex4PrintedWeights j := rfl

private lemma sum_fin_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h : (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [h]; abel

private def ex4WeightNat : ℕ → ℤ
  | 0 => 644 | 1 => 570 | 2 => 589 | 3 => 655 | 4 => 775
  | 5 => 959 | 6 => 1227 | 7 => 1646 | 8 => 2488 | 9 => 5447 | _ => 0

private lemma ex4PrintedWeights_eq_int (j : Fin 10) :
    ex4PrintedWeights j = (ex4WeightNat j.1 : ℝ) / 10000 := by
  fin_cases j <;> simp [ex4PrintedWeights_apply, ex4WeightNat]

private def tupleMul2 (A B : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def tupleToMatR (A : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (A.1 : ℝ) else (A.2.1 : ℝ))
    else (if j = 0 then (A.2.2.1 : ℝ) else (A.2.2.2 : ℝ))

private lemma tupleToMatR_mul (A B : ℤ × ℤ × ℤ × ℤ) :
    tupleToMatR (tupleMul2 A B) = tupleToMatR A * tupleToMatR B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tupleToMatR, tupleMul2, Matrix.mul_apply, Fin.sum_univ_two]

private def ex4M1Int : ℤ × ℤ × ℤ × ℤ := (100000, 10000, -69017, 29015)

private def ex4M1PowTuple : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 1)
  | k + 1 => tupleMul2 ex4M1Int (ex4M1PowTuple k)

private noncomputable def ex4M1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  switchedSysA (1 / 10) (1 / 2) 1 + switchedSysB (1 / 10) * ex4K1

private noncomputable def ex4Mm1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  switchedSysA (1 / 10) (1 / 2) (-1) + switchedSysB (1 / 10) * ex4Km1

private def ex4FlipMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

private lemma ex4FlipMat_mul_self : ex4FlipMat * ex4FlipMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4FlipMat, Matrix.mul_apply]

private lemma ex4FlipMat_isSymm : ex4FlipMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4FlipMat]

private lemma ex4Mm1Mat_eq_conj : ex4Mm1Mat = ex4FlipMat * ex4M1Mat * ex4FlipMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4Mm1Mat, ex4M1Mat, ex4FlipMat, switchedSysA_apply, switchedSysB_apply,
      ex4K1_apply, ex4Km1_apply, Matrix.mul_apply]
  norm_num

private lemma ex4Mm1Mat_pow_eq_conj (k : ℕ) :
    ex4Mm1Mat ^ k = ex4FlipMat * (ex4M1Mat ^ k) * ex4FlipMat := by
  induction k with
  | zero => simp [ex4FlipMat_mul_self]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih, ex4Mm1Mat_eq_conj]
    calc (ex4FlipMat * ex4M1Mat * ex4FlipMat) * (ex4FlipMat * ex4M1Mat ^ k * ex4FlipMat)
        = ex4FlipMat * ex4M1Mat * (ex4FlipMat * ex4FlipMat) * ex4M1Mat ^ k * ex4FlipMat := by
          simp only [Matrix.mul_assoc]
      _ = ex4FlipMat * (ex4M1Mat * ex4M1Mat ^ k) * ex4FlipMat := by
          rw [ex4FlipMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma ex4M1Mat_eq_tuple :
    ex4M1Mat = ((100000 : ℝ)⁻¹) • tupleToMatR ex4M1Int := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4M1Mat, switchedSysA_apply, switchedSysB_apply, ex4K1_apply,
      tupleToMatR, ex4M1Int, Matrix.mul_apply] <;>
    norm_num

private lemma ex4M1Mat_pow_eq_tuple (k : ℕ) :
    ex4M1Mat ^ k = ((100000 : ℝ) ^ k)⁻¹ • tupleToMatR (ex4M1PowTuple k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [ex4M1PowTuple, tupleToMatR]
  | succ k ih =>
    rw [pow_succ', ih, ex4M1Mat_eq_tuple, ex4M1PowTuple, tupleToMatR_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', mul_inv]

/-- The closed-loop matrix at `h = 1 / 10`, `α = 1 / 2`, `θ = 1` with gain `ex4K1` is
Schur stable. -/
theorem ex4_isSchurStable_pos :
    (switchedSysA (1 / 10) (1 / 2) 1 + switchedSysB (1 / 10) * ex4K1).IsSchurStable := by
  change ex4M1Mat.IsSchurStable
  have hrow0 : |((ex4M1PowTuple 3).1)| + |((ex4M1PowTuple 3).2.1)| ≤ 99 * 10 ^ 13 := by decide
  have hrow1 : |((ex4M1PowTuple 3).2.2.1)| + |((ex4M1PowTuple 3).2.2.2)| ≤ 99 * 10 ^ 13 := by
    decide
  refine isSchurStable_of_linftyOpNorm_pow_lt_one (d := 3) (r := 99 / 100)
    (by omega) (by norm_num) fun i ↦ ?_
  rw [ex4M1Mat_pow_eq_tuple 3, Fin.sum_univ_two]
  have hinv : (0 : ℝ) ≤ ((100000 : ℝ) ^ 3)⁻¹ := by positivity
  have hscale : ((100000 : ℝ) ^ 3)⁻¹ * (99 * 10 ^ 13) = 99 / 100 := by norm_num
  fin_cases i
  · change |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 0 0| +
        |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 0 1| ≤ 99 / 100
    have hrow : (|(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 0 0| +
        |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 0 1|) =
        ((100000 : ℝ) ^ 3)⁻¹ * (|(ex4M1PowTuple 3).1| + |(ex4M1PowTuple 3).2.1|) := by
      simp [tupleToMatR, abs_mul, abs_of_nonneg hinv]; ring
    rw [hrow]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hrow0) hinv).trans_eq hscale
  · change |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 1 0| +
        |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 1 1| ≤ 99 / 100
    have hrow : (|(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 1 0| +
        |(((100000 : ℝ) ^ 3)⁻¹ • tupleToMatR (ex4M1PowTuple 3)) 1 1|) =
        ((100000 : ℝ) ^ 3)⁻¹ * (|(ex4M1PowTuple 3).2.2.1| + |(ex4M1PowTuple 3).2.2.2|) := by
      simp [tupleToMatR, abs_mul, abs_of_nonneg hinv]; ring
    rw [hrow]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hrow1) hinv).trans_eq hscale

/-- The closed-loop matrix at `h = 1 / 10`, `α = 1 / 2`, `θ = -1` with gain `ex4Km1` is
Schur stable. -/
theorem ex4_isSchurStable_neg :
    (switchedSysA (1 / 10) (1 / 2) (-1) + switchedSysB (1 / 10) * ex4Km1).IsSchurStable := by
  change ex4Mm1Mat.IsSchurStable
  rw [Matrix.isSchurStable_iff]
  have hpos := Matrix.isSchurStable_iff.mp ex4_isSchurStable_pos
  change Filter.Tendsto (fun k : ℕ ↦ ex4M1Mat ^ k) Filter.atTop (𝓝 0) at hpos
  have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ex4FlipMat * M * ex4FlipMat := by
    fun_prop
  simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul, ← ex4Mm1Mat_pow_eq_conj]
    using (hcont.tendsto 0).comp hpos

/-- Sum of the 10 printed weights `ex4PrintedWeights` equals `3 / 2`. -/
theorem ex4PrintedWeights_sum_eq : ∑ j : Fin 10, ex4PrintedWeights j = 3 / 2 := by
  rw [sum_fin_ten]
  simp only [ex4PrintedWeights_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The printed weights `ex4PrintedWeights` fail the average-weight lower bound
`1 ≤ (∑ j, σ j) / 10` of `IsADCWeightVec`. -/
theorem ex4PrintedWeights_not_isADCWeightVec : ¬ IsADCWeightVec 10 ex4PrintedWeights := by
  intro h; have hsum := h.sum_ge; rw [ex4PrintedWeights_sum_eq] at hsum; norm_num at hsum

/-- The block-diagonal matrix `adcWeightBlockMatrix 2 10 ex4PrintedWeights` has trace
`3 / 10 < 2`. -/
theorem ex4PrintedWeights_trace_lt :
    (adcWeightBlockMatrix 2 10 ex4PrintedWeights).trace = 3 / 10 ∧
      (adcWeightBlockMatrix 2 10 ex4PrintedWeights).trace < 2 := by
  have htr : (adcWeightBlockMatrix 2 10 ex4PrintedWeights).trace = 3 / 10 := by
    rw [trace_adcWeightBlockMatrix, ex4PrintedWeights_sum_eq]; norm_num
  exact ⟨htr, by linarith⟩

/-- For every `θ` and `ε`, the printed weights `ex4PrintedWeights` do not solve
`IsADCLMISolution` with `ex4K1`. -/
theorem ex4PrintedWeights_not_isADCLMISolution (θ ε : ℝ) :
    ¬ IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) θ) (switchedSysB (1 / 10))
      ex4K1 10 ε ex4PrintedWeights := fun h ↦
  ex4PrintedWeights_not_isADCWeightVec h.isADCWeightVec

/-- For every `θ` and `ε`, the printed weights `ex4PrintedWeights` do not solve
`IsADCLMISolution` with `ex4Km1`. -/
theorem ex4PrintedWeights_not_isADCLMISolution_neg (θ ε : ℝ) :
    ¬ IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) θ) (switchedSysB (1 / 10))
      ex4Km1 10 ε ex4PrintedWeights := fun h ↦
  ex4PrintedWeights_not_isADCWeightVec h.isADCWeightVec

/-- The rescaled weights `ex4ScaledWeights` form a valid `IsADCWeightVec`. -/
theorem ex4ScaledWeights_isADCWeightVec : IsADCWeightVec 10 ex4ScaledWeights := by
  refine ⟨by omega, fun j ↦ ?_, ?_⟩
  · rw [ex4ScaledWeights_apply, ex4PrintedWeights_eq_int j]
    have hnn : (0 : ℤ) ≤ ex4WeightNat j.1 := by fin_cases j <;> decide
    have hnnR : (0 : ℝ) ≤ ex4WeightNat j.1 := by exact_mod_cast hnn
    positivity
  · have hsum : ∑ j : Fin 10, ex4ScaledWeights j = 15 := by
      have heq : ∑ j : Fin 10, ex4ScaledWeights j = 10 * ∑ j : Fin 10, ex4PrintedWeights j := by
        simp_rw [ex4ScaledWeights_apply, Finset.mul_sum]
      rw [heq, ex4PrintedWeights_sum_eq]; norm_num
    rw [hsum]; norm_num

private def ex4GramEntries (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.1 * t.1 + t.2.2.1 * t.2.2.1,
   t.1 * t.2.1 + t.2.2.1 * t.2.2.2,
   t.2.1 * t.2.1 + t.2.2.2 * t.2.2.2)

private lemma ex4GramEntries_eq (t : ℤ × ℤ × ℤ × ℤ) :
    let G := (tupleToMatR t)ᵀ * tupleToMatR t
    G 0 0 = ((ex4GramEntries t).1 : ℝ) ∧
      G 0 1 = ((ex4GramEntries t).2.1 : ℝ) ∧
      G 1 1 = ((ex4GramEntries t).2.2 : ℝ) := by
  dsimp only [ex4GramEntries]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tupleToMatR, Matrix.mul_apply, Fin.sum_univ_two]

private def ex4GramAcc : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | k + 1 =>
    let acc := ex4GramAcc k
    let c := ex4WeightNat k * (10 : ℤ) ^ (10 * (9 - k))
    let g := ex4GramEntries (ex4M1PowTuple (k + 1))
    (acc.1 + c * g.1, acc.2.1 + c * g.2.1, acc.2.2 + c * g.2.2)

private lemma ex4GramAcc_sum_eq (r c : Fin 2) (S : ℤ)
    (hEntry : ∀ t : ℤ × ℤ × ℤ × ℤ, ((tupleToMatR t)ᵀ * tupleToMatR t) r c =
      ((if r = 0 then (if c = 0 then (ex4GramEntries t).1 else (ex4GramEntries t).2.1)
        else (ex4GramEntries t).2.2) : ℝ))
    (hS : S = if r = 0 then (if c = 0 then (ex4GramAcc 10).1 else (ex4GramAcc 10).2.1)
      else (ex4GramAcc 10).2.2) :
    (∑ j : Fin 10, (ex4WeightNat j.1 * (10 : ℤ) ^ (10 * (9 - j.1)) : ℤ) *
        (((tupleToMatR (ex4M1PowTuple (j.1 + 1)))ᵀ *
          tupleToMatR (ex4M1PowTuple (j.1 + 1))) r c)) = (S : ℝ) := by
  have hrange : ∀ k : ℕ, (∑ j ∈ Finset.range k, (ex4WeightNat j * (10 : ℤ) ^ (10 * (9 - j)) : ℤ) *
        (((tupleToMatR (ex4M1PowTuple (j + 1)))ᵀ *
          tupleToMatR (ex4M1PowTuple (j + 1))) r c)) =
      ((if r = 0 then (if c = 0 then (ex4GramAcc k).1 else (ex4GramAcc k).2.1)
        else (ex4GramAcc k).2.2) : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [ex4GramAcc]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hEntry]
      fin_cases r <;> fin_cases c <;> (dsimp only [ex4GramAcc]; push_cast; ring)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ex4WeightNat j * (10 : ℤ) ^ (10 * (9 - j)) : ℤ) *
      (((tupleToMatR (ex4M1PowTuple (j + 1)))ᵀ * tupleToMatR (ex4M1PowTuple (j + 1))) r c)) 10,
    hS, hrange 10]
  split_ifs <;> rfl

private noncomputable def ex4LMIMat (θ : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  -((stackedClosedLoopPow (switchedSysA (1 / 10) (1 / 2) θ) (switchedSysB (1 / 10)) K 10)ᵀ *
      adcWeightBlockMatrix 2 10 ex4ScaledWeights *
      stackedClosedLoopPow (switchedSysA (1 / 10) (1 / 2) θ) (switchedSysB (1 / 10)) K 10) +
    1 - ε • 1

private lemma ex4LMIMat_isSymm (θ : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (ε : ℝ) :
    (ex4LMIMat θ K ε).IsSymm := by
  refine ((Matrix.IsSymm.neg ?_).add Matrix.isSymm_one).sub (Matrix.isSymm_one.smul _)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_adcWeightBlockMatrix 2 10 ex4ScaledWeights).eq, Matrix.mul_assoc]

private lemma isADCLMISolution_of_le {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε ε' : ℝ}
    {σ : Fin m → ℝ} (hsol : IsADCLMISolution A B K m ε σ) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsADCLMISolution A B K m ε' σ := by
  refine ⟨hsol.1, hε', lt_of_le_of_lt hle hsol.2.2.1, hsol.2.2.2.1, ?_, hsol.2.2.2.2.2.1,
    hsol.2.2.2.2.2.2⟩
  have heq : -((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
        stackedClosedLoopPow A B K m) + 1 - ε' • 1 =
      (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
          stackedClosedLoopPow A B K m) + 1 - ε • 1) + (ε - ε') • 1 := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; ring
  exact heq ▸ hsol.2.2.2.2.1.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle))

private lemma ex4LMI_entry_eq (r c : Fin 2) (S : ℤ)
    (hS : (∑ j : Fin 10, (ex4WeightNat j.1 * (10 : ℤ) ^ (10 * (9 - j.1)) : ℤ) *
        (((tupleToMatR (ex4M1PowTuple (j.1 + 1)))ᵀ *
          tupleToMatR (ex4M1PowTuple (j.1 + 1))) r c)) = (S : ℝ)) :
    ex4LMIMat 1 ex4K1 (1 / 30) r c = (30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ *
      ((if r = c then 29 * (10 : ℤ) ^ 104 else 0) - 30 * S : ℤ) := by
  have hL_sum : ex4LMIMat 1 ex4K1 (1 / 30) = (1 - 1 / 30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      ∑ j : Fin 10, (ex4PrintedWeights j) • ((ex4M1Mat ^ (j.1 + 1))ᵀ * (ex4M1Mat ^ (j.1 + 1))) := by
    dsimp only [ex4LMIMat]; rw [transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul]
    simp_rw [show ∀ j : Fin 10, ex4ScaledWeights j / (10 : ℕ) = ex4PrintedWeights j from fun j ↦
      by rw [ex4ScaledWeights_apply]; norm_num]
    change -(∑ j : Fin 10, ex4PrintedWeights j • ((ex4M1Mat ^ (j.1 + 1))ᵀ * ex4M1Mat ^ (j.1 + 1))) +
        1 - (1 / 30 : ℝ) • 1 =
      (1 - 1 / 30 : ℝ) • 1 -
        ∑ j : Fin 10, ex4PrintedWeights j • ((ex4M1Mat ^ (j.1 + 1))ᵀ * ex4M1Mat ^ (j.1 + 1))
    rw [sub_smul, one_smul]; abel
  have hterm : ∀ j : Fin 10,
      (ex4PrintedWeights j • ((ex4M1Mat ^ (j.1 + 1))ᵀ * ex4M1Mat ^ (j.1 + 1))) r c =
        ((10 : ℝ) ^ (104 : ℕ))⁻¹ * ((ex4WeightNat j.1 * (10 : ℤ) ^ (10 * (9 - j.1)) : ℤ) *
          (((tupleToMatR (ex4M1PowTuple (j.1 + 1)))ᵀ *
            tupleToMatR (ex4M1PowTuple (j.1 + 1))) r c)) := fun j ↦ by
    rw [ex4M1Mat_pow_eq_tuple (j.1 + 1), ex4PrintedWeights_eq_int j]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_apply, smul_eq_mul]
    have hexp : (100000 : ℝ) ^ (j.1 + 1) = (10 : ℝ) ^ (5 * (j.1 + 1)) := by
      rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, ← pow_mul]
    have hj_le : j.1 ≤ 9 := Nat.le_of_lt_succ j.2
    have hpow_eq : (10 : ℝ) ^ (104 : ℕ) = (10 : ℝ) ^ 4 * (10 : ℝ) ^ (5 * (j.1 + 1)) *
        (10 : ℝ) ^ (5 * (j.1 + 1)) * (10 : ℝ) ^ (10 * (9 - j.1)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hexp, hpow_eq]; push_cast; field_simp; norm_num; ring
  rw [hL_sum]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, hterm]
  rw [← Finset.mul_sum, hS]
  by_cases hrc : r = c <;> simp only [hrc, ↓reduceIte] <;> push_cast <;> ring

private lemma ex4ScaledWeights_pos_eps_one_thirtieth :
    IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) 1) (switchedSysB (1 / 10))
      ex4K1 10 (1 / 30) ex4ScaledWeights := by
  let L00 : ℤ := 29 * (10 : ℤ) ^ 104 - 30 * (ex4GramAcc 10).1
  let L01 : ℤ := -(30 * (ex4GramAcc 10).2.1)
  let L11 : ℤ := 29 * (10 : ℤ) ^ 104 - 30 * (ex4GramAcc 10).2.2
  have hL00_pos : 0 < L00 := by decide
  have hLdet_nn : 0 ≤ L00 * L11 - L01 ^ 2 := by decide
  have hL00_eq : ex4LMIMat 1 ex4K1 (1 / 30) 0 0 = (30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L00 : ℝ) := by
    simpa [L00] using
      ex4LMI_entry_eq 0 0 _ (ex4GramAcc_sum_eq 0 0 _ (fun t ↦ (ex4GramEntries_eq t).1) rfl)
  have hL01_eq : ex4LMIMat 1 ex4K1 (1 / 30) 0 1 = (30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L01 : ℝ) := by
    simpa [L01] using
      ex4LMI_entry_eq 0 1 _ (ex4GramAcc_sum_eq 0 1 _ (fun t ↦ (ex4GramEntries_eq t).2.1) rfl)
  have hL11_eq : ex4LMIMat 1 ex4K1 (1 / 30) 1 1 = (30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L11 : ℝ) := by
    simpa [L11] using
      ex4LMI_entry_eq 1 1 _ (ex4GramAcc_sum_eq 1 1 _ (fun t ↦ (ex4GramEntries_eq t).2.2) rfl)
  have hc_pos : (0 : ℝ) < (30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ := by positivity
  have h00_pos : 0 < ex4LMIMat 1 ex4K1 (1 / 30) 0 0 :=
    hL00_eq ▸ mul_pos hc_pos (by exact_mod_cast hL00_pos)
  have hdet_nn : 0 ≤ ex4LMIMat 1 ex4K1 (1 / 30) 0 0 * ex4LMIMat 1 ex4K1 (1 / 30) 1 1 -
      ex4LMIMat 1 ex4K1 (1 / 30) 0 1 ^ 2 := by
    rw [hL00_eq, hL01_eq, hL11_eq, show ((30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L00 : ℝ)) *
        ((30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L11 : ℝ)) -
        ((30 * (10 : ℝ) ^ (104 : ℕ))⁻¹ * (L01 : ℝ)) ^ 2 =
      ((30 * (10 : ℝ) ^ (104 : ℕ))⁻¹) ^ 2 * ((L00 * L11 - L01 ^ 2 : ℤ) : ℝ) by push_cast; ring]
    exact mul_nonneg (sq_nonneg _) (by exact_mod_cast hLdet_nn)
  have hσ := ex4ScaledWeights_isADCWeightVec
  exact ⟨hσ.pos, by norm_num, by norm_num, hσ.nonneg,
    posSemidef_finTwo_of_minors (ex4LMIMat_isSymm 1 ex4K1 (1 / 30)) h00_pos hdet_nn,
    posSemidef_adcWeightBlockMatrix_of_nonneg hσ.nonneg, hσ.2.2⟩

private lemma ex4ScaledWeights_neg_eps_one_thirtieth :
    IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) (-1)) (switchedSysB (1 / 10))
      ex4Km1 10 (1 / 30) ex4ScaledWeights := by
  have hpos := ex4ScaledWeights_pos_eps_one_thirtieth
  have hσ := ex4ScaledWeights_isADCWeightVec
  refine ⟨hσ.pos, by norm_num, by norm_num, hσ.nonneg, ?_,
    posSemidef_adcWeightBlockMatrix_of_nonneg hσ.nonneg, hσ.2.2⟩
  change (ex4LMIMat (-1) ex4Km1 (1 / 30)).PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (ex4LMIMat_isSymm (-1) ex4Km1 (1 / 30))) fun x ↦ ?_
  rw [star_trivial]
  have hnorm_flip : (ex4FlipMat *ᵥ x) ⬝ᵥ (ex4FlipMat *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ex4FlipMat_isSymm.eq,
      Matrix.mulVec_mulVec, ex4FlipMat_mul_self, Matrix.one_mulVec]
  have hpow_flip : ∀ j : Fin 10, (ex4Mm1Mat ^ (j.1 + 1) *ᵥ x) ⬝ᵥ (ex4Mm1Mat ^ (j.1 + 1) *ᵥ x) =
      (ex4M1Mat ^ (j.1 + 1) *ᵥ (ex4FlipMat *ᵥ x)) ⬝ᵥ
        (ex4M1Mat ^ (j.1 + 1) *ᵥ (ex4FlipMat *ᵥ x)) := fun j ↦ by
    rw [ex4Mm1Mat_pow_eq_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ex4FlipMat_isSymm.eq, Matrix.mulVec_mulVec, ex4FlipMat_mul_self,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hdot_eq : x ⬝ᵥ (ex4LMIMat (-1) ex4Km1 (1 / 30) *ᵥ x) =
      (ex4FlipMat *ᵥ x) ⬝ᵥ (ex4LMIMat 1 ex4K1 (1 / 30) *ᵥ (ex4FlipMat *ᵥ x)) := by
    dsimp only [ex4LMIMat]; rw [dotProduct_adcLMI_eq, dotProduct_adcLMI_eq, hnorm_flip]
    have hsum_eq : (∑ j : Fin 10, ex4ScaledWeights j *
          ((ex4Mm1Mat ^ (j.1 + 1) *ᵥ x) ⬝ᵥ (ex4Mm1Mat ^ (j.1 + 1) *ᵥ x))) =
        ∑ j : Fin 10, ex4ScaledWeights j * ((ex4M1Mat ^ (j.1 + 1) *ᵥ (ex4FlipMat *ᵥ x)) ⬝ᵥ
          (ex4M1Mat ^ (j.1 + 1) *ᵥ (ex4FlipMat *ᵥ x))) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (ex4ScaledWeights j * ·) (hpow_flip j)
    exact congrArg (fun s ↦ (1 - 1 / 30 : ℝ) * (x ⬝ᵥ x) - s / (10 : ℕ)) hsum_eq
  have hpos_psd : (ex4LMIMat 1 ex4K1 (1 / 30)).PosSemidef := hpos.2.2.2.2.1
  have hpos_dot := hpos_psd.dotProduct_mulVec_nonneg (ex4FlipMat *ᵥ x)
  rw [star_trivial] at hpos_dot; exact hdot_eq ▸ hpos_dot

/-- The rescaled weights `ex4ScaledWeights` simultaneously solve the ADC LMI system at
`ε = 10⁻⁵` for both `θ = 1` (with `ex4K1`) and `θ = -1` (with `ex4Km1`). -/
theorem ex4ScaledWeights_coupled_LMI :
    IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) 1) (switchedSysB (1 / 10))
        ex4K1 10 ((10 : ℝ) ^ (-5 : ℤ)) ex4ScaledWeights ∧
      IsADCLMISolution (switchedSysA (1 / 10) (1 / 2) (-1)) (switchedSysB (1 / 10))
        ex4Km1 10 ((10 : ℝ) ^ (-5 : ℤ)) ex4ScaledWeights :=
  ⟨isADCLMISolution_of_le ex4ScaledWeights_pos_eps_one_thirtieth (by norm_num) (by norm_num),
   isADCLMISolution_of_le ex4ScaledWeights_neg_eps_one_thirtieth (by norm_num) (by norm_num)⟩

/-- At `h = 1 / 10` and `α = 1 / 2`, `quadLyapunov` is a common `q = 0` generalized DCLF
of order `10` with weight vector `ex4ScaledWeights` across `switchedThetaSet`. -/
theorem switchedSys_admits_quadratic_common_gdclf :
    IsCommonGeneralizedDCLFZero (switchedLinearDynamics (1 / 10) (1 / 2))
      switchedThetaSet Set.univ Set.univ 10 ex4ScaledWeights quadLyapunov := by
  have hLMI := ex4ScaledWeights_coupled_LMI
  refine isCommonGeneralizedDCLFZero_of_coupled_isADCLMISolution
    (switchedSysA (1 / 10) (1 / 2)) (fun _ ↦ switchedSysB (1 / 10))
    switchedThetaSet (ε := (10 : ℝ) ^ (-5 : ℤ)) (by norm_num) (by norm_num)
    ex4ScaledWeights_isADCWeightVec fun θ hθ ↦ ?_
  rw [mem_switchedThetaSet_iff] at hθ
  rcases hθ with rfl | rfl
  · exact ⟨ex4Km1, hLMI.2⟩
  · exact ⟨ex4K1, hLMI.1⟩

private noncomputable def arbSwitchState (θ : ℕ → ℝ) (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := arbSwitchState θ x₀ k
    let xNext0 := xk 0 + (1 / 10 : ℝ) * θ k * xk 1
    ![xNext0, if k < 9 then -(θ (k + 1)) * xNext0 else 0]

private noncomputable def arbSwitchInput (α : ℝ) (θ : ℕ → ℝ) (x₀ : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  10 * (arbSwitchState θ x₀ (k + 1) 1 -
    (-(1 + α) * (θ k * (1 / 10 : ℝ)) * arbSwitchState θ x₀ k 0 + arbSwitchState θ x₀ k 1))

private lemma arbSwitchState_rollout (α : ℝ) (θ : ℕ → ℝ) (x₀ : Fin 2 → ℝ) (k : ℕ) :
    switchedRollout (switchedLinearDynamics (1 / 10) α) θ x₀
      (fun t _ ↦ arbSwitchInput α θ x₀ t) k = arbSwitchState θ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [switchedRollout_succ, ih]
    ext i; fin_cases i
    · change switchedLinearDynamics (1 / 10) α (θ k) (arbSwitchState θ x₀ k)
        (fun _ ↦ arbSwitchInput α θ x₀ k) 0 = arbSwitchState θ x₀ (k + 1) 0
      rw [switchedLinearDynamics_zero]; simp only [arbSwitchState, Matrix.cons_val_zero]; ring
    · change switchedLinearDynamics (1 / 10) α (θ k) (arbSwitchState θ x₀ k)
        (fun _ ↦ arbSwitchInput α θ x₀ k) 1 = arbSwitchState θ x₀ (k + 1) 1
      rw [switchedLinearDynamics_one]; dsimp only [arbSwitchInput]; ring

private lemma arbSwitchState_spec {θ : ℕ → ℝ} (hθ : ∀ k, θ k ∈ switchedThetaSet)
    (x₀ : Fin 2 → ℝ) : ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      arbSwitchState θ x₀ k 0 = (9 / 10 : ℝ) ^ (k - 1) * arbSwitchState θ x₀ 1 0 ∧
        arbSwitchState θ x₀ k 1 = if k < 10 then -(θ k) * arbSwitchState θ x₀ k 0 else 0 := by
  intro k hk1 hk10
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨by simp, rfl⟩
    · obtain ⟨ih0, ih1⟩ := ih hk_pos (by omega)
      have hth_sq : θ k * θ k = 1 := by
        rcases mem_switchedThetaSet_iff.mp (hθ k) with h | h <;> rw [h] <;> norm_num
      have hstep0 : arbSwitchState θ x₀ (k + 1) 0 = (9 / 10 : ℝ) * arbSwitchState θ x₀ k 0 := by
        change arbSwitchState θ x₀ k 0 + (1 / 10 : ℝ) * θ k * arbSwitchState θ x₀ k 1 = _
        rw [ih1]; simp only [show k < 10 by omega, ↓reduceIte]
        linear_combination -(1 / 10 : ℝ) * arbSwitchState θ x₀ k 0 * hth_sq
      have hstep1 : arbSwitchState θ x₀ (k + 1) 1 =
          if k + 1 < 10 then -(θ (k + 1)) * arbSwitchState θ x₀ (k + 1) 0 else 0 := by
        change (if k < 9 then -(θ (k + 1)) * arbSwitchState θ x₀ (k + 1) 0 else 0) = _
        simp only [show (k < 9) ↔ (k + 1 < 10) by omega]
      exact ⟨by rw [hstep0, ih0, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', mul_assoc],
        hstep1⟩

private lemma arbSwitch_adc_general (α : ℝ) {θ : ℕ → ℝ} (hθ : ∀ k, θ k ∈ switchedThetaSet)
    (x₀ : Fin 2 → ℝ) :
    let ν : Matrix (Fin 1) (Fin 10) ℝ := Matrix.of fun _ j ↦ arbSwitchInput α θ x₀ j.1
    (∑ j : Fin 10, ex4ScaledWeights j * quadLyapunov (switchedRollout
      (switchedLinearDynamics (1 / 10) α) θ x₀
      (fun k ↦ if hk : k < 10 then controlMatCol ν ⟨k, hk⟩ else 0) (j.1 + 1))) / 10 -
      quadLyapunov x₀ ≤ -epsQuadDecay ((10 : ℝ) ^ (-5 : ℤ)) x₀ := by
  intro ν
  have hroll : ∀ k ≤ 10, switchedRollout (switchedLinearDynamics (1 / 10) α) θ x₀
        (fun k ↦ if hk : k < 10 then controlMatCol ν ⟨k, hk⟩ else 0) k =
        arbSwitchState θ x₀ k := fun k hk ↦ by
    rw [← arbSwitchState_rollout α θ x₀ k, switchedRollout_def, switchedRollout_def]
    refine Dynamics.stateRollout_congr_control fun t ht ↦ ?_
    simp only [lt_of_lt_of_le ht hk, ↓reduceDIte]; ext i; simp [ν, controlMatCol_apply]
  have hx1_sq : (arbSwitchState θ x₀ 1 0) ^ 2 ≤ (101 / 100 : ℝ) * (x₀ ⬝ᵥ x₀) := by
    have hth0 : θ 0 * θ 0 = 1 := by
      rcases mem_switchedThetaSet_iff.mp (hθ 0) with h | h <;> rw [h] <;> norm_num
    have hdot : x₀ ⬝ᵥ x₀ = (x₀ 0) ^ 2 + (x₀ 1) ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    change (x₀ 0 + (1 / 10 : ℝ) * θ 0 * x₀ 1) ^ 2 ≤ _
    rw [hdot]; nlinarith [hth0, sq_nonneg (x₀ 0 - 10 * θ 0 * x₀ 1)]
  have hnorm_step : ∀ j : Fin 10, quadLyapunov (arbSwitchState θ x₀ (j.1 + 1)) =
      (if j.1 < 9 then 2 * (81 / 100 : ℝ) ^ j.1 else (81 / 100 : ℝ) ^ 9) *
        (arbSwitchState θ x₀ 1 0) ^ 2 := fun j ↦ by
    obtain ⟨h0, h1⟩ := arbSwitchState_spec hθ x₀ (j.1 + 1) (by omega) (by omega)
    rw [quadLyapunov_apply, dotProduct, Fin.sum_univ_two, h1]
    have hpow : ((9 / 10 : ℝ) ^ j.1) ^ 2 = (81 / 100 : ℝ) ^ j.1 := by
      rw [← pow_mul, mul_comm j.1 2, pow_mul]; norm_num
    by_cases hj : j.1 < 9
    · have hth_sq : θ (j.1 + 1) * θ (j.1 + 1) = 1 := by
        rcases mem_switchedThetaSet_iff.mp (hθ (j.1 + 1)) with h | h <;> rw [h] <;> norm_num
      simp only [hj, show j.1 + 1 < 10 by omega, ↓reduceIte]
      rw [h0]; simp only [Nat.add_sub_cancel]
      linear_combination (81 / 100 : ℝ) ^ j.1 * (arbSwitchState θ x₀ 1 0) ^ 2 * hth_sq +
        (1 + θ (j.1 + 1) * θ (j.1 + 1)) * (arbSwitchState θ x₀ 1 0) ^ 2 * hpow
    · have hj_eq : j.1 = 9 := by omega
      simp only [show ¬ (j.1 + 1 < 10) by omega, ↓reduceIte]
      rw [h0]; simp only [Nat.add_sub_cancel, hj_eq, show ¬ (9 < 9) by omega, ↓reduceIte]
      norm_num; ring
  have hcoeff_bound : (∑ j : Fin 10, ex4ScaledWeights j *
      (if j.1 < 9 then 2 * (81 / 100 : ℝ) ^ j.1 else (81 / 100 : ℝ) ^ 9)) / 10 ≤ 83 / 100 := by
    rw [sum_fin_ten]; simp only [ex4ScaledWeights_apply, ex4PrintedWeights_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsum_eq : (∑ j : Fin 10, ex4ScaledWeights j * quadLyapunov (switchedRollout
        (switchedLinearDynamics (1 / 10) α) θ x₀
        (fun k ↦ if hk : k < 10 then controlMatCol ν ⟨k, hk⟩ else 0) (j.1 + 1))) / 10 =
      ((∑ j : Fin 10, ex4ScaledWeights j *
        (if j.1 < 9 then 2 * (81 / 100 : ℝ) ^ j.1 else (81 / 100 : ℝ) ^ 9)) / 10) *
        (arbSwitchState θ x₀ 1 0) ^ 2 := by
    rw [← mul_div_right_comm, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hroll (j.1 + 1) (by omega), hnorm_step j]; ring
  rw [hsum_eq, quadLyapunov_apply, epsQuadDecay_apply]
  have hprod1 := (mul_le_mul_of_nonneg_right hcoeff_bound (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hx1_sq (by norm_num))
  have hdot_nn := dotProduct_self_nonneg x₀
  nlinarith [show ((10 : ℝ) ^ (-5 : ℤ)) = 1 / 100000 by norm_num]

/-- At `h = 1 / 10` and `α = 1 / 2`, `quadLyapunov` satisfies the arbitrary-switching
generalized DCLF condition (`IsSwitchedGeneralizedDCLFZero`) of order `10` with
`ex4ScaledWeights` and `ε = 10⁻⁵`. -/
theorem switchedSys_admits_arbitrary_switching_gdclf_m10 :
    IsSwitchedGeneralizedDCLFZero (switchedLinearDynamics (1 / 10) (1 / 2))
      switchedThetaSet 10 ex4ScaledWeights ((10 : ℝ) ^ (-5 : ℤ)) quadLyapunov :=
  ⟨continuous_quadLyapunov, isPosDefFun_quadLyapunov, ex4ScaledWeights_isADCWeightVec,
    by norm_num, quadLyapunov_sub_epsQuadDecay_nonneg (by norm_num),
    fun _ hθ x₀ ↦ ⟨_, arbSwitch_adc_general (1 / 2) hθ x₀⟩⟩

/-- For any nonzero `h` and any `α : ℝ`, `quadLyapunov` satisfies the arbitrary-switching
generalized DCLF condition (`IsSwitchedGeneralizedDCLFZero`) of order `m = 2` with weight
vector `![0, 2]` and `ε = 1 / 2`, via two-step deadbeat steering to the origin. -/
theorem switchedSys_admits_arbitrary_switching_gdclf_m2 {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    IsSwitchedGeneralizedDCLFZero (switchedLinearDynamics h α)
      switchedThetaSet 2 ![0, 2] (1 / 2) quadLyapunov := by
  have hσ : IsADCWeightVec 2 ![0, 2] :=
    ⟨by omega, fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨continuous_quadLyapunov, isPosDefFun_quadLyapunov, hσ, by norm_num,
    quadLyapunov_sub_epsQuadDecay_nonneg (by norm_num), fun θ hθ x₀ ↦ ?_⟩
  have hth1 : θ 1 ≠ 0 := by
    rcases mem_switchedThetaSet_iff.mp (hθ 1) with h1 | h1 <;> rw [h1] <;> norm_num
  let x10 := x₀ 0 + θ 0 * h * x₀ 1
  let target1 := -x10 / (θ 1 * h)
  let u0 := (target1 - (-(1 + α) * (θ 0 * h) * x₀ 0 + x₀ 1)) / h
  let u1 := ((1 + α) * (θ 1 * h) * x10 - target1) / h
  let ν : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![u0, u1]
  let uSeq : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 2 then controlMatCol ν ⟨k, hk⟩ else 0
  have hx1 : switchedRollout (switchedLinearDynamics h α) θ x₀ uSeq 1 = ![x10, target1] := by
    rw [switchedRollout_succ, switchedRollout_zero,
      show uSeq 0 = ![u0] by ext i; fin_cases i; simp [uSeq, ν, controlMatCol_apply]]
    ext i; fin_cases i
    · change switchedLinearDynamics h α (θ 0) x₀ ![u0] 0 = x10; rw [switchedLinearDynamics_zero]
    · change switchedLinearDynamics h α (θ 0) x₀ ![u0] 1 = target1
      rw [switchedLinearDynamics_one]; simp only [Matrix.cons_val_fin_one]
      dsimp only [u0]; field_simp [hh]; ring
  have hx2 : switchedRollout (switchedLinearDynamics h α) θ x₀ uSeq 2 = 0 := by
    rw [switchedRollout_succ, hx1,
      show uSeq 1 = ![u1] by ext i; fin_cases i; simp [uSeq, ν, controlMatCol_apply]]
    ext i; fin_cases i
    · change switchedLinearDynamics h α (θ 1) ![x10, target1] ![u1] 0 = 0
      rw [switchedLinearDynamics_zero]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [target1]; field_simp [hh, hth1]; ring
    · change switchedLinearDynamics h α (θ 1) ![x10, target1] ![u1] 1 = 0
      rw [switchedLinearDynamics_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [u1]; field_simp [hh]; ring
  refine ⟨ν, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Matrix.cons_val_zero, Nat.one_mod,
    Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show (fun k ↦ if hk : k < 2 then controlMatCol ν ⟨k, hk⟩ else 0) = uSeq from rfl,
    hx2, quadLyapunov_apply, dotProduct_zero, mul_zero, zero_mul, add_zero, zero_div, zero_sub,
    epsQuadDecay_apply]
  linarith [dotProduct_self_nonneg x₀]

/-- Main result for the planar switched linear system (`α = 1 / 2`, `θ ∈ {-1, 1}`): for all
`h > 0`, no positive-definite matrix defines a weak or strong quadratic common CLF, whereas at
`h = 1 / 10`, `quadLyapunov` is both a common `q = 0` generalized DCLF and an
arbitrary-switching generalized DCLF of order `10` with `ex4ScaledWeights` and
`ε = 10⁻⁵`. -/
theorem theorem_4_1_switchedSys :
    (∀ h > 0, ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsWeakQuadraticCommonCLF (switchedLinearDynamics h (1 / 2)) switchedThetaSet P) ∧
    (∀ h > 0, ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsQuadraticCommonCLF (switchedLinearDynamics h (1 / 2)) switchedThetaSet P) ∧
    IsCommonGeneralizedDCLFZero (switchedLinearDynamics (1 / 10) (1 / 2))
      switchedThetaSet Set.univ Set.univ 10 ex4ScaledWeights quadLyapunov ∧
    IsSwitchedGeneralizedDCLFZero (switchedLinearDynamics (1 / 10) (1 / 2))
      switchedThetaSet 10 ex4ScaledWeights ((10 : ℝ) ^ (-5 : ℤ)) quadLyapunov :=
  ⟨fun h _ P hq ↦ no_weakQuadraticCommonCLF_switchedSys h P hq.1 hq.2,
   fun h _ P ↦ no_quadraticCommonCLF_switchedSys h P,
   switchedSys_admits_quadratic_common_gdclf,
   switchedSys_admits_arbitrary_switching_gdclf_m10⟩

end CoupledLMIAndArbitrarySwitching

/-! ### Switched MPC simulation problem -/

section SimulationProblem

/-- Quadratic stage cost `(x, u) ↦ x ⬝ᵥ x + 5 * (u ⬝ᵥ u)` for the switched MPC simulation
problem. -/
def ex4Cost (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ := x ⬝ᵥ x + 5 * (u ⬝ᵥ u)

/-- Definitional equality for `ex4Cost`. -/
theorem ex4Cost_def : ex4Cost = fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ x ⬝ᵥ x + 5 * (u ⬝ᵥ u) := rfl

@[simp, grind =]
lemma ex4Cost_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ex4Cost x u = x ⬝ᵥ x + 5 * (u ⬝ᵥ u) := rfl

/-- Positive definiteness of `Function.uncurry ex4Cost`. -/
theorem ex4Cost_isPosDefFun : IsPosDefFun (Function.uncurry ex4Cost) := by
  refine ⟨by simp [Function.uncurry], fun z hz ↦ ?_⟩
  dsimp only [Function.uncurry, ex4Cost_apply]
  have hx_nn := dotProduct_self_nonneg z.1
  have hu_nn := dotProduct_self_nonneg z.2
  by_contra! hle
  have hx0 : quadLyapunov z.1 = 0 := by rw [quadLyapunov_apply]; linarith
  have hu0 : quadLyapunov z.2 = 0 := by rw [quadLyapunov_apply]; linarith
  exact hz (Prod.ext (isPosDefFun_quadLyapunov.eq_zero_iff.mp hx0)
    (isPosDefFun_quadLyapunov.eq_zero_iff.mp hu0))

/-- Initial state `[4, 5]` for the switched MPC simulation problem. -/
def ex4InitState : Fin 2 → ℝ := ![4, 5]

/-- Definitional equality for `ex4InitState`. -/
theorem ex4InitState_def : ex4InitState = ![4, 5] := rfl

@[simp, grind =]
lemma ex4InitState_apply (i : Fin 2) : ex4InitState i = (![4, 5] : Fin 2 → ℝ) i := rfl

/-- Alternating switching signal `θ(k, j) = 1` if `k + j` is even and `-1` otherwise. -/
def ex4AlternatingTheta (k j : ℕ) : ℝ := if (k + j) % 2 = 0 then 1 else -1

/-- Definitional equality for `ex4AlternatingTheta`. -/
theorem ex4AlternatingTheta_def (k j : ℕ) :
    ex4AlternatingTheta k j = if (k + j) % 2 = 0 then 1 else -1 := rfl

@[simp, grind =]
lemma ex4AlternatingTheta_apply (k j : ℕ) :
    ex4AlternatingTheta k j = if (k + j) % 2 = 0 then 1 else -1 := rfl

/-- Every value of `ex4AlternatingTheta` belongs to `switchedThetaSet`. -/
theorem ex4AlternatingTheta_mem (k j : ℕ) : ex4AlternatingTheta k j ∈ switchedThetaSet := by
  rw [ex4AlternatingTheta_apply, mem_switchedThetaSet_iff]; split_ifs <;> simp

/-- Feasibility of the switched MPC simulation problem under alternating switching
`ex4AlternatingTheta k` for arbitrary parameter `α : ℝ`, time offset `k : ℕ`, and
initial state `x : Fin 2 → ℝ` (covering both `α = 1 / 2` and `α = -1 / 2` as well as
`x = ex4InitState`), producing a 10-step control sequence satisfying the switched
dynamics, the ADC inequality with `ex4ScaledWeights` and `ε = 10⁻⁵`, and nonnegative
finite-horizon objective `∑ j, ex4Cost (traj j) (u j)`. -/
theorem ex4_problem_feasible_switched (α : ℝ) (k : ℕ) (x : Fin 2 → ℝ) :
    ∃ u : Fin 10 → Fin 1 → ℝ,
      let traj := switchedRollout (switchedLinearDynamics (1 / 10) α)
        (ex4AlternatingTheta k) x (fun j ↦ if hj : j < 10 then u ⟨j, hj⟩ else 0)
      traj 0 = x ∧
      (∀ j : Fin 10, traj (j.1 + 1) =
        switchedLinearDynamics (1 / 10) α (ex4AlternatingTheta k j.1) (traj j.1) (u j)) ∧
      (∑ j : Fin 10, ex4ScaledWeights j * quadLyapunov (traj (j.1 + 1))) / 10 -
        quadLyapunov x ≤ -epsQuadDecay ((10 : ℝ) ^ (-5 : ℤ)) x ∧
      0 ≤ ∑ j : Fin 10, ex4Cost (traj j.1) (u j) := by
  let ν : Matrix (Fin 1) (Fin 10) ℝ :=
    Matrix.of fun _ j ↦ arbSwitchInput α (ex4AlternatingTheta k) x j.1
  let u : Fin 10 → Fin 1 → ℝ := fun j ↦ controlMatCol ν j
  have hadc := arbSwitch_adc_general α (ex4AlternatingTheta_mem k) x
  dsimp only at hadc
  refine ⟨u, rfl, fun j ↦ ?_, hadc,
    Finset.sum_nonneg fun j _ ↦ ex4Cost_isPosDefFun.nonneg (_, u j)⟩
  simp [switchedRollout_succ, j.2, u]

/-- Specialization of `ex4_problem_feasible_switched` to the initial state
`ex4InitState = ![4, 5]` for both `α = 1 / 2` (coefficient `-1.5`) and `α = -1 / 2`
(coefficient `-0.5`). -/
theorem ex4_problem_feasible_switched_at_init (k : ℕ) :
    (∃ u : Fin 10 → Fin 1 → ℝ,
      let traj := switchedRollout (switchedLinearDynamics (1 / 10) (1 / 2))
        (ex4AlternatingTheta k) ex4InitState (fun j ↦ if hj : j < 10 then u ⟨j, hj⟩ else 0)
      traj 0 = ex4InitState ∧ (∀ j : Fin 10, traj (j.1 + 1) =
        switchedLinearDynamics (1 / 10) (1 / 2) (ex4AlternatingTheta k j.1) (traj j.1) (u j)) ∧
      (∑ j : Fin 10, ex4ScaledWeights j * quadLyapunov (traj (j.1 + 1))) / 10 -
        quadLyapunov ex4InitState ≤ -epsQuadDecay ((10 : ℝ) ^ (-5 : ℤ)) ex4InitState ∧
      0 ≤ ∑ j : Fin 10, ex4Cost (traj j.1) (u j)) ∧
    (∃ u : Fin 10 → Fin 1 → ℝ,
      let traj := switchedRollout (switchedLinearDynamics (1 / 10) (-1 / 2))
        (ex4AlternatingTheta k) ex4InitState (fun j ↦ if hj : j < 10 then u ⟨j, hj⟩ else 0)
      traj 0 = ex4InitState ∧ (∀ j : Fin 10, traj (j.1 + 1) =
        switchedLinearDynamics (1 / 10) (-1 / 2) (ex4AlternatingTheta k j.1) (traj j.1) (u j)) ∧
      (∑ j : Fin 10, ex4ScaledWeights j * quadLyapunov (traj (j.1 + 1))) / 10 -
        quadLyapunov ex4InitState ≤ -epsQuadDecay ((10 : ℝ) ^ (-5 : ℤ)) ex4InitState ∧
      0 ≤ ∑ j : Fin 10, ex4Cost (traj j.1) (u j)) :=
  ⟨ex4_problem_feasible_switched (1 / 2) k ex4InitState,
   ex4_problem_feasible_switched (-1 / 2) k ex4InitState⟩

end SimulationProblem

end Papers.arxiv_2404_07870
