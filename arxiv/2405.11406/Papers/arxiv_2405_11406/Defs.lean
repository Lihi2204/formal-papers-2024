module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Probability.Control.ExitTimeVerification
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Core Stochastic Control Definitions and Operators (`arXiv:2405.11406`)

Foundational controlled SDE definitions, second-order generator operators, stability and
zeroing-barrier safety controller spaces, closed-form approximate projections, supervision losses,
gradient-descent updates, and stochastic Hessian trace estimators for `arXiv:2405.11406`
(*"FESSNC: Fast Exponentially Stable and Safe Neural Controller"*), under standard Lean axioms.

## Main declarations
- **Controlled SDEs & flow**: `controlledDrift`, `IsEquilibrium`, `IsControlledSDESolution`,
  `controlledFlow`, `erealLog`.
- **Stochastic derivative operator**: `derivativeOperator` and its trace, `homEllipticOp`,
  coordinate-sum, linearity, and equilibrium-vanishing lemmas.
- **Local class-`K` bridge, safe sets & projections**: `IsClassKOn`,
  `isClassKOn_of_odeIsClassK`, `safeRegion`, `safeStrictRegion`, `IsSafeTrajectory`,
  `IsSafeControlLaw`, `IsExpStableController`, `expStableControllers`, `IsSafeController`,
  `safeControllerSet`, `IsUniformProjMinimizer`, `approxExpStableProj`,
  `IsPointwiseExpStableQPMinimizer`, `approxSafetyProj`, `IsPointwiseSafetyQPMinimizer`,
  `fessncController`, `itoSafetyResidual`, `itoApproxSafetyProj`, `itoFessncController`
  (using canonical `ODE.IsClassK` for global class-`K` functions).
- **Losses, gradient step & trace estimators**: `stabilizationLoss`, `safetyLoss`,
  `fessncTotalLoss`, `fessncGradStep`, `hutchinsonTraceSample`, `hutchinsonTraceEstimator`,
  `rankOneVJPTrace`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406`): Sections 2.1–2.3
(Eqs. (1)–(2), Definition 2.1, Theorem 2.1, Definition 2.2, Eq. (4)) and Sections 3–5
(Definitions 3.1 & 4.2, Eqs. (5)–(6), (8)–(11), Algorithm 1).

## Formalization notes
Definitions match `main.tex` (`arXiv:2405.11406v1`), with `IsControlledSDESolution` fixing initial
time `t₀ = 0` per the autonomous SDE formulation in Section 2.1 (`main.tex:170-174`). Note that
`approxSafetyProj` and `fessncController` implement the paper's unadjusted ZBF inequality
(`safeControllerSet`), which implies trajectory safety (`IsSafeControlLaw`) under the tangent- or
quadratic-diffusion hypotheses of `SafetyBarrier.lean`; `itoApproxSafetyProj` and
`itoFessncController` provide the Itô-corrected projection variants aligned with
`stochastic_zbf_safety_ito_corrected` on `safeStrictRegion h` for general non-tangent diffusion.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Gradient Matrix RealInnerProductSpace

/-! ### 1. Controlled SDEs, flow maps, and extended logarithm (`Sections 2.1–2.3`) -/

section ControlledSDE

variable {d r : ℕ}

/-- Controlled drift vector field `f_u(x) := f(x) + u(x)` for a controlled SDE. -/
def controlledDrift (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := f x + u x
theorem controlledDrift_def (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    controlledDrift f u = fun x ↦ f x + u x := by ext x; rw [controlledDrift]
@[simp, grind =] theorem controlledDrift_apply
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift f u x = f x + u x := by rw [controlledDrift]
@[simp] theorem controlledDrift_zero (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    controlledDrift f 0 = f := by ext x; simp
theorem controlledDrift_add_right (f u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift f (fun y ↦ u y + w y) x = controlledDrift f u x + w x := by simp [add_assoc]
theorem controlledDrift_sub_right (f u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift f (fun y ↦ u y - w y) x = controlledDrift f u x - w x := by simp [add_sub_assoc]

/-- Equilibrium condition `f(x*) = 0` and `g(x*) = 0` for the uncontrolled SDE. -/
def IsEquilibrium (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop := f xStar = 0 ∧ g xStar = 0
@[simp, grind =] theorem isEquilibrium_iff (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (xStar) :
    IsEquilibrium f g xStar ↔ f xStar = 0 ∧ g xStar = 0 := by rw [IsEquilibrium]

/-- Vanishing of the drift vector field `f` at an equilibrium `xStar`. -/
theorem IsEquilibrium.drift_eq_zero {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {xStar}
    (h : IsEquilibrium f g xStar) : f xStar = 0 := ((isEquilibrium_iff f g xStar).mp h).1

/-- Vanishing of the diffusion matrix `g` at an equilibrium `xStar`. -/
theorem IsEquilibrium.diff_eq_zero {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {xStar}
    (h : IsEquilibrium f g xStar) : g xStar = 0 := ((isEquilibrium_iff f g xStar).mp h).2

/-- Strong sample-continuous solution `X` of `dX_t = (f(X_t) + u(X_t)) dt + g(X_t) dB_t`. -/
def IsControlledSDESolution (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ω, Continuous (fun t ↦ X t ω)) ∧
  ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ x₀ ω i)
    (fun t ω ↦ controlledDrift f u (X t ω) i) (fun k t ω ↦ g (X t ω) i k)
@[simp, grind =] theorem isControlledSDESolution_iff
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x₀ X) :
    IsControlledSDESolution f u g x₀ X ↔ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ x₀ ω i)
        (fun t ω ↦ controlledDrift f u (X t ω) i) (fun k t ω ↦ g (X t ω) i k) := by
  rw [IsControlledSDESolution]

section SolutionProps
variable {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}

/-- Sample-path continuity of a controlled SDE solution for every sample point `ω`. -/
theorem IsControlledSDESolution.continuous (hX : IsControlledSDESolution f u g x₀ X)
    (ω : MultiWienerSpace (Fin r)) : Continuous (fun t ↦ X t ω) :=
  ((isControlledSDESolution_iff f u g x₀ X).mp hX).1 ω

/-- Coordinatewise localized multi-Brownian Itô process property of a controlled SDE solution. -/
theorem IsControlledSDESolution.coord (hX : IsControlledSDESolution f u g x₀ X) (i : Fin d) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ x₀ ω i)
      (fun t ω ↦ controlledDrift f u (X t ω) i) (fun k t ω ↦ g (X t ω) i k) :=
  ((isControlledSDESolution_iff f u g x₀ X).mp hX).2 i

/-- Almost-sure initial-value agreement `X 0 =ᵐ x₀` of a controlled SDE solution. -/
theorem IsControlledSDESolution.zero_ae_eq (hX : IsControlledSDESolution f u g x₀ X) :
    X 0 =ᵐ[multiWienerMeasure (Fin r)] x₀ := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hX.coord i).zero_ae_eq] with ω hω
  ext i; exact hω i

/-- Adaptedness of a controlled SDE solution to `multiWienerFiltration (Fin r)`. -/
theorem IsControlledSDESolution.adapted (hX : IsControlledSDESolution f u g x₀ X) :
    Adapted (multiWienerFiltration (Fin r)) X := by
  intro t
  let : MeasurableSpace (MultiWienerSpace (Fin r)) := multiWienerFiltration (Fin r) t
  have hpi : Measurable (fun ω ↦ fun i : Fin d ↦ X t ω i) := measurable_pi_iff.mpr fun i ↦
    ((hX.coord i).isStronglyPredictable_X.stronglyAdapted t).measurable
  change Measurable (fun ω ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ X t ω i))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hpi

/-- Measurability of `X t` at each time `t : ℝ≥0` for a controlled SDE solution `X`. -/
theorem IsControlledSDESolution.measurable (hX : IsControlledSDESolution f u g x₀ X) (t : ℝ≥0) :
    Measurable (X t) := (hX.adapted t).mono ((multiWienerFiltration (Fin r)).le t) le_rfl
end SolutionProps

/-- Stochastic integral flow map `S_t(x₀)(ω) := x₀(ω) + ∫₀ᵗ f_u(X_s) ds + ∫₀ᵗ g(X_s) dB_s`. -/
def controlledFlow (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin r)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    x₀ ω i + (∫ s in Ioc 0 t, controlledDrift f u (X s ω) i ∂nnvolume) +
      multiWienerLocalItoIntegral (fun k s ω' ↦ g (X s ω') i k) t ω
theorem controlledFlow_def (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x₀ X) :
    controlledFlow f u g x₀ X = fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      x₀ ω i + (∫ s in Ioc 0 t, controlledDrift f u (X s ω) i ∂nnvolume) +
        multiWienerLocalItoIntegral (fun k s ω' ↦ g (X s ω') i k) t ω := by
  ext t ω i; rw [controlledFlow]
@[simp, grind =] theorem controlledFlow_apply
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x₀ X t ω) (i : Fin d) :
    controlledFlow f u g x₀ X t ω i = x₀ ω i +
      (∫ s in Ioc 0 t, controlledDrift f u (X s ω) i ∂nnvolume) +
      multiWienerLocalItoIntegral (fun k s ω' ↦ g (X s ω') i k) t ω := by rw [controlledFlow]; simp

/-- Indistinguishability of a controlled SDE solution `X` from its integral `controlledFlow`. -/
theorem IsControlledSDESolution.indist_controlledFlow
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {x₀ X}
    (hX : IsControlledSDESolution f u g x₀ X) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω = controlledFlow f u g x₀ X t ω := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hX.coord i).eq_indist] with ω hω t
  ext i; simpa using hω i t

/-- Extended real logarithm mapping `(0, ∞)` to `Real.log x` and `(-∞, 0]` to `⊥ : EReal`. -/
def erealLog (x : ℝ) : EReal := if x ≤ 0 then ⊥ else (Real.log x : EReal)
theorem erealLog_def (x : ℝ) : erealLog x = if x ≤ 0 then ⊥ else (Real.log x : EReal) := by
  rw [erealLog]
@[simp] theorem erealLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : erealLog x = ⊥ := by
  rw [erealLog_def, ite_eq_left_iff]; intro h; exact absurd hx h
@[simp] theorem erealLog_of_pos {x : ℝ} (hx : 0 < x) : erealLog x = (Real.log x : EReal) := by
  rw [erealLog_def, ite_eq_right_iff]; intro h; exact absurd hx (not_lt_of_ge h)
/-- At `0`, the extended real logarithm takes value `⊥`. -/
theorem erealLog_zero : erealLog 0 = ⊥ := erealLog_of_nonpos le_rfl
/-- Monotonicity of `erealLog` across all of `ℝ`. -/
theorem erealLog_mono : Monotone erealLog := by
  intro x y hxy; by_cases hx : x ≤ 0
  · rw [erealLog_of_nonpos hx]; exact bot_le
  · have hx_pos : 0 < x := lt_of_not_ge hx
    rw [erealLog_of_pos hx_pos, erealLog_of_pos (hx_pos.trans_le hxy)]
    exact EReal.coe_le_coe_iff.mpr (Real.log_le_log hx_pos hxy)
end ControlledSDE

/-! ### 2. Stochastic derivative operator `ℒ_u` (`Definition 2.1`) -/

section DerivativeOperator

variable {d r : ℕ}
  (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
  (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Second-order stochastic generator `ℒ_u V(x) = ⟪∇ V x, f_u(x)⟫ + (1/2) Tr(g(x)ᵀ ∇²V(x) g(x))`. -/
def derivativeOperator (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪∇ V x, controlledDrift f u x⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x)
theorem derivativeOperator_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    derivativeOperator f g u V = fun x ↦ ⟪∇ V x, controlledDrift f u x⟫ +
      (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  ext x; rw [derivativeOperator]
@[simp, grind =] theorem derivativeOperator_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    derivativeOperator f g u V x = ⟪∇ V x, controlledDrift f u x⟫ +
      (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by rw [derivativeOperator]

/-- Cyclic trace form `ℒ_u V(x) = ⟪∇ V x, f_u(x)⟫ + (1/2) Tr((g(x) g(x)ᵀ) ∇² V(x))`. -/
theorem derivativeOperator_eq_trace_left (V : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    derivativeOperator f g u V x = ⟪∇ V x, controlledDrift f u x⟫ +
      (1 / 2 : ℝ) * Matrix.trace ((g x * (g x)ᵀ) * hessianMatrix V x) := by
  rw [derivativeOperator_apply, Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- Identification of `derivativeOperator` with undiscounted `ProbabilityTheory.homEllipticOp`. -/
theorem derivativeOperator_eq_homEllipticOp (V : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    derivativeOperator f g u V x = homEllipticOp (fun y (_ : Unit) ↦ controlledDrift f u y)
      (fun y (_ : Unit) ↦ g y) 0 () V x := by
  rw [derivativeOperator_eq_trace_left, homEllipticOp_apply, real_inner_comm]; simp

/-- Coordinate-sum partial-derivative expansion of `derivativeOperator`. -/
theorem derivativeOperator_eq_coord_sum (V : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    derivativeOperator f g u V x =
      (∑ i : Fin d, fderiv ℝ V x (EuclideanSpace.single i 1) * controlledDrift f u x i) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ∑ k : Fin r, g x i k * g x j k := by
  rw [derivativeOperator_eq_homEllipticOp, homEllipticOp_eq_nonDivergence_sum]
  simp only [neg_zero, zero_mul, add_zero]
  have h1 : fderiv ℝ V x (controlledDrift f u x) =
      ∑ i : Fin d, fderiv ℝ V x (EuclideanSpace.single i 1) * controlledDrift f u x i := by
    have hdecomp : controlledDrift f u x = ∑ i : Fin d, controlledDrift f u x i •
        EuclideanSpace.single i (1 : ℝ) := by ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (g x * (g x)ᵀ) i j) *
        fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ∑ k : Fin r, g x i k * g x j k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; ring
  rw [h1, h2, add_comm]

/-- Affine dependence of `derivativeOperator` on additive control perturbations `u + w`. -/
theorem derivativeOperator_add_right (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g (fun y ↦ u y + w y) V x =
      derivativeOperator f g u V x + ⟪∇ V x, w x⟫ := by
  simp only [derivativeOperator_apply, controlledDrift_add_right, inner_add_right]; ring

/-- Affine dependence of `derivativeOperator` on subtractive control perturbations `u - w`. -/
theorem derivativeOperator_sub_right (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g (fun y ↦ u y - w y) V x =
      derivativeOperator f g u V x - ⟪∇ V x, w x⟫ := by
  have hsub : (fun y ↦ u y - w y) = fun y ↦ u y + (-w y) := by ext y; simp [sub_eq_add_neg]
  rw [hsub, derivativeOperator_add_right, inner_neg_right, sub_eq_add_neg]

/-- `derivativeOperator` vanishes on constant scalar functions. -/
theorem derivativeOperator_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g u (fun _ ↦ c) x = 0 := by
  rw [derivativeOperator_eq_homEllipticOp, homEllipticOp_const]; ring

/-- `derivativeOperator` vanishes on the zero function. -/
theorem derivativeOperator_zero (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g u 0 x = 0 := derivativeOperator_const f g u 0 x

/-- Negation linearity of `derivativeOperator` in the test function `V`. -/
theorem derivativeOperator_neg (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g u (-V) x = -derivativeOperator f g u V x := by
  rw [derivativeOperator_eq_homEllipticOp, derivativeOperator_eq_homEllipticOp, homEllipticOp_neg]

/-- Scalar homogeneity of `derivativeOperator` in the test function `V`. -/
theorem derivativeOperator_smul (a : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    derivativeOperator f g u (a • V) x = a * derivativeOperator f g u V x := by
  rw [derivativeOperator_eq_homEllipticOp, derivativeOperator_eq_homEllipticOp, homEllipticOp_smul]

/-- Additivity of `derivativeOperator` on functions `C²` at `x`. -/
theorem derivativeOperator_add {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x}
    (h₁ : ContDiffAt ℝ 2 V₁ x) (h₂ : ContDiffAt ℝ 2 V₂ x) :
    derivativeOperator f g u (V₁ + V₂) x =
      derivativeOperator f g u V₁ x + derivativeOperator f g u V₂ x := by
  rw [derivativeOperator_eq_homEllipticOp, derivativeOperator_eq_homEllipticOp,
    derivativeOperator_eq_homEllipticOp, homEllipticOp_add _ _ 0 () h₁ h₂]

/-- Subtractivity of `derivativeOperator` on functions `C²` at `x`. -/
theorem derivativeOperator_sub {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x}
    (h₁ : ContDiffAt ℝ 2 V₁ x) (h₂ : ContDiffAt ℝ 2 V₂ x) :
    derivativeOperator f g u (V₁ - V₂) x =
      derivativeOperator f g u V₁ x - derivativeOperator f g u V₂ x := by
  rw [derivativeOperator_eq_homEllipticOp, derivativeOperator_eq_homEllipticOp,
    derivativeOperator_eq_homEllipticOp, homEllipticOp_sub _ _ 0 () h₁ h₂]

end DerivativeOperator

/-- At an equilibrium `xStar` with `u(xStar) = 0`, `derivativeOperator f g u V xStar = 0`. -/
theorem derivativeOperator_zero_at_equilibrium {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {xStar} (hEq : IsEquilibrium f g xStar) (hu : u xStar = 0) :
    derivativeOperator f g u V xStar = 0 := by simp [hEq.drift_eq_zero, hEq.diff_eq_zero, hu]

/-! ### 3. Class-`K` functions, safe sets, controller spaces, and projections (`Sections 2.3–4`) -/

section SpacesAndProjections

variable {d r : ℕ}

/-- Local class-`K` function on `[0, a)` (`0 < a`): continuous, strictly increasing, `α 0 = 0`. -/
structure IsClassKOn (α : ℝ → ℝ) (a : ℝ) : Prop where
  /-- Positivity of the right endpoint `a`. -/
  pos_bound : 0 < a
  /-- Continuity of `α` on `[0, a)`. -/
  continuousOn : ContinuousOn α (Ico 0 a)
  /-- Strict monotonicity of `α` on `[0, a)`. -/
  strictMonoOn : StrictMonoOn α (Ico 0 a)
  /-- Zero-anchoring condition `α(0) = 0`. -/
  map_zero : α 0 = 0
@[simp, grind =] theorem isClassKOn_iff {α : ℝ → ℝ} {a : ℝ} :
    IsClassKOn α a ↔ 0 < a ∧ ContinuousOn α (Ico 0 a) ∧ StrictMonoOn α (Ico 0 a) ∧ α 0 = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Nonnegativity of a local class-`K` function on `[0, a)`. -/
theorem IsClassKOn.nonneg {α : ℝ → ℝ} {a : ℝ} (hα : IsClassKOn α a) {x : ℝ} (hx : x ∈ Ico 0 a) :
    0 ≤ α x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · exact hα.map_zero.symm.le
  · rw [← hα.map_zero]; exact (hα.strictMonoOn ⟨le_rfl, hα.pos_bound⟩ hx hpos).le

/-- Strict positivity of a local class-`K` function on `(0, a)`. -/
theorem IsClassKOn.pos_of_pos {α : ℝ → ℝ} {a : ℝ} (hα : IsClassKOn α a)
    {x : ℝ} (hx0 : 0 < x) (hxa : x < a) : 0 < α x := by
  rw [← hα.map_zero]; exact hα.strictMonoOn ⟨le_rfl, hα.pos_bound⟩ ⟨hx0.le, hxa⟩ hx0

/-- Restriction of a canonical global `ODE.IsClassK` function on `[0, ∞)` to `IsClassKOn α a` on
`[0, a)` for any `0 < a`. -/
theorem isClassKOn_of_odeIsClassK {α : ℝ → ℝ} (hα : ODE.IsClassK α) {a : ℝ} (ha : 0 < a) :
    IsClassKOn α a :=
  ⟨ha, hα.continuousOn.mono Ico_subset_Ici_self, hα.strictMonoOn.mono Ico_subset_Ici_self,
    hα.map_zero⟩

/-- Superlevel safe region `C = {x | 0 ≤ h(x)}` induced by a barrier function `h`. -/
def safeRegion (h : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 ≤ h x}
theorem safeRegion_def (h : EuclideanSpace ℝ (Fin d) → ℝ) : safeRegion h = {x | 0 ≤ h x} := by
  rw [safeRegion]
@[simp, grind =] theorem mem_safeRegion_iff (h : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    x ∈ safeRegion h ↔ 0 ≤ h x := by rw [safeRegion]; rfl

/-- Closedness of `safeRegion h` whenever `h` is continuous. -/
theorem isClosed_safeRegion {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h) :
    IsClosed (safeRegion h) := by rw [safeRegion_def]; exact isClosed_le continuous_const hh

/-- Strict positivity region `{x | 0 < h(x)}` of a barrier function `h`. -/
def safeStrictRegion (h : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < h x}
theorem safeStrictRegion_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    safeStrictRegion h = {x | 0 < h x} := by rw [safeStrictRegion]
@[simp, grind =] theorem mem_safeStrictRegion_iff (h : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    x ∈ safeStrictRegion h ↔ 0 < h x := by rw [safeStrictRegion]; rfl

/-- Openness of `safeStrictRegion h` whenever `h` is continuous. -/
theorem isOpen_safeStrictRegion {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h) :
    IsOpen (safeStrictRegion h) := by rw [safeStrictRegion_def]; exact isOpen_lt continuous_const hh

/-- Inclusion of `safeStrictRegion h` inside `safeRegion h`. -/
theorem safeStrictRegion_subset_safeRegion (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    safeStrictRegion h ⊆ safeRegion h := fun x hx ↦
  (mem_safeRegion_iff h x).mpr ((mem_safeStrictRegion_iff h x).mp hx).le

/-- Inclusion of `safeStrictRegion h` inside `interior (safeRegion h)` when `h` is continuous. -/
theorem safeStrictRegion_subset_interior_safeRegion {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Continuous h) : safeStrictRegion h ⊆ interior (safeRegion h) :=
  interior_maximal (safeStrictRegion_subset_safeRegion h) (isOpen_safeStrictRegion hh)

/-- Almost-sure forward invariance `∀ᵐ ω, ∀ t ≥ 0, X t ω ∈ safeRegion h` of a state trajectory. -/
def IsSafeTrajectory (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ safeRegion h
@[simp, grind =] theorem isSafeTrajectory_iff (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)) :
    IsSafeTrajectory h X ↔ ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ safeRegion h := by
  rw [IsSafeTrajectory]

/-- Exact uniform-norm (`C(Xset)`) projection minimizer `uStar ∈ Uset` minimizing
`(1 / 2) * sup_{x ∈ Xset} ‖u x - v x‖²` over `v ∈ Uset` with bounded difference on `Xset`. -/
def IsUniformProjMinimizer
    (Uset : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Xset : Set (EuclideanSpace ℝ (Fin d)))
    (u uStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  uStar ∈ Uset ∧ (∃ B : ℝ, ∀ x ∈ Xset, ‖u x - uStar x‖ ≤ B) ∧
    ∀ v ∈ Uset, ∀ B : ℝ, (∀ x ∈ Xset, ‖u x - v x‖ ≤ B) → 0 ≤ B →
      ∀ x ∈ Xset, (1 / 2 : ℝ) * ‖u x - uStar x‖ ^ 2 ≤ (1 / 2 : ℝ) * B ^ 2
@[simp, grind =] theorem isUniformProjMinimizer_iff
    (Uset : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) (Xset u uStar) :
    IsUniformProjMinimizer Uset Xset u uStar ↔
      uStar ∈ Uset ∧ (∃ B : ℝ, ∀ x ∈ Xset, ‖u x - uStar x‖ ≤ B) ∧
        ∀ v ∈ Uset, ∀ B : ℝ, (∀ x ∈ Xset, ‖u x - v x‖ ≤ B) → 0 ≤ B →
          ∀ x ∈ Xset, (1 / 2 : ℝ) * ‖u x - uStar x‖ ^ 2 ≤ (1 / 2 : ℝ) * B ^ 2 := by
  rw [IsUniformProjMinimizer]

section ControllerAndProjectionOps

variable (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)

/-- Safe control law property: every controlled SDE solution `X` initialized at a deterministic
point `x₀ ∈ interior (safeRegion h)` stays in `safeRegion h` for all `t ≥ 0` almost surely. -/
def IsSafeControlLaw (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin d), x₀ ∈ interior (safeRegion h) →
    ∀ X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d),
      IsControlledSDESolution f u g (fun _ ↦ x₀) X → IsSafeTrajectory h X
@[simp, grind =] theorem isSafeControlLaw_iff (h u) :
    IsSafeControlLaw f g h u ↔ ∀ x₀ : EuclideanSpace ℝ (Fin d), x₀ ∈ interior (safeRegion h) →
      ∀ X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d),
        IsControlledSDESolution f u g (fun _ ↦ x₀) X → IsSafeTrajectory h X := by
  rw [IsSafeControlLaw]

/-- Exponentially stable controller predicate `u ∈ Lip(Xset)` with `ℒ_u V(x) ≤ c V(x)` on `Xset`. -/
def IsExpStableController (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (Xset : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ K : NNReal, LipschitzOnWith K u Xset) ∧ ∀ x ∈ Xset, derivativeOperator f g u V x ≤ c * V x
@[simp, grind =] theorem isExpStableController_iff (V c Xset u) :
    IsExpStableController f g V c Xset u ↔ (∃ K : NNReal, LipschitzOnWith K u Xset) ∧
      ∀ x ∈ Xset, derivativeOperator f g u V x ≤ c * V x := by rw [IsExpStableController]

/-- Space `U_es(V, Xset)` of Lipschitz controllers satisfying `ℒ_u V ≤ c V` on `Xset`. -/
def expStableControllers (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (Xset : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {u | IsExpStableController f g V c Xset u}
theorem expStableControllers_def (V c Xset) :
    expStableControllers f g V c Xset = {u | IsExpStableController f g V c Xset u} := by
  rw [expStableControllers]
@[simp, grind =] theorem mem_expStableControllers_iff (V c Xset u) :
    u ∈ expStableControllers f g V c Xset ↔ IsExpStableController f g V c Xset u := by
  rw [expStableControllers]; rfl

/-- Zeroing-barrier safe controller predicate `u ∈ Lip(Cset)` with `-ℒ_u h(x) - α(h(x)) ≤ 0`. -/
def IsSafeController (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ K : NNReal, LipschitzOnWith K u Cset) ∧
    ∀ x ∈ Cset, -derivativeOperator f g u h x - α (h x) ≤ 0
@[simp, grind =] theorem isSafeController_iff (h α Cset u) :
    IsSafeController f g h α Cset u ↔ (∃ K : NNReal, LipschitzOnWith K u Cset) ∧
      ∀ x ∈ Cset, -derivativeOperator f g u h x - α (h x) ≤ 0 := by rw [IsSafeController]

/-- Space `U_sf(α, Cset)` of Lipschitz controllers satisfying `-ℒ_u h - α(h) ≤ 0` on `Cset`. -/
def safeControllerSet (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (Cset : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {u | IsSafeController f g h α Cset u}
theorem safeControllerSet_def (h α Cset) :
    safeControllerSet f g h α Cset = {u | IsSafeController f g h α Cset u} := by
  rw [safeControllerSet]
@[simp, grind =] theorem mem_safeControllerSet_iff (h α Cset u) :
    u ∈ safeControllerSet f g h α Cset ↔ IsSafeController f g h α Cset u := by
  rw [safeControllerSet]; rfl

/-- Closed-form approximate exponential-stability projection operator. -/
def approxExpStableProj (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x - (max 0 (derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x
theorem approxExpStableProj_def (V c u) : approxExpStableProj f g V c u = fun x ↦
    u x - (max 0 (derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  ext x i; rw [approxExpStableProj]
@[simp, grind =] theorem approxExpStableProj_apply (V c u x) : approxExpStableProj f g V c u x =
    u x - (max 0 (derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rw [approxExpStableProj]

/-- Pointwise QP minimizer characterization at state `x` for `ℒ_v V(x) ≤ c V(x)`. -/
def IsPointwiseExpStableQPMinimizer (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x uStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ⟪∇ V x, f x + uStar⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x ∧
  ∀ v : EuclideanSpace ℝ (Fin d),
    ⟪∇ V x, f x + v⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x →
    (1 / 2 : ℝ) * ‖u x - uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u x - v‖ ^ 2
@[simp, grind =] theorem isPointwiseExpStableQPMinimizer_iff (V c u x uStar) :
    IsPointwiseExpStableQPMinimizer f g V c u x uStar ↔
      ⟪∇ V x, f x + uStar⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x ∧
      ∀ v, ⟪∇ V x, f x + v⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x →
        (1 / 2 : ℝ) * ‖u x - uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u x - v‖ ^ 2 := by
  rw [IsPointwiseExpStableQPMinimizer]

/-- Closed-form approximate safety projection operator. -/
def approxSafetyProj (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x + (max 0 (-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x
theorem approxSafetyProj_def (h α u) : approxSafetyProj f g h α u = fun x ↦
    u x + (max 0 (-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  ext x i; rw [approxSafetyProj]
@[simp, grind =] theorem approxSafetyProj_apply (h α u x) : approxSafetyProj f g h α u x =
    u x + (max 0 (-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  rw [approxSafetyProj]

/-- Pointwise QP minimizer characterization at state `x` for `ℒ_v h(x) ≥ -α(h(x))`. -/
def IsPointwiseSafetyQPMinimizer (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x uStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ⟪∇ h x, f x + uStar⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) ∧
  ∀ v : EuclideanSpace ℝ (Fin d),
    ⟪∇ h x, f x + v⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) →
    (1 / 2 : ℝ) * ‖u x - uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u x - v‖ ^ 2
@[simp, grind =] theorem isPointwiseSafetyQPMinimizer_iff (h α u x uStar) :
    IsPointwiseSafetyQPMinimizer f g h α u x uStar ↔
      ⟪∇ h x, f x + uStar⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) ∧
      ∀ v, ⟪∇ h x, f x + v⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) →
        (1 / 2 : ℝ) * ‖u x - uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u x - v‖ ^ 2 := by
  rw [IsPointwiseSafetyQPMinimizer]

/-- Composed FESSNC controller `π̂_es(π̂_sf(u))` applying safety then stability projection. -/
def fessncController (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  approxExpStableProj f g V c (approxSafetyProj f g h α u)
theorem fessncController_def (V c h α u) :
    fessncController f g V c h α u = approxExpStableProj f g V c (approxSafetyProj f g h α u) := by
  rw [fessncController]
@[simp, grind =] theorem fessncController_apply (V c h α u x) :
    fessncController f g V c h α u x =
      approxExpStableProj f g V c (approxSafetyProj f g h α u) x := by rw [fessncController]

/-- Itô-corrected zeroing-barrier safety residual on `safeStrictRegion h` (`0 < h x`):
`-ℒ_u h(x) + (1 / (2 h(x))) ∑_k (∑_i ∂_i h(x) g_{ik}(x))² - α(h(x))`. -/
def itoSafetyResidual (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -derivativeOperator f g u h x +
    (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 - α (h x)
theorem itoSafetyResidual_def (h α u) : itoSafetyResidual f g h α u = fun x ↦
    -derivativeOperator f g u h x +
      (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 - α (h x) := by
  ext x; rw [itoSafetyResidual]
@[simp, grind =] theorem itoSafetyResidual_apply (h α u x) : itoSafetyResidual f g h α u x =
    -derivativeOperator f g u h x +
      (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 - α (h x) := by
  rw [itoSafetyResidual]

/-- Itô-corrected closed-form approximate safety projection operator aligning `approxSafetyProj`
with `stochastic_zbf_safety_ito_corrected` on `safeStrictRegion h`. -/
def itoApproxSafetyProj (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x + (max 0 (itoSafetyResidual f g h α u x) / ‖∇ h x‖ ^ 2) • ∇ h x
theorem itoApproxSafetyProj_def (h α u) : itoApproxSafetyProj f g h α u = fun x ↦
    u x + (max 0 (itoSafetyResidual f g h α u x) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  ext x i; rw [itoApproxSafetyProj]
@[simp, grind =] theorem itoApproxSafetyProj_apply (h α u x) : itoApproxSafetyProj f g h α u x =
    u x + (max 0 (itoSafetyResidual f g h α u x) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  rw [itoApproxSafetyProj]

/-- Itô-corrected composed FESSNC controller `π̂_es(π̂_sf^Itô(u))` applying Itô-corrected safety
projection followed by exponential-stability projection. -/
def itoFessncController (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  approxExpStableProj f g V c (itoApproxSafetyProj f g h α u)
theorem itoFessncController_def (V c h α u) :
    itoFessncController f g V c h α u =
      approxExpStableProj f g V c (itoApproxSafetyProj f g h α u) := by
  rw [itoFessncController]
@[simp, grind =] theorem itoFessncController_apply (V c h α u x) :
    itoFessncController f g V c h α u x =
      approxExpStableProj f g V c (itoApproxSafetyProj f g h α u) x := by
  rw [itoFessncController]

end ControllerAndProjectionOps
end SpacesAndProjections

/-! ### 4. Supervision losses, gradient step, and trace estimators (`Sections 3.1, 4.1, 5`) -/

section LossesAndEstimators

variable {d r N M : ℕ}

/-- Empirical exponential stabilization loss over `N` states. -/
def stabilizationLoss (R : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
    lam1 * max 0 (derivativeOperator f g u V (xs i) - c * V (xs i)))
theorem stabilizationLoss_def (R : Matrix (Fin d) (Fin d) ℝ) (lam1 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (V c u) :
    stabilizationLoss R lam1 f g V c u = fun xs : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
        lam1 * max 0 (derivativeOperator f g u V (xs i) - c * V (xs i))) := by
  ext xs; rw [stabilizationLoss]
@[simp, grind =] theorem stabilizationLoss_apply (R : Matrix (Fin d) (Fin d) ℝ) (lam1 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (V c u)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : stabilizationLoss R lam1 f g V c u xs =
      (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
        lam1 * max 0 (derivativeOperator f g u V (xs i) - c * V (xs i))) := by
  rw [stabilizationLoss]

/-- Empirical zeroing-barrier safety loss over `N` states. -/
def safetyLoss (R : Matrix (Fin d) (Fin d) ℝ) (lam2 : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
    lam2 * max 0 (-derivativeOperator f g u h (xs i) - α (h (xs i))))
theorem safetyLoss_def (R : Matrix (Fin d) (Fin d) ℝ) (lam2 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (h α u) :
    safetyLoss R lam2 f g h α u = fun xs : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
        lam2 * max 0 (-derivativeOperator f g u h (xs i) - α (h (xs i)))) := by
  ext xs; rw [safetyLoss]
@[simp, grind =] theorem safetyLoss_apply (R : Matrix (Fin d) (Fin d) ℝ) (lam2 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (h α u)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : safetyLoss R lam2 f g h α u xs =
      (1 / (N : ℝ)) * ∑ i : Fin N, (dotProduct (u (xs i)) (R *ᵥ u (xs i)) +
        lam2 * max 0 (-derivativeOperator f g u h (xs i) - α (h (xs i)))) := by rw [safetyLoss]

/-- Joint FESSNC training objective `L_es + L_sf` summing the stabilization and safety losses. -/
def fessncTotalLoss (R : Matrix (Fin d) (Fin d) ℝ) (lam1 lam2 : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  stabilizationLoss R lam1 f g V c u xs + safetyLoss R lam2 f g h α u xs
theorem fessncTotalLoss_def (R : Matrix (Fin d) (Fin d) ℝ) (lam1 lam2 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (V c h α u) :
    fessncTotalLoss R lam1 lam2 f g V c h α u = fun xs : Fin N → EuclideanSpace ℝ (Fin d) ↦
      stabilizationLoss R lam1 f g V c u xs + safetyLoss R lam2 f g h α u xs := by
  ext xs; rw [fessncTotalLoss]
@[simp, grind =] theorem fessncTotalLoss_apply (R : Matrix (Fin d) (Fin d) ℝ) (lam1 lam2 f)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (V c h α u)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : fessncTotalLoss R lam1 lam2 f g V c h α u xs =
      stabilizationLoss R lam1 f g V c u xs + safetyLoss R lam2 f g h α u xs := by
  rw [fessncTotalLoss]

/-- Single gradient-descent parameter update step `θ - γ • ∇ L θ` with learning rate `γ`. -/
def fessncGradStep {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L : Θ → ℝ) (γ : ℝ) (θ : Θ) : Θ := θ - γ • ∇ L θ
theorem fessncGradStep_def {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L : Θ → ℝ) (γ : ℝ) : fessncGradStep L γ = fun θ ↦ θ - γ • ∇ L θ := by
  ext θ; rw [fessncGradStep]
@[simp, grind =] theorem fessncGradStep_apply {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (L : Θ → ℝ) (γ : ℝ) (θ : Θ) :
    fessncGradStep L γ θ = θ - γ • ∇ L θ := by rw [fessncGradStep]

/-- Single-probe vector-Jacobian Hutchinson Hessian trace sample. -/
def hutchinsonTraceSample (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x xi : EuclideanSpace ℝ (Fin d)) :
    ℝ := ⟪∇ (fun y ↦ ⟪xi, ∇ V y⟫) x, (WithLp.equiv 2 (Fin d → ℝ)).symm ((g x * (g x)ᵀ) *ᵥ xi.ofLp)⟫
theorem hutchinsonTraceSample_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hutchinsonTraceSample V g x = fun xi ↦ ⟪∇ (fun y ↦ ⟪xi, ∇ V y⟫) x,
      (WithLp.equiv 2 (Fin d → ℝ)).symm ((g x * (g x)ᵀ) *ᵥ xi.ofLp)⟫ := by
  ext xi; rw [hutchinsonTraceSample]
@[simp, grind =] theorem hutchinsonTraceSample_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x xi) :
    hutchinsonTraceSample V g x xi = ⟪∇ (fun y ↦ ⟪xi, ∇ V y⟫) x,
      (WithLp.equiv 2 (Fin d → ℝ)).symm ((g x * (g x)ᵀ) *ᵥ xi.ofLp)⟫ := by
  rw [hutchinsonTraceSample]

/-- Monte Carlo Hutchinson Hessian trace estimator over `M` probe vectors. -/
def hutchinsonTraceEstimator (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (xis : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, hutchinsonTraceSample V g x (xis i)
theorem hutchinsonTraceEstimator_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hutchinsonTraceEstimator V g x = fun xis : Fin M → EuclideanSpace ℝ (Fin d) ↦
      (1 / (M : ℝ)) * ∑ i : Fin M, hutchinsonTraceSample V g x (xis i) := by
  ext xis; rw [hutchinsonTraceEstimator]
@[simp, grind =] theorem hutchinsonTraceEstimator_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (x)
    (xis : Fin M → EuclideanSpace ℝ (Fin d)) : hutchinsonTraceEstimator V g x xis =
      (1 / (M : ℝ)) * ∑ i : Fin M, hutchinsonTraceSample V g x (xis i) := by
  rw [hutchinsonTraceEstimator]

/-- Detached rank-one (`r = 1`) vector-Jacobian product trace `⟪g(x), ∇(y ↦ ⟪g(x), ∇ V y⟫)(x)⟫`. -/
def rankOneVJPTrace (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪g x, ∇ (fun y ↦ ⟪g x, ∇ V y⟫) x⟫
theorem rankOneVJPTrace_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (g) :
    rankOneVJPTrace V g = fun x ↦ ⟪g x, ∇ (fun y ↦ ⟪g x, ∇ V y⟫) x⟫ := by
  ext x; rw [rankOneVJPTrace]
@[simp, grind =] theorem rankOneVJPTrace_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (g x) :
    rankOneVJPTrace V g x = ⟪g x, ∇ (fun y ↦ ⟪g x, ∇ V y⟫) x⟫ := by rw [rankOneVJPTrace]

end LossesAndEstimators
end
end Papers.arxiv_2405_11406
end
