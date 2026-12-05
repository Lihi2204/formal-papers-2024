module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18182.GradientRegularity.Sobolev

import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gradient Regularity via State and Adjoint Regularity

$W_1^\infty(0, 1; \mathbb{R}^d)$ lifts and uniqueness of state and adjoint trajectories, relative
Gâteaux differentiability, Lipschitz continuity, Carathéodory measurability, dominated expectation
differentiation for the risk-neutral and sample-average reduced objectives, and deterministic
Sobolev-ball containment of the reduced gradient for the uncertain affine-control problem of
Melnikov and Milz (`arXiv:2407.18182v2`, Section 4), formalized under standard Lean axioms. Publicly
re-exports `Papers.arxiv_2407_18182.GradientRegularity.Sobolev`.

## Main declarations

- State, adjoint, and gradient $W_1^\infty$ estimates: `IsStateSobolevInftySolution`,
  `stateSobolevInfty`, `existsUnique_stateSobolevInfty`, `IsAdjointSobolevInftySolution`,
  `adjointSobolevInfty`, `existsUnique_adjointSobolevInfty`, `reducedGradSobolevInfty`,
  `eLpNorm_reducedGradL2_top_le`, `norm_reducedGradL2_le`, `norm_prev_reducedGradSobolevInfty_le`,
  `norm_weakFDeriv_reducedGradSobolevInfty_le`, `w1InftyNorm_reducedGradSobolevInfty_le`.
- Relative Gâteaux calculus & expectation interchange:
  `lipschitzOnWith_reducedCost_effectiveDomain`, `hasRelGateauxGradAt_reducedCost`,
  `differentiableRelGateauxOn_reducedCost`, `relGateauxGrad_reducedCost_eq`,
  `relGateauxGrad_reducedCost_coeFn_ae`, `lipschitzOnWith_relGateauxGrad_reducedCost`,
  `continuousOn_reducedCost_effectiveDomain`, `measurable_reducedCost_effectiveDomain`,
  `continuousOn_relGateauxGrad_reducedCost`, `stronglyMeasurable_relGateauxGrad_reducedCost`,
  `measurable_relGateauxGrad_reducedCost`, `expectedReducedCost`, `saaReducedCost`,
  `integrable_reducedCost_of_mem_openBall`, `integrable_reducedGradL2`,
  `hasRelGateauxGradAt_expectedReducedCost`, `differentiableRelGateauxOn_expectedReducedCost`,
  `relGateauxGrad_expectedReducedCost_eq`, `hasRelGateauxGradAt_saaReducedCost`,
  `differentiableRelGateauxOn_saaReducedCost`, `relGateauxGrad_saaReducedCost_eq`.
- Main gradient regularity theorem: `reducedGradL2_mem_w1InftyClosedBall`,
  `relGateauxGrad_reducedCost_mem_w1InftyClosedBall`, `relGateauxGrad_reducedCost_mem_w12BallInL2`,
  `gradient_regularity`, `exists_initial_bound_gradient_regularity`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`):
`\label{eq:objective-functions}`, and
`\label{eq:adjointstabilityestimates}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 3. State, Adjoint, and Gradient $W_1^\infty$ Estimates -/

section StateAdjointSobolevEstimates

private lemma volume_restrict_Ioo_univ_gr : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨volume_restrict_Ioo_univ_gr⟩


/-- Weak $W_1^\infty(0, 1; \mathbb{R}^n)$ solution predicate for the parameterized state initial
value problem $\dot{x}(t, \xi) = f_0(x(t, \xi), \xi) + f_1(x(t, \xi), \xi) u(t)$,
$x(0, \xi) = x_0(\xi)$, formulated via a continuous representative on `[0, 1]` and the weak time
derivative `weakFDeriv _ w · 1`. -/
def IsStateSobolevInftySolution {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (w : VectorSobolevInfty n) : Prop :=
  ∃ x : ℝ → StateSpace n, ContinuousOn x (Set.Icc 0 1) ∧ x 0 = x₀ ξ ∧
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] x ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 = affineControlRHS f₀ f₁ (x t) (u t) ξ

theorem isStateSobolevInftySolution_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (w : VectorSobolevInfty n) :
    IsStateSobolevInftySolution f₀ f₁ x₀ u ξ w =
      (∃ x : ℝ → StateSpace n, ContinuousOn x (Set.Icc 0 1) ∧ x 0 = x₀ ξ ∧
        ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] x ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 =
            affineControlRHS f₀ f₁ (x t) (u t) ξ) := by
  rfl

@[simp, grind =]
theorem isStateSobolevInftySolution_iff {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ} {w : VectorSobolevInfty n} :
    IsStateSobolevInftySolution f₀ f₁ x₀ u ξ w ↔
      ∃ x : ℝ → StateSpace n, ContinuousOn x (Set.Icc 0 1) ∧ x 0 = x₀ ξ ∧
        ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] x ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 =
            affineControlRHS f₀ f₁ (x t) (u t) ξ := by
  rfl

/-- Canonical $W_1^\infty(0, 1; \mathbb{R}^n)$ state trajectory associated with `stateTraj`. -/
noncomputable def stateSobolevInfty {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) : VectorSobolevInfty n :=
  sobolevInftyOfCurve (stateTraj f₀ f₁ x₀ u ξ)

theorem stateSobolevInfty_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    stateSobolevInfty f₀ f₁ x₀ u ξ = sobolevInftyOfCurve (stateTraj f₀ f₁ x₀ u ξ) := by
  rfl

/-- Weak $W_1^\infty(0, 1; \mathbb{R}^n)$ solution predicate for the parameterized adjoint terminal
value problem $\dot{p}(t, \xi) = -D_x f(x^u(t, \xi), u(t), \xi)^* p(t, \xi)$,
$p(1, \xi) = \nabla_x F(x^u(1, \xi), \xi)$. -/
def IsAdjointSobolevInftySolution {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (w : VectorSobolevInfty n) : Prop :=
  ∃ p : ℝ → StateSpace n, ContinuousOn p (Set.Icc 0 1) ∧
    p 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ ∧
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] p ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 =
        -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (p t)

theorem isAdjointSobolevInftySolution_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (w : VectorSobolevInfty n) :
    IsAdjointSobolevInftySolution f₀ f₁ F x₀ u ξ w =
      (∃ p : ℝ → StateSpace n, ContinuousOn p (Set.Icc 0 1) ∧
        p 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ ∧
        ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] p ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 =
            -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (p t)) := by
  rfl

@[simp, grind =]
theorem isAdjointSobolevInftySolution_iff {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ}
    {w : VectorSobolevInfty n} :
    IsAdjointSobolevInftySolution f₀ f₁ F x₀ u ξ w ↔
      ∃ p : ℝ → StateSpace n, ContinuousOn p (Set.Icc 0 1) ∧
        p 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ ∧
        ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] p ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w t 1 =
            -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (p t) := by
  rfl

/-- Canonical $W_1^\infty(0, 1; \mathbb{R}^n)$ adjoint trajectory associated with `adjointTraj`. -/
noncomputable def adjointSobolevInfty {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    VectorSobolevInfty n :=
  sobolevInftyOfCurve (adjointTraj f₀ f₁ F x₀ u ξ)

theorem adjointSobolevInfty_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    adjointSobolevInfty f₀ f₁ F x₀ u ξ = sobolevInftyOfCurve (adjointTraj f₀ f₁ F x₀ u ξ) := by
  rfl

/-- Canonical $W_1^\infty(0, 1; \mathbb{R}^m)$ lift of `reducedGradCurve`. -/
noncomputable def reducedGradSobolevInfty {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    VectorSobolevInfty m :=
  sobolevInftyOfCurve (reducedGradCurve f₀ f₁ F x₀ u ξ)

theorem reducedGradSobolevInfty_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    reducedGradSobolevInfty f₀ f₁ F x₀ u ξ =
      sobolevInftyOfCurve (reducedGradCurve f₀ f₁ F x₀ u ξ) := by
  rfl

section UnderTubeAndRegularity

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

private lemma exists_ae_norm_deriv_stateTraj_bound
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (stateTraj f₀ f₁ x₀ u ξ) t‖ ≤ M₁ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_stateTraj hX hR hu ξ)
  refine ⟨rhsLipschitzConst Lf rψ * (M₀ + 2 * rψ + 1), ?_⟩
  filter_upwards [ae_norm_deriv_stateTraj_le hX hR hu ξ,
    ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  exact ht.trans (mul_le_mul_of_nonneg_left
    (by linarith [hM₀ t (Ioo_subset_Icc_self htIoo)])
    (rhsLipschitzConst_pos hR.lf_pos rψ).le)

/-- Almost-everywhere agreement of `stateSobolevInfty` with `stateTraj` on `(0, 1)`. -/
theorem prev_stateSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n))
      (stateSobolevInfty f₀ f₁ x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      stateTraj f₀ f₁ x₀ u ξ := by
  obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_stateTraj_bound hX hR hu ξ
  rw [stateSobolevInfty_def,
    sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_stateTraj hX hR hu ξ) hM₁]
  exact prev_sobolevInftyOfAC_coeFn_ae _ _

/-- Almost-everywhere weak derivative formula for `stateSobolevInfty` on `(0, 1)`. -/
theorem weakFDeriv_stateSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n))
      (stateSobolevInfty f₀ f₁ x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv (stateTraj f₀ f₁ x₀ u ξ) t) := by
  obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_stateTraj_bound hX hR hu ξ
  rw [stateSobolevInfty_def,
    sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_stateTraj hX hR hu ξ) hM₁]
  exact weakFDeriv_sobolevInftyOfAC_coeFn_ae _ _

/-- `stateSobolevInfty` satisfies `IsStateSobolevInftySolution` on `(0, 1)`. -/
theorem isStateSobolevInftySolution_stateSobolevInfty
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    IsStateSobolevInftySolution f₀ f₁ x₀ u ξ (stateSobolevInfty f₀ f₁ x₀ u ξ) := by
  refine ⟨stateTraj f₀ f₁ x₀ u ξ, continuousOn_stateTraj hX hR hu ξ,
    stateTraj_initial hX hR hu ξ, prev_stateSobolevInfty_coeFn_ae hX hR hu ξ, ?_⟩
  filter_upwards [weakFDeriv_stateSobolevInfty_coeFn_ae hX hR hu ξ,
    ae_hasDerivAt_stateTraj hX hR hu ξ] with t hwf hd
  rw [hwf, ContinuousLinearMap.toSpanSingleton_apply, one_smul, hd.deriv]

/-- **Existence, uniqueness, and stability of the $W_1^\infty(0, 1; \mathbb{R}^n)$ state solution**:
for every `u ∈ lInftyOpenBall m (2 * rψ)` and `ξ : Ξ` (given `∀ ξ, ‖x₀ ξ‖ ≤ V₀`),
`stateSobolevInfty f₀ f₁ x₀ u ξ` is the unique $W_1^\infty(0, 1; \mathbb{R}^n)$ solution of the
state IVP and satisfies the $L^\infty$ and a.e. stability bounds. -/
theorem existsUnique_stateSobolevInfty (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    (∃! w : VectorSobolevInfty n, IsStateSobolevInftySolution f₀ f₁ x₀ u ξ w) ∧
      ‖TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n)) (stateSobolevInfty f₀ f₁ x₀ u ξ)‖ ≤
        (1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) (stateSobolevInfty f₀ f₁ x₀ u ξ) t‖ ≤
          (1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n)) (stateSobolevInfty f₀ f₁ x₀ u ξ) t‖ ≤
          rhsLipschitzConst Lf rψ *
            (‖TauCeti.WeakDerivStep.prev (mu := volume)
                (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
                (ContinuousLinearMap.id ℝ (VectorLpInfty n))
                (stateSobolevInfty f₀ f₁ x₀ u ξ) t‖ + 2 * rψ + 1)) := by
  refine ⟨⟨stateSobolevInfty f₀ f₁ x₀ u ξ,
    isStateSobolevInftySolution_stateSobolevInfty hX hR hu ξ, fun w' hw' ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨y, hy_cont, hy0, hy_ae, hy_deriv⟩ := hw'
    have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ y
        (fun t ↦ affineControlRHS f₀ f₁ (y t) (u t) ξ) 1 :=
      (((TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w').hasWeakLineDerivOn 1).congr_ae
        hy_ae).congr_ae_deriv hy_deriv
    have hint : IntegrableOn (fun t ↦ affineControlRHS f₀ f₁ (y t) (u t) ξ) (Ioo 0 1) :=
      (integrableOn_rhs_of_continuousOn hR hy_cont u ξ).mono_set Ioo_subset_Icc_self
    have hy_sol : IsStateSolution f₀ f₁ x₀ u ξ y := ⟨hy_cont, fun t ht ↦ by
      have hsub := hw_line.integral_eq_sub hint hy_cont EventuallyEq.rfl
        (left_mem_Icc.mpr zero_le_one) ht
      rw [hy0] at hsub; exact eq_add_of_sub_eq' hsub.symm⟩
    have heq := eqOn_stateTraj_of_isStateSolution hX hR hu hy_sol
    refine TauCeti.WeakDerivStep.ext (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (base := ContinuousLinearMap.id ℝ (VectorLpInfty n)) (Lp.ext ?_)
    filter_upwards [hy_ae, prev_stateSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htIoo
    rw [ht1, ht2, heq (Ioo_subset_Icc_self htIoo)]
  · obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_stateTraj_bound hX hR hu ξ
    rw [stateSobolevInfty_def,
      sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_stateTraj hX hR hu ξ) hM₁]
    exact norm_prev_sobolevInftyOfAC_le _ _ (norm_stateTraj_le hX hR hV₀ hu ξ)
  · filter_upwards [prev_stateSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; exact norm_stateTraj_le hX hR hV₀ hu ξ t (Ioo_subset_Icc_self htIoo)
  · filter_upwards [prev_stateSobolevInfty_coeFn_ae hX hR hu ξ,
      weakFDeriv_stateSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_norm_deriv_stateTraj_le hX hR hu ξ] with t hprev hwf hderiv
    rwa [hwf, ContinuousLinearMap.norm_toSpanSingleton, hprev]

private lemma ae_norm_deriv_adjointTraj_le_const
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (adjointTraj f₀ f₁ F x₀ u ξ) t‖ ≤
        rhsLipschitzConst Lf rψ * ((1 + LF') * Real.exp (rhsLipschitzConst Lf rψ)) := by
  filter_upwards [ae_hasDerivAt_adjointTraj hX hR hu ξ,
    ae_norm_le_of_mem_lInftyOpenBall hu, ae_restrict_mem measurableSet_Ioo] with t hd hut htIoo
  rw [hd.deriv, norm_neg]
  have htIcc := Ioo_subset_Icc_self htIoo
  have hstep : ‖(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)‖ ≤
      ‖stateLinearOp f₀ f₁ x₀ u ξ t‖ * ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using
      (stateLinearOp f₀ f₁ x₀ u ξ t).adjoint.le_opNorm _
  exact hstep.trans (mul_le_mul
    (norm_fderiv_affineControlRHS_le hR (stateTraj_mem_tube hX hR hu ξ t htIcc) hut ξ)
    (norm_adjointTraj_le hX hR hu ξ t htIcc) (norm_nonneg _)
    (rhsLipschitzConst_pos hR.lf_pos rψ).le)

/-- Almost-everywhere agreement of `adjointSobolevInfty` with `adjointTraj` on `(0, 1)`. -/
theorem prev_adjointSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n))
      (adjointSobolevInfty f₀ f₁ F x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      adjointTraj f₀ f₁ F x₀ u ξ := by
  rw [adjointSobolevInfty_def,
    sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_adjointTraj hX hR hu ξ)
      (ae_norm_deriv_adjointTraj_le_const hX hR hu ξ)]
  exact prev_sobolevInftyOfAC_coeFn_ae _ _

/-- Almost-everywhere weak derivative formula for `adjointSobolevInfty` on `(0, 1)`. -/
theorem weakFDeriv_adjointSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty n))
      (adjointSobolevInfty f₀ f₁ F x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv (adjointTraj f₀ f₁ F x₀ u ξ) t) := by
  rw [adjointSobolevInfty_def,
    sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_adjointTraj hX hR hu ξ)
      (ae_norm_deriv_adjointTraj_le_const hX hR hu ξ)]
  exact weakFDeriv_sobolevInftyOfAC_coeFn_ae _ _

/-- `adjointSobolevInfty` satisfies `IsAdjointSobolevInftySolution` on `(0, 1)`. -/
theorem isAdjointSobolevInftySolution_adjointSobolevInfty
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    IsAdjointSobolevInftySolution f₀ f₁ F x₀ u ξ (adjointSobolevInfty f₀ f₁ F x₀ u ξ) := by
  refine ⟨adjointTraj f₀ f₁ F x₀ u ξ, continuousOn_adjointTraj hX hR hu ξ,
    adjointTraj_terminal hX hR hu ξ, prev_adjointSobolevInfty_coeFn_ae hX hR hu ξ, ?_⟩
  filter_upwards [weakFDeriv_adjointSobolevInfty_coeFn_ae hX hR hu ξ,
    ae_hasDerivAt_adjointTraj hX hR hu ξ] with t hwf hd
  rw [hwf, ContinuousLinearMap.toSpanSingleton_apply, one_smul, hd.deriv]

/-- **Existence, uniqueness, and stability of the $W_1^\infty(0, 1; \mathbb{R}^n)$ adjoint
solution**: for every `u ∈ lInftyOpenBall m (2 * rψ)` and `ξ : Ξ`,
`adjointSobolevInfty f₀ f₁ F x₀ u ξ` is the unique $W_1^\infty(0, 1; \mathbb{R}^n)$ solution of the
adjoint TVP and satisfies the $L^\infty$ and a.e. stability estimates. -/
theorem existsUnique_adjointSobolevInfty (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    (∃! w : VectorSobolevInfty n, IsAdjointSobolevInftySolution f₀ f₁ F x₀ u ξ w) ∧
      ‖TauCeti.WeakDerivStep.prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty n))
          (adjointSobolevInfty f₀ f₁ F x₀ u ξ)‖ ≤
        (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n))
            (adjointSobolevInfty f₀ f₁ F x₀ u ξ) t‖ ≤
          (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty n))
            (adjointSobolevInfty f₀ f₁ F x₀ u ξ) t‖ ≤
          rhsLipschitzConst Lf rψ *
            ‖TauCeti.WeakDerivStep.prev (mu := volume)
                (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
                (ContinuousLinearMap.id ℝ (VectorLpInfty n))
                (adjointSobolevInfty f₀ f₁ F x₀ u ξ) t‖) := by
  refine ⟨⟨adjointSobolevInfty f₀ f₁ F x₀ u ξ,
    isAdjointSobolevInftySolution_adjointSobolevInfty hX hR hu ξ, fun w' hw' ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨p, hp_cont, hp1, hp_ae, hp_deriv⟩ := hw'
    have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ p
        (fun t ↦ -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (p t)) 1 :=
      (((TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty n)) w').hasWeakLineDerivOn 1).congr_ae
        hp_ae).congr_ae_deriv hp_deriv
    have hint : IntegrableOn (fun t ↦ -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (p t)) (Ioo 0 1) :=
      ((isCaratheodoryLipschitzOn_adjoint hX hR hu ξ).integrableOn_comp hp_cont).mono_set
        Ioo_subset_Icc_self
    have hp_sol : IsAdjointSolution f₀ f₁ F x₀ u ξ p := ⟨hp_cont, fun t ht ↦ by
      have hsub := hw_line.integral_eq_sub hint hp_cont EventuallyEq.rfl ht
        (right_mem_Icc.mpr zero_le_one)
      rw [hp1, intervalIntegral.integral_neg] at hsub
      exact (by
        have h2 : gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ =
            -(∫ s in t..1, (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s)) + p t :=
          eq_add_of_sub_eq hsub.symm
        rw [h2]; abel)⟩
    have heq := eqOn_adjointTraj_of_isAdjointSolution hX hR hu hp_sol
    refine TauCeti.WeakDerivStep.ext (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (base := ContinuousLinearMap.id ℝ (VectorLpInfty n)) (Lp.ext ?_)
    filter_upwards [hp_ae, prev_adjointSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htIoo
    rw [ht1, ht2, heq (Ioo_subset_Icc_self htIoo)]
  · rw [adjointSobolevInfty_def,
      sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_adjointTraj hX hR hu ξ)
        (ae_norm_deriv_adjointTraj_le_const hX hR hu ξ)]
    exact norm_prev_sobolevInftyOfAC_le _ _ (norm_adjointTraj_le hX hR hu ξ)
  · filter_upwards [prev_adjointSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; exact norm_adjointTraj_le hX hR hu ξ t (Ioo_subset_Icc_self htIoo)
  · filter_upwards [prev_adjointSobolevInfty_coeFn_ae hX hR hu ξ,
      weakFDeriv_adjointSobolevInfty_coeFn_ae hX hR hu ξ,
      ae_norm_deriv_adjointTraj_le hX hR hu ξ] with t hprev hwf hderiv
    rwa [hwf, ContinuousLinearMap.norm_toSpanSingleton, hprev]

private lemma exists_ae_norm_deriv_reducedGradCurve_bound
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (reducedGradCurve f₀ f₁ F x₀ u ξ) t‖ ≤ M₁ := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  obtain ⟨V₀, -, hV₀⟩ := hX.exists_initial_bound hrψ
  exact ⟨_, ae_norm_deriv_reducedGradCurve_le_of_mem_openBall hX hR hV₀ hu ξ⟩

/-- Almost-everywhere agreement of `reducedGradSobolevInfty` with `reducedGradCurve` on `(0, 1)`. -/
theorem prev_reducedGradSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m))
      (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      reducedGradCurve f₀ f₁ F x₀ u ξ := by
  obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_reducedGradCurve_bound hX hR hu ξ
  rw [reducedGradSobolevInfty_def,
    sobolevInftyOfCurve_eq
      (absolutelyContinuousOnInterval_reducedGradCurve_of_mem_openBall hX hR hu ξ) hM₁]
  exact prev_sobolevInftyOfAC_coeFn_ae _ _

/-- Almost-everywhere weak derivative formula for `reducedGradSobolevInfty` on `(0, 1)`. -/
theorem weakFDeriv_reducedGradSobolevInfty_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ⇑(TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m))
      (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ
        (deriv (reducedGradCurve f₀ f₁ F x₀ u ξ) t) := by
  obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_reducedGradCurve_bound hX hR hu ξ
  rw [reducedGradSobolevInfty_def,
    sobolevInftyOfCurve_eq
      (absolutelyContinuousOnInterval_reducedGradCurve_of_mem_openBall hX hR hu ξ) hM₁]
  exact weakFDeriv_sobolevInftyOfAC_coeFn_ae _ _

/-- Embedding `reducedGradSobolevInfty` into `ControlSpace m` recovers `reducedGradL2`. -/
theorem sobolevInftyToControl_reducedGradSobolevInfty
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    sobolevInftyToControl m (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ) =
      reducedGradL2 f₀ f₁ F x₀ u ξ := by
  refine Lp.ext ((sobolevInftyToControl_coeFn_ae _).trans ?_)
  exact (prev_reducedGradSobolevInfty_coeFn_ae hX hR hu ξ).trans
    (reducedGradL2_coeFn_ae hX hR hu ξ).symm

/-- **Essential-supremum bound on `reducedGradL2`** for `u ∈ effectiveDomain ψ`:
`eLpNorm (reducedGradL2 ... u ξ) ⊤ (volume.restrict (Ioo 0 1)) ≤ ENNReal.ofReal R₀`. -/
theorem eLpNorm_reducedGradL2_top_le (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    MeasureTheory.eLpNorm (reducedGradL2 f₀ f₁ F x₀ u ξ) ⊤
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal (gradRadiusBase Lf LF' rψ) := by
  have hrψ := hψ.rψ_pos
  have hu_cl := hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith) hu_cl
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [reducedGradL2_coeFn_ae hX hR hu_op ξ,
    ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  rw [ht, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal
    ((norm_reducedGradCurve_le hX hR hrψ hu_cl ξ t (Ioo_subset_Icc_self htIoo)).trans_eq
      (gradRadiusBase_apply Lf LF' rψ).symm)

/-- Uniform $L^2$-norm bound `‖reducedGradL2 f₀ f₁ F x₀ u ξ‖ ≤ gradRadiusBase Lf LF' rψ` for
`u ∈ effectiveDomain ψ`. -/
theorem norm_reducedGradL2_le (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    ‖reducedGradL2 f₀ f₁ F x₀ u ξ‖ ≤ gradRadiusBase Lf LF' rψ :=
  norm_le_of_mem_lInftyClosedBall ⟨(gradRadiusBase_pos hR.lf_pos hR.lf'_pos rψ).le,
    eLpNorm_reducedGradL2_top_le hψ hX hR hu ξ⟩

/-- $L^\infty$-norm bound on the value component of `reducedGradSobolevInfty` for
`u ∈ effectiveDomain ψ`. -/
theorem norm_prev_reducedGradSobolevInfty_le (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    ‖TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m))
      (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ)‖ ≤ gradRadiusBase Lf LF' rψ := by
  have hrψ := hψ.rψ_pos
  have hu_cl := hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith) hu_cl
  obtain ⟨M₁, hM₁⟩ := exists_ae_norm_deriv_reducedGradCurve_bound hX hR hu_op ξ
  rw [reducedGradSobolevInfty_def,
    sobolevInftyOfCurve_eq
      (absolutelyContinuousOnInterval_reducedGradCurve_of_mem_openBall hX hR hu_op ξ) hM₁]
  exact norm_prev_sobolevInftyOfAC_le _ _ fun t ht ↦
    (norm_reducedGradCurve_le hX hR hrψ hu_cl ξ t ht).trans_eq
      (gradRadiusBase_apply Lf LF' rψ).symm

/-- **Essential-supremum bound on the weak derivative of the reduced gradient** for
`u ∈ effectiveDomain ψ`: `‖weakFDeriv _ (reducedGradSobolevInfty ... u ξ)‖ ≤ gradDerivRadius`. -/
theorem norm_weakFDeriv_reducedGradSobolevInfty_le (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m))
      (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ)‖ ≤ gradDerivRadius Lf LF' rψ V₀ := by
  have hrψ := hψ.rψ_pos
  have hu_cl := hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)
  have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (reducedGradCurve f₀ f₁ F x₀ u ξ) t‖ ≤ gradDerivRadius Lf LF' rψ V₀ := by
    filter_upwards [ae_norm_deriv_reducedGradCurve_le hX hR hrψ hV₀ hu_cl ξ] with t ht
    refine ht.trans_eq ?_
    rw [gradDerivRadius_apply, gradRadiusBase_apply]
    ring
  rw [reducedGradSobolevInfty_def,
    sobolevInftyOfCurve_eq (absolutelyContinuousOnInterval_reducedGradCurve hX hR hrψ hu_cl ξ) hae]
  exact norm_weakFDeriv_sobolevInftyOfAC_le _ hae

/-- Sum-norm $W_1^\infty$ bound `w1InftyNorm (reducedGradSobolevInfty ... u ξ) ≤ gradSobolevRadius`.
-/
theorem w1InftyNorm_reducedGradSobolevInfty_le (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    w1InftyNorm (reducedGradSobolevInfty f₀ f₁ F x₀ u ξ) ≤
      gradSobolevRadius Lf LF' rψ V₀ := by
  rw [w1InftyNorm_apply, gradSobolevRadius_apply]
  exact add_le_add (norm_prev_reducedGradSobolevInfty_le hψ hX hR hu ξ)
    (norm_weakFDeriv_reducedGradSobolevInfty_le hψ hX hR hV₀ hu ξ)

end UnderTubeAndRegularity
end StateAdjointSobolevEstimates

/-! ### 4. Relative Gâteaux Differentiability, Carathéodory Properties, and Expectation -/

section ReducedObjectiveGateauxAndExpectation

/-- Expected reduced control objective
$g(u) := \mathbb{E}[T(u, \xi)] = \int_\Omega F(x^u(1, \xi(\omega)), \xi(\omega))\,\mathrm{d}P$.
-/
noncomputable def expectedReducedCost {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) : ℝ :=
  ∫ ω, reducedCost f₀ f₁ F x₀ u (ξ ω) ∂P

theorem expectedReducedCost_def {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) :
    expectedReducedCost f₀ f₁ F x₀ P ξ = fun u ↦ ∫ ω, reducedCost f₀ f₁ F x₀ u (ξ ω) ∂P := by
  rfl

@[simp, grind =]
theorem expectedReducedCost_apply {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    expectedReducedCost f₀ f₁ F x₀ P ξ u = ∫ ω, reducedCost f₀ f₁ F x₀ u (ξ ω) ∂P := by
  rfl

/-- Sample-average approximation (SAA) reduced control objective
$\widehat{g}_N(u, \omega) := \frac{1}{N} \sum_{i = 0}^{N - 1} T(u, \xi_i(\omega))$. -/
noncomputable def saaReducedCost {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) : ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, reducedCost f₀ f₁ F x₀ u (ξ i ω)

theorem saaReducedCost_def {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) :
    saaReducedCost f₀ f₁ F x₀ ξ ω =
      fun u ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, reducedCost f₀ f₁ F x₀ u (ξ i ω) := by
  rfl

@[simp, grind =]
theorem saaReducedCost_apply {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    saaReducedCost f₀ f₁ F x₀ ξ ω u =
      (N : ℝ)⁻¹ • ∑ i : Fin N, reducedCost f₀ f₁ F x₀ u (ξ i ω) := by
  rfl

section DeterministicAndCaratheodory

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- `LipschitzOnWith` of `u ↦ reducedCost f₀ f₁ F x₀ u ξ` on `effectiveDomain ψ` with Lipschitz
constant `reducedCostLipschitzConst Lf LF' rψ`. -/
theorem lipschitzOnWith_reducedCost_effectiveDomain (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (reducedCostLipschitzConst Lf LF' rψ))
      (fun u ↦ reducedCost f₀ f₁ F x₀ u ξ) (VariationalAnalysis.effectiveDomain ψ) :=
  (lipschitzOnWith_reducedCost hX hR ξ).mono
    ((VariationalAnalysis.effectiveDomain_eq_setOf_ne_top ψ ▸ hψ.setOf_ne_top_subset).trans
      (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith [hψ.rψ_pos])))

/-- Relative Gâteaux gradient of `reducedCost` on `lInftyClosedBall m rψ` (`0 < rψ`) relative to
`lInftyOpenBall m (2 * rψ)`. -/
theorem hasRelGateauxGradAt_reducedCost_of_mem_closedBall
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    VariationalAnalysis.HasRelGateauxGradAt (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) (reducedGradL2 f₀ f₁ F x₀ u ξ) u :=
  VariationalAnalysis.hasRelGateauxGradAt_iff.mpr fun _ hh ↦
    tendsto_slope_reducedCost hX hR hrψ hu hh ξ

/-- **Relative Gâteaux gradient of `reducedCost` on `effectiveDomain ψ`**: at every
`u ∈ effectiveDomain ψ`, `v ↦ reducedCost f₀ f₁ F x₀ v ξ` has relative Gâteaux gradient
`reducedGradL2 f₀ f₁ F x₀ u ξ` relative to `lInftyOpenBall m (2 * rψ)`. -/
theorem hasRelGateauxGradAt_reducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    VariationalAnalysis.HasRelGateauxGradAt (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) (reducedGradL2 f₀ f₁ F x₀ u ξ) u :=
  hasRelGateauxGradAt_reducedCost_of_mem_closedBall hX hR hψ.rψ_pos
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)) ξ

/-- Relative Gâteaux differentiability of `reducedCost` on `effectiveDomain ψ` relative to
`lInftyOpenBall m (2 * rψ)`. -/
theorem differentiableRelGateauxOn_reducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    VariationalAnalysis.DifferentiableRelGateauxOn (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) (VariationalAnalysis.effectiveDomain ψ) :=
  fun _ hu ↦ ⟨_, hasRelGateauxGradAt_reducedCost hψ hX hR hu ξ⟩

/-- Identification of `VariationalAnalysis.relGateauxGrad` with `reducedGradL2` on
`lInftyClosedBall m rψ` (`0 < rψ`) via dense radial span. -/
theorem relGateauxGrad_reducedCost_eq_of_mem_closedBall
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) u = reducedGradL2 f₀ f₁ F x₀ u ξ :=
  VariationalAnalysis.relGateauxGrad_eq_of_dense (dense_span_radial_lInftyOpenBall hrψ hu)
    (hasRelGateauxGradAt_reducedCost_of_mem_closedBall hX hR hrψ hu ξ)

/-- **Adjoint representation of the relative Gâteaux gradient**: for `u ∈ effectiveDomain ψ`,
`relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ) (lInftyOpenBall m (2 * rψ)) u` equals
`reducedGradL2 f₀ f₁ F x₀ u ξ`. -/
theorem relGateauxGrad_reducedCost_eq (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) u = reducedGradL2 f₀ f₁ F x₀ u ξ :=
  relGateauxGrad_reducedCost_eq_of_mem_closedBall hX hR hψ.rψ_pos
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)) ξ

/-- Pointwise a.e. formula $[\nabla_u T(u, \xi)](t) = f_1(x^u(t, \xi), \xi)^* p^u(t, \xi)$ on
`(0, 1)` for `u ∈ effectiveDomain ψ`. -/
theorem relGateauxGrad_reducedCost_coeFn_ae (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      (VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u : ControlSpace m) t =
        (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t) := by
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall
    (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  rw [relGateauxGrad_reducedCost_eq hψ hX hR hu ξ]
  exact reducedGradL2_coeFn_ae hX hR hu_op ξ

/-- **Lipschitz continuity of `relGateauxGrad (reducedCost ...)` on `effectiveDomain ψ`** with
strictly positive constant `reducedGradLipschitzConst Lf LF' rψ`. -/
theorem lipschitzOnWith_relGateauxGrad_reducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (reducedGradLipschitzConst Lf LF' rψ))
      (fun u ↦ VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u)
      (VariationalAnalysis.effectiveDomain ψ) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [relGateauxGrad_reducedCost_eq hψ hX hR hu ξ, relGateauxGrad_reducedCost_eq hψ hX hR hv ξ]
  have hle := (lipschitzOnWith_reducedGradL2 hX hR hψ.rψ_pos ξ).dist_le_mul
    u (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
    v (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hv))
  simpa only [dist_eq_norm] using hle

/-- Carathéodory continuity in `u ∈ effectiveDomain ψ` of `reducedCost`. -/
theorem continuousOn_reducedCost_effectiveDomain (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ContinuousOn (fun u ↦ reducedCost f₀ f₁ F x₀ u ξ) (VariationalAnalysis.effectiveDomain ψ) :=
  (lipschitzOnWith_reducedCost_effectiveDomain hψ hX hR ξ).continuousOn

/-- Carathéodory measurability in `ξ : Ξ` of `reducedCost` for `u ∈ effectiveDomain ψ`. -/
theorem measurable_reducedCost_effectiveDomain (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    Measurable (fun ξ ↦ reducedCost f₀ f₁ F x₀ u ξ) :=
  measurable_reducedCost hX hR hx₀
    (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)))

/-- Carathéodory continuity in `u ∈ effectiveDomain ψ` of `relGateauxGrad (reducedCost ...)`. -/
theorem continuousOn_relGateauxGrad_reducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ContinuousOn
      (fun u ↦ VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u)
      (VariationalAnalysis.effectiveDomain ψ) :=
  (lipschitzOnWith_relGateauxGrad_reducedCost hψ hX hR ξ).continuousOn

/-- Carathéodory strong Bochner measurability in `ξ : Ξ` of `relGateauxGrad (reducedCost ...)` for
`u ∈ effectiveDomain ψ`. -/
theorem stronglyMeasurable_relGateauxGrad_reducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    StronglyMeasurable (fun ξ ↦
      VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u) := by
  have heq : (fun ξ ↦ VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) u) = fun ξ ↦ reducedGradL2 f₀ f₁ F x₀ u ξ :=
    funext (relGateauxGrad_reducedCost_eq hψ hX hR hu)
  rw [heq]
  exact stronglyMeasurable_reducedGradL2 hX hR hx₀
    (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)))

/-- Borel measurability in `ξ : Ξ` of `relGateauxGrad (reducedCost ...)` for
`u ∈ effectiveDomain ψ`. -/
theorem measurable_relGateauxGrad_reducedCost
    {mC : MeasurableSpace (ControlSpace m)} (hBC : @BorelSpace (ControlSpace m) _ mC)
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    @Measurable Ξ (ControlSpace m) _ mC (fun ξ ↦
      VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u) :=
  let _m := mC
  let _h := hBC
  (stronglyMeasurable_relGateauxGrad_reducedCost hψ hX hR hx₀ hu).measurable

end DeterministicAndCaratheodory

section ExpectationAndSAA

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : MeasureTheory.Measure Ω}
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Integrability of `ω ↦ reducedCost f₀ f₁ F x₀ w (ξ ω)` across all
`w ∈ lInftyOpenBall m (2 * rψ)` from integrability at `w = 0`. -/
theorem integrable_reducedCost_of_mem_openBall [IsProbabilityMeasure P]
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {w : ControlSpace m} (hw : w ∈ lInftyOpenBall m (2 * rψ)) :
    Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ w (ξ ω)) P := by
  have h0_mem : (0 : ControlSpace m) ∈ lInftyOpenBall m (2 * rψ) :=
    zero_mem_lInftyOpenBall (pos_of_mem_lInftyOpenBall hw)
  have hasm : AEStronglyMeasurable (fun ω ↦ reducedCost f₀ f₁ F x₀ w (ξ ω)) P :=
    (measurable_reducedCost hX hR hx₀ hw).comp_aemeasurable hξ |>.aestronglyMeasurable
  refine (hint₀.norm.add
    (integrable_const (reducedCostLipschitzConst Lf LF' rψ * ‖w‖))).mono' hasm
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := abs_reducedCost_sub_le hX hR hw h0_mem (ξ ω)
  rw [sub_zero] at hlip
  rw [Real.norm_eq_abs]
  have htri : |reducedCost f₀ f₁ F x₀ w (ξ ω)| ≤
      |reducedCost f₀ f₁ F x₀ 0 (ξ ω)| +
        |reducedCost f₀ f₁ F x₀ w (ξ ω) - reducedCost f₀ f₁ F x₀ 0 (ξ ω)| := by
    simpa only [add_sub_cancel] using abs_add_le (reducedCost f₀ f₁ F x₀ 0 (ξ ω))
      (reducedCost f₀ f₁ F x₀ w (ξ ω) - reducedCost f₀ f₁ F x₀ 0 (ξ ω))
  simp only [Real.norm_eq_abs]
  exact htri.trans (add_le_add le_rfl hlip)

/-- Bochner integrability of `ω ↦ reducedGradL2 f₀ f₁ F x₀ u (ξ ω)` for `u ∈ effectiveDomain ψ`.
-/
theorem integrable_reducedGradL2 [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    Integrable (fun ω ↦ reducedGradL2 f₀ f₁ F x₀ u (ξ ω)) P := by
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall
    (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  have hasm : AEStronglyMeasurable (fun ω ↦ reducedGradL2 f₀ f₁ F x₀ u (ξ ω)) P :=
    (stronglyMeasurable_reducedGradL2 hX hR hx₀ hu_op).aestronglyMeasurable.comp_aemeasurable hξ
  exact (integrable_const (gradRadiusBase Lf LF' rψ)).mono' hasm
    (Eventually.of_forall fun ω ↦ norm_reducedGradL2_le hψ hX hR hu (ξ ω))

/-- **Relative Gâteaux gradient of `expectedReducedCost`** via dominated expectation interchange:
at every `u ∈ effectiveDomain ψ`, `expectedReducedCost f₀ f₁ F x₀ P ξ` has relative Gâteaux
gradient `∫ ω, reducedGradL2 f₀ f₁ F x₀ u (ξ ω) ∂P` relative to `lInftyOpenBall m (2 * rψ)`. -/
theorem hasRelGateauxGradAt_expectedReducedCost [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.HasRelGateauxGradAt (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ)) (∫ ω, reducedGradL2 f₀ f₁ F x₀ u (ξ ω) ∂P) u := by
  have hconv := convex_lInftyOpenBall m (2 * rψ)
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall
    (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  have hint : ∀ w ∈ lInftyOpenBall m (2 * rψ),
      Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ w (ξ ω)) P :=
    fun _ hw ↦ integrable_reducedCost_of_mem_openBall hX hR hx₀ hξ hint₀ hw
  have hgrad : ∀ ω, VariationalAnalysis.HasRelGateauxGradAt
      (fun v ↦ reducedCost f₀ f₁ F x₀ v (ξ ω)) (lInftyOpenBall m (2 * rψ))
      (reducedGradL2 f₀ f₁ F x₀ u (ξ ω)) u :=
    fun ω ↦ hasRelGateauxGradAt_reducedCost hψ hX hR hu (ξ ω)
  have hlip : ∀ ω, LipschitzOnWith (Real.toNNReal (reducedCostLipschitzConst Lf LF' rψ))
      (fun v ↦ reducedCost f₀ f₁ F x₀ v (ξ ω)) (lInftyOpenBall m (2 * rψ)) :=
    fun ω ↦ lipschitzOnWith_reducedCost (Lf := Lf) (LF' := LF') hX hR (ξ ω)
  have hintg : Integrable (fun ω ↦ reducedGradL2 f₀ f₁ F x₀ u (ξ ω)) P :=
    integrable_reducedGradL2 hψ hX hR hx₀ hξ hu
  rw [expectedReducedCost_def]
  exact VariationalAnalysis.hasRelGateauxGradAt_integral
    (T := fun v ω ↦ reducedCost f₀ f₁ F x₀ v (ξ ω))
    (gradT := fun v ω ↦ reducedGradL2 f₀ f₁ F x₀ v (ξ ω))
    (L := Real.toNNReal (reducedCostLipschitzConst Lf LF' rψ))
    hconv hu_op hint hgrad hlip hintg

/-- **Relative Gâteaux differentiability of `expectedReducedCost`** on `effectiveDomain ψ` relative
to `lInftyOpenBall m (2 * rψ)`. -/
theorem differentiableRelGateauxOn_expectedReducedCost [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P) :
    VariationalAnalysis.DifferentiableRelGateauxOn (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ)) (VariationalAnalysis.effectiveDomain ψ) :=
  fun _ hu ↦ ⟨_, hasRelGateauxGradAt_expectedReducedCost hψ hX hR hx₀ hξ hint₀ hu⟩

/-- **Bochner expectation formula for `relGateauxGrad (expectedReducedCost ...)`** on
`effectiveDomain ψ`. -/
theorem relGateauxGrad_expectedReducedCost_eq [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ)) u = ∫ ω, reducedGradL2 f₀ f₁ F x₀ u (ξ ω) ∂P :=
  VariationalAnalysis.relGateauxGrad_eq_of_dense
    (dense_span_radial_lInftyOpenBall hψ.rψ_pos
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)))
    (hasRelGateauxGradAt_expectedReducedCost hψ hX hR hx₀ hξ hint₀ hu)

/-- Interchange of `relGateauxGrad` and Bochner expectation $\nabla_u \mathbb{E}[T(u, \xi)] =
\mathbb{E}[\nabla_u T(u, \xi)]$ on `effectiveDomain ψ`. -/
theorem relGateauxGrad_expectedReducedCost_eq_integral_relGateauxGrad [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ)) u =
        ∫ ω, VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ξ ω))
          (lInftyOpenBall m (2 * rψ)) u ∂P := by
  rw [relGateauxGrad_expectedReducedCost_eq hψ hX hR hx₀ hξ hint₀ hu]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    (relGateauxGrad_reducedCost_eq hψ hX hR hu (ξ ω)).symm)

omit [MeasurableSpace Ω] in
/-- **Relative Gâteaux gradient of `saaReducedCost`** on `effectiveDomain ψ` relative to
`lInftyOpenBall m (2 * rψ)`. -/
theorem hasRelGateauxGradAt_saaReducedCost {N : ℕ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.HasRelGateauxGradAt (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, reducedGradL2 f₀ f₁ F x₀ u (ξ i ω)) u :=
  VariationalAnalysis.hasRelGateauxGradAt_fin_avg fun i ↦
    hasRelGateauxGradAt_reducedCost hψ hX hR hu (ξ i ω)

omit [MeasurableSpace Ω] in
/-- Relative Gâteaux differentiability of `saaReducedCost` on `effectiveDomain ψ` relative to
`lInftyOpenBall m (2 * rψ)`. -/
theorem differentiableRelGateauxOn_saaReducedCost {N : ℕ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω) :
    VariationalAnalysis.DifferentiableRelGateauxOn (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ)) (VariationalAnalysis.effectiveDomain ψ) :=
  fun _ hu ↦ ⟨_, hasRelGateauxGradAt_saaReducedCost hψ hX hR ξ ω hu⟩

omit [MeasurableSpace Ω] in
/-- **Sample-average formula for `relGateauxGrad (saaReducedCost ...)`** on `effectiveDomain ψ`. -/
theorem relGateauxGrad_saaReducedCost_eq {N : ℕ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ)) u =
        (N : ℝ)⁻¹ • ∑ i : Fin N, reducedGradL2 f₀ f₁ F x₀ u (ξ i ω) :=
  VariationalAnalysis.relGateauxGrad_eq_of_dense
    (dense_span_radial_lInftyOpenBall hψ.rψ_pos
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)))
    (hasRelGateauxGradAt_saaReducedCost hψ hX hR ξ ω hu)

omit [MeasurableSpace Ω] in
/-- Interchange of `relGateauxGrad` and empirical averaging $\nabla \widehat{g}_N(u) =
\frac{1}{N} \sum_{i = 0}^{N - 1} \nabla_u T(u, \xi_i)$ on `effectiveDomain ψ`. -/
theorem relGateauxGrad_saaReducedCost_eq_sum_relGateauxGrad {N : ℕ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ)) u =
        (N : ℝ)⁻¹ • ∑ i : Fin N,
          VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ξ i ω))
            (lInftyOpenBall m (2 * rψ)) u := by
  rw [relGateauxGrad_saaReducedCost_eq hψ hX hR ξ ω hu]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (relGateauxGrad_reducedCost_eq hψ hX hR hu (ξ i ω)).symm

end ExpectationAndSAA
end ReducedObjectiveGateauxAndExpectation

/-! ### 5. Gradient Regularity in $W_1^\infty(0, 1; \mathbb{R}^m)$ and $W_1^2(0, 1; \mathbb{R}^m)$
-/

section MainGradientRegularity

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Containment of `reducedGradL2` in `w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀)` for
every `u ∈ effectiveDomain ψ` and `ξ : Ξ`. -/
theorem reducedGradL2_mem_w1InftyClosedBall (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    reducedGradL2 f₀ f₁ F x₀ u ξ ∈ w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀) := by
  have hV₀_nn : 0 ≤ V₀ := (norm_nonneg (x₀ ξ)).trans (hV₀ ξ)
  have hu_op := lInftyClosedBall_subset_lInftyOpenBall
    (show rψ < 2 * rψ by linarith [hψ.rψ_pos])
    (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  exact mem_w1InftyClosedBall_iff.mpr ⟨reducedGradSobolevInfty f₀ f₁ F x₀ u ξ,
    ⟨(gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hψ.rψ_pos.le hV₀_nn).le,
      w1InftyNorm_reducedGradSobolevInfty_le hψ hX hR hV₀ hu ξ⟩,
    sobolevInftyToControl_reducedGradSobolevInfty hX hR hu_op ξ⟩

/-- **Gradient Regularity in $W_1^\infty(0, 1; \mathbb{R}^m)$**: for every `u ∈ effectiveDomain ψ`
and `ξ : Ξ`, the relative Gâteaux gradient of `reducedCost` lies in the deterministic closed
$W_1^\infty$-ball of radius `gradSobolevRadius Lf LF' rψ V₀`. -/
theorem relGateauxGrad_reducedCost_mem_w1InftyClosedBall (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) u ∈ w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀) := by
  rw [relGateauxGrad_reducedCost_eq hψ hX hR hu ξ]
  exact reducedGradL2_mem_w1InftyClosedBall hψ hX hR hV₀ hu ξ

/-- **Gradient Regularity in $W_1^2(0, 1; \mathbb{R}^m)$**: for every `u ∈ effectiveDomain ψ` and
`ξ : Ξ`, the relative Gâteaux gradient of `reducedCost` lies in the deterministic closed
$W_1^2$-ball `MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem relGateauxGrad_reducedCost_mem_w12BallInL2 (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) (ξ : Ξ) :
    VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
      (lInftyOpenBall m (2 * rψ)) u ∈
        MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀) :=
  w1InftyClosedBall_subset_w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀)
    (relGateauxGrad_reducedCost_mem_w1InftyClosedBall hψ hX hR hV₀ hu ξ)

/-- **Combined Gradient Regularity Theorem**: under `IsBoundedControlRegularizer`,
`HasInvariantCompactTube`, `HasDynamicalCostRegularity`, and `∀ ξ, ‖x₀ ξ‖ ≤ V₀`, every relative
Gâteaux gradient $\nabla_u T(u, \xi)$ for $(u, \xi) \in \mathrm{dom}(\psi) \times \Xi$ lies in
$\overline{\mathbb{B}}_{W_1^\infty(0, 1; \mathbb{R}^m)}(0; R) \subseteq
\overline{\mathbb{B}}_{W_1^2(0, 1; \mathbb{R}^m)}(0; R)$ with $R = \mathrm{gradSobolevRadius}$. -/
theorem gradient_regularity (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀) :
    (∀ u ∈ VariationalAnalysis.effectiveDomain ψ, ∀ ξ : Ξ,
      VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
        (lInftyOpenBall m (2 * rψ)) u ∈ w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀)) ∧
      w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀) ⊆
        MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀) :=
  ⟨fun _ hu ξ ↦ relGateauxGrad_reducedCost_mem_w1InftyClosedBall hψ hX hR hV₀ hu ξ,
    w1InftyClosedBall_subset_w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀)⟩

/-- Tube-derived form of `gradient_regularity` obtaining `V₀ > 0` directly from
`HasInvariantCompactTube.exists_initial_bound`. -/
theorem exists_initial_bound_gradient_regularity (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') :
    ∃ V₀ : ℝ, 0 < V₀ ∧ (∀ ξ, ‖x₀ ξ‖ ≤ V₀) ∧
      (∀ u ∈ VariationalAnalysis.effectiveDomain ψ, ∀ ξ : Ξ,
        VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v ξ)
          (lInftyOpenBall m (2 * rψ)) u ∈ w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀)) ∧
      w1InftyClosedBall m (gradSobolevRadius Lf LF' rψ V₀) ⊆
        MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀) := by
  obtain ⟨V₀, hV₀_pos, hV₀⟩ := hX.exists_initial_bound hψ.rψ_pos
  exact ⟨V₀, hV₀_pos, hV₀, gradient_regularity hψ hX hR hV₀⟩

end MainGradientRegularity

end Papers.arxiv_2407_18182
