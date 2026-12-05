module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Chiara Segala, and Giuseppe
Visconti, "Controllability of continuous networks and a kernel-based learning approximation",
arXiv:2403.08690 (v1), https://arxiv.org/abs/2403.08690v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2403_08690/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_08690.MeanFieldLimit
public import Papers.arxiv_2403_08690.MicroControllability
public import Papers.arxiv_2403_08690.MicroHumControllability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean-Field Controllability and Hilbert Uniqueness Method (HUM) Duality

Formalizes the first half of Section 3 (`\label{sec:control_pb}`, lines 83–151) of Michael Herty,
Chiara Segala, and Giuseppe Visconti, *Controllability of continuous networks and a kernel-based
learning approximation* (`arXiv:2403.08690v1`), covering Definition 2, Proposition 2, and
Theorem 3 under standard Lean axioms.

## Main declarations

- **Mean-field controllability (Definition 2)**: `Dynamics.IsMeanFieldControllableFor`,
  `Dynamics.IsMeanFieldControllable`, `Dynamics.isMeanFieldControllableFor_id_dirac`,
  `Dynamics.not_isMeanFieldControllable_id_one`.
- **Linear characteristic & adjoint flows, Prop. 2 & Thm. 3**: `Dynamics.linearMeanFieldFlow`,
  `Dynamics.zeroInitLinearMeanFieldFlow`, `Dynamics.adjointMeanFieldFlow`,
  `Dynamics.linearMeanFieldFlow_terminal_inner_eq`, `Dynamics.linearMeanFieldFlow_lp_inner_eq`,
  `Dynamics.zeroInitLinearMeanFieldFlow_lp_inner_eq`, `Dynamics.meanFieldHumControl`,
  `Dynamics.meanFieldHumOp`, `Dynamics.inner_meanFieldHumOp_eq_integral_sq`,
  `Dynamics.isSymmetric_meanFieldHumOp`, `Dynamics.meanFieldZeroInitReachable`,
  `Dynamics.meanFieldZeroInitReachable_eq_range_humOp`,
  `Dynamics.range_meanFieldHumOp_eq_const`.

## Source correspondence

- `Sections/Control_problem.tex`, lines 83–91:
  `Dynamics.IsMeanFieldControllableFor`, `Dynamics.IsMeanFieldControllable`,
  `Dynamics.isMeanFieldControllableFor_id_dirac`, `Dynamics.not_isMeanFieldControllable_id_one`.
- `Sections/Control_problem.tex`, lines 91–113 (`\eqref{eq:flow}`, `\eqref{eq:flow_adj}`):
  `Dynamics.linearMeanFieldFlow`, `Dynamics.zeroInitLinearMeanFieldFlow`,
  `Dynamics.adjointMeanFieldFlow`.
- `Sections/Control_problem.tex`, lines 116–133:
  `Dynamics.linearMeanFieldFlow_terminal_inner_eq`, `Dynamics.linearMeanFieldFlow_lp_inner_eq`,
  `Dynamics.zeroInitLinearMeanFieldFlow_lp_inner_eq`.
- `Sections/Control_problem.tex`, lines 135–151 (`\eqref{eq:control_flow}`):
  `Dynamics.meanFieldHumControl`, `Dynamics.meanFieldHumOp`,
  `Dynamics.inner_meanFieldHumOp_eq_integral_sq`, `Dynamics.isSymmetric_meanFieldHumOp`,
  `Dynamics.meanFieldZeroInitReachable`, `Dynamics.range_meanFieldHumOp_eq_const`,
  `Dynamics.meanFieldZeroInitReachable_eq_range_humOp`.

## Formalization notes

- **Linear-activation mean-field controllability (`\label{def:meso:controllab}`,
  `Sections/Control_problem.tex:83–91`)**:
  `Dynamics.not_isMeanFieldControllable_id_one` proves that Definition 2 cannot hold universally
  for `σ = id` in `d = 1` (characteristic pushforwards cannot split `\delta_0` into
  `\frac12 \delta_{-1} + \frac12 \delta_1`), while `Dynamics.isMeanFieldControllableFor_id_dirac`
  proves Dirac-to-Dirac controllability.
- **Duality identity in Proposition 2 (`\label{prop:flow}`,
  `Sections/Control_problem.tex:116–133`)**:
  `Dynamics.linearMeanFieldFlow_lp_inner_eq` restores the omitted initial-condition boundary term
  `\langle x_0(x), \Lambda(t_0; \lambda^T(x)) \rangle` and replaces Lebesgue `L^2(\mathbb{R}^d)`
  (where nonzero constant `b(t)` and `x \mapsto x` fail `L^2`-integrability) with `L^2(\mu_0)` for
  any finite measure `\mu_0`; `Dynamics.zeroInitLinearMeanFieldFlow_lp_inner_eq` records the
  zero-initial-state form.
- **Mean-field HUM operator in Theorem 3 (`\label{thm:flow}`,
  `Sections/Control_problem.tex:135–151`)**:
  For time-only controls `b(t)`, `Dynamics.meanFieldHumControl` uses the `\mu_0`-averaged adjoint
  control `b(s) = \int \Lambda(s; \lambda^T(x))\,d\mu_0(x)` on `L^2(\mu_0)` with zero initial
  state, and `Dynamics.meanFieldZeroInitReachable_eq_range_humOp` and
  `Dynamics.range_meanFieldHumOp_eq_const` show both `\mathcal{R}_\Phi` and
  `\Gamma_\Phi(L^2(\mu_0))` coincide with the spatially constant fields `x \mapsto z` (while
  `(x, y)`-dependent controls `b(t, x, y)` are formalized via the extended flow in
  `ExtendedMeanFieldFlow.lean`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### 1. Mean-Field Controllability (Definition 2) -/

section Controllability

/-- Mean-field controllability between two finite-first-moment probability distributions
`μ₀, ν ∈ 𝒫₁(ℝ^d)` on `[0, T]` (`T > 0`): there exist Lipschitz controls `(w, b)` on `[0, T]` and
a Lipschitz scalar activation `σ` whose characteristic flow `Dynamics.neuralCharFlow` satisfies
`Φ_T # μ₀ = ν`. -/
def IsMeanFieldControllableFor {d : ℕ} (σ : ℝ → ℝ) (T : ℝ)
    (μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (hT : 0 < T),
    Integrable norm (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∧
    Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∃ (Lσ : ℝ≥0) (hσ : LipschitzWith Lσ σ)
      (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin d))
      (Lw Lb : ℝ≥0)
      (hw : LipschitzOnWith Lw (fun t i j ↦ w t i j) (Set.Icc 0 T))
      (hb : LipschitzOnWith Lb b (Set.Icc 0 T)),
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ neuralCharFlow hσ hT.le hw.continuousOn hb.continuousOn x T) =
        (ν : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `Dynamics.IsMeanFieldControllableFor`. -/
theorem isMeanFieldControllableFor_def {d : ℕ} (σ : ℝ → ℝ) (T : ℝ)
    (μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsMeanFieldControllableFor σ T μ₀ ν =
      (∃ (hT : 0 < T),
        Integrable norm (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∧
        Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∃ (Lσ : ℝ≥0) (hσ : LipschitzWith Lσ σ)
          (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin d))
          (Lw Lb : ℝ≥0)
          (hw : LipschitzOnWith Lw (fun t i j ↦ w t i j) (Set.Icc 0 T))
          (hb : LipschitzOnWith Lb b (Set.Icc 0 T)),
          (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map
            (fun x ↦ neuralCharFlow hσ hT.le hw.continuousOn hb.continuousOn x T) =
            (ν : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Global mean-field controllability of the mean-field neural ODE with activation `σ` on `[0, T]`:
every pair `μ₀, ν ∈ 𝒫₁(ℝ^d)` is steered via `Dynamics.IsMeanFieldControllableFor σ T μ₀ ν`. -/
def IsMeanFieldControllable {d : ℕ} (σ : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ∀ μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
    Integrable norm (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) →
    Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin d))) →
    IsMeanFieldControllableFor σ T μ₀ ν

/-- Definitional unfolding of `Dynamics.IsMeanFieldControllable`. -/
theorem isMeanFieldControllable_def {d : ℕ} (σ : ℝ → ℝ) (T : ℝ) :
    IsMeanFieldControllable (d := d) σ T =
      (0 < T ∧ ∀ μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        Integrable norm (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) →
        Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin d))) →
        IsMeanFieldControllableFor σ T μ₀ ν) := by
  rfl

/-- With identity activation `σ = id` and any `T > 0`, any pair of Dirac distributions
`δ_{x₀}, δ_{y₀}` is mean-field controllable using `w ≡ 0` and constant bias `T⁻¹ • (y₀ - x₀)`. -/
theorem isMeanFieldControllableFor_id_dirac {d : ℕ} {T : ℝ} (hT : 0 < T)
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    IsMeanFieldControllableFor id T
      ⟨Measure.dirac x₀, inferInstance⟩ ⟨Measure.dirac y₀, inferInstance⟩ := by
  let w : ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 0
  let b : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ T⁻¹ • (y₀ - x₀)
  have hw : LipschitzOnWith 0 (fun t i j ↦ w t i j) (Set.Icc 0 T) :=
    (LipschitzWith.const (0 : Fin d → Fin d → ℝ)).lipschitzOnWith
  have hb : LipschitzOnWith 0 b (Set.Icc 0 T) :=
    (LipschitzWith.const (T⁻¹ • (y₀ - x₀))).lipschitzOnWith
  refine ⟨hT, integrable_dirac (by simp), integrable_dirac (by simp),
    1, LipschitzWith.id, w, b, 0, 0, hw, hb, ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + (t * T⁻¹) • (y₀ - x₀)
  have hsol : IsNeuralODESolOn id w b 0 T x₀ γ := by
    refine isNeuralODESolOn_of_hasDerivWithinAt (by fun_prop) (by simp [γ])
      (fun t _ ↦ ?_) ?_
    · have hderiv : HasDerivAt γ (T⁻¹ • (y₀ - x₀)) t := by
        simpa only [one_mul, smul_smul] using
          (((hasDerivAt_id' t).mul_const T⁻¹).smul_const (y₀ - x₀)).const_add x₀
      simpa [γ, w, b, neuralODEField_id] using hderiv.hasDerivWithinAt
    · simp only [w, b, neuralODEField_id, map_zero, LinearMap.zero_apply, zero_add]
      exact (continuous_const.continuousOn).integrableOn_Icc
  have hterm : neuralCharFlow LipschitzWith.id hT.le hw.continuousOn hb.continuousOn x₀ T = y₀ := by
    rw [← hsol.eq_neuralCharFlow LipschitzWith.id hT.le hw.continuousOn hb.continuousOn
      (Set.right_mem_Icc.mpr hT.le)]
    simp [γ, hT.ne']
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      neuralCharFlow LipschitzWith.id hT.le hw.continuousOn hb.continuousOn x T :=
    (lipschitzWith_neuralCharFlow LipschitzWith.id hT.le
      hw.continuousOn hb.continuousOn T).continuous.measurable
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_dirac' hmeas, hterm]

/-- The unextended mean-field equation `\eqref{eq:meso}` with `σ = id` on `ℝ` (`d = 1`) is **not**
globally controllable across all `μ₀, ν ∈ 𝒫₁(ℝ)`: no deterministic characteristic flow can push
forward `δ₀` to the two-point mixture `2⁻¹ • δ_{-1} + 2⁻¹ • δ₁`. -/
theorem not_isMeanFieldControllable_id_one {T : ℝ} (hT : 0 < T) :
    ¬ IsMeanFieldControllable (d := 1) id T := by
  intro ⟨_, hctrl⟩
  let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h
    norm_num [p₁, p₂] at h0
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := ⟨Measure.dirac 0, inferInstance⟩
  let νm : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂
  have hν_prob : IsProbabilityMeasure νm := by
    refine ⟨?_⟩
    simp [νm, ENNReal.inv_two_add_inv_two]
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := ⟨νm, hν_prob⟩
  have hν_int : Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin 1))) := by
    change Integrable norm νm
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  obtain ⟨_, _, _, Lσ, hσ, w, b, Lw, Lb, hw, hb, hmap⟩ :=
    hctrl μ₀ ν (integrable_dirac (by simp)) hν_int
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
      neuralCharFlow hσ hT.le hw.continuousOn hb.continuousOn x T :=
    (lipschitzWith_neuralCharFlow hσ hT.le hw.continuousOn hb.continuousOn T).continuous.measurable
  let z : EuclideanSpace ℝ (Fin 1) :=
    neuralCharFlow hσ hT.le hw.continuousOn hb.continuousOn 0 T
  have hdirac : Measure.dirac z = νm := by
    simpa [μ₀, ν, z, Measure.map_dirac' hmeas] using hmap
  have heval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 1)) ↦ m ({z}ᶜ)) hdirac
  rw [Measure.dirac_apply' _ (measurableSet_singleton z).compl] at heval
  have hzero : νm ({z}ᶜ) = 0 := by simpa using heval.symm
  have hdirac_le (p : EuclideanSpace ℝ (Fin 1))
      (hsupp : (2⁻¹ : ℝ≥0∞) • Measure.dirac p ({z}ᶜ) ≤ νm ({z}ᶜ))
      (hp : p ∈ ({z}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) : False := by
    have hle : (2⁻¹ : ℝ≥0∞) ≤ νm ({z}ᶜ) := by simpa [hp] using hsupp
    rw [hzero] at hle
    norm_num at hle
  by_cases hzp : p₁ = z
  · exact hdirac_le p₂ (by simp [νm]) (by simp [← hzp, hp_ne.symm])
  · exact hdirac_le p₁ (by simp [νm]) (by simp [hzp])

end Controllability

/-! ### 2. Linear Characteristic & Adjoint Flows, Proposition 2, and Theorem 3 -/

section LinearMeanFieldHUM

/-- Linear mean-field characteristic flow `\partial_t \Phi(t, x_0) = w(t) \Phi(t, x_0) + b(t)`,
`\Phi(t_0, x_0) = x_0` (`\eqref{eq:flow}`). -/
noncomputable def linearMeanFieldFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  linearControlTrajectory hT hw (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x₀ b t

/-- Definitional unfolding of `Dynamics.linearMeanFieldFlow`. -/
theorem linearMeanFieldFlow_def {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearMeanFieldFlow hT hw b x₀ t =
      linearControlTrajectory hT hw (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x₀ b t := by
  unfold linearMeanFieldFlow; rfl

/-- Zero-initial-state linear mean-field characteristic flow `\Phi_0(t)` (`x_0 = 0`). -/
noncomputable def zeroInitLinearMeanFieldFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  linearMeanFieldFlow hT hw b 0 t

/-- Definitional unfolding of `Dynamics.zeroInitLinearMeanFieldFlow`. -/
theorem zeroInitLinearMeanFieldFlow_def {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    zeroInitLinearMeanFieldFlow hT hw b t = linearMeanFieldFlow hT hw b 0 t := by
  unfold zeroInitLinearMeanFieldFlow; rfl

/-- Backward adjoint characteristic flow `-\partial_t \Lambda(t) = w(t)^T \Lambda(t)`,
`\Lambda(T) = \lambda^T` (`\eqref{eq:flow_adj}`). -/
noncomputable def adjointMeanFieldFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  adjointTrajectory hT hw lamT t

/-- Definitional unfolding of `Dynamics.adjointMeanFieldFlow`. -/
theorem adjointMeanFieldFlow_def {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    adjointMeanFieldFlow hT hw lamT t = adjointTrajectory hT hw lamT t := by
  unfold adjointMeanFieldFlow; rfl

/-- Pointwise characteristic-adjoint pairing identity on `[t₀, T]`:
`⟪\Phi(T, x_0), \lambda^T⟫ = ⟪x_0, \Lambda(t_0)⟫ + \int_{t_0}^T ⟪b(s), \Lambda(s)⟫ ds`. -/
theorem linearMeanFieldFlow_terminal_inner_eq {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {b : ℝ → EuclideanSpace ℝ (Fin d)} (hb : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)))
    (x₀ lamT : EuclideanSpace ℝ (Fin d)) :
    ⟪linearMeanFieldFlow hT hw b x₀ T, lamT⟫_ℝ =
      ⟪x₀, adjointMeanFieldFlow hT hw lamT t₀⟫_ℝ +
        ∫ s in t₀..T, ⟪b s, adjointMeanFieldFlow hT hw lamT s⟫_ℝ := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ⊤
      (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const (1 : Matrix (Fin d) (Fin d) ℝ)
  have hsol := isLinearControlSolOn_linearControlTrajectory hT hw h1 x₀ hb
  have hid := inner_terminal_sub_prop_adjoint_eq_integral hT hw h1 hb hsol lamT
  have htr : ∀ v : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ v = v := by
    intro v; ext i; simp
  have hinit : ⟪Matrix.toEuclideanLin (linFundMatrix hT hw T) x₀, lamT⟫ =
      ⟪x₀, adjointMeanFieldFlow hT hw lamT t₀⟫ := by
    rw [adjointMeanFieldFlow_def, adjointTrajectory_def, linFundMatrixInv_init,
      Matrix.transpose_one, one_mul]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [inner_sub_left, sub_eq_iff_eq_add', hinit] at hid
  simpa only [linearMeanFieldFlow_def, adjointMeanFieldFlow_def, htr] using hid

private noncomputable def adjointFlowCLM {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin
    ((linFundMatrixInv hT hw s)ᵀ * (linFundMatrix hT hw T)ᵀ)).toContinuousLinearMap

private lemma adjointFlowCLM_apply {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    adjointFlowCLM hT hw s v = adjointMeanFieldFlow hT hw v s := by
  unfold adjointFlowCLM
  rw [adjointMeanFieldFlow_def, adjointTrajectory_def]
  rfl

/-- **Proposition 2 (`\label{prop:flow}`, `Control_problem.tex`, lines 116–133)**:
for any finite measure `μ₀` on `ℝ^d`, `x₀(·), λ^T(·) ∈ L²(μ₀; ℝ^d)`, and
`b ∈ L²((t₀, T); ℝ^d)`, the `L²(μ₀)` terminal pairing satisfies
`∫ ⟪Φ(T, x₀(x)), λ^T(x)⟫ dμ₀(x) =`
`∫ ⟪x₀(x), Λ(t₀; λ^T(x))⟫ dμ₀(x) + ∫_{t₀}^T ⟪b(s), ∫ Λ(s; λ^T(x)) dμ₀(x)⟫ ds`. -/
theorem linearMeanFieldFlow_lp_inner_eq {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {b : ℝ → EuclideanSpace ℝ (Fin d)} (hb : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {x₀Field lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : MemLp x₀Field 2 μ₀) (hlamT : MemLp lamTField 2 μ₀) :
    ∫ x, ⟪linearMeanFieldFlow hT hw b (x₀Field x) T, lamTField x⟫ ∂μ₀ =
      (∫ x, ⟪x₀Field x, adjointMeanFieldFlow hT hw (lamTField x) t₀⟫ ∂μ₀) +
        ∫ s in t₀..T,
          ⟪b s, ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀⟫ := by
  have hlamT_int : Integrable lamTField μ₀ := hlamT.integrable (by norm_num)
  let vbar : EuclideanSpace ℝ (Fin d) := ∫ x, lamTField x ∂μ₀
  have hcomm_adj : ∀ s : ℝ,
      ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀ =
        adjointMeanFieldFlow hT hw vbar s := fun s ↦ by
    simpa only [adjointFlowCLM_apply] using (adjointFlowCLM hT hw s).integral_comp_comm hlamT_int
  have htime_eq :
      ∫ s in t₀..T, ⟪b s, ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀⟫ =
        ∫ x, ⟪zeroInitLinearMeanFieldFlow hT hw b T, lamTField x⟫ ∂μ₀ := by
    simp_rw [hcomm_adj]
    have h0 := linearMeanFieldFlow_terminal_inner_eq hT hw hb 0 vbar
    simp only [inner_zero_left, zero_add] at h0
    rw [← h0]
    exact ((innerSL ℝ (zeroInitLinearMeanFieldFlow hT hw b T)).integral_comp_comm hlamT_int).symm
  let ΦT : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin (linFundMatrix hT hw T)).toContinuousLinearMap
  have hsplit : ∀ x,
      ⟪linearMeanFieldFlow hT hw b (x₀Field x) T, lamTField x⟫ =
        ⟪x₀Field x, adjointMeanFieldFlow hT hw (lamTField x) t₀⟫ +
          ⟪zeroInitLinearMeanFieldFlow hT hw b T, lamTField x⟫ := by
    intro x
    have hlin : linearMeanFieldFlow hT hw b (x₀Field x) T =
        ΦT (x₀Field x) + zeroInitLinearMeanFieldFlow hT hw b T := by
      simp [linearMeanFieldFlow_def, zeroInitLinearMeanFieldFlow_def, linearControlTrajectory_def,
        map_add, ΦT]
    have hb0_mem : MemLp (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) 2
        (volume.restrict (Set.Ioo t₀ T)) := MemLp.zero
    have hb0 := linearMeanFieldFlow_terminal_inner_eq hT hw hb0_mem (x₀Field x) (lamTField x)
    simp only [inner_zero_left, intervalIntegral.integral_zero, add_zero] at hb0
    rw [hlin, inner_add_left]
    congr 1
    simpa [linearMeanFieldFlow_def, linearControlTrajectory_def, ΦT] using hb0
  have hint1 : Integrable
      (fun x ↦ ⟪x₀Field x, adjointMeanFieldFlow hT hw (lamTField x) t₀⟫) μ₀ := by
    have hadj_memLp : MemLp (fun x ↦ adjointMeanFieldFlow hT hw (lamTField x) t₀) 2 μ₀ := by
      simp_rw [← adjointFlowCLM_apply]
      exact hlamT.of_le_mul
        ((adjointFlowCLM hT hw t₀).continuous.comp_aestronglyMeasurable hlamT.aestronglyMeasurable)
        (c := ‖adjointFlowCLM hT hw t₀‖)
        (Eventually.of_forall fun x ↦ (adjointFlowCLM hT hw t₀).le_opNorm (lamTField x))
    refine (hx₀.norm.integrable_mul hadj_memLp.norm).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact AEStronglyMeasurable.inner hx₀.aestronglyMeasurable hadj_memLp.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm (x₀Field x) (adjointMeanFieldFlow hT hw (lamTField x) t₀)
  have hint2 : Integrable (fun x ↦ ⟪zeroInitLinearMeanFieldFlow hT hw b T, lamTField x⟫) μ₀ :=
    (innerSL ℝ (zeroInitLinearMeanFieldFlow hT hw b T)).integrable_comp hlamT_int
  simp_rw [hsplit]
  rw [integral_add hint1 hint2, htime_eq]

/-- Zero-initial-state specialization of Proposition 2 (`x₀Field = 0`). -/
theorem zeroInitLinearMeanFieldFlow_lp_inner_eq {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {b : ℝ → EuclideanSpace ℝ (Fin d)} (hb : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlamT : MemLp lamTField 2 μ₀) :
    ∫ x, ⟪zeroInitLinearMeanFieldFlow hT hw b T, lamTField x⟫ ∂μ₀ =
      ∫ s in t₀..T,
        ⟪b s, ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀⟫ := by
  have hz : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 μ₀ :=
    MemLp.zero
  have h := linearMeanFieldFlow_lp_inner_eq hT hw hb μ₀ hz hlamT
  simpa [zeroInitLinearMeanFieldFlow_def] using h

/-- Mean-field HUM control `b(s) = ∫_{ℝ^d} Λ(s; λ^T(x)) dμ₀(x)`
(`Control_problem.tex`, line 145). -/
noncomputable def meanFieldHumControl {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀

/-- Mean-field HUM operator `Γ_Φ(λ^T)` mapping a terminal adjoint field `λ^T` to the zero-initial
terminal trajectory `x ↦ Φ_0(T; meanFieldHumControl λ^T)` (`Control_problem.tex`, line 143). -/
noncomputable def meanFieldHumOp {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ zeroInitLinearMeanFieldFlow hT hw (meanFieldHumControl hT hw μ₀ lamTField) T

private lemma memLp_top_meanFieldHumControl {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlamT : MemLp lamTField 2 μ₀) :
    MemLp (meanFieldHumControl hT hw μ₀ lamTField) ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ⊤
      (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const (1 : Matrix (Fin d) (Fin d) ℝ)
  let vbar := ∫ x, lamTField x ∂μ₀
  have heq : meanFieldHumControl hT hw μ₀ lamTField = humControl hT hw (fun _ ↦ 1) vbar := by
    ext s i
    have hcomm : ∫ x, adjointMeanFieldFlow hT hw (lamTField x) s ∂μ₀ =
        adjointMeanFieldFlow hT hw vbar s := by
      simpa only [adjointFlowCLM_apply] using
        (adjointFlowCLM hT hw s).integral_comp_comm (hlamT.integrable (by norm_num))
    simp only [meanFieldHumControl, humControl_def]
    rw [hcomm, adjointMeanFieldFlow_def]
    simp
  rw [heq]
  exact memLp_top_humControl hT hw h1 vbar

/-- Symmetry of the mean-field HUM operator `Γ_Φ` on `L²(μ₀)`
(`Control_problem.tex`, lines 142–151). -/
theorem isSymmetric_meanFieldHumOp {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {lamT₁ lamT₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h1 : MemLp lamT₁ 2 μ₀) (h2 : MemLp lamT₂ 2 μ₀) :
    ∫ x, ⟪meanFieldHumOp hT hw μ₀ lamT₁ x, lamT₂ x⟫ ∂μ₀ =
      ∫ x, ⟪lamT₁ x, meanFieldHumOp hT hw μ₀ lamT₂ x⟫ ∂μ₀ := by
  have hb1 : MemLp (meanFieldHumControl hT hw μ₀ lamT₁) 2 (volume.restrict (Set.Ioo t₀ T)) :=
    (memLp_top_meanFieldHumControl hT hw μ₀ h1).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hb2 : MemLp (meanFieldHumControl hT hw μ₀ lamT₂) 2 (volume.restrict (Set.Ioo t₀ T)) :=
    (memLp_top_meanFieldHumControl hT hw μ₀ h2).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hp1 := zeroInitLinearMeanFieldFlow_lp_inner_eq hT hw hb1 μ₀ h2
  have hp2 := zeroInitLinearMeanFieldFlow_lp_inner_eq hT hw hb2 μ₀ h1
  simp only [meanFieldHumOp, meanFieldHumControl] at hp1 hp2 ⊢
  rw [hp1]
  have hcomm : ∫ s in t₀..T,
      ⟪∫ x, adjointMeanFieldFlow hT hw (lamT₁ x) s ∂μ₀,
        ∫ x, adjointMeanFieldFlow hT hw (lamT₂ x) s ∂μ₀⟫ =
      ∫ s in t₀..T,
        ⟪∫ x, adjointMeanFieldFlow hT hw (lamT₂ x) s ∂μ₀,
          ∫ x, adjointMeanFieldFlow hT hw (lamT₁ x) s ∂μ₀⟫ := by
    refine intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _
  rw [hcomm, ← hp2]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

/-- Nonnegativity of the quadratic form `⟪Γ_Φ(λ^T), λ^T⟫_{L²(μ₀)} = ∫_{t₀}^T ‖b(s)‖² ds ≥ 0`. -/
theorem inner_meanFieldHumOp_eq_integral_sq {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlamT : MemLp lamTField 2 μ₀) :
    ∫ x, ⟪meanFieldHumOp hT hw μ₀ lamTField x, lamTField x⟫ ∂μ₀ =
      ∫ s in t₀..T, ‖meanFieldHumControl hT hw μ₀ lamTField s‖ ^ 2 := by
  have hb := (memLp_top_meanFieldHumControl hT hw μ₀ hlamT).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hp := zeroInitLinearMeanFieldFlow_lp_inner_eq hT hw hb μ₀ hlamT
  simpa only [meanFieldHumOp, meanFieldHumControl, real_inner_self_eq_norm_sq] using hp

/-- Zero-initial-state reachable terminal vector fields `ℛ_Φ` for the linear mean-field equation
`\eqref{eq:flow}` under `L^∞((t₀, T); ℝ^d)` controls (`Control_problem.tex`, line 150). -/
def meanFieldZeroInitReachable {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ b : ℝ → EuclideanSpace ℝ (Fin d),
    MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
      ∀ x, zeroInitLinearMeanFieldFlow hT hw b T = y x}

private lemma exists_memLp_top_steers_unit {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ b : ℝ → EuclideanSpace ℝ (Fin d),
      MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
        zeroInitLinearMeanFieldFlow hT.le hw b T = z := by
  let v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (linFundMatrixInv hT.le hw T) z
  let b : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (T - t₀)⁻¹ • Matrix.toEuclideanLin (linFundMatrix hT.le hw (Set.projIcc t₀ T hT.le s)) v
  have hb_cont : Continuous b := by
    have hΦ_proj : Continuous fun s : ℝ ↦ linFundMatrix hT.le hw (Set.projIcc t₀ T hT.le s) :=
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_linFundMatrix hT.le hw)).comp
        continuous_projIcc
    have hprod : Continuous fun s : ℝ ↦
        Matrix.toEuclideanLin (linFundMatrix hT.le hw (Set.projIcc t₀ T hT.le s)) v :=
      (Matrix.continuous_uncurry_toEuclideanCLM.comp (hΦ_proj.prodMk continuous_const)).congr
        fun _ ↦ rfl
    exact (continuous_const (y := (T - t₀)⁻¹)).smul hprod
  have hb_top : MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont.continuousOn
    refine memLp_top_of_bound
      ((hb_cont.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hC s (Set.Ioo_subset_Icc_self hs)).trans (le_max_left C 0)
  refine ⟨b, hb_top, ?_⟩
  rw [zeroInitLinearMeanFieldFlow_def, linearMeanFieldFlow_def, linearControlTrajectory_def,
    zero_add]
  have hcongr : Set.EqOn
      (fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT.le hw s * 1) (b s))
      (fun _ ↦ (T - t₀)⁻¹ • v) (Set.uIcc t₀ T) := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs
    have hproj : (Set.projIcc t₀ T hT.le s : ℝ) = s :=
      congrArg Subtype.val (Set.projIcc_of_mem hT.le hs)
    have hmul : Matrix.toEuclideanLin (linFundMatrixInv hT.le hw s)
        (Matrix.toEuclideanLin (linFundMatrix hT.le hw s) v) = v := by
      have hid := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.toEuclideanLin M v)
        (linFundMatrixInv_mul_linFundMatrix hT.le hw hs)
      ext j
      have hlj := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) hid
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hlj
    simp only [mul_one, b, hproj, map_smul, hmul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp only [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hT.ne'), one_smul]
  dsimp only [v]
  have hidT := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.toEuclideanLin M z)
    (linFundMatrix_mul_linFundMatrixInv hT.le hw ⟨hT.le, le_rfl⟩)
  ext j
  have hlj := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) hidT
  simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hlj

/-- **Theorem 3 (`\label{thm:flow}`, `Control_problem.tex`, lines 148–151)**:
for any probability measure `μ₀` on `ℝ^d` and `t₀ < T`, the zero-initial-state reachable set
`ℛ_Φ` coincides with the range of the mean-field HUM operator `Γ_Φ` on `L²(μ₀; ℝ^d)`, and equals
all spatially constant vector fields `x ↦ z` (`z ∈ ℝ^d`). -/
theorem range_meanFieldHumOp_eq_const {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] :
    {y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) |
      ∃ lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        MemLp lamTField 2 μ₀ ∧ meanFieldHumOp hT.le hw μ₀ lamTField = y} =
      {y | ∃ z : EuclideanSpace ℝ (Fin d), y = fun _ ↦ z} := by
  ext y
  constructor
  · rintro ⟨lamTField, _, hy⟩
    exact ⟨zeroInitLinearMeanFieldFlow hT.le hw (meanFieldHumControl hT.le hw μ₀ lamTField) T,
      hy.symm⟩
  · rintro ⟨z, rfl⟩
    have h1 : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ⊤
        (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const (1 : Matrix (Fin d) (Fin d) ℝ)
    have hctrl1 : IsMicroControllable w (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t₀ T := by
      rw [isMicroControllable_iff]
      intro x₀ y₀
      let dz := y₀ - Matrix.toEuclideanLin (linFundMatrix hT.le hw T) x₀
      obtain ⟨b, hb_top, hbz⟩ := exists_memLp_top_steers_unit hT hw dz
      have hb_two : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)) :=
        hb_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
      refine ⟨b, hb_top, linearControlTrajectory hT.le hw (fun _ ↦ 1) x₀ b,
        isLinearControlSolOn_linearControlTrajectory hT.le hw h1 x₀ hb_two, ?_⟩
      rw [zeroInitLinearMeanFieldFlow_def, linearMeanFieldFlow_def, linearControlTrajectory_def,
        zero_add] at hbz
      rw [linearControlTrajectory_def, map_add, hbz]
      dsimp only [dz]
      abel
    obtain ⟨lamT₀, hlamT₀⟩ : z ∈ LinearMap.range (humOperator hT.le hw h1) := by
      rw [(isMicroControllable_iff_range_humOperator hT.le hw h1).mp hctrl1]
      exact Submodule.mem_top
    refine ⟨fun _ ↦ lamT₀, memLp_const lamT₀, ?_⟩
    have hctrl_eq : meanFieldHumControl hT.le hw μ₀ (fun _ ↦ lamT₀) =
        humControl hT.le hw (fun _ ↦ 1) lamT₀ := by
      ext s i
      have hcomm : ∫ _, adjointMeanFieldFlow hT.le hw lamT₀ s ∂μ₀ =
          adjointMeanFieldFlow hT.le hw lamT₀ s := by
        rw [integral_const, probReal_univ, one_smul]
      simp only [meanFieldHumControl, humControl_def]
      rw [hcomm, adjointMeanFieldFlow_def]
      simp
    funext _
    simp only [meanFieldHumOp, zeroInitLinearMeanFieldFlow_def, linearMeanFieldFlow_def, hctrl_eq]
    simpa [humOperator_apply] using hlamT₀

theorem meanFieldZeroInitReachable_eq_range_humOp {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] :
    meanFieldZeroInitReachable hT.le hw =
      {y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) |
        ∃ lamTField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          MemLp lamTField 2 μ₀ ∧ meanFieldHumOp hT.le hw μ₀ lamTField = y} := by
  rw [range_meanFieldHumOp_eq_const hT hw μ₀]
  ext y
  constructor
  · rintro ⟨b, _, hb⟩
    refine ⟨zeroInitLinearMeanFieldFlow hT.le hw b T, funext fun x ↦ (hb x).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨b, hb_top, hbz⟩ := exists_memLp_top_steers_unit hT hw z
    exact ⟨b, hb_top, fun _ ↦ hbz⟩

end LinearMeanFieldHUM

end Dynamics

end Papers.arxiv_2403_08690

end
