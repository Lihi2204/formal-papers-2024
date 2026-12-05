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

public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Papers.arxiv_2403_08690.MeanFieldControllability
public import Papers.arxiv_2403_08690.MeanFieldLimit
public import Papers.arxiv_2403_08690.MicroHumControllability
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended Autonomous Flow and Mean-Field Transport PDEs

Formalizes the second half of Section 3 (`\label{sec:control_pb}`, lines 153–245) of Michael Herty,
Chiara Segala, and Giuseppe Visconti, *Controllability of continuous networks and a kernel-based
learning approximation* (`arXiv:2403.08690v1`), under standard Lean axioms.

## Main declarations

- **Extended state space `ℝ^{3d}` & velocity field**: `Dynamics.ExtendedState`,
  `Dynamics.mkExtendedState`, `Dynamics.extStateX1`, `Dynamics.extStateX2`,
  `Dynamics.extStateX3`, `Dynamics.extendedFlowField`.
- **Extended autonomous flow & block conservation**: `Dynamics.extendedFlow`,
  `Dynamics.extendedFlow_zero`, `Dynamics.hasDerivAt_extendedFlow_of_mem_Icc`,
  `Dynamics.extStateX2_extendedFlow`, `Dynamics.extStateX3_extendedFlow`,
  `Dynamics.extStateX1_extendedFlow_eq_linearMeanFieldFlow`.
- **Extended continuity equation (Propositions 3 & 4)**: `Dynamics.extendedEmpiricalMeasure`,
  `Dynamics.isContinuityEquation_extendedEmpiricalMeasure`,
  `Dynamics.isContinuityEquation_map_extendedFlow`.
- **Exact mean-field marginal transport & concrete witness**:
  `Dynamics.exists_extendedFlow_transport_marginals`,
  `Dynamics.twoDim_extendedMeanField_witness`.

## Source correspondence

- `Sections/Control_problem.tex`, lines 153–192 (`\eqref{eq:flow:new}`–`\eqref{eq:bar_mu}`):
  `Dynamics.ExtendedState`, `Dynamics.mkExtendedState`, `Dynamics.extStateX1`,
  `Dynamics.extStateX2`, `Dynamics.extStateX3`, `Dynamics.extendedFlowField`,
  `Dynamics.extendedFlow`.
- `Sections/Control_problem.tex`, lines 196–224 (**Proposition 3**,
  `\eqref{emp}`): `Dynamics.extendedEmpiricalMeasure`,
  `Dynamics.isContinuityEquation_extendedEmpiricalMeasure`.
- `Sections/Control_problem.tex`, lines 227–244 (**Proposition 4** & marginal transport):
  `Dynamics.isContinuityEquation_map_extendedFlow`,
  `Dynamics.exists_extendedFlow_transport_marginals`,
  `Dynamics.twoDim_extendedMeanField_witness`.

## Formalization notes

- The extended autonomous flow `ξ_t` (`Dynamics.extendedFlow`) formalizes pointwise
  `(x, y)`-dependent bias controls `b(t, x, y)` from `\eqref{eq:flow:new}`–`\eqref{eq:flow_xi}`
  (`Sections/Control_problem.tex`, lines 153–192, `arXiv:2403.08690v1`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

section ExtendedAutonomousFlow

/-- Extended autonomous state space `ℝ^{3d}` (`ξ = (x₁, x₂, x₃)`) for
`\eqref{eq:flow_aut}`–`\eqref{eq:flow_xi}` (`Control_problem.tex`, line 161). -/
abbrev ExtendedState (d : ℕ) := EuclideanSpace ℝ (Fin (3 * d))

/-- First block `x₁ ∈ ℝ^d` (evolving state) of an extended state `ξ = (x₁, x₂, x₃) ∈ ℝ^{3d}`. -/
noncomputable def extStateX1 {d : ℕ} (ξ : ExtendedState d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ξ.ofLp (finProdFinEquiv (0, j))

/-- Second block `x₂ ∈ ℝ^d` (frozen initial state) of an extended state `ξ ∈ ℝ^{3d}`. -/
noncomputable def extStateX2 {d : ℕ} (ξ : ExtendedState d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ξ.ofLp (finProdFinEquiv (1, j))

/-- Third block `x₃ ∈ ℝ^d` (frozen target state) of an extended state `ξ ∈ ℝ^{3d}`. -/
noncomputable def extStateX3 {d : ℕ} (ξ : ExtendedState d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ξ.ofLp (finProdFinEquiv (2, j))

/-- Pack `(x₁, x₂, x₃) ∈ (ℝ^d)³` into `ExtendedState d = ℝ^{3d}`. -/
noncomputable def mkExtendedState {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    ExtendedState d :=
  WithLp.toLp 2 fun idx : Fin (3 * d) ↦
    match (finProdFinEquiv.symm idx).1 with
    | 0 => x₁.ofLp (finProdFinEquiv.symm idx).2
    | 1 => x₂.ofLp (finProdFinEquiv.symm idx).2
    | 2 => x₃.ofLp (finProdFinEquiv.symm idx).2

@[simp]
private lemma extStateX1_apply {d : ℕ} (ξ : ExtendedState d) (j : Fin d) :
    (extStateX1 ξ).ofLp j = ξ.ofLp (finProdFinEquiv (0, j)) := by
  unfold extStateX1; rfl

@[simp]
private lemma extStateX2_apply {d : ℕ} (ξ : ExtendedState d) (j : Fin d) :
    (extStateX2 ξ).ofLp j = ξ.ofLp (finProdFinEquiv (1, j)) := by
  unfold extStateX2; rfl

@[simp]
private lemma extStateX3_apply {d : ℕ} (ξ : ExtendedState d) (j : Fin d) :
    (extStateX3 ξ).ofLp j = ξ.ofLp (finProdFinEquiv (2, j)) := by
  unfold extStateX3; rfl

@[simp]
private lemma mkExtendedState_apply {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d))
    (idx : Fin (3 * d)) :
    (mkExtendedState x₁ x₂ x₃).ofLp idx =
      match (finProdFinEquiv.symm idx).1 with
      | 0 => x₁.ofLp (finProdFinEquiv.symm idx).2
      | 1 => x₂.ofLp (finProdFinEquiv.symm idx).2
      | 2 => x₃.ofLp (finProdFinEquiv.symm idx).2 := by
  unfold mkExtendedState; rfl

@[simp]
theorem extStateX1_mkExtendedState {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    extStateX1 (mkExtendedState x₁ x₂ x₃) = x₁ := by
  ext j; simp

@[simp]
theorem extStateX2_mkExtendedState {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    extStateX2 (mkExtendedState x₁ x₂ x₃) = x₂ := by
  ext j; simp

@[simp]
theorem extStateX3_mkExtendedState {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    extStateX3 (mkExtendedState x₁ x₂ x₃) = x₃ := by
  ext j; simp

@[simp]
theorem mkExtendedState_extState {d : ℕ} (ξ : ExtendedState d) :
    mkExtendedState (extStateX1 ξ) (extStateX2 ξ) (extStateX3 ξ) = ξ := by
  ext idx
  simp only [mkExtendedState_apply, extStateX1_apply, extStateX2_apply, extStateX3_apply]
  rcases h : finProdFinEquiv.symm idx with ⟨k, j⟩
  have hidx : idx = finProdFinEquiv (k, j) := (Equiv.symm_apply_eq finProdFinEquiv).mp h
  fin_cases k <;> simp [hidx]

@[simp]
theorem extStateX1_zero {d : ℕ} : extStateX1 (0 : ExtendedState d) = 0 := by ext j; simp

@[simp]
theorem extStateX2_zero {d : ℕ} : extStateX2 (0 : ExtendedState d) = 0 := by ext j; simp

@[simp]
theorem extStateX3_zero {d : ℕ} : extStateX3 (0 : ExtendedState d) = 0 := by ext j; simp

private lemma continuous_extStateX1 {d : ℕ} : Continuous (extStateX1 (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply (finProdFinEquiv (0, j))).comp
      (PiLp.continuous_ofLp 2 _))

private lemma continuous_extStateX2 {d : ℕ} : Continuous (extStateX2 (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply (finProdFinEquiv (1, j))).comp
      (PiLp.continuous_ofLp 2 _))

private lemma continuous_extStateX3 {d : ℕ} : Continuous (extStateX3 (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply (finProdFinEquiv (2, j))).comp
      (PiLp.continuous_ofLp 2 _))

private lemma continuous_mkExtendedState {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ mkExtendedState p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ (mkExtendedState p.1 p.2.1 p.2.2).ofLp idx) =
      fun p ↦ match (finProdFinEquiv.symm idx).1 with
        | 0 => p.1.ofLp (finProdFinEquiv.symm idx).2
        | 1 => p.2.1.ofLp (finProdFinEquiv.symm idx).2
        | 2 => p.2.2.ofLp (finProdFinEquiv.symm idx).2 := by
    funext p; exact mkExtendedState_apply p.1 p.2.1 p.2.2 idx
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ (mkExtendedState p.1 p.2.1 p.2.2).ofLp idx)
  rw [hfun]
  rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
  fin_cases k <;>
    exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp (by fun_prop))

private lemma norm_extStateBlock_le {d : ℕ} (ξ : ExtendedState d) (k : Fin 3) :
    ‖WithLp.toLp 2 fun j : Fin d ↦ ξ.ofLp (finProdFinEquiv (k, j))‖ ≤ ‖ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simpa using Finset.single_le_sum
    (f := fun r : Fin 3 ↦ ∑ j : Fin d, ‖ξ.ofLp (finProdFinEquiv (r, j))‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

private lemma norm_extStateX1_le {d : ℕ} (ξ : ExtendedState d) : ‖extStateX1 ξ‖ ≤ ‖ξ‖ :=
  norm_extStateBlock_le ξ 0

private lemma norm_extStateX2_le {d : ℕ} (ξ : ExtendedState d) : ‖extStateX2 ξ‖ ≤ ‖ξ‖ :=
  norm_extStateBlock_le ξ 1

private lemma norm_extStateX3_le {d : ℕ} (ξ : ExtendedState d) : ‖extStateX3 ξ‖ ≤ ‖ξ‖ :=
  norm_extStateBlock_le ξ 2

private lemma norm_mkExtendedState_le {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    ‖mkExtendedState x₁ x₂ x₃‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ := by
  have heq : mkExtendedState x₁ x₂ x₃ =
      mkExtendedState x₁ 0 0 + mkExtendedState 0 x₂ 0 + mkExtendedState 0 0 x₃ := by
    ext idx
    simp only [mkExtendedState_apply, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
      Pi.zero_apply]
    rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
    fin_cases k <;> simp
  have h1 : ‖mkExtendedState x₁ 0 0‖ ≤ ‖x₁‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    simp
  have h2 : ‖mkExtendedState 0 x₂ 0‖ ≤ ‖x₂‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    simp
  have h3 : ‖mkExtendedState 0 0 x₃‖ ≤ ‖x₃‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    simp
  rw [heq]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans
    (add_le_add (add_le_add h1 h2) le_rfl)

/-- Extended velocity field `G_t(x₁, x₂, x₃) = (w(t) x₁ + b(t, x₂, x₃), 0, 0)ᵀ`
(`\eqref{eq:flow_xi}`, `Control_problem.tex`, line 181). -/
noncomputable def extendedFlowField {d : ℕ}
    (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ξ : ExtendedState d) : ExtendedState d :=
  mkExtendedState (Matrix.toEuclideanLin (w t) (extStateX1 ξ) + b t (extStateX2 ξ) (extStateX3 ξ))
    0 0

/-- Definitional unfolding of `Dynamics.extendedFlowField`. -/
theorem extendedFlowField_def {d : ℕ}
    (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ξ : ExtendedState d) :
    extendedFlowField w b t ξ =
      mkExtendedState
        (Matrix.toEuclideanLin (w t) (extStateX1 ξ) + b t (extStateX2 ξ) (extStateX3 ξ)) 0 0 := by
  unfold extendedFlowField; rfl

private noncomputable def mulVecMatCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦ Matrix.toEuclideanLin A
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    1 fun A x ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm x)

private lemma measurable_uncurry_extendedFlowField {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw_meas : ∀ i j, Measurable fun t ↦ w t i j)
    (hb_meas : Measurable (uncurry fun t (p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ b t p.1 p.2)) :
    Measurable (uncurry (extendedFlowField w b)) := by
  have hlin : Measurable fun p : ℝ × ExtendedState d ↦
      Matrix.toEuclideanLin (w p.1) (extStateX1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hsum_j : Measurable fun p : ℝ × ExtendedState d ↦
        ∑ k : Fin d, w p.1 j k * (extStateX1 p.2).ofLp k :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((hw_meas j k).comp measurable_fst).mul
          (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
            (continuous_extStateX1.measurable.comp measurable_snd))
    convert hsum_j using 1
    ext p
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hb : Measurable fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2) :=
    hb_meas.comp (measurable_fst.prodMk
      ((continuous_extStateX2.measurable.comp measurable_snd).prodMk
        (continuous_extStateX3.measurable.comp measurable_snd)))
  have hpair : Measurable fun p : ℝ × ExtendedState d ↦
      (Matrix.toEuclideanLin (w p.1) (extStateX1 p.2) + b p.1 (extStateX2 p.2) (extStateX3 p.2),
        ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d)))) :=
    (hlin.add hb).prodMk (measurable_const.prodMk measurable_const)
  have hcomp := continuous_mkExtendedState.measurable.comp hpair
  have heq : (fun p : ℝ × ExtendedState d ↦
      mkExtendedState (Matrix.toEuclideanLin (w p.1) (extStateX1 p.2) +
        b p.1 (extStateX2 p.2) (extStateX3 p.2)) 0 0) = uncurry (extendedFlowField w b) := by
    ext ⟨t, ξ⟩ idx
    exact congrArg (fun v : ExtendedState d ↦ v.ofLp idx) (extendedFlowField_def w b t ξ).symm
  exact heq ▸ hcomp

/-- **Proposition 3 (`\label{ex:dirac}`, `\eqref{emp}`, `Control_problem.tex`, lines 196–224)**:
the extended empirical measure
`\bar{μ}^M(t) = (1/M) ∑_{i=1}^M δ_{(x_i(t), x_i⁰, y_i)}`
solves the extended continuity equation `\eqref{eq:bar_mu}` on `(t₀, T)` in the distributional sense
whenever each particle satisfies `\dot{x}_i(t) = w(t) x_i(t) + b(t, x_i⁰, y_i)` on `[t₀, T]`. -/
noncomputable def extendedEmpiricalMeasure {M d : ℕ}
    (x : Fin M → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ y : Fin M → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (ExtendedState d) :=
  (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (mkExtendedState (x i t) (x₀ i) (y i))

theorem isContinuityEquation_extendedEmpiricalMeasure {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hw_meas : ∀ i j, Measurable fun t ↦ w t i j)
    (hb_meas : Measurable (uncurry fun t (p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ b t p.1 p.2))
    (hw_cont : ContinuousOn w (Set.Icc t₀ T))
    {x : Fin M → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ y : Fin M → EuclideanSpace ℝ (Fin d)}
    (hb_cont : ∀ i : Fin M, ContinuousOn (fun t ↦ b t (x₀ i) (y i)) (Set.Icc t₀ T))
    (hx_meas : ∀ i : Fin M, Measurable (x i))
    (hderiv : ∀ i : Fin M, ∀ t ∈ Set.Icc t₀ T,
      HasDerivAt (x i) (Matrix.toEuclideanLin (w t) (x i t) + b t (x₀ i) (y i)) t) :
    TauCeti.IsContinuityEquation (extendedEmpiricalMeasure x x₀ y)
      (extendedFlowField w b) t₀ T := by
  classical
  have hv_meas : Measurable (uncurry (extendedFlowField w b)) :=
    measurable_uncurry_extendedFlowField hw_meas hb_meas
  by_cases hM : M = 0
  · subst hM
    have hzero : extendedEmpiricalMeasure x x₀ y = fun _ ↦ 0 := by
      ext t s; simp [extendedEmpiricalMeasure]
    rw [hzero]
    refine (TauCeti.isContinuityEquation_const (0 : Measure (ExtendedState d)) t₀ T).congr
      hv_meas (ae_of_all _ fun _ _ ↦ by simp [Filter.EventuallyEq])
  · let mkCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ExtendedState d :=
      { toFun := fun v ↦ mkExtendedState v 0 0
        map_add' := fun u v ↦ by
          ext idx
          simp only [mkExtendedState_apply, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
            Pi.zero_apply]
          rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
          fin_cases k <;> simp
        map_smul' := fun c u ↦ by
          ext idx
          simp only [mkExtendedState_apply, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.smul_apply,
            Pi.zero_apply, RingHom.id_apply, smul_eq_mul]
          rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
          fin_cases k <;> simp
        cont := continuous_mkExtendedState.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const)) }
    let P : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count
    have hP_fin : IsFiniteMeasure P := by
      refine ⟨?_⟩
      have hcnt : (Measure.count : Measure (Fin M)) Set.univ < ⊤ := measure_lt_top _ _
      simp only [P, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)))
        hcnt
    let γ : Fin M → ℝ → ExtendedState d := fun i t ↦ mkExtendedState (x i t) (x₀ i) (y i)
    have hγ_deriv : ∀ i : Fin M, ∀ t ∈ Set.Icc t₀ T,
        HasDerivAt (γ i) (extendedFlowField w b t (γ i t)) t := by
      intro i t ht
      have heq : γ i = fun s ↦ mkCLM (x i s) + mkExtendedState 0 (x₀ i) (y i) := by
        ext s idx
        simp only [γ, mkCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          mkExtendedState_apply, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply]
        rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
        fin_cases k <;> simp
      have hd := (mkCLM.hasFDerivAt.comp_hasDerivAt t (hderiv i t ht)).add_const
        (mkExtendedState 0 (x₀ i) (y i))
      have hval : extendedFlowField w b t (γ i t) =
          mkCLM (Matrix.toEuclideanLin (w t) (x i t) + b t (x₀ i) (y i)) := by
        ext idx
        simp only [mkCLM, γ, extendedFlowField_def, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, mkExtendedState_apply, extStateX1_mkExtendedState,
          extStateX2_mkExtendedState, extStateX3_mkExtendedState]
      rw [hval, heq]
      exact hd
    have hv_bdd : ∀ i : Fin M, ∃ C : ℝ, ∀ t ∈ Set.Icc t₀ T,
        ‖extendedFlowField w b t (γ i t)‖ ≤ C := by
      intro i
      have hv_cont : ContinuousOn (fun t ↦ extendedFlowField w b t (γ i t)) (Set.Icc t₀ T) := by
        have hlin : ContinuousOn (fun t ↦ Matrix.toEuclideanLin (w t) (x i t)) (Set.Icc t₀ T) := by
          have hxi : ContinuousOn (x i) (Set.Icc t₀ T) := fun t ht ↦
            (hderiv i t ht).continuousAt.continuousWithinAt
          exact (Matrix.continuous_uncurry_toEuclideanCLM.comp_continuousOn
            (hw_cont.prodMk hxi)).congr fun _ _ ↦ rfl
        have hsum : ContinuousOn
            (fun t ↦ Matrix.toEuclideanLin (w t) (x i t) + b t (x₀ i) (y i)) (Set.Icc t₀ T) :=
          hlin.add (hb_cont i)
        have h0 : ContinuousOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) (Set.Icc t₀ T) :=
          continuousOn_const
        exact (continuous_mkExtendedState.comp_continuousOn
          (hsum.prodMk (h0.prodMk h0))).congr fun t _ ↦ by
            simp [γ, extendedFlowField_def]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
      exact ⟨max C 0, fun t ht ↦ (hC t ht).trans (le_max_left C 0)⟩
    have hγ_ac : ∀ i : Fin M, AbsolutelyContinuousOnInterval (γ i) t₀ T := by
      intro i
      obtain ⟨C, hC⟩ := hv_bdd i
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, hT⟩)
      set Cx : ℝ≥0 := ⟨C, hC0⟩
      have hlip : LipschitzOnWith Cx (γ i) (Set.uIcc t₀ T) := by
        rw [Set.uIcc_of_le hT]
        refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc t₀ T)
          (fun t ht ↦ (hγ_deriv i t ht).hasDerivWithinAt) fun t ht ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact hC t ht
      exact hlip.absolutelyContinuousOnInterval
    have hγ_meas : Measurable (uncurry γ) := by
      intro s hs
      have heq : uncurry γ ⁻¹' s = ⋃ i : Fin M, ({i} : Set (Fin M)) ×ˢ (γ i ⁻¹' s) := by
        ext ⟨i, t⟩; simp [uncurry]
      rw [heq]
      refine MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod ?_
      exact (continuous_mkExtendedState.measurable.comp
        ((hx_meas i).prodMk (measurable_const.prodMk measurable_const))) hs
    have hint_emp : ∫⁻ i, (∫⁻ t in Set.Ioo t₀ T,
        ‖extendedFlowField w b t (γ i t)‖ₑ) ∂P < ∞ := by
      simp only [P, lintegral_smul_measure, lintegral_count, smul_eq_mul, tsum_fintype]
      refine ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))) ?_
      refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
      obtain ⟨C, hC⟩ := hv_bdd i
      have hpt : (∫⁻ t in Set.Ioo t₀ T, ‖extendedFlowField w b t (γ i t)‖ₑ) ≤
          ENNReal.ofReal C * volume (Set.Ioo t₀ T) := by
        calc
          (∫⁻ t in Set.Ioo t₀ T, ‖extendedFlowField w b t (γ i t)‖ₑ)
              ≤ ∫⁻ _t in Set.Ioo t₀ T, ENNReal.ofReal C :=
                setLIntegral_mono measurable_const fun t ht ↦ by
                  rw [← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (hC t (Set.Ioo_subset_Icc_self ht))
          _ = ENNReal.ofReal C * volume (Set.Ioo t₀ T) := setLIntegral_const _ _
      exact hpt.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
    have hce := TauCeti.isContinuityEquation_map P hγ_meas hv_meas (ae_of_all _ hγ_ac)
      (ae_of_all _ fun i ↦ ae_of_all _ fun t ht ↦ hγ_deriv i t (Set.Ioo_subset_Icc_self ht))
      hint_emp
    have hmap : (fun t ↦ P.map (fun i ↦ γ i t)) = extendedEmpiricalMeasure x x₀ y := by
      ext t s hs
      rw [Measure.map_apply (measurable_of_finite _) hs]
      simp only [P, extendedEmpiricalMeasure, smul_apply, smul_eq_mul]
      rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
      have hfin_set : ((fun i : Fin M ↦ γ i t) ⁻¹' s) =
          (Finset.univ.filter (fun i : Fin M ↦ γ i t ∈ s) : Set (Fin M)) := by
        ext i; simp
      rw [hfin_set, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
      simp [γ, Measure.dirac_apply' _ hs, Set.indicator_apply]
    rwa [hmap] at hce

private lemma iccExtend_domRestrict_of_mem {α : Type*} {T : ℝ} (hT : 0 ≤ T) (f : ℝ → α)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Set.IccExtend hT ((Set.Icc 0 T).domRestrict f) t = f t := by
  rw [Set.IccExtend_of_mem hT _ ht, Set.domRestrict_apply]

private lemma memLp_top_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {t₀ T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Icc t₀ T)) :
    MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  rcases lt_or_ge T t₀ with hTt | _htT
  · rw [Set.Ioo_eq_empty_of_le hTt.le, Measure.restrict_empty]
    exact memLp_measure_zero
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine memLp_top_of_bound
      ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hC t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left C 0)

private noncomputable def extendedFlowFieldExt {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (ξ : ExtendedState d) : ExtendedState d :=
  extendedFlowField (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
    (fun s x₂ x₃ ↦
      Set.IccExtend hT ((Set.Icc 0 T).domRestrict (fun r ↦ b r x₂ x₃)) s) t ξ

private lemma continuous_uncurry_extendedFlowFieldExt {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2))) :
    Continuous (uncurry (extendedFlowFieldExt (w := w) (b := b) hT)) := by
  have hw_ext := (continuousOn_iff_continuous_domRestrict.mp hw).Icc_extend' (h := hT)
  have hlin : Continuous fun p : ℝ × ExtendedState d ↦
      Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) p.1)
        (extStateX1 p.2) :=
    (Matrix.continuous_uncurry_toEuclideanCLM.comp
      (hw_ext.prodMap continuous_extStateX1)).congr fun _ ↦ rfl
  have hb_ext : Continuous fun p : ℝ × ExtendedState d ↦
      Set.IccExtend hT ((Set.Icc 0 T).domRestrict
        (fun r ↦ b r (extStateX2 p.2) (extStateX3 p.2))) p.1 := by
    have hcomp : Continuous fun p : ℝ × ExtendedState d ↦
        b (Set.projIcc 0 T hT p.1) (extStateX2 p.2) (extStateX3 p.2) :=
      hb_cont.comp
        ((continuous_subtype_val.comp (continuous_projIcc (h := hT))).prodMap continuous_id)
    exact hcomp.congr fun _ ↦ rfl
  have hz : Continuous fun _ : ℝ × ExtendedState d ↦ (0 : EuclideanSpace ℝ (Fin d)) :=
    continuous_const
  exact (continuous_mkExtendedState.comp
    ((hlin.add hb_ext).prodMk (hz.prodMk hz))).congr
    fun p ↦ by simp [uncurry, extendedFlowFieldExt, extendedFlowField_def]

private lemma lipschitzWith_extendedFlowFieldExt {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η) (t : ℝ) :
    LipschitzWith (weightOpNormSup hT hw + Lb) (extendedFlowFieldExt (w := w) (b := b) hT t) := by
  refine LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : extendedFlowFieldExt (w := w) (b := b) hT t ξ -
      extendedFlowFieldExt (w := w) (b := b) hT t η =
      mkExtendedState
        (Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)
          (extStateX1 ξ - extStateX1 η) +
          (b (Set.projIcc 0 T hT t) (extStateX2 ξ) (extStateX3 ξ) -
            b (Set.projIcc 0 T hT t) (extStateX2 η) (extStateX3 η))) 0 0 := by
    ext idx
    simp only [extendedFlowFieldExt, extendedFlowField_def, mkExtendedState_apply, WithLp.ofLp_sub,
      WithLp.ofLp_add, WithLp.ofLp_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, map_sub,
      Set.IccExtend, Function.comp_apply, Set.domRestrict_apply]
    rcases _h : finProdFinEquiv.symm idx with ⟨k, j⟩
    fin_cases k <;> simp [sub_add_sub_comm]
  rw [hdiff]
  have hmk : ‖mkExtendedState
      (Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)
        (extStateX1 ξ - extStateX1 η) +
        (b (Set.projIcc 0 T hT t) (extStateX2 ξ) (extStateX3 ξ) -
          b (Set.projIcc 0 T hT t) (extStateX2 η) (extStateX3 η))) 0 0‖ ≤
      ‖Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)
        (extStateX1 ξ - extStateX1 η) +
        (b (Set.projIcc 0 T hT t) (extStateX2 ξ) (extStateX3 ξ) -
          b (Set.projIcc 0 T hT t) (extStateX2 η) (extStateX3 η))‖ :=
    (norm_mkExtendedState_le _ 0 0).trans (by simp)
  have hw_le : ‖Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)
      (extStateX1 ξ - extStateX1 η)‖ ≤ (weightOpNormSup hT hw : ℝ) * ‖ξ - η‖ := by
    have h1 := ((Matrix.toEuclideanLin
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)).toContinuousLinearMap.le_opNorm
      (extStateX1 ξ - extStateX1 η))
    have h2 : ‖(Matrix.toEuclideanLin
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)).toContinuousLinearMap‖ ≤
        (weightOpNormSup hT hw : ℝ) := by
      exact_mod_cast le_weightOpNormSup hT hw (Set.projIcc 0 T hT t).2
    have h3 : ‖extStateX1 ξ - extStateX1 η‖ ≤ ‖ξ - η‖ := by
      have : extStateX1 ξ - extStateX1 η = extStateX1 (ξ - η) := by ext j; rfl
      rw [this]; exact norm_extStateX1_le (ξ - η)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg _)))
  have hb_le : ‖b (Set.projIcc 0 T hT t) (extStateX2 ξ) (extStateX3 ξ) -
      b (Set.projIcc 0 T hT t) (extStateX2 η) (extStateX3 η)‖ ≤ (Lb : ℝ) * ‖ξ - η‖ := by
    simpa only [dist_eq_norm] using hb_lip (Set.projIcc 0 T hT t) (Set.projIcc 0 T hT t).2 ξ η
  calc
    ‖mkExtendedState _ 0 0‖ ≤ _ := hmk
    _ ≤ ‖Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)
          (extStateX1 ξ - extStateX1 η)‖ +
        ‖b (Set.projIcc 0 T hT t) (extStateX2 ξ) (extStateX3 ξ) -
          b (Set.projIcc 0 T hT t) (extStateX2 η) (extStateX3 η)‖ := norm_add_le _ _
    _ ≤ (weightOpNormSup hT hw : ℝ) * ‖ξ - η‖ + (Lb : ℝ) * ‖ξ - η‖ := add_le_add hw_le hb_le
    _ = ((weightOpNormSup hT hw + Lb : ℝ≥0) : ℝ) * ‖ξ - η‖ := by push_cast; ring

private lemma exists_norm_zero_extendedFlowFieldExt {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T)
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2))) :
    ∃ M, ∀ t, ‖extendedFlowFieldExt (w := w) (b := b) hT t 0‖ ≤ M := by
  have hb0_cont : ContinuousOn (fun r ↦ b r 0 0) (Set.Icc 0 T) := by
    have h : Continuous fun r : ℝ ↦
        b r (extStateX2 (0 : ExtendedState d)) (extStateX3 (0 : ExtendedState d)) :=
      hb_cont.comp (continuous_id.prodMk continuous_const)
    simpa only [extStateX2_zero, extStateX3_zero] using h.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb0_cont
  refine ⟨max C 0, fun t ↦ ?_⟩
  have heq : extendedFlowFieldExt (w := w) (b := b) hT t 0 =
      mkExtendedState (b (Set.projIcc 0 T hT t) 0 0) 0 0 := by
    simp [extendedFlowFieldExt, extendedFlowField_def, Set.IccExtend]
  rw [heq]
  exact ((norm_mkExtendedState_le _ 0 0).trans (by simp)).trans
    ((hC _ (Set.projIcc 0 T hT t).2).trans (le_max_left C 0))

/-- Autonomous extended flow `ξ_t` on `ℝ^{3d}` solving `\eqref{eq:flow_xi}` on `[0, T]`. -/
noncomputable def extendedFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (ξ₀ : ExtendedState d) (t : ℝ) : ExtendedState d :=
  ODE.nonautonomousFlow (extendedFlowFieldExt hT)
    (continuous_uncurry_extendedFlowFieldExt hT hw hb_cont)
    (lipschitzWith_extendedFlowFieldExt hT hw hb_lip)
    (exists_norm_zero_extendedFlowFieldExt hT hb_cont) 0 t ξ₀

@[simp]
theorem extendedFlow_zero {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (ξ₀ : ExtendedState d) :
    extendedFlow hT hw hb_cont hb_lip ξ₀ 0 = ξ₀ := by
  unfold extendedFlow
  exact ODE.nonautonomousFlow_self _ _ _ _ 0 ξ₀

theorem hasDerivAt_extendedFlow_of_mem_Icc {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (ξ₀ : ExtendedState d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (extendedFlow hT hw hb_cont hb_lip ξ₀)
      (extendedFlowField w b t (extendedFlow hT hw hb_cont hb_lip ξ₀ t)) t := by
  have hd : HasDerivAt (extendedFlow hT hw hb_cont hb_lip ξ₀)
      (extendedFlowFieldExt (w := w) (b := b) hT t
        (extendedFlow hT hw hb_cont hb_lip ξ₀ t)) t :=
    ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t ξ₀
  have hfeq : extendedFlowFieldExt (w := w) (b := b) hT t
      (extendedFlow hT hw hb_cont hb_lip ξ₀ t) =
      extendedFlowField w b t (extendedFlow hT hw hb_cont hb_lip ξ₀ t) := by
    simp [extendedFlowFieldExt, extendedFlowField_def, Set.IccExtend, Set.projIcc_of_mem hT ht]
  rwa [hfeq] at hd

private lemma eq_zero_of_forall_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t : ℝ) :
    f t = f 0 := by
  have hlip : LipschitzOnWith 0 f Set.univ :=
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le convex_univ
      (fun s _ ↦ (hf s).hasDerivWithinAt) (fun _ _ ↦ by simp)
  have hd := hlip.dist_le_mul t (Set.mem_univ t) 0 (Set.mem_univ 0)
  simpa using hd

@[simp]
theorem extStateX2_extendedFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (ξ₀ : ExtendedState d) (t : ℝ) :
    extStateX2 (extendedFlow hT hw hb_cont hb_lip ξ₀ t) = extStateX2 ξ₀ := by
  let L2 : ExtendedState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := extStateX2
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      cont := continuous_extStateX2 }
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ L2 (extendedFlow hT hw hb_cont hb_lip ξ₀ r)) 0 s := by
    intro s
    have hd0 : HasDerivAt (extendedFlow hT hw hb_cont hb_lip ξ₀)
        (extendedFlowFieldExt (w := w) (b := b) hT s
          (extendedFlow hT hw hb_cont hb_lip ξ₀ s)) s :=
      ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 s ξ₀
    have hd := L2.hasFDerivAt.comp_hasDerivAt s hd0
    simpa only [Function.comp_def, L2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, extendedFlowFieldExt, extendedFlowField_def, extStateX2_mkExtendedState]
      using hd
  have hconst := eq_zero_of_forall_hasDerivAt_zero hderiv t
  simpa only [L2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    extendedFlow_zero] using hconst

@[simp]
theorem extStateX3_extendedFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (ξ₀ : ExtendedState d) (t : ℝ) :
    extStateX3 (extendedFlow hT hw hb_cont hb_lip ξ₀ t) = extStateX3 ξ₀ := by
  let L3 : ExtendedState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := extStateX3
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      cont := continuous_extStateX3 }
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ L3 (extendedFlow hT hw hb_cont hb_lip ξ₀ r)) 0 s := by
    intro s
    have hd0 : HasDerivAt (extendedFlow hT hw hb_cont hb_lip ξ₀)
        (extendedFlowFieldExt (w := w) (b := b) hT s
          (extendedFlow hT hw hb_cont hb_lip ξ₀ s)) s :=
      ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 s ξ₀
    have hd := L3.hasFDerivAt.comp_hasDerivAt s hd0
    simpa only [Function.comp_def, L3, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, extendedFlowFieldExt, extendedFlowField_def, extStateX3_mkExtendedState]
      using hd
  have hconst := eq_zero_of_forall_hasDerivAt_zero hderiv t
  simpa only [L3, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    extendedFlow_zero] using hconst

/-- **Proposition 4 (`Control_problem.tex`, lines 227–242)**:
for any finite measure `μ̄₀` on `ℝ^{3d}` with finite first moment (`Integrable norm μ̄₀`), the
pushforward measure `μ̄_t = ξ_t # μ̄₀` satisfies the extended continuity equation
`\eqref{eq:bar_mu}` on `(0, T)` in the distributional sense. -/
theorem isContinuityEquation_map_extendedFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hw_meas : ∀ i j, Measurable fun t ↦ w t i j)
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (muBar₀ : Measure (ExtendedState d)) [IsFiniteMeasure muBar₀]
    (hmuBar₀ : Integrable norm muBar₀) :
    TauCeti.IsContinuityEquation
      (fun t ↦ muBar₀.map (fun ξ ↦ extendedFlow hT hw hb_cont hb_lip ξ t))
      (extendedFlowField w b) 0 T := by
  let v := extendedFlowFieldExt (w := w) (b := b) hT
  have hv_cont := continuous_uncurry_extendedFlowFieldExt hT hw hb_cont
  have hv_lip := lipschitzWith_extendedFlowFieldExt (w := w) (b := b) hT hw hb_lip
  have hv_0 := exists_norm_zero_extendedFlowFieldExt (w := w) (b := b) hT hb_cont
  set L : ℝ := ((weightOpNormSup hT hw + Lb : ℝ≥0) : ℝ)
  obtain ⟨B₀, hB₀_raw⟩ := hv_0
  set B₀ : ℝ := max B₀ 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right _ _
  have hB₀ : ∀ t, ‖v t 0‖ ≤ B₀ := fun t ↦ (hB₀_raw t).trans (le_max_left _ _)
  have hL_nonneg : 0 ≤ L := NNReal.coe_nonneg _
  set A : ℝ := L * Real.exp (L * T)
  set B : ℝ := B₀ + L * Real.exp (L * T) * (B₀ * T)
  have hnorm_flow (ξ : ExtendedState d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ‖extendedFlow hT hw hb_cont hb_lip ξ t‖ ≤ Real.exp (L * T) * (‖ξ‖ + B₀ * T) := by
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s ↦ extendedFlow hT hw hb_cont hb_lip ξ s)
      (f' := fun s ↦ v s (extendedFlow hT hw hb_cont hb_lip ξ s))
      (δ := ‖ξ‖) (K := L) (ε := B₀) (a := 0) (b := T)
      (fun s _ ↦ (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip
        ⟨B₀, hB₀⟩ 0 s ξ).continuousAt.continuousWithinAt)
      (fun s _ ↦ (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip
        ⟨B₀, hB₀⟩ 0 s ξ).hasDerivWithinAt)
      (by rw [extendedFlow_zero])
      (fun s _ ↦ by
        have hlip : ‖v s (extendedFlow hT hw hb_cont hb_lip ξ s) - v s 0‖ ≤
            L * ‖extendedFlow hT hw hb_cont hb_lip ξ s‖ := by
          have h0 := (hv_lip s).dist_le_mul (extendedFlow hT hw hb_cont hb_lip ξ s) 0
          rwa [dist_eq_norm, dist_zero_right] at h0
        linarith [norm_sub_norm_le (v s (extendedFlow hT hw hb_cont hb_lip ξ s)) (v s 0), hB₀ s])
      t ht
    have hgr : gronwallBound ‖ξ‖ L B₀ (t - 0) ≤ Real.exp (L * T) * (‖ξ‖ + B₀ * T) := by
      rw [sub_zero]
      unfold gronwallBound
      split_ifs with hL0
      · simp only [hL0, zero_mul, Real.exp_zero, one_mul]
        nlinarith [ht.2]
      · have hexp_sub : Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := by
          have h1 := Real.add_one_le_exp (-(L * t))
          have hpos : 0 < Real.exp (L * t) := Real.exp_pos _
          rw [Real.exp_neg] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
          rw [mul_add, mul_inv_cancel₀ hpos.ne', mul_one] at h2
          linarith
        have hdiv : B₀ / L * (Real.exp (L * t) - 1) ≤ B₀ * t * Real.exp (L * t) := by
          calc
            B₀ / L * (Real.exp (L * t) - 1)
                ≤ B₀ / L * (L * t * Real.exp (L * t)) :=
                  mul_le_mul_of_nonneg_left hexp_sub (by positivity)
            _ = B₀ * t * Real.exp (L * t) := by field_simp
        have hexpT : Real.exp (L * t) ≤ Real.exp (L * T) := by gcongr; exact ht.2
        calc
          ‖ξ‖ * Real.exp (L * t) + B₀ / L * (Real.exp (L * t) - 1)
              ≤ ‖ξ‖ * Real.exp (L * t) + B₀ * t * Real.exp (L * t) := add_le_add le_rfl hdiv
          _ ≤ ‖ξ‖ * Real.exp (L * T) + B₀ * T * Real.exp (L * T) := by gcongr; exact ht.2
          _ = Real.exp (L * T) * (‖ξ‖ + B₀ * T) := by ring
    exact hgb.trans hgr
  have hv_along (ξ : ExtendedState d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ ≤ A * ‖ξ‖ + B := by
    have hvz : ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ ≤
        B₀ + L * ‖extendedFlow hT hw hb_cont hb_lip ξ t‖ := by
      have hlip : ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t) - v t 0‖ ≤
          L * ‖extendedFlow hT hw hb_cont hb_lip ξ t‖ := by
        have h0 := (hv_lip t).dist_le_mul (extendedFlow hT hw hb_cont hb_lip ξ t) 0
        rwa [dist_eq_norm, dist_zero_right] at h0
      linarith [norm_sub_norm_le (v t (extendedFlow hT hw hb_cont hb_lip ξ t)) (v t 0), hB₀ t]
    nlinarith [mul_le_mul_of_nonneg_left (hnorm_flow ξ ht) hL_nonneg]
  have hac (ξ : ExtendedState d) :
      AbsolutelyContinuousOnInterval (extendedFlow hT hw hb_cont hb_lip ξ) 0 T := by
    set Cx : ℝ≥0 := ⟨A * ‖ξ‖ + B, by positivity⟩
    have hlip_on : LipschitzOnWith Cx (extendedFlow hT hw hb_cont hb_lip ξ) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
        (fun t _ ↦
          (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip ⟨B₀, hB₀⟩ 0 t ξ).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hv_along ξ ht
    exact hlip_on.absolutelyContinuousOnInterval
  have hint : ∫⁻ ξ, (∫⁻ t in Set.Ioo 0 T,
      ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ₑ) ∂muBar₀ < ∞ := by
    have hpt (ξ : ExtendedState d) :
        (∫⁻ t in Set.Ioo 0 T, ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ₑ) ≤
          ENNReal.ofReal T * ENNReal.ofReal (A * ‖ξ‖ + B) := by
      calc
        (∫⁻ t in Set.Ioo 0 T, ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ₑ)
            ≤ ∫⁻ _t in Set.Ioo 0 T, ENNReal.ofReal (A * ‖ξ‖ + B) :=
              setLIntegral_mono measurable_const fun t ht ↦ by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hv_along ξ (Set.Ioo_subset_Icc_self ht))
        _ = ENNReal.ofReal (A * ‖ξ‖ + B) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
        _ = ENNReal.ofReal T * ENNReal.ofReal (A * ‖ξ‖ + B) := by
          rw [Real.volume_Ioo, sub_zero, mul_comm]
    have hfin : ∫⁻ ξ, ENNReal.ofReal (A * ‖ξ‖ + B) ∂muBar₀ < ∞ :=
      (lintegral_mono fun _ ↦ (Real.eNorm_eq_ofReal (by positivity)).symm.le).trans_lt
        ((hmuBar₀.const_mul A).add (integrable_const B)).2
    calc
      ∫⁻ ξ, (∫⁻ t in Set.Ioo 0 T, ‖v t (extendedFlow hT hw hb_cont hb_lip ξ t)‖ₑ) ∂muBar₀
          ≤ ∫⁻ ξ, ENNReal.ofReal T * ENNReal.ofReal (A * ‖ξ‖ + B) ∂muBar₀ := lintegral_mono hpt
      _ = ENNReal.ofReal T * ∫⁻ ξ, ENNReal.ofReal (A * ‖ξ‖ + B) ∂muBar₀ :=
        lintegral_const_mul _
          (((continuous_norm.const_mul A).add continuous_const).measurable.ennreal_ofReal)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hflow_meas : Measurable (uncurry (extendedFlow hT hw hb_cont hb_lip)) :=
    ((ODE.continuous_nonautonomousFlow v hv_cont hv_lip ⟨B₀, hB₀⟩).comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)).measurable
  have hce := TauCeti.isContinuityEquation_map muBar₀ hflow_meas hv_cont.measurable
    (ae_of_all _ hac)
    (ae_of_all _ fun ξ ↦ ae_of_all _ fun t _ ↦
      ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip ⟨B₀, hB₀⟩ 0 t ξ) hint
  have hb_meas : Measurable (uncurry fun t (p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ b t p.1 p.2) := by
    have hcont2 : Continuous (uncurry fun t (p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ b t p.1 p.2) := by
      have heq : (uncurry fun t (p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ↦ b t p.1 p.2) =
        fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          b q.1 (extStateX2 (mkExtendedState 0 q.2.1 q.2.2))
            (extStateX3 (mkExtendedState 0 q.2.1 q.2.2)) := by
        ext ⟨t, p⟩; simp [uncurry]
      rw [heq]
      exact hb_cont.comp (continuous_fst.prodMk
        (continuous_mkExtendedState.comp
          (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))))
    exact hcont2.measurable
  have hvw_meas : Measurable (uncurry (extendedFlowField w b)) :=
    measurable_uncurry_extendedFlowField hw_meas hb_meas
  refine hce.congr hvw_meas (ae_of_all _ fun t ht ↦ ae_of_all _ fun ξ ↦ ?_)
  have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  simp [extendedFlowFieldExt, extendedFlowField_def, Set.IccExtend, Set.projIcc_of_mem hT htIcc]

theorem extStateX1_extendedFlow_eq_linearMeanFieldFlow {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)))
    {Lb : ℝ≥0}
    (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η)
    (hw_top : MemLp w ⊤ (volume.restrict (Set.Ioo 0 T)))
    (x₀ x₂ x₃ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    extStateX1 (extendedFlow hT hw hb_cont hb_lip (mkExtendedState x₀ x₂ x₃) t) =
      linearMeanFieldFlow hT hw_top (fun s ↦ b s x₂ x₃) x₀ t := by
  let ξ₀ := mkExtendedState x₀ x₂ x₃
  let x₁ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ extStateX1 (extendedFlow hT hw hb_cont hb_lip ξ₀ s)
  let L1 : ExtendedState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := extStateX1
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      cont := continuous_extStateX1 }
  have hx₁_cont : Continuous x₁ :=
    continuous_extStateX1.comp
      (ODE.continuous_nonautonomousFlow_right _
        (continuous_uncurry_extendedFlowFieldExt hT hw hb_cont)
        (lipschitzWith_extendedFlowFieldExt hT hw hb_lip)
        (exists_norm_zero_extendedFlowFieldExt hT hb_cont) 0 ξ₀)
  have hx₁_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt x₁ (Matrix.toEuclideanLin (w s) (x₁ s) + b s x₂ x₃) s := by
    intro s hs
    have hd := L1.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_extendedFlow_of_mem_Icc hT hw hb_cont hb_lip ξ₀ hs)
    have h2 : extStateX2 (extendedFlow hT hw hb_cont hb_lip ξ₀ s) = x₂ := by
      rw [extStateX2_extendedFlow]; simp [ξ₀]
    have h3 : extStateX3 (extendedFlow hT hw hb_cont hb_lip ξ₀ s) = x₃ := by
      rw [extStateX3_extendedFlow]; simp [ξ₀]
    simpa only [Function.comp_def, L1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, x₁, extendedFlowField_def, extStateX1_mkExtendedState, h2, h3] using hd
  have hb_cont' : ContinuousOn (fun s ↦ b s x₂ x₃) (Set.Icc 0 T) := by
    have h : Continuous fun s : ℝ ↦ b s (extStateX2 ξ₀) (extStateX3 ξ₀) :=
      hb_cont.comp (continuous_id.prodMk continuous_const)
    simpa only [ξ₀, extStateX2_mkExtendedState, extStateX3_mkExtendedState] using h.continuousOn
  have hw_cont' : ContinuousOn (fun s ↦ Matrix.toEuclideanLin (w s) (x₁ s)) (Set.Icc 0 T) := by
    have hw_ext := (continuousOn_iff_continuous_domRestrict.mp hw).Icc_extend' (h := hT)
    have hprod : Continuous fun s : ℝ ↦
        Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) s) (x₁ s) :=
      (Matrix.continuous_uncurry_toEuclideanCLM.comp (hw_ext.prodMk hx₁_cont)).congr fun _ ↦ rfl
    exact hprod.continuousOn.congr fun s hs ↦ by
      simp [iccExtend_domRestrict_of_mem hT w hs]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (w s) (x₁ s) + b s x₂ x₃) volume 0 T :=
    ((hw_cont'.add hb_cont').mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hsol : IsLinearControlSolOn w (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 T x₀
      (fun s ↦ b s x₂ x₃) x₁ := by
    rw [isLinearControlSolOn_iff]
    have h1' : ∀ v : EuclideanSpace ℝ (Fin d),
        Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := fun v ↦ by ext i; simp
    simp only [h1']
    refine ⟨hx₁_cont.continuousOn,
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint_rhs, fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hx₁_cont.continuousOn.mono (Set.Icc_subset_Icc_right hs.2))
      (fun r hr ↦ hx₁_deriv r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
      (hint_rhs.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hs.2))
    have hx₁_0 : x₁ 0 = x₀ := by simp [x₁, extendedFlow_zero, ξ₀]
    rw [hftc, hx₁_0, add_sub_cancel]
  have hb_two : MemLp (fun s ↦ b s x₂ x₃) 2 (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_top_of_continuousOn_Icc hb_cont').mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  rw [linearMeanFieldFlow_def]
  exact hsol.eq_linearControlTrajectory hT hw_top
    (memLp_top_const (1 : Matrix (Fin d) (Fin d) ℝ)) hb_two ht

/-- **Exact mean-field marginal transport via the extended autonomous flow** (`Control_problem.tex`,
lines 153–244): for any `T > 0`, continuous weights `w` on `[0, T]`, and ANY two finite-first-moment
probability measures `μ₀, ν ∈ 𝒫₁(ℝ^d)`, the closed-loop feedback control
`b(t, x₂, x₃) = T⁻¹ Φ_w(t) Φ_w(T)⁻¹ (x₃ - Φ_w(T) x₂)` lifts the product coupling `μ₀ ⊗ ν` to a
probability measure `μ̄₀ ∈ 𝒫₁(ℝ^{3d})` whose extended pushforward `μ̄_t = ξ_t # μ̄₀` solves
`\eqref{eq:bar_mu}` on `(0, T)` and transports `μ₀` at `t = 0` to `ν` at `t = T` in the
`x₁`-marginal. -/
theorem exists_extendedFlow_transport_marginals {d : ℕ} {T : ℝ} (hT : 0 < T)
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} (hw : ContinuousOn w (Set.Icc 0 T))
    (hw_meas : ∀ i j, Measurable fun t ↦ w t i j)
    (μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ₀ : Integrable norm (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hν : Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
        b p.1 (extStateX2 p.2) (extStateX3 p.2)))
      (Lb : ℝ≥0)
      (hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
        dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
          (Lb : ℝ) * dist ξ η)
      (muBar₀ : ProbabilityMeasure (ExtendedState d)),
      Integrable norm (muBar₀ : Measure (ExtendedState d)) ∧
      TauCeti.IsContinuityEquation
        (fun t ↦ (muBar₀ : Measure (ExtendedState d)).map
          (fun ξ ↦ extendedFlow hT.le hw hb_cont hb_lip ξ t))
        (extendedFlowField w b) 0 T ∧
      (muBar₀ : Measure (ExtendedState d)).map extStateX1 =
        (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ((muBar₀ : Measure (ExtendedState d)).map
        (fun ξ ↦ extendedFlow hT.le hw hb_cont hb_lip ξ T)).map extStateX1 =
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hw_top : MemLp w ⊤ (volume.restrict (Set.Ioo 0 T)) := memLp_top_of_continuousOn_Icc hw
  let ΦT_CLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T)).toContinuousLinearMap
  let ΨT_CLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top T)).toContinuousLinearMap
  let Φ_proj_CLM : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun t ↦
    (Matrix.toEuclideanLin
      (linFundMatrix hT.le hw_top (Set.projIcc 0 T hT.le t))).toContinuousLinearMap
  let b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t x₂ x₃ ↦ T⁻¹ • Φ_proj_CLM t (ΨT_CLM (x₃ - ΦT_CLM x₂))
  have hb_cont : Continuous (fun p : ℝ × ExtendedState d ↦
      b p.1 (extStateX2 p.2) (extStateX3 p.2)) := by
    have hΦ_proj : Continuous fun t : ℝ ↦
        linFundMatrix hT.le hw_top (Set.projIcc 0 T hT.le t) :=
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_linFundMatrix hT.le hw_top)).comp
        continuous_projIcc
    have harg : Continuous fun p : ℝ × ExtendedState d ↦
        ΨT_CLM (extStateX3 p.2 - ΦT_CLM (extStateX2 p.2)) :=
      ΨT_CLM.continuous.comp
        ((continuous_extStateX3.comp continuous_snd).sub
          (ΦT_CLM.continuous.comp (continuous_extStateX2.comp continuous_snd)))
    exact (continuous_const (y := T⁻¹)).smul
      ((mulVecMatCLM d d).continuous₂.comp ((hΦ_proj.comp continuous_fst).prodMk harg))
  have hΦ_bdd : ∃ CΦ : ℝ, 0 ≤ CΦ ∧ ∀ s ∈ Set.Icc 0 T, ‖Φ_proj_CLM s‖ ≤ CΦ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_linFundMatrix hT.le hw_top)
    refine ⟨max C 0, le_max_right C 0, fun s hs ↦ ?_⟩
    have hproj : (Set.projIcc 0 T hT.le s : ℝ) = s :=
      congrArg Subtype.val (Set.projIcc_of_mem hT.le hs)
    have hle : ‖Φ_proj_CLM s‖ ≤ ‖linFundMatrix hT.le hw_top s‖ := by
      dsimp only [Φ_proj_CLM]; rw [hproj]; exact le_rfl
    exact hle.trans ((hC s hs).trans (le_max_left C 0))
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := hΦ_bdd
  let Lval : ℝ := T⁻¹ * CΦ * ‖ΨT_CLM‖ * (1 + ‖ΦT_CLM‖)
  have hLval0 : 0 ≤ Lval := by positivity
  let Lb : ℝ≥0 := ⟨Lval, hLval0⟩
  have hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ ξ η : ExtendedState d,
      dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
        (Lb : ℝ) * dist ξ η := by
    intro t ht ξ η
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : b t (extStateX2 ξ) (extStateX3 ξ) - b t (extStateX2 η) (extStateX3 η) =
        T⁻¹ • Φ_proj_CLM t (ΨT_CLM ((extStateX3 (ξ - η)) - ΦT_CLM (extStateX2 (ξ - η)))) := by
      have hx2 : extStateX2 ξ - extStateX2 η = extStateX2 (ξ - η) := by ext j; rfl
      have hx3 : extStateX3 ξ - extStateX3 η = extStateX3 (ξ - η) := by ext j; rfl
      simp only [b, ← smul_sub, ← map_sub, sub_sub_sub_comm, hx2, hx3]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have h1 := (Φ_proj_CLM t).le_opNorm
      (ΨT_CLM (extStateX3 (ξ - η) - ΦT_CLM (extStateX2 (ξ - η))))
    have h2 := ΨT_CLM.le_opNorm (extStateX3 (ξ - η) - ΦT_CLM (extStateX2 (ξ - η)))
    have h3 : ‖extStateX3 (ξ - η) - ΦT_CLM (extStateX2 (ξ - η))‖ ≤
        (1 + ‖ΦT_CLM‖) * ‖ξ - η‖ := by
      calc
        ‖extStateX3 (ξ - η) - ΦT_CLM (extStateX2 (ξ - η))‖
            ≤ ‖extStateX3 (ξ - η)‖ + ‖ΦT_CLM (extStateX2 (ξ - η))‖ := norm_sub_le _ _
        _ ≤ ‖ξ - η‖ + ‖ΦT_CLM‖ * ‖extStateX2 (ξ - η)‖ :=
            add_le_add (norm_extStateX3_le _) (ΦT_CLM.le_opNorm _)
        _ ≤ ‖ξ - η‖ + ‖ΦT_CLM‖ * ‖ξ - η‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_extStateX2_le _) (norm_nonneg _))
        _ = (1 + ‖ΦT_CLM‖) * ‖ξ - η‖ := by ring
    calc
      T⁻¹ * ‖Φ_proj_CLM t (ΨT_CLM (extStateX3 (ξ - η) - ΦT_CLM (extStateX2 (ξ - η))))‖
          ≤ T⁻¹ * (CΦ * (‖ΨT_CLM‖ * ((1 + ‖ΦT_CLM‖) * ‖ξ - η‖))) := by
            gcongr
            exact h1.trans ((mul_le_mul_of_nonneg_right (hCΦ t ht) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
                hCΦ0))
      _ = Lval * ‖ξ - η‖ := by dsimp only [Lval]; ring
  let liftFn : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ExtendedState d :=
    fun p ↦ mkExtendedState p.1 p.1 p.2
  have hlift_cont : Continuous liftFn :=
    continuous_mkExtendedState.comp
      (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
  let π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).prod (ν : Measure (EuclideanSpace ℝ (Fin d)))
  let muBar₀m : Measure (ExtendedState d) := π.map liftFn
  have hmuBar₀_prob : IsProbabilityMeasure muBar₀m :=
    ⟨by rw [Measure.map_apply hlift_cont.measurable MeasurableSet.univ]; simp⟩
  let muBar₀ : ProbabilityMeasure (ExtendedState d) := ⟨muBar₀m, hmuBar₀_prob⟩
  have hmuBar₀_int : Integrable norm (muBar₀ : Measure (ExtendedState d)) := by
    change Integrable norm (π.map liftFn)
    rw [integrable_map_measure
      (continuous_norm.aestronglyMeasurable : AEStronglyMeasurable norm (π.map liftFn))
      hlift_cont.aemeasurable]
    have hbd1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖) π := hμ₀.comp_fst (ν := (ν : Measure (EuclideanSpace ℝ (Fin d))))
    have hbd2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2‖) π := hν.comp_snd (μ := (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
    have hbd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ + ‖p.1‖ + ‖p.2‖) π :=
      (hbd1.add hbd1).add hbd2
    refine hbd.mono' (continuous_norm.comp hlift_cont).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_mkExtendedState_le p.1 p.1 p.2
  have hce :=
    isContinuityEquation_map_extendedFlow hT.le hw hw_meas hb_cont hb_lip muBar₀m hmuBar₀_int
  have hinit_marg : muBar₀m.map extStateX1 = (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.map_map continuous_extStateX1.measurable hlift_cont.measurable]
    have hcomp : extStateX1 ∘ liftFn = Prod.fst := by
      ext p; simp [liftFn]
    rw [hcomp]
    simp only [π, Measure.map_fst_prod, measure_univ, one_smul]
  have hterm_marg :
      (muBar₀m.map (fun ξ ↦ extendedFlow hT.le hw hb_cont hb_lip ξ T)).map extStateX1 =
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hflow_meas : Measurable fun ξ : ExtendedState d ↦
        extendedFlow hT.le hw hb_cont hb_lip ξ T := by
      unfold extendedFlow
      exact (ODE.lipschitzWith_nonautonomousFlow _ _ _ _ 0 T).continuous.measurable
    rw [Measure.map_map continuous_extStateX1.measurable hflow_meas,
      Measure.map_map (continuous_extStateX1.measurable.comp hflow_meas) hlift_cont.measurable]
    have hcomp :
        (extStateX1 ∘ fun ξ ↦ extendedFlow hT.le hw hb_cont hb_lip ξ T) ∘ liftFn = Prod.snd := by
      ext p j
      dsimp only [Function.comp_apply, liftFn]
      rw [extStateX1_extendedFlow_eq_linearMeanFieldFlow hT.le hw hb_cont hb_lip hw_top
        p.1 p.1 p.2 ⟨hT.le, le_rfl⟩]
      rw [linearMeanFieldFlow_def, linearControlTrajectory_def]
      have hint_eq :
          (∫ s in (0 : ℝ)..T,
            Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top s * 1) (b s p.1 p.2)) =
          ΨT_CLM (p.2 - ΦT_CLM p.1) := by
        have hcongr : Set.EqOn
            (fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top s * 1) (b s p.1 p.2))
            (fun _ ↦ T⁻¹ • ΨT_CLM (p.2 - ΦT_CLM p.1)) (Set.uIcc 0 T) := by
          intro s hs
          rw [Set.uIcc_of_le hT.le] at hs
          have hproj : (Set.projIcc 0 T hT.le s : ℝ) = s :=
            congrArg Subtype.val (Set.projIcc_of_mem hT.le hs)
          let u : EuclideanSpace ℝ (Fin d) := ΨT_CLM (p.2 - ΦT_CLM p.1)
          have hmul : Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top s)
              (Matrix.toEuclideanLin (linFundMatrix hT.le hw_top s) u) = u := by
            have hid := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.toEuclideanLin M u)
              (linFundMatrixInv_mul_linFundMatrix hT.le hw_top hs)
            ext i
            have hlj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hid
            simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hlj
          dsimp only [b, Φ_proj_CLM]
          rw [mul_one, hproj, map_smul]
          exact congrArg (T⁻¹ • ·) hmul
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
        simp only [sub_zero, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
      rw [hint_eq]
      dsimp only [ΦT_CLM, ΨT_CLM]
      rw [map_add]
      have hmulT : Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T)
          (Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top T)
            (p.2 - Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T) p.1)) =
          p.2 - Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T) p.1 := by
        have hid := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          Matrix.toEuclideanLin M (p.2 - Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T) p.1))
          (linFundMatrix_mul_linFundMatrixInv hT.le hw_top ⟨hT.le, le_rfl⟩)
        ext i
        have hli := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hid
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hli
      change ((Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T)) p.1 +
        (Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T))
          (Matrix.toEuclideanLin (linFundMatrixInv hT.le hw_top T)
            (p.2 - Matrix.toEuclideanLin (linFundMatrix hT.le hw_top T) p.1))).ofLp j =
        p.2.ofLp j
      rw [hmulT]
      simp
    rw [hcomp]
    simp only [π, Measure.map_snd_prod, measure_univ, one_smul]
  exact ⟨b, hb_cont, Lb, hb_lip, muBar₀, hmuBar₀_int, hce, hinit_marg, hterm_marg⟩

/-- Concrete `d = 2, T = 1` witness for exact mean-field transport via the extended autonomous
flow `\eqref{eq:flow_aut}`, steering `δ₀` to the two-point mixture `2⁻¹ • δ_{e₁} + 2⁻¹ • δ_{e₂}`
under rotation weights `w(t) = !![0, -1; 1, 0]`. -/
theorem twoDim_extendedMeanField_witness :
    let w : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![(0 : ℝ), -1; 1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨Measure.dirac 0, inferInstance⟩
    let νm : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac e₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₂
    have hν : IsProbabilityMeasure νm := ⟨by simp [νm, ENNReal.inv_two_add_inv_two]⟩
    let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨νm, hν⟩
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hb_cont : Continuous (fun p : ℝ × ExtendedState 2 ↦
        b p.1 (extStateX2 p.2) (extStateX3 p.2)))
      (Lb : ℝ≥0)
      (hb_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ξ η : ExtendedState 2,
        dist (b t (extStateX2 ξ) (extStateX3 ξ)) (b t (extStateX2 η) (extStateX3 η)) ≤
          (Lb : ℝ) * dist ξ η)
      (muBar₀ : ProbabilityMeasure (ExtendedState 2)),
      TauCeti.IsContinuityEquation
        (fun t ↦ (muBar₀ : Measure (ExtendedState 2)).map
          (fun ξ ↦ extendedFlow zero_le_one (w := w) continuousOn_const hb_cont hb_lip ξ t))
        (extendedFlowField w b) 0 1 ∧
      (muBar₀ : Measure (ExtendedState 2)).map extStateX1 =
        (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      ((muBar₀ : Measure (ExtendedState 2)).map
        (fun ξ ↦ extendedFlow zero_le_one (w := w) continuousOn_const hb_cont hb_lip ξ 1)).map
          extStateX1 = (ν : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro w e₁ e₂ μ₀ νm hν ν
  have hν_int : Integrable norm (ν : Measure (EuclideanSpace ℝ (Fin 2))) := by
    change Integrable norm νm
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  obtain ⟨b, hb_cont, Lb, hb_lip, muBar₀, _, hce, h0, h1⟩ :=
    exists_extendedFlow_transport_marginals (d := 2) (T := 1) zero_lt_one
      (w := w) continuousOn_const (fun _ _ ↦ measurable_const) μ₀ ν
      (integrable_dirac (by simp)) hν_int
  exact ⟨b, hb_cont, Lb, hb_lip, muBar₀, hce, h0, h1⟩

end ExtendedAutonomousFlow

end Dynamics

end Papers.arxiv_2403_08690

end
