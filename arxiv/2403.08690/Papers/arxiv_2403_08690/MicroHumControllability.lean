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

public import Papers.arxiv_2403_08690.MicroControllability

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint System, HUM Operator, and Kronecker Linear Neural Network Controllability

Formalizes the adjoint Cauchy problem, the Hilbert Uniqueness Method (HUM) controllability
characterization, and the Kronecker linear neural ODE network reformulation from Michael Herty,
Chiara Segala, and Giuseppe Visconti, *Controllability of continuous networks and a kernel-based
learning approximation* (`arXiv:2403.08690v1`, `Sections/Control_problem.tex`, lines 24–81),
in Lean with standard axioms.

## Main declarations

- **Adjoint system & Proposition 1**: `Dynamics.IsAdjointSolOn`, `Dynamics.adjointTrajectory`,
  `Dynamics.isAdjointSolOn_adjointTrajectory`, `Dynamics.inner_terminal_adjoint_eq_integral`,
  `Dynamics.inner_terminal_sub_prop_adjoint_eq_integral`.
- **HUM operator & Theorem 2**: `Dynamics.humControl`, `Dynamics.humOperator`,
  `Dynamics.inner_humOperator_eq_integral_sq`, `Dynamics.isSymmetric_humOperator`,
  `Dynamics.microReachableSet_eq_range_humOperator`,
  `Dynamics.isMicroControllable_iff_range_humOperator`,
  `Dynamics.isMicroControllable_iff_adjoint_observability`.
- **Kronecker network reformulation & Corollary 1**: `Dynamics.netWeightMatrix`,
  `Dynamics.netBiasMatrix`, `Dynamics.splitNetState`, `Dynamics.joinNetState`,
  `Dynamics.isLinearControlSolOn_net_iff_forall_particle`,
  `Dynamics.humControl_net_eq_sum`, `Dynamics.isMicroControllable_net_single`,
  `Dynamics.exists_continuous_bias_steers_net_single`, `Dynamics.net_sharedBias_reachable_iff`,
  `Dynamics.isMicroControllable_net_iff`, `Dynamics.isControllable_net_individualBias`,
  `Dynamics.twoDim_singleParticle_net_controllable_witness`,
  `Dynamics.twoDim_twoParticle_net_not_controllable_witness`.

## Source correspondence

- `Sections/Control_problem.tex`, lines 24–34 (`\eqref{eq:Cauchy_pb_back}`):
  `Dynamics.IsAdjointSolOn`, `Dynamics.adjointTrajectory`,
  `Dynamics.inner_terminal_adjoint_eq_integral`.
- `Sections/Control_problem.tex`, lines 36–46: `Dynamics.humControl`,
  `Dynamics.humOperator`, `Dynamics.microReachableSet_eq_range_humOperator`,
  `Dynamics.isMicroControllable_iff_range_humOperator`.
- `Sections/Control_problem.tex`, lines 55–81: `Dynamics.netWeightMatrix`,
  `Dynamics.netBiasMatrix`, `Dynamics.isLinearControlSolOn_net_iff_forall_particle`,
  `Dynamics.humControl_net_eq_sum`, `Dynamics.isMicroControllable_net_single`,
  `Dynamics.net_sharedBias_reachable_iff`, `Dynamics.isMicroControllable_net_iff`,
  `Dynamics.isControllable_net_individualBias`.

## Formalization notes

- **Statement discrepancy in Corollary 1 (`\label{corr1}`, `Sections/Control_problem.tex`,
  lines 57–81, `arXiv:2403.08690v1`)**:
  Corollary 1 asserts controllability for every `(x₀, y) ∈ ℝ^{Md} × ℝ^{Md}` using only a shared
  bias `b ∈ L^∞((0, T); ℝ^d)`. For `M ≥ 2` and `d ≥ 1`, all `M` particles receive the same bias
  shift `z = Φ_w(T) ∫_{t₀}^T Ψ_w(s) b(s) ds`, so only targets of the form
  `y_i = Φ_w(T) x₀_i + z` are reachable (`Dynamics.net_sharedBias_reachable_iff`,
  `Dynamics.isMicroControllable_net_iff`,
  `Dynamics.twoDim_twoParticle_net_not_controllable_witness`).
  Shared-bias controllability holds unconditionally for `M = 1`
  (`Dynamics.isMicroControllable_net_single`), and arbitrary `M ≥ 1` particle controllability holds
  with particle-dependent biases `b_i ∈ L^∞((t₀, T); ℝ^d)`
  (`Dynamics.isControllable_net_individualBias`).
- **Scope separation in Theorem 2 (`\label{thm:coron}`, `Sections/Control_problem.tex`,
  lines 41–44, `arXiv:2403.08690v1`)**:
  Theorem 2 states controllability of `\eqref{eq:system_Coron}` directly as `ℛ = Γ(ℝ^{Md})`.
  The formalization separates the unconditional reachable-set identity
  `Dynamics.microReachableSet_eq_range_humOperator` (`ℛ = Set.range (humOperator hT hA hB)`) from
  the controllability criterion `Dynamics.isMicroControllable_iff_range_humOperator`
  (`IsMicroControllable A B t₀ T ↔ LinearMap.range (humOperator hT hA hB) = ⊤`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Kronecker Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### 1. Adjoint System and Integration-by-Parts Identity (Proposition 1) -/

section Adjoint

/-- Carathéodory / integral solution predicate on `[t₀, T]` for the backward adjoint system
`\dot{λ} = -A(t)ᵀ λ`, `λ(T) = λ^T` (`\eqref{eq:Cauchy_pb_back}`). -/
def IsAdjointSolOn {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℝ)
    (lamT : EuclideanSpace ℝ (Fin n)) (lam : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn lam (Set.Icc t₀ T) ∧
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (lam s)) (Set.Icc t₀ T) ∧
    ∀ t ∈ Set.Icc t₀ T, lam t = lamT + ∫ s in t..T, Matrix.toEuclideanLin (A s)ᵀ (lam s)

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
  {lamT : EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Definitional unfolding of `Dynamics.IsAdjointSolOn`. -/
theorem isAdjointSolOn_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℝ)
    (lamT : EuclideanSpace ℝ (Fin n)) (lam : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdjointSolOn A t₀ T lamT lam =
      (ContinuousOn lam (Set.Icc t₀ T) ∧
        IntegrableOn (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (lam s)) (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, lam t = lamT + ∫ s in t..T, Matrix.toEuclideanLin (A s)ᵀ (lam s)) := by
  rfl

/-- Characterizing equivalence for `Dynamics.IsAdjointSolOn`. -/
theorem isAdjointSolOn_iff :
    IsAdjointSolOn A t₀ T lamT lam ↔
      ContinuousOn lam (Set.Icc t₀ T) ∧
        IntegrableOn (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (lam s)) (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, lam t = lamT + ∫ s in t..T, Matrix.toEuclideanLin (A s)ᵀ (lam s) := by
  rfl

/-- Continuity on `[t₀, T]` of a solution satisfying `Dynamics.IsAdjointSolOn`. -/
theorem IsAdjointSolOn.continuousOn (hlam : IsAdjointSolOn A t₀ T lamT lam) :
    ContinuousOn lam (Set.Icc t₀ T) :=
  hlam.1

/-- Integrability on `[t₀, T]` of the adjoint right-hand side along a solution satisfying
`Dynamics.IsAdjointSolOn`. -/
theorem IsAdjointSolOn.integrableOn (hlam : IsAdjointSolOn A t₀ T lamT lam) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (lam s)) (Set.Icc t₀ T) :=
  hlam.2.1

/-- Interval integrability on `t₀..T` of the adjoint right-hand side along a solution satisfying
`Dynamics.IsAdjointSolOn` when `t₀ ≤ T`. -/
theorem IsAdjointSolOn.intervalIntegrable (hlam : IsAdjointSolOn A t₀ T lamT lam) (hT : t₀ ≤ T) :
    IntervalIntegrable (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (lam s)) volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hlam.integrableOn

/-- Terminal evaluation `lam T = lamT` for any solution of `Dynamics.IsAdjointSolOn`
when `t₀ ≤ T`. -/
theorem IsAdjointSolOn.terminal (hlam : IsAdjointSolOn A t₀ T lamT lam) (hT : t₀ ≤ T) :
    lam T = lamT := by
  simpa using hlam.2.2 T ⟨hT, le_rfl⟩

/-- Explicit adjoint trajectory `λ(t) = Ψ(t)ᵀ Φ(T)ᵀ λ^T` on `[t₀, T]`. -/
noncomputable def adjointTrajectory {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin ((linFundMatrixInv hT hA t)ᵀ * (linFundMatrix hT hA T)ᵀ) lamT

/-- Definitional unfolding of `Dynamics.adjointTrajectory`. -/
theorem adjointTrajectory_def {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    adjointTrajectory hT hA lamT t =
      Matrix.toEuclideanLin ((linFundMatrixInv hT hA t)ᵀ * (linFundMatrix hT hA T)ᵀ) lamT := by
  rfl

/-- Terminal value `adjointTrajectory hT hA lamT T = lamT`. -/
@[simp, grind =]
theorem adjointTrajectory_terminal {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    adjointTrajectory hT hA lamT T = lamT := by
  rw [adjointTrajectory_def, ← Matrix.transpose_mul,
    linFundMatrix_mul_linFundMatrixInv hT hA ⟨hT, le_rfl⟩, Matrix.transpose_one]
  ext i
  simp

private noncomputable def transposeMatCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1 fun A ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose A).le

private noncomputable def mulVecMatCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦ Matrix.toEuclideanLin A
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    1 fun A x ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm x)

private noncomputable def mulMatCLMRect (l n m : ℕ) :
    Matrix (Fin l) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin l) (Fin m) ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      fun c M N ↦ Matrix.mul_smul M c N)
    1 fun M N ↦ (Matrix.l2_opNorm_mul M N).trans_eq (by rw [one_mul])

private noncomputable def mulLeftMatCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)

private lemma norm_transposeMatCLM_le_one (n m : ℕ) :
    ‖transposeMatCLM n m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  dsimp only [transposeMatCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [one_mul]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose A).le

private lemma inner_toEuclideanLin_left {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M x, y⟫ = ⟪x, Matrix.toEuclideanLin Mᵀ y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply]
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma toEuclideanLin_mul {l n m : ℕ} (M : Matrix (Fin l) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (M * N) v = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  ext j
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma isFiniteMeasure_Ioo (t₀ T : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo t₀ T)) :=
  ⟨by simp⟩

private lemma exists_ae_norm_le_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hf : MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), ‖f t‖ ≤ K := by
  have hlt : eLpNormEssSup f (volume.restrict (Set.Ioo t₀ T)) < ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  exact ⟨C, C.2, hC⟩

private lemma memLp_top_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hf : ContinuousOn f (Set.Icc t₀ T)) :
    MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  rcases lt_or_ge T t₀ with hTt | _htT
  · rw [Set.Ioo_eq_empty_of_le hTt.le, Measure.restrict_empty]
    exact memLp_measure_zero
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine memLp_top_of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left C 0)

private lemma memLp_two_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hf : MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    MemLp f 2 (volume.restrict (Set.Ioo t₀ T)) :=
  have := isFiniteMeasure_Ioo t₀ T
  hf.mono_exponent le_top

private lemma integrableOn_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioo t₀ T))) :
    IntegrableOn f (Set.Ioo t₀ T) :=
  have := isFiniteMeasure_Ioo t₀ T
  hf.integrable (by norm_num)

private lemma intervalIntegrable_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hT : t₀ ≤ T) (hf : IntegrableOn f (Set.Ioo t₀ T)) :
    IntervalIntegrable f volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hf

private lemma memLp_bilinear_of_memLp_top {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (β : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ → E₁} {g : ℝ → E₂} {t₀ T : ℝ} {p : ENNReal}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hg : MemLp g p (volume.restrict (Set.Ioo t₀ T))) :
    MemLp (fun t ↦ β (f t) (g t)) p (volume.restrict (Set.Ioo t₀ T)) := by
  obtain ⟨K, _hK0, hK⟩ := exists_ae_norm_le_of_memLp_top hf
  have hmeas : AEStronglyMeasurable (fun t ↦ β (f t) (g t)) (volume.restrict (Set.Ioo t₀ T)) :=
    β.continuous₂.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable hg.aestronglyMeasurable
  refine hg.of_le_mul hmeas (c := ‖β‖ * K) ?_
  filter_upwards [hK] with t ht
  calc
    ‖β (f t) (g t)‖ ≤ ‖β‖ * ‖f t‖ * ‖g t‖ := β.le_opNorm₂ (f t) (g t)
    _ ≤ ‖β‖ * K * ‖g t‖ := by gcongr

/-- Continuity of `Dynamics.adjointTrajectory` on `[t₀, T]`. -/
theorem continuousOn_adjointTrajectory {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (adjointTrajectory hT hA lamT) (Set.Icc t₀ T) := by
  have hΨ_cont : ContinuousOn (fun t ↦ (linFundMatrixInv hT hA t)ᵀ) (Set.Icc t₀ T) :=
    (transposeMatCLM n n).continuous.comp_continuousOn (continuousOn_linFundMatrixInv hT hA)
  have hmul_cont : ContinuousOn
      (fun t ↦ (linFundMatrixInv hT hA t)ᵀ * (linFundMatrix hT hA T)ᵀ) (Set.Icc t₀ T) :=
    ((mulLeftMatCLM n).flip (linFundMatrix hT hA T)ᵀ).continuous.comp_continuousOn hΨ_cont
  exact ((mulVecMatCLM n n).flip lamT).continuous.comp_continuousOn hmul_cont

/-- `Dynamics.adjointTrajectory` solves `Dynamics.IsAdjointSolOn A t₀ T lamT` on `[t₀, T]`. -/
theorem isAdjointSolOn_adjointTrajectory {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    IsAdjointSolOn A t₀ T lamT (adjointTrajectory hT hA lamT) := by
  have hAt : MemLp (fun s ↦ (A s)ᵀ) ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
    obtain ⟨K, _, hK⟩ := exists_ae_norm_le_of_memLp_top hA
    refine memLp_top_of_bound
      ((transposeMatCLM n n).continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable) K ?_
    filter_upwards [hK] with s hs
    exact ((transposeMatCLM n n).le_opNorm (A s)).trans
      ((mul_le_mul_of_nonneg_right (norm_transposeMatCLM_le_one n n) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hs))
  have hadj_int_Ioo : IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (adjointTrajectory hT hA lamT s)) (Set.Ioo t₀ T) :=
    integrableOn_of_memLp_two
      (memLp_bilinear_of_memLp_top (mulVecMatCLM n n) hAt
        (memLp_two_of_memLp_top
          (memLp_top_of_continuousOn (continuousOn_adjointTrajectory hT hA lamT))))
  have hadj_int : IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s)ᵀ (adjointTrajectory hT hA lamT s)) (Set.Icc t₀ T) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine ⟨continuousOn_adjointTrajectory hT hA lamT, hadj_int, fun t ht ↦ ?_⟩
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((mulVecMatCLM n n).flip lamT).comp
      (((mulLeftMatCLM n).flip (linFundMatrix hT hA T)ᵀ).comp (transposeMatCLM n n))
  have hL_apply (M : Matrix (Fin n) (Fin n) ℝ) :
      L M = Matrix.toEuclideanLin (Mᵀ * (linFundMatrix hT hA T)ᵀ) lamT := rfl
  have hint_Ioo : IntegrableOn (fun s ↦ -(linFundMatrixInv hT hA s * A s)) (Set.Ioo t₀ T) := by
    have hΨ := memLp_top_of_continuousOn (continuousOn_linFundMatrixInv hT hA)
    have hA2 := memLp_two_of_memLp_top hA
    exact (integrableOn_of_memLp_two (memLp_bilinear_of_memLp_top (mulLeftMatCLM n) hΨ hA2)).neg
  have hIcc : IntegrableOn (fun s ↦ -(linFundMatrixInv hT hA s * A s)) (Set.Icc t₀ T) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hint_Icc : IntervalIntegrable (fun s ↦ -(linFundMatrixInv hT hA s * A s)) volume t T :=
    (hIcc.mono_set (Set.uIcc_subset_Icc ht ⟨hT, le_rfl⟩)).intervalIntegrable
  have hint_t : IntervalIntegrable (fun s ↦ -(linFundMatrixInv hT hA s * A s)) volume t₀ t :=
    (hIcc.mono_set (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable
  have hΨ_diff :
      linFundMatrixInv hT hA T - linFundMatrixInv hT hA t =
        ∫ s in t..T, -(linFundMatrixInv hT hA s * A s) := by
    rw [linFundMatrixInv_eq_add_integral hT hA ⟨hT, le_rfl⟩,
      linFundMatrixInv_eq_add_integral hT hA ht,
      ← intervalIntegral.integral_add_adjacent_intervals hint_t hint_Icc]
    abel
  have hcomm := L.intervalIntegral_comp_comm hint_Icc
  have hL_diff : L (linFundMatrixInv hT hA T) - L (linFundMatrixInv hT hA t) =
      ∫ s in t..T, -(Matrix.toEuclideanLin (A s)ᵀ (adjointTrajectory hT hA lamT s)) := by
    rw [← map_sub, hΨ_diff, ← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hL_apply]
    ext j
    simp [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc, adjointTrajectory_def,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have hLT : L (linFundMatrixInv hT hA T) = lamT := adjointTrajectory_terminal hT hA lamT
  have hLt : L (linFundMatrixInv hT hA t) = adjointTrajectory hT hA lamT t := rfl
  rw [hLT, hLt, intervalIntegral.integral_neg] at hL_diff
  have h1 : adjointTrajectory hT hA lamT t =
      lamT - (lamT - adjointTrajectory hT hA lamT t) := by abel
  rw [h1, hL_diff, sub_neg_eq_add]

/-- **Proposition 1**: integration-by-parts duality identity between a
zero-initialized trajectory `x` of `\dot{x} = A(t) x + B(t) u` and the backward adjoint
trajectory `λ` with `λ(T) = λ^T`:
`⟪x(T), λ^T⟫ = ∫_{t₀}^T ⟪u(t), B(t)ᵀ λ(t)⟫ dt`. -/
theorem inner_terminal_adjoint_eq_integral {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Set.Ioo t₀ T)))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsLinearControlSolOn A B t₀ T 0 u x)
    (lamT : EuclideanSpace ℝ (Fin n)) :
    ⟪x T, lamT⟫ =
      ∫ t in t₀..T, ⟪u t, Matrix.toEuclideanLin (B t)ᵀ (adjointTrajectory hT hA lamT t)⟫ := by
  have hxT := hx.eq_linearControlTrajectory hT hA hB hu ⟨hT, le_rfl⟩
  rw [hxT, linearControlTrajectory_def, zero_add, inner_toEuclideanLin_left]
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s) (u s)
  have hg_int : IntervalIntegrable g volume t₀ T := by
    have hΨB : MemLp (fun s ↦ linFundMatrixInv hT hA s * B s) ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
      memLp_bilinear_of_memLp_top (mulMatCLMRect n n m)
        (memLp_top_of_continuousOn (continuousOn_linFundMatrixInv hT hA)) hB
    exact intervalIntegrable_of_integrableOn_Ioo hT
      (integrableOn_of_memLp_two (memLp_bilinear_of_memLp_top (mulVecMatCLM n m) hΨB hu))
  let wT : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (linFundMatrix hT hA T)ᵀ lamT
  have hcomm := (innerSL ℝ wT).intervalIntegral_comp_comm hg_int
  rw [real_inner_comm]
  change (innerSL ℝ wT) (∫ s in t₀..T, g s) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [innerSL_apply_apply]
  rw [real_inner_comm (y := wT)]
  dsimp only [g, wT]
  rw [inner_toEuclideanLin_left, Matrix.transpose_mul, toEuclideanLin_mul, adjointTrajectory_def,
    toEuclideanLin_mul]

/-- General initial-condition extension of Proposition 1 (`Control_problem.tex`, line 46):
for any `x(t₀) = x₀`,
`⟪x(T) - Φ(T) x₀, λ^T⟫ = ∫_{t₀}^T ⟪u(t), B(t)ᵀ λ(t)⟫ dt`. -/
theorem inner_terminal_sub_prop_adjoint_eq_integral {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo t₀ T)))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsLinearControlSolOn A B t₀ T x₀ u x)
    (lamT : EuclideanSpace ℝ (Fin n)) :
    ⟪x T - Matrix.toEuclideanLin (linFundMatrix hT hA T) x₀, lamT⟫ =
      ∫ t in t₀..T, ⟪u t, Matrix.toEuclideanLin (B t)ᵀ (adjointTrajectory hT hA lamT t)⟫ := by
  have hxT := hx.eq_linearControlTrajectory hT hA hB hu ⟨hT, le_rfl⟩
  have h0 : IsLinearControlSolOn A B t₀ T 0 u (linearControlTrajectory hT hA B 0 u) :=
    isLinearControlSolOn_linearControlTrajectory hT hA hB 0 hu
  have hdiff : x T - Matrix.toEuclideanLin (linFundMatrix hT hA T) x₀ =
      linearControlTrajectory hT hA B 0 u T := by
    rw [hxT, linearControlTrajectory_def, linearControlTrajectory_def, map_add, zero_add,
      add_sub_cancel_left]
  rw [hdiff]
  exact inner_terminal_adjoint_eq_integral hT hA hB hu h0 lamT

end Adjoint

/-! ### 2. Hilbert Uniqueness Method (HUM) Operator and Controllability (Theorem 2) -/

section HUM

/-- HUM feedback control `\bar{u}(t) = B(t)ᵀ λ(t)` generated by terminal adjoint data `λ^T`. -/
noncomputable def humControl {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (lamT : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (B t)ᵀ (adjointTrajectory hT hA lamT t)

/-- Definitional unfolding of `Dynamics.humControl`. -/
theorem humControl_def {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (lamT : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    humControl hT hA B lamT t =
      Matrix.toEuclideanLin (B t)ᵀ (adjointTrajectory hT hA lamT t) := by
  rfl

/-- `Dynamics.humControl` belongs to `L^∞((t₀, T); ℝ^m)` whenever `A, B ∈ L^∞((t₀, T))`. -/
theorem memLp_top_humControl {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    MemLp (humControl hT hA B lamT) ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  have hBt : MemLp (fun t ↦ (B t)ᵀ) ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
    obtain ⟨K, _hK0, hK⟩ := exists_ae_norm_le_of_memLp_top hB
    refine memLp_top_of_bound
      ((transposeMatCLM n m).continuous.comp_aestronglyMeasurable hB.aestronglyMeasurable) K ?_
    filter_upwards [hK] with t ht
    exact ((transposeMatCLM n m).le_opNorm (B t)).trans
      ((mul_le_mul_of_nonneg_right (norm_transposeMatCLM_le_one n m) (norm_nonneg _)).trans
        (by simpa only [one_mul] using ht))
  exact memLp_bilinear_of_memLp_top (mulVecMatCLM m n) hBt
    (memLp_top_of_continuousOn (continuousOn_adjointTrajectory hT hA lamT))

/-- `Dynamics.humControl` belongs to `L^2((t₀, T); ℝ^m)` whenever `A, B ∈ L^∞((t₀, T))`. -/
theorem memLp_two_humControl {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    MemLp (humControl hT hA B lamT) 2 (volume.restrict (Set.Ioo t₀ T)) :=
  memLp_two_of_memLp_top (memLp_top_humControl hT hA hB lamT)

private lemma intervalIntegrable_invMulB_humControl {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s)
        (humControl hT hA B lamT s)) volume t₀ T := by
  have hΨB : MemLp (fun s ↦ linFundMatrixInv hT hA s * B s) ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
    memLp_bilinear_of_memLp_top (mulMatCLMRect n n m)
      (memLp_top_of_continuousOn (continuousOn_linFundMatrixInv hT hA)) hB
  exact intervalIntegrable_of_integrableOn_Ioo hT
    (integrableOn_of_memLp_two
      (memLp_bilinear_of_memLp_top (mulVecMatCLM n m) hΨB
        (memLp_two_humControl hT hA hB lamT)))

/-- HUM operator `Γ : ℝ^n →ₗ[ℝ] ℝ^n`, sending `λ^T` to the terminal state `x(T)` of
`\dot{x} = A(t) x + B(t) (B(t)ᵀ λ(t))` initialized at `x(t₀) = 0`. -/
noncomputable def humOperator {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun lamT := linearControlTrajectory hT hA B 0 (humControl hT hA B lamT) T
  map_add' lam₁ lam₂ := by
    simp only [linearControlTrajectory_def, zero_add]
    rw [← map_add, ← intervalIntegral.integral_add
      (intervalIntegrable_invMulB_humControl hT hA hB lam₁)
      (intervalIntegrable_invMulB_humControl hT hA hB lam₂)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [humControl_def, adjointTrajectory_def, map_add]
  map_smul' c lamT := by
    simp only [linearControlTrajectory_def, zero_add, RingHom.id_apply]
    rw [← map_smul, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [humControl_def, adjointTrajectory_def, map_smul]

/-- Definitional evaluation of `Dynamics.humOperator`. -/
@[simp, grind =]
theorem humOperator_apply {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    humOperator hT hA hB lamT =
      linearControlTrajectory hT hA B 0 (humControl hT hA B lamT) T := by
  rfl

/-- Quadratic energy identity for the HUM operator:
`⟪Γ λ^T, λ^T⟫ = ∫_{t₀}^T ‖B(t)ᵀ λ(t)‖² dt`. -/
theorem inner_humOperator_eq_integral_sq {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin n)) :
    ⟪humOperator hT hA hB lamT, lamT⟫ = ∫ t in t₀..T, ‖humControl hT hA B lamT t‖ ^ 2 := by
  have hsol := isLinearControlSolOn_linearControlTrajectory hT hA hB 0
    (memLp_two_humControl hT hA hB lamT)
  rw [humOperator_apply, inner_terminal_adjoint_eq_integral hT hA hB
    (memLp_two_humControl hT hA hB lamT) hsol lamT]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [humControl_def, real_inner_self_eq_norm_sq]

/-- Symmetry of the HUM operator `Γ` with respect to the Euclidean inner product. -/
theorem isSymmetric_humOperator {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    (humOperator hT hA hB).IsSymmetric := by
  intro lam₁ lam₂
  have hsol₁ := isLinearControlSolOn_linearControlTrajectory hT hA hB 0
    (memLp_two_humControl hT hA hB lam₁)
  have hsol₂ := isLinearControlSolOn_linearControlTrajectory hT hA hB 0
    (memLp_two_humControl hT hA hB lam₂)
  rw [humOperator_apply, humOperator_apply,
    inner_terminal_adjoint_eq_integral hT hA hB (memLp_two_humControl hT hA hB lam₁) hsol₁ lam₂,
    real_inner_comm (x := linearControlTrajectory hT hA B 0 (humControl hT hA B lam₂) T),
    inner_terminal_adjoint_eq_integral hT hA hB (memLp_two_humControl hT hA hB lam₂) hsol₂ lam₁]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [humControl_def, humControl_def, real_inner_comm]

/-- **Theorem 2**: the zero-initial reachable set `ℛ` equals the range of
the HUM operator `Γ`:
`microReachableSet A B t₀ T = Set.range (humOperator hT hA hB)`. -/
theorem microReachableSet_eq_range_humOperator {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    microReachableSet A B t₀ T = Set.range (humOperator hT hA hB) := by
  ext y
  rw [mem_microReachableSet_iff]
  constructor
  · rintro ⟨u, hu_top, x, hx, rfl⟩
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (humOperator hT hA hB)
    obtain ⟨yV, hyV, yPerp, hyPerp, hy_eq⟩ := V.exists_add_mem_mem_orthogonal (x T)
    have horth_self : ⟪humOperator hT hA hB yPerp, yPerp⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self (humOperator hT hA hB) yPerp) hyPerp
    rw [inner_humOperator_eq_integral_sq] at horth_self
    have hint_sq : IntegrableOn (fun t ↦ ‖humControl hT hA B yPerp t‖ ^ 2) (Set.Ioo t₀ T) :=
      (memLp_two_humControl hT hA hB yPerp).norm.integrable_sq
    rw [intervalIntegral.integral_of_le hT,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at horth_self
    have hae_zero : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), humControl hT hA B yPerp t = 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ sq_nonneg _) hint_sq).mp horth_self
      filter_upwards [hae_sq] with t ht
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
    have hu_two : MemLp u 2 (volume.restrict (Set.Ioo t₀ T)) := memLp_two_of_memLp_top hu_top
    have hinner_y : ⟪x T, yPerp⟫ = 0 := by
      rw [inner_terminal_adjoint_eq_integral hT hA hB hu_two hx yPerp,
        intervalIntegral.integral_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_zero] with t ht
      rw [← humControl_def, ht, inner_zero_right]
      rfl
    have hperp_zero : yPerp = 0 := by
      have h1 : ⟪x T, yPerp⟫ = ⟪yV, yPerp⟫ + ⟪yPerp, yPerp⟫ := by
        rw [hy_eq, inner_add_left]
      rw [hinner_y, Submodule.inner_right_of_mem_orthogonal hyV hyPerp, zero_add,
        real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1.symm)
    rw [hy_eq, hperp_zero, add_zero]
    exact hyV
  · rintro ⟨lamT, rfl⟩
    exact ⟨humControl hT hA B lamT, memLp_top_humControl hT hA hB lamT,
      linearControlTrajectory hT hA B 0 (humControl hT hA B lamT),
      isLinearControlSolOn_linearControlTrajectory hT hA hB 0
        (memLp_two_humControl hT hA hB lamT),
      rfl⟩

/-- **HUM surjectivity criterion for exact microscopic controllability** (`Control_problem.tex`,
lines 41–46): `\dot{x} = A(t) x + B(t) u` is controllable on `[t₀, T]` if and only if the HUM
operator `Γ` is surjective (`LinearMap.range (humOperator hT hA hB) = ⊤`). -/
theorem isMicroControllable_iff_range_humOperator {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IsMicroControllable A B t₀ T ↔ LinearMap.range (humOperator hT hA hB) = ⊤ := by
  rw [isMicroControllable_iff]
  constructor
  · intro hctrl
    rw [eq_top_iff]
    intro y _
    obtain ⟨u, hu_top, x, hx, hxy⟩ := hctrl 0 y
    have hy_mem : y ∈ microReachableSet A B t₀ T :=
      mem_microReachableSet_iff.mpr ⟨u, hu_top, x, hx, hxy⟩
    rwa [microReachableSet_eq_range_humOperator hT hA hB] at hy_mem
  · intro hrange x₀ y
    let z : EuclideanSpace ℝ (Fin n) := y - Matrix.toEuclideanLin (linFundMatrix hT hA T) x₀
    have hz_mem : z ∈ LinearMap.range (humOperator hT hA hB) := hrange ▸ Submodule.mem_top
    obtain ⟨lamT, hlamT⟩ := hz_mem
    let u := humControl hT hA B lamT
    refine ⟨u, memLp_top_humControl hT hA hB lamT,
      linearControlTrajectory hT hA B x₀ u,
      isLinearControlSolOn_linearControlTrajectory hT hA hB x₀
        (memLp_two_humControl hT hA hB lamT), ?_⟩
    have hsplit : linearControlTrajectory hT hA B x₀ u T =
        Matrix.toEuclideanLin (linFundMatrix hT hA T) x₀ + humOperator hT hA hB lamT := by
      rw [humOperator_apply, linearControlTrajectory_def, linearControlTrajectory_def,
        zero_add, map_add]
    rw [hsplit, hlamT]
    dsimp only [z]
    abel

/-- **Adjoint observability criterion**: `\dot{x} = A(t) x + B(t) u` is controllable on `[t₀, T]`
if and only if `B(t)ᵀ λ(t) = 0` a.e. on `(t₀, T)` implies `λ^T = 0`. -/
theorem isMicroControllable_iff_adjoint_observability {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IsMicroControllable A B t₀ T ↔
      ∀ lamT : EuclideanSpace ℝ (Fin n),
        (∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), humControl hT hA B lamT t = 0) → lamT = 0 := by
  rw [isMicroControllable_iff_range_humOperator hT hA hB]
  let Γ := humOperator hT hA hB
  change LinearMap.range Γ = ⊤ ↔ _
  constructor
  · intro hrange lamT hae
    have hΓ0 : Γ lamT = 0 := by
      rw [humOperator_apply, linearControlTrajectory_def, zero_add]
      have hint0 : ∫ s in t₀..T,
          Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s)
            (humControl hT hA B lamT s) = 0 := by
        rw [intervalIntegral.integral_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with s hs
        rw [hs, map_zero]
        rfl
      rw [hint0, map_zero]
    have horth : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, lamT⟫ = 0 := by
      intro v
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range Γ := hrange ▸ Submodule.mem_top
      rw [← hw, isSymmetric_humOperator hT hA hB w lamT, hΓ0, inner_zero_right]
    have hself := horth lamT
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  · intro hobs
    have hker : LinearMap.ker Γ = ⊥ := by
      rw [eq_bot_iff]
      intro lamT hlamT
      rw [LinearMap.mem_ker] at hlamT
      have hsq : ∫ t in t₀..T, ‖humControl hT hA B lamT t‖ ^ 2 = 0 := by
        rw [← inner_humOperator_eq_integral_sq (hB := hB), hlamT, inner_zero_left]
      have hint_sq : IntegrableOn (fun t ↦ ‖humControl hT hA B lamT t‖ ^ 2) (Set.Ioo t₀ T) :=
        (memLp_two_humControl (hT := hT) (hA := hA) (hB := hB) lamT).norm.integrable_sq
      rw [intervalIntegral.integral_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hsq
      have hae : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), humControl hT hA B lamT t = 0 := by
        have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq
        filter_upwards [hae_sq] with t ht
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
      exact hobs lamT hae
    exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hker))

end HUM

/-! ### 3. Kronecker Linear Neural ODE Network & Corollary 1 -/

section KroneckerNetwork

/-- Block-diagonal Kronecker weight matrix `A(t) = I_{M × M} ⊗ w(t)` (`Control_problem.tex`,
line 65). -/
def netWeightMatrix {M d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin (M * d)) (Fin (M * d)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ w t)

/-- Definitional unfolding of `Dynamics.netWeightMatrix`. -/
theorem netWeightMatrix_def {M d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    netWeightMatrix w t =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ w t) := by
  rfl

/-- Constant Kronecker bias-selection matrix `B(t) = 1_{M × 1} ⊗ I_{d × d}`
(`Control_problem.tex`, line 66). -/
def netBiasMatrix (M d : ℕ) (_t : ℝ) : Matrix (Fin (M * d)) (Fin d) ℝ :=
  Matrix.reindex finProdFinEquiv (Equiv.punitProd (Fin d))
    (Matrix.replicateCol Unit (fun _ : Fin M ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `Dynamics.netBiasMatrix`. -/
theorem netBiasMatrix_def (M d : ℕ) (t : ℝ) :
    netBiasMatrix M d t =
      Matrix.reindex finProdFinEquiv (Equiv.punitProd (Fin d))
        (Matrix.replicateCol Unit (fun _ : Fin M ↦ (1 : ℝ)) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- Extract the `i`-th particle state `x_i ∈ ℝ^d` from a stacked network state `X ∈ ℝ^{Md}`. -/
noncomputable def splitNetState {M d : ℕ} (X : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ X.ofLp (finProdFinEquiv (i, j))

/-- Stack `M` particle states `x : Fin M → ℝ^d` into a joint network state `X ∈ ℝ^{Md}`. -/
noncomputable def joinNetState {M d : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (M * d)) :=
  WithLp.toLp 2 fun idx : Fin (M * d) ↦ (x (finProdFinEquiv.symm idx).1).ofLp
    (finProdFinEquiv.symm idx).2

@[simp, grind =]
theorem splitNetState_apply {M d : ℕ} (X : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) (j : Fin d) :
    (splitNetState X i).ofLp j = X.ofLp (finProdFinEquiv (i, j)) := by
  unfold splitNetState; rfl

@[simp, grind =]
theorem joinNetState_apply {M d : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d)) (idx : Fin (M * d)) :
    (joinNetState x).ofLp idx =
      (x (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2 := by
  unfold joinNetState; rfl

@[simp]
theorem splitNetState_joinNetState {M d : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    splitNetState (joinNetState x) i = x i := by
  ext j
  rw [splitNetState_apply, joinNetState_apply, finProdFinEquiv.symm_apply_apply]

@[simp]
theorem joinNetState_splitNetState {M d : ℕ} (X : EuclideanSpace ℝ (Fin (M * d))) :
    joinNetState (splitNetState X) = X := by
  ext idx
  rw [joinNetState_apply, splitNetState_apply, finProdFinEquiv.apply_symm_apply]

@[simp]
theorem splitNetState_zero {M d : ℕ} (i : Fin M) :
    splitNetState (0 : EuclideanSpace ℝ (Fin (M * d))) i = 0 := by
  ext j; rfl

@[simp]
theorem splitNetState_add {M d : ℕ} (X Y : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) :
    splitNetState (X + Y) i = splitNetState X i + splitNetState Y i := by
  ext j; rfl

@[simp]
theorem splitNetState_smul {M d : ℕ} (c : ℝ) (X : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) :
    splitNetState (c • X) i = c • splitNetState X i := by
  ext j; rfl

/-- Block-diagonal action of `netWeightMatrix w t` on stacked particle states. -/
@[simp]
theorem splitNetState_toEuclideanLin_netWeightMatrix {M d : ℕ}
    (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) :
    splitNetState (Matrix.toEuclideanLin (netWeightMatrix w t) X) i =
      Matrix.toEuclideanLin (w t) (splitNetState X i) := by
  ext j
  simp only [splitNetState_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]
  rw [← finProdFinEquiv.sum_comp]
  simp [Fintype.sum_prod_type, netWeightMatrix_def, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Broadcast action of `netBiasMatrix M d t` on a shared bias `b : ℝ^d`. -/
@[simp]
theorem splitNetState_toEuclideanLin_netBiasMatrix {M d : ℕ} (t : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    splitNetState (Matrix.toEuclideanLin (netBiasMatrix M d t) b) i = b := by
  ext j
  simp [splitNetState_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    netBiasMatrix_def, Matrix.reindex_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Transpose action of `netBiasMatrix M d t` sums particle adjoint vectors:
`B(t)ᵀ Λ = ∑_{i=1}^M Λ_i` (`Control_problem.tex`, line 74). -/
@[simp]
theorem toEuclideanLin_transpose_netBiasMatrix {M d : ℕ} (t : ℝ)
    (Λ : EuclideanSpace ℝ (Fin (M * d))) :
    Matrix.toEuclideanLin (netBiasMatrix M d t)ᵀ Λ = ∑ i : Fin M, splitNetState Λ i := by
  ext j
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, WithLp.ofLp_sum, Finset.sum_apply, splitNetState_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp [Fintype.sum_prod_type, netBiasMatrix_def, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Exact sum characterization of the network HUM bias control (`Control_problem.tex`, line 78):
`b(t) = ∑_{i=1}^M λ_i(t)`. -/
theorem humControl_net_eq_sum {M d : ℕ} {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp (netWeightMatrix (M := M) w) ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (lamT : EuclideanSpace ℝ (Fin (M * d))) (t : ℝ) :
    humControl hT hA (netBiasMatrix M d) lamT t =
      ∑ i : Fin M, splitNetState (adjointTrajectory hT hA lamT t) i := by
  rw [humControl_def, toEuclideanLin_transpose_netBiasMatrix]

private lemma continuous_splitNetState {M d : ℕ} (i : Fin M) :
    Continuous (fun X : EuclideanSpace ℝ (Fin (M * d)) ↦ splitNetState X i) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply (finProdFinEquiv (i, j))).comp
      (PiLp.continuous_ofLp 2 _))

private lemma continuous_joinNetState {M d : ℕ} :
    Continuous (joinNetState (M := M) (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun idx ↦
      ((continuous_apply (finProdFinEquiv.symm idx).2).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_apply (finProdFinEquiv.symm idx).1))

private noncomputable def splitNetCLM {M d : ℕ} (i : Fin M) :
    EuclideanSpace ℝ (Fin (M * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := fun X ↦ splitNetState X i
    map_add' := fun X Y ↦ splitNetState_add X Y i
    map_smul' := fun c X ↦ splitNetState_smul c X i
    cont := continuous_splitNetState i }

private noncomputable def joinNetCLM {M d : ℕ} :
    (Fin M → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (M * d)) :=
  { toFun := joinNetState
    map_add' := fun x y ↦ by ext idx; rfl
    map_smul' := fun c x ↦ by ext idx; rfl
    cont := continuous_joinNetState }

private lemma norm_splitNetState_le {M d : ℕ} (X : EuclideanSpace ℝ (Fin (M * d))) (i : Fin M) :
    ‖splitNetState X i‖ ≤ ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k : Fin M ↦ ∑ j : Fin d, ‖(splitNetState X k).ofLp j‖ ^ 2)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma norm_joinNetState_le {M d : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    ‖joinNetState x‖ ≤ ∑ i : Fin M, ‖x i‖ := by
  have heq : joinNetState x = ∑ i : Fin M,
      joinNetState (fun k ↦ if k = i then x i else 0) := by
    ext idx
    simp only [joinNetState_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1]
    · simp
    · intro k _ hk
      change k ≠ idx.divNat at hk
      simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  have hsum : ∑ k : Fin M, ∑ j : Fin d,
      ‖(joinNetState (fun m ↦ if m = i then x i else 0)).ofLp (finProdFinEquiv (k, j))‖ ^ 2 =
      ∑ j : Fin d, ‖(x i).ofLp j‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [joinNetState_apply]
    · intro k _ hk
      simp [joinNetState_apply, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hsum.le

private lemma net_velocity_eq_joinNetState {M d : ℕ}
    (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → EuclideanSpace ℝ (Fin (M * d))) (s : ℝ) :
    Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
      Matrix.toEuclideanLin (netBiasMatrix M d s) (b s) =
      joinNetState fun k : Fin M ↦ neuralODEField id w b s (splitNetState (X s) k) := by
  ext idx
  simp only [WithLp.ofLp_add, Pi.add_apply, joinNetState_apply, neuralODEField_id]
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp (finProdFinEquiv.symm idx).2)
    (splitNetState_toEuclideanLin_netWeightMatrix (M := M) w s (X s)
      (finProdFinEquiv.symm idx).1)
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp (finProdFinEquiv.symm idx).2)
    (splitNetState_toEuclideanLin_netBiasMatrix (M := M) (d := d) s (b s)
      (finProdFinEquiv.symm idx).1)
  simp only [splitNetState_apply, finProdFinEquiv.apply_symm_apply] at h1 h2
  rw [h1, h2]

/-- **Particlewise equivalence for the Kronecker neural ODE system** (`Control_problem.tex`,
lines 62–68): given interval integrability on `[t₀, T]`, `X` solves
`\dot{X} = (I_M ⊗ w(t)) X + (1_{M×1} ⊗ I_d) b(t)` on `[t₀, T]` if and only if each particle
trajectory `x_i(t) = splitNetState (X t) i` solves `\dot{x}_i = w(t) x_i + b(t)` on `[t₀, T]`. -/
theorem isLinearControlSolOn_net_iff_forall_particle {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    {X₀ : EuclideanSpace ℝ (Fin (M * d))} {b : ℝ → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → EuclideanSpace ℝ (Fin (M * d))}
    (hint : IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
        Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) volume t₀ T) :
    IsLinearControlSolOn (netWeightMatrix w) (netBiasMatrix M d) t₀ T X₀ b X ↔
      ∀ i : Fin M,
        IsNeuralODESolOn id w b t₀ T (splitNetState X₀ i) (fun t ↦ splitNetState (X t) i) := by
  simp only [isLinearControlSolOn_iff, isNeuralODESolOn_iff]
  have hint_Icc : IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
        Matrix.toEuclideanLin (netBiasMatrix M d s) (b s))
      (Set.Icc t₀ T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint
  constructor
  · intro ⟨hX_cont, _, hX_int⟩ i
    have hint_i : IntegrableOn (fun s ↦ neuralODEField id w b s (splitNetState (X s) i))
        (Set.Icc t₀ T) := by
      refine IntegrableOn.congr_fun ((splitNetCLM (M := M) (d := d) i).integrable_comp hint_Icc)
        (fun s _ ↦ ?_) measurableSet_Icc
      change splitNetState (Matrix.toEuclideanLin (netWeightMatrix w s) (X s) +
        Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) i = _
      rw [splitNetState_add, splitNetState_toEuclideanLin_netWeightMatrix,
        splitNetState_toEuclideanLin_netBiasMatrix, neuralODEField_id]
    refine ⟨(continuous_splitNetState i).comp_continuousOn hX_cont, hint_i, fun t ht ↦ ?_⟩
    have hint_t : IntervalIntegrable
        (fun s ↦ Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
          Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) volume t₀ t :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2)
    have hcomm := (splitNetCLM (M := M) (d := d) i).intervalIntegral_comp_comm hint_t
    have hev := congrArg (splitNetState · i) (hX_int t ht)
    rw [splitNetState_add] at hev
    change splitNetState (X t) i = splitNetState X₀ i + (splitNetCLM i) _ at hev
    rw [hev, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change splitNetState (Matrix.toEuclideanLin (netWeightMatrix w s) (X s) +
      Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) i = _
    rw [splitNetState_add, splitNetState_toEuclideanLin_netWeightMatrix,
      splitNetState_toEuclideanLin_netBiasMatrix, neuralODEField_id]
  · intro hpart
    have hX_cont : ContinuousOn X (Set.Icc t₀ T) := by
      have hpi : ContinuousOn (fun t (i : Fin M) ↦ splitNetState (X t) i) (Set.Icc t₀ T) :=
        continuousOn_pi.mpr fun i ↦ (hpart i).1
      have hcomp := continuous_joinNetState.comp_continuousOn hpi
      have heq : (joinNetState ∘ fun t (i : Fin M) ↦ splitNetState (X t) i) = X := by
        funext t; exact joinNetState_splitNetState (X t)
      rwa [heq] at hcomp
    refine ⟨hX_cont, hint_Icc, fun t ht ↦ ?_⟩
    have hint_t : IntervalIntegrable
        (fun s ↦ Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
          Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) volume t₀ t :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2)
    ext idx
    let i : Fin M := (finProdFinEquiv.symm idx).1
    let j : Fin d := (finProdFinEquiv.symm idx).2
    have hcomm := (splitNetCLM (M := M) (d := d) i).intervalIntegral_comp_comm hint_t
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp j) ((hpart i).2.2 t ht)
    have hcomm_j := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp j) hcomm
    have h_int_eq : ∫ s in t₀..t, (splitNetCLM (M := M) (d := d) i)
        (Matrix.toEuclideanLin (netWeightMatrix w s) (X s) +
          Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) =
        ∫ s in t₀..t, neuralODEField id w b s (splitNetState (X s) i) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change splitNetState (Matrix.toEuclideanLin (netWeightMatrix w s) (X s) +
        Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) i = _
      rw [splitNetState_add, splitNetState_toEuclideanLin_netWeightMatrix,
        splitNetState_toEuclideanLin_netBiasMatrix, neuralODEField_id]
    rw [h_int_eq] at hcomm_j
    change (∫ s in t₀..t, neuralODEField id w b s (splitNetState (X s) i)).ofLp j =
      (splitNetState (∫ x in t₀..t,
        (Matrix.toEuclideanLin (netWeightMatrix w x) (X x) +
          Matrix.toEuclideanLin (netBiasMatrix M d x) (b x))) i).ofLp j at hcomm_j
    have hidx_eq : finProdFinEquiv (i, j) = idx := finProdFinEquiv.apply_symm_apply idx
    simp only [splitNetState_apply, hidx_eq, WithLp.ofLp_add, Pi.add_apply] at hi hcomm_j ⊢
    linarith

private lemma memLp_top_netWeightMatrix {M d : ℕ} {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t₀ T : ℝ} (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    MemLp (netWeightMatrix (M := M) w) ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  let kronLM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin (M * d)) (Fin (M * d)) ℝ :=
    { toFun := fun W ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ W)
      map_add' := fun W₁ W₂ ↦ by
        ext a b
        simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_add]
      map_smul' := fun c W ↦ by
        ext a b
        simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_left_comm] }
  let kronCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin (M * d)) (Fin (M * d)) ℝ :=
    { kronLM with cont := kronLM.continuous_of_finiteDimensional }
  obtain ⟨K, _, hK⟩ := exists_ae_norm_le_of_memLp_top hw
  refine memLp_top_of_bound
    (kronCLM.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable) (‖kronCLM‖ * K) ?_
  filter_upwards [hK] with t ht
  exact (kronCLM.le_opNorm (w t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private lemma memLp_top_netBiasMatrix (M d : ℕ) (t₀ T : ℝ) :
    MemLp (netBiasMatrix M d) ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
  memLp_top_const (netBiasMatrix M d 0)

private lemma memLp_top_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} (hf : ContinuousOn f (Set.Icc t₀ T)) :
    MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T)) := by
  rcases lt_or_ge T t₀ with hTt | _htT
  · rw [Set.Ioo_eq_empty_of_le hTt.le, Measure.restrict_empty]
    exact memLp_measure_zero
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine memLp_top_of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left C 0)

private lemma integrableOn_toEuclideanLin_of_memLp_top {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ}
    (hM : MemLp M ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hv : MemLp v ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (M s) (v s)) (Set.Ioo t₀ T) := by
  have hltM : eLpNormEssSup M (volume.restrict (Set.Ioo t₀ T)) < ⊤ := by
    rw [← eLpNorm_exponent_top hM.aestronglyMeasurable]; exact hM.eLpNorm_lt_top
  have hltv : eLpNormEssSup v (volume.restrict (Set.Ioo t₀ T)) < ⊤ := by
    rw [← eLpNorm_exponent_top hv.aestronglyMeasurable]; exact hv.eLpNorm_lt_top
  obtain ⟨CM, hCM⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hltM
  obtain ⟨Cv, hCv⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hltv
  have hmeas : AEStronglyMeasurable (fun s ↦ Matrix.toEuclideanLin (M s) (v s))
      (volume.restrict (Set.Ioo t₀ T)) :=
    (mulVecMatCLM n m).continuous₂.comp_aestronglyMeasurable₂
      hM.aestronglyMeasurable hv.aestronglyMeasurable
  refine (integrableOn_const (C := (CM : ℝ) * (Cv : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
    hmeas ?_
  filter_upwards [hCM, hCv] with s hsM hsv
  have hle : ‖Matrix.toEuclideanLin (M s) (v s)‖ ≤ ‖M s‖ * ‖v s‖ := by
    rw [Matrix.l2_opNorm_def]
    exact (Matrix.toEuclideanLin (M s)).toContinuousLinearMap.le_opNorm (v s)
  exact hle.trans (mul_le_mul hsM hsv (norm_nonneg _) CM.2)

private lemma intervalIntegrable_net_rhs {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → EuclideanSpace ℝ (Fin (M * d))} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hb : MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hX : ContinuousOn X (Set.Icc t₀ T)) :
    IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (netWeightMatrix (M := M) w s) (X s) +
        Matrix.toEuclideanLin (netBiasMatrix M d s) (b s)) volume t₀ T := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr ?_
  exact (integrableOn_toEuclideanLin_of_memLp_top (memLp_top_netWeightMatrix hw)
    (memLp_top_of_continuousOn_Icc hX)).add
    (integrableOn_toEuclideanLin_of_memLp_top (memLp_top_netBiasMatrix M d t₀ T) hb)

private lemma isNeuralODESolOn_id_iff_isLinearControlSolOn {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsNeuralODESolOn id w b t₀ T x₀ x ↔
      IsLinearControlSolOn w (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t₀ T x₀ b x := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
    intro v; ext i; simp
  simp only [isNeuralODESolOn_iff, isLinearControlSolOn_iff, neuralODEField_id, h1]

private noncomputable def unitMatrixSteeringControl {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (T - t₀)⁻¹ • Matrix.toEuclideanLin (linFundMatrix hT hA (Set.projIcc t₀ T hT s))
    (Matrix.toEuclideanLin (linFundMatrixInv hT hA T) z)

private lemma continuous_unitMatrixSteeringControl {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (unitMatrixSteeringControl hT hA z) := by
  let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (linFundMatrixInv hT hA T) z
  have hΦ_proj : Continuous fun s : ℝ ↦ linFundMatrix hT hA (Set.projIcc t₀ T hT s) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_linFundMatrix hT hA)).comp
      continuous_projIcc
  exact (continuous_const (y := (T - t₀)⁻¹)).smul
    (((mulVecMatCLM n n).flip v).continuous.comp hΦ_proj)

private lemma unitMatrixSteeringControl_steers {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    linearControlTrajectory hT.le hA (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x₀
      (unitMatrixSteeringControl hT.le hA (y - Matrix.toEuclideanLin (linFundMatrix hT.le hA T) x₀))
      T = y := by
  let z := y - Matrix.toEuclideanLin (linFundMatrix hT.le hA T) x₀
  let v := Matrix.toEuclideanLin (linFundMatrixInv hT.le hA T) z
  have hcongr : ∫ s in t₀..T,
      Matrix.toEuclideanLin (linFundMatrixInv hT.le hA s * (1 : Matrix (Fin n) (Fin n) ℝ))
        (unitMatrixSteeringControl hT.le hA z s) =
      ∫ _s in t₀..T, (T - t₀)⁻¹ • v := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hs
    have hproj : (Set.projIcc t₀ T hT.le s : ℝ) = s :=
      congrArg Subtype.val (Set.projIcc_of_mem hT.le hs)
    dsimp only [unitMatrixSteeringControl]
    rw [Matrix.mul_one, map_smul, ← toEuclideanLin_mul, hproj,
      linFundMatrixInv_mul_linFundMatrix hT.le hA hs]
    ext i; simp [v]
  rw [linearControlTrajectory_def, hcongr, intervalIntegral.integral_const, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hT.ne'), one_smul, map_add, ← toEuclideanLin_mul,
    linFundMatrix_mul_linFundMatrixInv hT.le hA ⟨hT.le, le_rfl⟩]
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) w = w := fun w ↦ by ext i; simp
  rw [h1]
  dsimp only [z]
  abel

/-- **Exact reachability characterization for Kronecker shared-bias linear neural ODE networks**
(`Control_problem.tex`, lines 62–81): a target state `Y ∈ ℝ^{Md}` is reachable from `X₀ ∈ ℝ^{Md}`
on `[t₀, T]` (`t₀ < T`) via a shared bias `b ∈ L^∞((t₀, T); ℝ^d)` if and only if there exists a
common shift `z ∈ ℝ^d` such that every particle `i ∈ Fin M` satisfies `Y_i = Φ_w(T) X_{0,i} + z`. -/
theorem net_sharedBias_reachable_iff {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (X₀ Y : EuclideanSpace ℝ (Fin (M * d))) :
    (∃ b : ℝ → EuclideanSpace ℝ (Fin d),
      MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
        ∃ X : ℝ → EuclideanSpace ℝ (Fin (M * d)),
          IsLinearControlSolOn (netWeightMatrix w) (netBiasMatrix M d) t₀ T X₀ b X ∧ X T = Y) ↔
      ∃ z : EuclideanSpace ℝ (Fin d),
        ∀ i : Fin M,
          splitNetState Y i =
            Matrix.toEuclideanLin (linFundMatrix hT.le hw T) (splitNetState X₀ i) + z := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ⊤
      (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const 1
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo t₀ T)) := ⟨by simp⟩
  constructor
  · rintro ⟨b, hb, X, hX, rfl⟩
    have hint := intervalIntegrable_net_rhs hT.le hw hb hX.continuousOn
    have hpart := (isLinearControlSolOn_net_iff_forall_particle hT.le hint).mp hX
    refine ⟨Matrix.toEuclideanLin (linFundMatrix hT.le hw T)
      (∫ s in t₀..T, Matrix.toEuclideanLin (linFundMatrixInv hT.le hw s * 1) (b s)), fun i ↦ ?_⟩
    have hi :=
      (isNeuralODESolOn_id_iff_isLinearControlSolOn.mp (hpart i)).eq_linearControlTrajectory
        hT.le hw h1 (hb.mono_exponent le_top) ⟨hT.le, le_rfl⟩
    rw [hi, linearControlTrajectory_def, map_add]
  · rintro ⟨z, hz⟩
    let b := unitMatrixSteeringControl hT.le hw z
    have hb_cont : Continuous b := continuous_unitMatrixSteeringControl hT.le hw z
    have hb_top : MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
      memLp_top_of_continuousOn_Icc hb_cont.continuousOn
    have hb_two : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)) := hb_top.mono_exponent le_top
    let X : ℝ → EuclideanSpace ℝ (Fin (M * d)) := fun t ↦
      joinNetState fun i : Fin M ↦
        linearControlTrajectory hT.le hw (fun _ ↦ 1) (splitNetState X₀ i) b t
    have hpart : ∀ i : Fin M,
        IsNeuralODESolOn id w b t₀ T (splitNetState X₀ i) (fun t ↦ splitNetState (X t) i) := by
      intro i
      have hsol :=
        isLinearControlSolOn_linearControlTrajectory hT.le hw h1 (splitNetState X₀ i) hb_two
      simpa only [X, splitNetState_joinNetState] using
        isNeuralODESolOn_id_iff_isLinearControlSolOn.mpr hsol
    have hX_cont : ContinuousOn X (Set.Icc t₀ T) :=
      continuous_joinNetState.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ by
          simpa only [X, splitNetState_joinNetState] using (isNeuralODESolOn_iff.mp (hpart i)).1)
    have hX_sol : IsLinearControlSolOn (netWeightMatrix w) (netBiasMatrix M d) t₀ T X₀ b X := by
      have hint := intervalIntegrable_net_rhs hT.le hw hb_top hX_cont
      have hmain := (isLinearControlSolOn_net_iff_forall_particle hT.le hint).mpr hpart
      simpa only [joinNetState_splitNetState] using hmain
    refine ⟨b, hb_top, X, hX_sol, ?_⟩
    ext idx
    have hi : splitNetState (X T) (finProdFinEquiv.symm idx).1 =
        splitNetState Y (finProdFinEquiv.symm idx).1 := by
      simp only [X, splitNetState_joinNetState, linearControlTrajectory_def, map_add, hz]
      congr 1
      have hsteer := unitMatrixSteeringControl_steers hT hw (0 : EuclideanSpace ℝ (Fin d)) z
      simpa [linearControlTrajectory_def, b] using hsteer
    have hcoord :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp (finProdFinEquiv.symm idx).2) hi
    rw [splitNetState_apply, splitNetState_apply, finProdFinEquiv.apply_symm_apply] at hcoord
    exact hcoord

/-- **Single-particle (`M = 1`) Kronecker network controllability with a continuous shared bias**
(`Control_problem.tex`, Corollary 1, `M = 1` case). -/
theorem exists_continuous_bias_steers_net_single {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (X₀ Y : EuclideanSpace ℝ (Fin (1 * d))) :
    ∃ b : ℝ → EuclideanSpace ℝ (Fin d),
      Continuous b ∧
        ∃ X : ℝ → EuclideanSpace ℝ (Fin (1 * d)),
          IsLinearControlSolOn (netWeightMatrix (M := 1) w) (netBiasMatrix 1 d) t₀ T X₀ b X ∧
            X T = Y := by
  let z : EuclideanSpace ℝ (Fin d) :=
    splitNetState Y 0 - Matrix.toEuclideanLin (linFundMatrix hT.le hw T) (splitNetState X₀ 0)
  let b := unitMatrixSteeringControl hT.le hw z
  have hb_cont : Continuous b := continuous_unitMatrixSteeringControl hT.le hw z
  have hb_top : MemLp b ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
    memLp_top_of_continuousOn_Icc hb_cont.continuousOn
  have hb_two : MemLp b 2 (volume.restrict (Set.Ioo t₀ T)) := hb_top.mono_exponent le_top
  have h1 : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ⊤
      (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const 1
  let X : ℝ → EuclideanSpace ℝ (Fin (1 * d)) := fun t ↦
    joinNetState fun i : Fin 1 ↦
      linearControlTrajectory hT.le hw (fun _ ↦ 1) (splitNetState X₀ i) b t
  have hpart : ∀ i : Fin 1,
      IsNeuralODESolOn id w b t₀ T (splitNetState X₀ i) (fun t ↦ splitNetState (X t) i) := by
    intro i
    have hsol :=
      isLinearControlSolOn_linearControlTrajectory hT.le hw h1 (splitNetState X₀ i) hb_two
    simpa only [X, splitNetState_joinNetState] using
      isNeuralODESolOn_id_iff_isLinearControlSolOn.mpr hsol
  have hX_cont : ContinuousOn X (Set.Icc t₀ T) :=
    continuous_joinNetState.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ by
        simpa only [X, splitNetState_joinNetState] using (isNeuralODESolOn_iff.mp (hpart i)).1)
  have hX_sol :
      IsLinearControlSolOn (netWeightMatrix (M := 1) w) (netBiasMatrix 1 d) t₀ T X₀ b X := by
    have hint := intervalIntegrable_net_rhs hT.le hw hb_top hX_cont
    simpa only [joinNetState_splitNetState] using
      (isLinearControlSolOn_net_iff_forall_particle hT.le hint).mpr hpart
  refine ⟨b, hb_cont, X, hX_sol, ?_⟩
  ext idx
  have hi0 : (finProdFinEquiv.symm idx).1 = 0 := Subsingleton.elim _ _
  have hidx : finProdFinEquiv (0, (finProdFinEquiv.symm idx).2) = idx := by
    rw [← hi0, finProdFinEquiv.apply_symm_apply]
  have hsteer : linearControlTrajectory hT.le hw (fun _ ↦ 1) (splitNetState X₀ 0) b T =
      splitNetState Y 0 :=
    unitMatrixSteeringControl_steers hT hw (splitNetState X₀ 0) (splitNetState Y 0)
  have hcoord :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp (finProdFinEquiv.symm idx).2) hsteer
  rw [splitNetState_apply, hidx] at hcoord
  dsimp only [X]
  rw [joinNetState_apply, hi0]
  exact hcoord

/-- **Single-particle (`M = 1`) Kronecker network controllability** (`Control_problem.tex`,
Corollary 1 for `M = 1`). -/
theorem isMicroControllable_net_single {d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IsMicroControllableNet (netWeightMatrix (M := 1) w) (netBiasMatrix 1 d) t₀ T := by
  rw [isMicroControllableNet_iff, isMicroControllable_iff]
  intro X₀ Y
  obtain ⟨b, hb_cont, X, hX, hXT⟩ := exists_continuous_bias_steers_net_single hT hw X₀ Y
  exact ⟨b, memLp_top_of_continuousOn_Icc hb_cont.continuousOn, X, hX, hXT⟩

/-- **Complete necessary and sufficient condition for Kronecker shared-bias controllability**
(`Control_problem.tex`, Corollary 1 `\label{corr1}`): for `t₀ < T` and
`w ∈ L^∞((t₀, T); ℝ^{d×d})`, `(I_M ⊗ w(t), 1_{M×1} ⊗ I_d)` is controllable on `[t₀, T]` if and
only if `M ≤ 1 ∨ d = 0`. For `M ≥ 2` and `d ≥ 1`, all particles share a single bias shift `z ∈ ℝ^d`,
so general targets `Y ∈ ℝ^{Md}` cannot be reached independently. -/
theorem isMicroControllable_net_iff {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IsMicroControllableNet (netWeightMatrix (M := M) w) (netBiasMatrix M d) t₀ T ↔
      M ≤ 1 ∨ d = 0 := by
  constructor
  · intro hctrl
    rw [isMicroControllableNet_iff, isMicroControllable_iff] at hctrl
    by_contra hnot
    push Not at hnot
    obtain ⟨hM, hd⟩ := hnot
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let e₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ if j = ⟨0, hd_pos⟩ then 1 else 0
    let Y : EuclideanSpace ℝ (Fin (M * d)) :=
      joinNetState fun i : Fin M ↦ if i = ⟨0, by omega⟩ then e₀ else 0
    obtain ⟨z, hz⟩ := (net_sharedBias_reachable_iff hT hw 0 Y).mp (hctrl 0 Y)
    have h0 := hz ⟨0, by omega⟩
    have h1 := hz ⟨1, hM⟩
    simp only [Y, splitNetState_joinNetState, ↓reduceIte, splitNetState_zero, map_zero,
      zero_add] at h0 h1
    have hne : (⟨1, hM⟩ : Fin M) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp only [hne, ↓reduceIte] at h1
    have he₀ : e₀ = 0 := h0.trans h1.symm
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd_pos⟩) he₀
    simp [e₀] at hcoord
  · rintro (hM | rfl)
    · interval_cases M
      · rw [isMicroControllableNet_iff, isMicroControllable_iff]
        intro X₀ Y
        have hsub : Subsingleton (EuclideanSpace ℝ (Fin (0 * d))) := by
          rw [Nat.zero_mul]; infer_instance
        rw [Subsingleton.elim Y X₀]
        refine ⟨0, memLp_top_const 0, fun _ ↦ X₀, ?_, rfl⟩
        rw [isLinearControlSolOn_iff]
        refine ⟨continuousOn_const,
          integrableOn_zero.congr_fun (fun _ _ ↦ Subsingleton.elim _ _) measurableSet_Icc,
          fun t _ ↦ Subsingleton.elim _ _⟩
      · exact isMicroControllable_net_single hT hw
    · rw [isMicroControllableNet_iff, isMicroControllable_iff]
      intro X₀ Y
      have hsub : Subsingleton (EuclideanSpace ℝ (Fin (M * 0))) := by
        rw [Nat.mul_zero]; infer_instance
      rw [Subsingleton.elim Y X₀]
      refine ⟨0, memLp_top_const 0, fun _ ↦ X₀, ?_, rfl⟩
      rw [isLinearControlSolOn_iff]
      refine ⟨continuousOn_const,
        integrableOn_zero.congr_fun (fun _ _ ↦ Subsingleton.elim _ _) measurableSet_Icc,
        fun t _ ↦ Subsingleton.elim _ _⟩

/-- **Repaired multi-particle controllability with individual particle biases**: when each of the
`M` particles has its own bias control `b_i(t) ∈ ℝ^d` (`B(t) = I_{Md}`), the Kronecker network
`\dot{X} = (I_M ⊗ w(t)) X + u(t)` is controllable on `[t₀, T]` for every `M, d : ℕ`, `t₀ < T`,
and `w ∈ L^∞((t₀, T); ℝ^{d×d})`. -/
theorem isControllable_net_individualBias {M d : ℕ}
    {w : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ T : ℝ}
    (hT : t₀ < T) (hw : MemLp w ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    IsMicroControllable (netWeightMatrix (M := M) w)
      (fun _ ↦ (1 : Matrix (Fin (M * d)) (Fin (M * d)) ℝ)) t₀ T := by
  have hA := memLp_top_netWeightMatrix (M := M) hw
  have hB : MemLp (fun _ : ℝ ↦ (1 : Matrix (Fin (M * d)) (Fin (M * d)) ℝ)) ⊤
      (volume.restrict (Set.Ioo t₀ T)) := memLp_top_const 1
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo t₀ T)) := ⟨by simp⟩
  rw [isMicroControllable_iff]
  intro X₀ Y
  let z := Y - Matrix.toEuclideanLin (linFundMatrix hT.le hA T) X₀
  let u := unitMatrixSteeringControl hT.le hA z
  have hu_top : MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
    memLp_top_of_continuousOn_Icc (continuous_unitMatrixSteeringControl hT.le hA z).continuousOn
  exact ⟨u, hu_top, linearControlTrajectory hT.le hA (fun _ ↦ 1) X₀ u,
    isLinearControlSolOn_linearControlTrajectory hT.le hA hB X₀ (hu_top.mono_exponent le_top),
    unitMatrixSteeringControl_steers hT hA X₀ Y⟩

/-- Non-trivial `d = 2, M = 1` witness for single-particle Kronecker network controllability on
`[0, 1]` with skew-symmetric rotation weights `w(t) = [[0, -1], [1, 0]]`. -/
theorem twoDim_singleParticle_net_controllable_witness :
    IsMicroControllableNet
      (netWeightMatrix (M := 1) (fun _ : ℝ ↦ !![(0 : ℝ), -1; 1, 0]))
      (netBiasMatrix 1 2) 0 1 :=
  isMicroControllable_net_single zero_lt_one (memLp_top_const _)

/-- Concrete `d = 2, M = 2` counterexample witness showing that shared-bias Kronecker network
controllability (`Control_problem.tex`, Corollary 1 `\label{corr1}`) fails for `M ≥ 2`. -/
theorem twoDim_twoParticle_net_not_controllable_witness :
    ¬ IsMicroControllableNet
      (netWeightMatrix (M := 2) (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)))
      (netBiasMatrix 2 2) 0 1 := by
  rw [isMicroControllable_net_iff zero_lt_one (memLp_top_const _)]
  omega

end KroneckerNetwork

end Dynamics

end Papers.arxiv_2403_08690

end
