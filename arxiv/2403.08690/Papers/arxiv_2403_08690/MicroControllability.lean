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

public import Papers.arxiv_2403_08690.Preliminaries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Caratheodory

/-!
# Microscopic Linear Time-Varying Controllability and Variation of Constants

Formalizes microscopic linear time-varying controllability, the reachable set, and the
Carathéodory fundamental matrix / variation-of-constants formula from Michael Herty, Chiara Segala,
and Giuseppe Visconti, *Controllability of continuous networks and a kernel-based learning
approximation* (`arXiv:2403.08690v1`, `Sections/Control_problem.tex`, lines 13–23), in Lean with
standard axioms.

## Main declarations

- **Linear control system & reachability**: `Dynamics.IsLinearControlSolOn`,
  `Dynamics.isLinearControlSolOn_of_hasDerivWithinAt`, `Dynamics.IsMicroControllable`,
  `Dynamics.IsMicroControllableNet`, `Dynamics.microReachableSet`.
- **Carathéodory fundamental matrix & variation of constants**: `Dynamics.linFundMatrix`,
  `Dynamics.linFundMatrixInv`, `Dynamics.linFundMatrixInv_mul_linFundMatrix`,
  `Dynamics.linFundMatrix_mul_linFundMatrixInv`, `Dynamics.linearControlTrajectory`,
  `Dynamics.isLinearControlSolOn_linearControlTrajectory`,
  `Dynamics.IsLinearControlSolOn.eq_linearControlTrajectory`.

## Source correspondence

- `Sections/Control_problem.tex`, lines 13–23 (`\label{def:micro:controllab}`,
  `\eqref{eq:system_Coron}`): `Dynamics.IsLinearControlSolOn`, `Dynamics.IsMicroControllable`,
  `Dynamics.IsMicroControllableNet`, `Dynamics.microReachableSet`.

## Formalization notes

- **Typo on line 23 of `Sections/Control_problem.tex` (`arXiv:2403.08690v1`)**:
  Line 23 writes `R ⊂ ℝ^d` before immediately clarifying `y ∈ ℝ^{Md}`; the formalization uses the
  state space `EuclideanSpace ℝ (Fin (M * d))` (`Dynamics.microReachableSet`, generalized to
  arbitrary state dimension `n` and control dimension `m`).
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### 1. Linear Time-Varying Control System and Reachability -/

section ControlDef

/-- Carathéodory / integral solution predicate on `[t₀, T]` for the linear time-varying control
system `\dot{x} = A(t) x + B(t) u` (`\eqref{eq:system_Coron}`) with initial value `x(t₀) = x₀`. -/
def IsLinearControlSolOn {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Set.Icc t₀ T) ∧
    IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
      (Set.Icc t₀ T) ∧
      ∀ t ∈ Set.Icc t₀ T,
        x t = x₀ + ∫ s in t₀..t, (Matrix.toEuclideanLin (A s) (x s) +
          Matrix.toEuclideanLin (B s) (u s))

variable {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
  {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Definitional unfolding of `Dynamics.IsLinearControlSolOn`. -/
theorem isLinearControlSolOn_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLinearControlSolOn A B t₀ T x₀ u x =
      (ContinuousOn x (Set.Icc t₀ T) ∧
        IntegrableOn
          (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
          (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T,
          x t = x₀ + ∫ s in t₀..t, (Matrix.toEuclideanLin (A s) (x s) +
            Matrix.toEuclideanLin (B s) (u s))) := by
  rfl

/-- Equivalence characterizing `Dynamics.IsLinearControlSolOn` by continuity, integrability, and
the integral equation on `[t₀, T]`. -/
theorem isLinearControlSolOn_iff :
    IsLinearControlSolOn A B t₀ T x₀ u x ↔
      ContinuousOn x (Set.Icc t₀ T) ∧
        IntegrableOn
          (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
          (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T,
          x t = x₀ + ∫ s in t₀..t, (Matrix.toEuclideanLin (A s) (x s) +
            Matrix.toEuclideanLin (B s) (u s)) := by
  rfl

/-- Continuity on `[t₀, T]` of a trajectory satisfying `Dynamics.IsLinearControlSolOn`. -/
theorem IsLinearControlSolOn.continuousOn (hx : IsLinearControlSolOn A B t₀ T x₀ u x) :
    ContinuousOn x (Set.Icc t₀ T) :=
  hx.1

/-- Integrability on `[t₀, T]` of the right-hand side of a trajectory satisfying
`Dynamics.IsLinearControlSolOn`. -/
theorem IsLinearControlSolOn.integrableOn (hx : IsLinearControlSolOn A B t₀ T x₀ u x) :
    IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
      (Set.Icc t₀ T) :=
  hx.2.1

/-- Interval integrability on `[t₀, T]` of the right-hand side of a trajectory satisfying
`Dynamics.IsLinearControlSolOn` when `t₀ ≤ T`. -/
theorem IsLinearControlSolOn.intervalIntegrable (hx : IsLinearControlSolOn A B t₀ T x₀ u x)
    (hT : t₀ ≤ T) :
    IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
      volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hx.integrableOn

/-- Integral representation on `[t₀, T]` of a trajectory satisfying
`Dynamics.IsLinearControlSolOn`. -/
theorem IsLinearControlSolOn.eq_add_integral (hx : IsLinearControlSolOn A B t₀ T x₀ u x)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    x t = x₀ + ∫ s in t₀..t, (Matrix.toEuclideanLin (A s) (x s) +
      Matrix.toEuclideanLin (B s) (u s)) :=
  hx.2.2 t ht

/-- Initial-value evaluation `x t₀ = x₀` when `t₀ ≤ T`. -/
theorem IsLinearControlSolOn.init (hx : IsLinearControlSolOn A B t₀ T x₀ u x) (hT : t₀ ≤ T) :
    x t₀ = x₀ := by
  simpa using hx.2.2 t₀ ⟨le_rfl, hT⟩

/-- Every continuous trajectory `x` on `[t₀, T]` with `x t₀ = x₀`, integrable right-hand side on
`[t₀, T]`, and derivative `A(t) x(t) + B(t) u(t)` within `[t₀, T]` on `(t₀, T)` satisfies
`Dynamics.IsLinearControlSolOn`. -/
theorem isLinearControlSolOn_of_hasDerivWithinAt
    (hcont : ContinuousOn x (Set.Icc t₀ T)) (hx₀ : x t₀ = x₀)
    (hderiv : ∀ t ∈ Set.Ioo t₀ T,
      HasDerivWithinAt x (Matrix.toEuclideanLin (A t) (x t) + Matrix.toEuclideanLin (B t) (u t))
        (Set.Icc t₀ T) t)
    (hint : IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
      (Set.Icc t₀ T)) :
    IsLinearControlSolOn A B t₀ T x₀ u x := by
  refine ⟨hcont, hint, fun t ht ↦ ?_⟩
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hint_t : IntervalIntegrable
      (fun s ↦ Matrix.toEuclideanLin (A s) (x s) + Matrix.toEuclideanLin (B s) (u s))
      volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint.mono_set hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hcont.mono hsub)
    (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hint_t
  rw [hftc, hx₀, add_sub_cancel]

/-- Exact microscopic controllability of `\dot{x} = A(t) x + B(t) u` on `[t₀, T]` via controls
`u ∈ L^∞((t₀, T); ℝ^m)`. -/
def IsMicroControllable {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) : Prop :=
  ∀ x₀ y : EuclideanSpace ℝ (Fin n),
    ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsLinearControlSolOn A B t₀ T x₀ u x ∧ x T = y

/-- Definitional unfolding of `Dynamics.IsMicroControllable`. -/
theorem isMicroControllable_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) :
    IsMicroControllable A B t₀ T =
      (∀ x₀ y : EuclideanSpace ℝ (Fin n),
        ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
          MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
              IsLinearControlSolOn A B t₀ T x₀ u x ∧ x T = y) := by
  rfl

/-- Characterization of `Dynamics.IsMicroControllable` in terms of `L^∞` controls steering
`x(t₀) = x₀` to `x(T) = y`. -/
theorem isMicroControllable_iff :
    IsMicroControllable A B t₀ T ↔
      ∀ x₀ y : EuclideanSpace ℝ (Fin n),
        ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
          MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
              IsLinearControlSolOn A B t₀ T x₀ u x ∧ x T = y := by
  rfl

/-- Network specialization of `Dynamics.IsMicroControllable` for `M` particles in `ℝ^d`
(`n = M * d`, `m = d`). -/
def IsMicroControllableNet {M d : ℕ} (A : ℝ → Matrix (Fin (M * d)) (Fin (M * d)) ℝ)
    (B : ℝ → Matrix (Fin (M * d)) (Fin d) ℝ) (t₀ T : ℝ) : Prop :=
  IsMicroControllable A B t₀ T

/-- Definitional unfolding of `Dynamics.IsMicroControllableNet`. -/
theorem isMicroControllableNet_def {M d : ℕ} (A : ℝ → Matrix (Fin (M * d)) (Fin (M * d)) ℝ)
    (B : ℝ → Matrix (Fin (M * d)) (Fin d) ℝ) (t₀ T : ℝ) :
    IsMicroControllableNet A B t₀ T = IsMicroControllable A B t₀ T := by
  rfl

@[simp, grind =]
theorem isMicroControllableNet_iff {M d : ℕ} (A : ℝ → Matrix (Fin (M * d)) (Fin (M * d)) ℝ)
    (B : ℝ → Matrix (Fin (M * d)) (Fin d) ℝ) (t₀ T : ℝ) :
    IsMicroControllableNet A B t₀ T ↔ IsMicroControllable A B t₀ T := by
  rfl

/-- Reachable set `ℛ` from the origin `x(t₀) = 0` at terminal time `T` under `L^∞` controls. -/
def microReachableSet (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsLinearControlSolOn A B t₀ T 0 u x ∧ x T = y}

/-- Definitional unfolding of `Dynamics.microReachableSet`. -/
theorem microReachableSet_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ T : ℝ) :
    microReachableSet A B t₀ T =
      {y | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
          ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsLinearControlSolOn A B t₀ T 0 u x ∧ x T = y} := by
  rfl

/-- Membership characterization for `Dynamics.microReachableSet`. -/
theorem mem_microReachableSet_iff {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ microReachableSet A B t₀ T ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        MemLp u ⊤ (volume.restrict (Set.Ioo t₀ T)) ∧
          ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsLinearControlSolOn A B t₀ T 0 u x ∧ x T = y := by
  rfl

end ControlDef

/-! ### 2. Analytic Helpers and Bilinear Fubini Integration by Parts -/

section Helpers

private noncomputable def mulVecMatCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦ Matrix.toEuclideanLin A
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    1 fun A x ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm x)

@[simp]
private lemma mulVecMatCLM_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    mulVecMatCLM n m A x = Matrix.toEuclideanLin A x :=
  rfl

private noncomputable def mulMatCLMRect (l n m : ℕ) :
    Matrix (Fin l) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin l) (Fin m) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun N ↦ M * N
          map_add' := fun N₁ N₂ ↦ Matrix.mul_add M N₁ N₂
          map_smul' := fun c N ↦ Matrix.mul_smul M c N }
      map_add' := fun M₁ M₂ ↦ by ext i j; simp [Matrix.add_mul]
      map_smul' := fun c M ↦ by ext i j; simp [Matrix.smul_mul] }
    1 fun M N ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact Matrix.l2_opNorm_mul M N

@[simp]
private lemma mulMatCLMRect_apply {l n m : ℕ} (M : Matrix (Fin l) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) :
    mulMatCLMRect l n m M N = M * N :=
  rfl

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

@[simp]
private lemma transposeMatCLM_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    transposeMatCLM n m A = Aᵀ :=
  rfl

private lemma inner_toEuclideanLin_left {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin Mᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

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

private lemma integrableOn_bilinear_of_memLp_top_integrableOn {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (β : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ → E₁} {g : ℝ → E₂} {t₀ T : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hg : IntegrableOn g (Set.Ioo t₀ T)) :
    IntegrableOn (fun t ↦ β (f t) (g t)) (Set.Ioo t₀ T) :=
  (memLp_bilinear_of_memLp_top β hf (memLp_one_iff_integrable.mpr hg)).integrable le_rfl

private lemma bilinear_eq_of_eq_add_integral {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
    (β : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {t₀ T : ℝ}
    {P f : ℝ → E₁} {Q g : ℝ → E₂} {P₀ : E₁} {Q₀ : E₂}
    (hP_cont : ContinuousOn P (Set.Icc t₀ T)) (hQ_cont : ContinuousOn Q (Set.Icc t₀ T))
    (hf : IntegrableOn f (Set.Ioo t₀ T)) (hg : IntegrableOn g (Set.Ioo t₀ T))
    (hP : ∀ t ∈ Set.Icc t₀ T, P t = P₀ + ∫ r in t₀..t, f r)
    (hQ : ∀ t ∈ Set.Icc t₀ T, Q t = Q₀ + ∫ s in t₀..t, g s) :
    ∀ t ∈ Set.Icc t₀ T,
      β (P t) (Q t) = β P₀ Q₀ + ∫ s in t₀..t, (β (f s) (Q s) + β (P s) (g s)) := by
  intro t ht
  set μ : Measure ℝ := volume.restrict (Set.Ioc t₀ t)
  have hIoc_sub : Set.Ioc t₀ t ⊆ Set.Icc t₀ T := fun _ hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hIoo_sub : Set.Ioo t₀ t ⊆ Set.Ioo t₀ T := fun _ hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hf_μ : Integrable f μ := by
    have h1 : IntegrableOn f (Set.Ioo t₀ t) := hf.mono_set hIoo_sub
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
  have hg_μ : Integrable g μ := by
    have h1 : IntegrableOn g (Set.Ioo t₀ t) := hg.mono_set hIoo_sub
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
  have hPQ_int : Integrable (fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (μ.prod μ) :=
      β.continuous₂.comp_aestronglyMeasurable₂
        (hf_μ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
        (hg_μ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun r ↦ ?_, ?_⟩
    · exact ((β (f r)).integrable_comp hg_μ)
    · have hbd : ∀ r, ∫ s, ‖β (f r) (g s)‖ ∂μ ≤ (‖β‖ * ∫ s, ‖g s‖ ∂μ) * ‖f r‖ := fun r ↦ by
        calc
          ∫ s, ‖β (f r) (g s)‖ ∂μ ≤ ∫ s, ‖β‖ * ‖f r‖ * ‖g s‖ ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hg_μ.norm.const_mul _) (Eventually.of_forall fun s ↦ β.le_opNorm₂ (f r) (g s))
          _ = (‖β‖ * ∫ s, ‖g s‖ ∂μ) * ‖f r‖ := by
            rw [integral_const_mul]; ring
      refine (hf_μ.norm.const_mul (‖β‖ * ∫ s, ‖g s‖ ∂μ)).mono' ?_ (Eventually.of_forall fun r ↦ ?_)
      · exact hm.norm.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hbd r
  let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let S₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
  have hH₁_int : Integrable (S₁.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (μ.prod μ) :=
    hPQ_int.indicator hS₁
  have hH₂_int : Integrable (S₂.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (μ.prod μ) :=
    hPQ_int.indicator hS₂
  have hH_split : (fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) =
      (S₁.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) +
        (S₂.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) := by
    ext p
    by_cases hp : p.2 ≤ p.1
    · simp [S₁, S₂, hp, not_lt.mpr hp]
    · simp [S₁, S₂, hp, lt_of_not_ge hp]
  have hdouble : β (∫ r in t₀..t, f r) (∫ s in t₀..t, g s) =
      (∫ r, ∫ s, (S₁.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (r, s) ∂μ ∂μ) +
        (∫ s, ∫ r, (S₂.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (r, s) ∂μ ∂μ) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    have h1 : β (∫ r, f r ∂μ) (∫ s, g s ∂μ) =
        ∫ r, β (f r) (∫ s, g s ∂μ) ∂μ :=
      ((β.flip (∫ s, g s ∂μ)).integral_comp_comm hf_μ).symm
    have h2 : (fun r ↦ β (f r) (∫ s, g s ∂μ)) = fun r ↦ ∫ s, β (f r) (g s) ∂μ := by
      ext r; exact ((β (f r)).integral_comp_comm hg_μ).symm
    rw [h1, h2, ← integral_prod (fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) hPQ_int]
    have hsplit_int : ∫ p, β (f p.1) (g p.2) ∂(μ.prod μ) =
        (∫ p, (S₁.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) p ∂(μ.prod μ)) +
          ∫ p, (S₂.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) p ∂(μ.prod μ) := by
      rw [← integral_add hH₁_int hH₂_int]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ congrFun hH_split p)
    rw [hsplit_int]
    congr 1
    · exact integral_prod _ hH₁_int
    · rw [integral_prod_symm _ hH₂_int]
  have htri₁ : (fun r ↦ ∫ s, (S₁.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (r, s) ∂μ) =ᵐ[μ]
      fun r ↦ β (f r) (Q r - Q₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_sub : r ∈ Set.Icc t₀ T := hIoc_sub hr
    have hQ_r : Q r - Q₀ = ∫ s in t₀..r, g s := by rw [hQ r hr_sub, add_sub_cancel_left]
    have hg_r : Integrable g (volume.restrict (Set.Ioc t₀ r)) :=
      hg_μ.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr.2) le_rfl)
    rw [hQ_r, intervalIntegral.integral_of_le hr.1.le, ← (β (f r)).integral_comp_comm hg_r,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs1 : s ∈ Set.Ioc t₀ t <;> by_cases hs2 : s ∈ Set.Ioc t₀ r
    · have : s ≤ r := hs2.2
      simp [S₁, hs1, hs2, this]
    · have hnot : ¬ s ≤ r := fun hsr ↦ hs2 ⟨hs1.1, hsr⟩
      simp [S₁, hs1, hs2, hnot]
    · exact absurd (Set.Ioc_subset_Ioc_right hr.2 hs2) hs1
    · simp [hs1, hs2]
  have htri₂ : (fun s ↦ ∫ r, (S₂.indicator fun p : ℝ × ℝ ↦ β (f p.1) (g p.2)) (r, s) ∂μ) =ᵐ[μ]
      fun s ↦ β (P s - P₀) (g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_sub : s ∈ Set.Icc t₀ T := hIoc_sub hs
    have hP_s : P s - P₀ = ∫ r in t₀..s, f r := by rw [hP s hs_sub, add_sub_cancel_left]
    have hf_s : Integrable f (volume.restrict (Set.Ioo t₀ s)) :=
      hf.mono_set (fun _ hr ↦ ⟨hr.1, hr.2.trans_le hs_sub.2⟩)
    have hf_s' : Integrable f (volume.restrict (Set.Ioc t₀ s)) := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf_s
    have hcomm : ∫ r in Set.Ioc t₀ s, β (f r) (g s) = β (∫ r in Set.Ioc t₀ s, f r) (g s) :=
      (β.flip (g s)).integral_comp_comm hf_s'
    rw [hP_s, intervalIntegral.integral_of_le hs.1.le, ← hcomm,
      ← integral_indicator measurableSet_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr1 : r ∈ Set.Ioc t₀ t <;> by_cases hr2 : r ∈ Set.Ioo t₀ s
    · simp [S₂, hr1, hr2, hr2.2]
    · have hnot : ¬ r < s := fun hrs ↦ hr2 ⟨hr1.1, hrs⟩
      simp [S₂, hr1, hr2, hnot]
    · exact absurd ⟨hr2.1, hr2.2.le.trans hs.2⟩ hr1
    · simp [hr1, hr2]
  have hf_Q : Integrable (fun s ↦ β (f s) (Q s)) μ := by
    have h_op := memLp_bilinear_of_memLp_top β.flip
      ((memLp_top_of_continuousOn hQ_cont).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl))
      (memLp_one_iff_integrable.mpr (hf.mono_set hIoo_sub))
    have h_int := h_op.integrable le_rfl
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_int
  have hP_g : Integrable (fun s ↦ β (P s) (g s)) μ := by
    have h_op := memLp_bilinear_of_memLp_top β
      ((memLp_top_of_continuousOn hP_cont).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl))
      (memLp_one_iff_integrable.mpr (hg.mono_set hIoo_sub))
    have h_int := h_op.integrable le_rfl
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_int
  have hf_Q0 : Integrable (fun r ↦ β (f r) Q₀) μ := (β.flip Q₀).integrable_comp hf_μ
  have hP0_g : Integrable (fun s ↦ β P₀ (g s)) μ := (β P₀).integrable_comp hg_μ
  have hexp : β (P₀ + ∫ r in t₀..t, f r) (Q₀ + ∫ s in t₀..t, g s) =
      β P₀ Q₀ + β (∫ r in t₀..t, f r) Q₀ + β P₀ (∫ s in t₀..t, g s) +
        β (∫ r in t₀..t, f r) (∫ s in t₀..t, g s) := by
    simp only [map_add, add_apply]; abel
  rw [hP t ht, hQ t ht, hexp, hdouble, integral_congr_ae htri₁, integral_congr_ae htri₂]
  have hL1 : β (∫ r in t₀..t, f r) Q₀ = ∫ r, β (f r) Q₀ ∂μ := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact ((β.flip Q₀).integral_comp_comm hf_μ).symm
  have hL2 : β P₀ (∫ s in t₀..t, g s) = ∫ s, β P₀ (g s) ∂μ := by
    rw [intervalIntegral.integral_of_le ht.1, ← (β P₀).integral_comp_comm hg_μ]
  have hR : ∫ s in t₀..t, (β (f s) (Q s) + β (P s) (g s)) =
      (∫ s, β (f s) (Q s) ∂μ) + ∫ s, β (P s) (g s) ∂μ := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_add hf_Q hP_g]
  rw [hL1, hL2, hR]
  have hsub1 : Integrable (fun r ↦ β (f r) (Q r - Q₀)) μ :=
    (hf_Q.sub hf_Q0).congr (Filter.Eventually.of_forall fun r ↦ by
      simp only [Pi.sub_apply, map_sub])
  have hsub2 : Integrable (fun s ↦ β (P s - P₀) (g s)) μ :=
    (hP_g.sub hP0_g).congr (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.sub_apply, map_sub, sub_apply])
  have hsum1 : (∫ r, β (f r) Q₀ ∂μ) + ∫ r, β (f r) (Q r - Q₀) ∂μ = ∫ r, β (f r) (Q r) ∂μ := by
    rw [← integral_add hf_Q0 hsub1]
    congr 1
    ext r
    rw [map_sub, add_sub_cancel]
  have hsum2 : (∫ s, β P₀ (g s) ∂μ) + ∫ s, β (P s - P₀) (g s) ∂μ = ∫ s, β (P s) (g s) ∂μ := by
    rw [← integral_add hP0_g hsub2]
    congr 1
    ext s
    rw [map_sub, sub_apply, add_sub_cancel]
  rw [← hsum1, ← hsum2]
  abel

end Helpers

/-! ### 3. Carathéodory Fundamental Matrix and Variation of Constants -/

section FundamentalMatrix

private noncomputable def mulLeftMatCLM (n : ℕ) :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)

private noncomputable def negMulRightMatCLM (n : ℕ) :=
  -(ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip

private noncomputable def commutatorMatCLM (n : ℕ) :=
  mulLeftMatCLM n + negMulRightMatCLM n

private lemma ae_bound_clm_of_memLp_top {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) {f : ℝ → E₁} {t₀ T : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    AEStronglyMeasurable (fun t ↦ L (f t)) (volume.restrict (Set.Ioo t₀ T)) ∧
      ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), ‖L (f t)‖ ≤ K := by
  obtain ⟨K, _hK0, hK⟩ := exists_ae_norm_le_of_memLp_top hf
  refine ⟨L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable, ‖L‖ * K, ?_⟩
  filter_upwards [hK] with t ht
  exact (L.le_opNorm (f t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg L))

private lemma exists_matrix_picard_sol {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E →L[ℝ] E) {A : ℝ → E} {t₀ T : ℝ}
    (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    ∃ Φ : ℝ → E,
      ContinuousOn Φ (Set.Icc t₀ T) ∧
        Φ t₀ = 1 ∧
        ∀ t ∈ Set.Icc t₀ T, Φ t = 1 + ∫ s in t₀..t, L (A s) (Φ s) := by
  have hbd := ae_bound_clm_of_memLp_top L hA
  simpa using TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (F := fun _ ↦ (0 : E)) hbd.1 hbd.2.choose_spec integrableOn_zero 1

/-- Carathéodory fundamental matrix propagator `Φ(t)` on `[t₀, T]` solving
`Φ(t) = 1 + ∫_{t₀}^t A(s) Φ(s) ds` for `A ∈ L^∞((t₀, T); ℝ^{n×n})`. -/
noncomputable def linFundMatrix {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (_hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  (exists_matrix_picard_sol (mulLeftMatCLM n) hA).choose

/-- Backward/inverse Carathéodory fundamental matrix `Ψ(t)` on `[t₀, T]` solving
`Ψ(t) = 1 - ∫_{t₀}^t Ψ(s) A(s) ds` for `A ∈ L^∞((t₀, T); ℝ^{n×n})`. -/
noncomputable def linFundMatrixInv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (_hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T))) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  (exists_matrix_picard_sol (negMulRightMatCLM n) hA).choose

section FundProps

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
  (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))

/-- Continuity of `Dynamics.linFundMatrix` on `[t₀, T]`. -/
theorem continuousOn_linFundMatrix : ContinuousOn (linFundMatrix hT hA) (Set.Icc t₀ T) :=
  (exists_matrix_picard_sol (mulLeftMatCLM n) hA).choose_spec.1

/-- Initial condition `Φ(t₀) = 1` for `Dynamics.linFundMatrix`. -/
@[simp, grind =]
theorem linFundMatrix_init : linFundMatrix hT hA t₀ = 1 :=
  (exists_matrix_picard_sol (mulLeftMatCLM n) hA).choose_spec.2.1

/-- Integral equation satisfied by `Dynamics.linFundMatrix` on `[t₀, T]`. -/
theorem linFundMatrix_eq_add_integral {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    linFundMatrix hT hA t = 1 + ∫ s in t₀..t, A s * linFundMatrix hT hA s :=
  (exists_matrix_picard_sol (mulLeftMatCLM n) hA).choose_spec.2.2 t ht

/-- Continuity of `Dynamics.linFundMatrixInv` on `[t₀, T]`. -/
theorem continuousOn_linFundMatrixInv : ContinuousOn (linFundMatrixInv hT hA) (Set.Icc t₀ T) :=
  (exists_matrix_picard_sol (negMulRightMatCLM n) hA).choose_spec.1

/-- Initial condition `Ψ(t₀) = 1` for `Dynamics.linFundMatrixInv`. -/
@[simp, grind =]
theorem linFundMatrixInv_init : linFundMatrixInv hT hA t₀ = 1 :=
  (exists_matrix_picard_sol (negMulRightMatCLM n) hA).choose_spec.2.1

/-- Integral equation satisfied by `Dynamics.linFundMatrixInv` on `[t₀, T]`. -/
theorem linFundMatrixInv_eq_add_integral {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    linFundMatrixInv hT hA t = 1 + ∫ s in t₀..t, -(linFundMatrixInv hT hA s * A s) :=
  (exists_matrix_picard_sol (negMulRightMatCLM n) hA).choose_spec.2.2 t ht

/-- Left inverse identity `Ψ(t) * Φ(t) = 1` on `[t₀, T]` via triangular Fubini. -/
@[simp]
theorem linFundMatrixInv_mul_linFundMatrix {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    linFundMatrixInv hT hA t * linFundMatrix hT hA t = 1 := by
  have hΦ_cont := continuousOn_linFundMatrix hT hA
  have hΨ_cont := continuousOn_linFundMatrixInv hT hA
  have hf_int : IntegrableOn (fun s ↦ -(linFundMatrixInv hT hA s * A s)) (Set.Ioo t₀ T) :=
    (integrableOn_bilinear_of_memLp_top_integrableOn (mulLeftMatCLM n).flip hA
      (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hΨ_cont)))).neg
  have hg_int : IntegrableOn (fun s ↦ A s * linFundMatrix hT hA s) (Set.Ioo t₀ T) :=
    integrableOn_bilinear_of_memLp_top_integrableOn (mulLeftMatCLM n) hA
      (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hΦ_cont)))
  have hfib := bilinear_eq_of_eq_add_integral (mulLeftMatCLM n) hΨ_cont hΦ_cont hf_int hg_int
    (fun s hs ↦ linFundMatrixInv_eq_add_integral hT hA hs)
    (fun s hs ↦ linFundMatrix_eq_add_integral hT hA hs) t ht
  simpa [mulLeftMatCLM, mul_assoc] using hfib

/-- Right inverse identity `Φ(t) * Ψ(t) = 1` on `[t₀, T]` via triangular Fubini and Picard
uniqueness for the commutator equation `Z(t) = 1 + ∫ (A Z - Z A)`. -/
@[simp]
theorem linFundMatrix_mul_linFundMatrixInv {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    linFundMatrix hT hA t * linFundMatrixInv hT hA t = 1 := by
  let Φ := linFundMatrix hT hA
  let Ψ := linFundMatrixInv hT hA
  have hΦ_cont := continuousOn_linFundMatrix hT hA
  have hΨ_cont := continuousOn_linFundMatrixInv hT hA
  have hf_int : IntegrableOn (fun s ↦ A s * Φ s) (Set.Ioo t₀ T) :=
    integrableOn_bilinear_of_memLp_top_integrableOn (mulLeftMatCLM n) hA
      (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hΦ_cont)))
  have hg_int : IntegrableOn (fun s ↦ -(Ψ s * A s)) (Set.Ioo t₀ T) :=
    (integrableOn_bilinear_of_memLp_top_integrableOn (mulLeftMatCLM n).flip hA
      (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hΨ_cont)))).neg
  have hZ_eq : ∀ s ∈ Set.Icc t₀ T,
      Φ s * Ψ s = 1 + ∫ r in t₀..s, (A r * (Φ r * Ψ r) - (Φ r * Ψ r) * A r) := by
    intro s hs
    have hfib := bilinear_eq_of_eq_add_integral (mulLeftMatCLM n) hΦ_cont hΨ_cont hf_int hg_int
      (fun r hr ↦ linFundMatrix_eq_add_integral hT hA hr)
      (fun r hr ↦ linFundMatrixInv_eq_add_integral hT hA hr) s hs
    simpa [mulLeftMatCLM, mul_assoc, sub_eq_add_neg] using hfib
  have hbd := ae_bound_clm_of_memLp_top (commutatorMatCLM n) hA
  have heq := TauCeti.eqOn_of_forall_mem_Icc_eq_picard
    (M := fun r ↦ commutatorMatCLM n (A r)) (F := fun _ ↦ 0) (a := t₀) (b := T) (x₀ := 1)
    (x₁ := fun r ↦ Φ r * Ψ r) (x₂ := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
    hbd.1 hbd.2.choose_spec integrableOn_zero (hΦ_cont.mul hΨ_cont) continuousOn_const
    (fun s hs ↦ by
      simpa [ODE.picard_apply, commutatorMatCLM, mulLeftMatCLM, negMulRightMatCLM,
        sub_eq_add_neg] using hZ_eq s hs)
    (fun s _ ↦ by
      simp [ODE.picard_apply, commutatorMatCLM, mulLeftMatCLM, negMulRightMatCLM])
  exact heq ht

end FundProps

/-- Variation-of-constants trajectory on `[t₀, T]` for `\dot{x} = A(t) x + B(t) u(t)`,
`x(t₀) = x₀`:
`x(t) = Φ(t) (x₀ + ∫_{t₀}^t Ψ(s) B(s) u(s) ds)`. -/
noncomputable def linearControlTrajectory {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (linFundMatrix hT hA t)
    (x₀ + ∫ s in t₀..t, Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s) (u s))

/-- Definitional unfolding of `Dynamics.linearControlTrajectory`. -/
theorem linearControlTrajectory_def {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    linearControlTrajectory hT hA B x₀ u t =
      Matrix.toEuclideanLin (linFundMatrix hT hA t)
        (x₀ + ∫ s in t₀..t, Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s) (u s)) := by
  rfl

@[simp, grind =]
theorem linearControlTrajectory_init {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    linearControlTrajectory hT hA B x₀ u t₀ = x₀ := by
  simp [linearControlTrajectory]

private lemma integrableOn_invMulB_apply {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Set.Ioo t₀ T))) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s) (u s))
      (Set.Ioo t₀ T) := by
  have hΨB : MemLp (fun s ↦ linFundMatrixInv hT hA s * B s) ⊤ (volume.restrict (Set.Ioo t₀ T)) :=
    memLp_bilinear_of_memLp_top (mulMatCLMRect n n m)
      (memLp_top_of_continuousOn (continuousOn_linFundMatrixInv hT hA)) hB
  exact integrableOn_bilinear_of_memLp_top_integrableOn (mulVecMatCLM n m) hΨB
    (integrableOn_of_memLp_two hu)

/-- Existence of Carathéodory solutions on `[t₀, T]`: `Dynamics.linearControlTrajectory` solves
`Dynamics.IsLinearControlSolOn A B t₀ T x₀ u` whenever `A, B ∈ L^∞` and `u ∈ L^2`. -/
theorem isLinearControlSolOn_linearControlTrajectory {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo t₀ T))) :
    IsLinearControlSolOn A B t₀ T x₀ u (linearControlTrajectory hT hA B x₀ u) := by
  let Φ := linFundMatrix hT hA
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (linFundMatrixInv hT hA s * B s) (u s)
  let Q : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + ∫ s in t₀..t, g s
  have hg_int : IntegrableOn g (Set.Ioo t₀ T) := integrableOn_invMulB_apply hT hA hB hu
  have hQ_cont : ContinuousOn Q (Set.Icc t₀ T) := by
    refine continuousOn_const.add ?_
    have hg_uIcc : IntegrableOn g (Set.uIcc t₀ T) := by
      rw [Set.uIcc_of_le hT]
      rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (intervalIntegral.continuousOn_primitive_interval hg_uIcc).mono fun t ht ↦ by
      rw [Set.uIcc_of_le hT]; exact ht
  have hΦ_cont := continuousOn_linFundMatrix hT hA
  have hx_cont : ContinuousOn (linearControlTrajectory hT hA B x₀ u) (Set.Icc t₀ T) :=
    ((mulVecMatCLM n n).continuous₂.comp_continuousOn (hΦ_cont.prodMk hQ_cont)).congr
      fun _ _ ↦ (linearControlTrajectory_def hT hA B x₀ u _).symm
  have hx_int : IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (A s) (linearControlTrajectory hT hA B x₀ u s) +
        Matrix.toEuclideanLin (B s) (u s))
      (Set.Icc t₀ T) := by
    have hAx_int : IntegrableOn
        (fun s ↦ Matrix.toEuclideanLin (A s) (linearControlTrajectory hT hA B x₀ u s))
        (Set.Ioo t₀ T) :=
      integrableOn_bilinear_of_memLp_top_integrableOn (mulVecMatCLM n n) hA
        (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hx_cont)))
    have hBu_int : IntegrableOn (fun s ↦ Matrix.toEuclideanLin (B s) (u s)) (Set.Ioo t₀ T) :=
      integrableOn_bilinear_of_memLp_top_integrableOn (mulVecMatCLM n m) hB
        (integrableOn_of_memLp_two hu)
    have hrhs : IntegrableOn
        (fun s ↦ Matrix.toEuclideanLin (A s) (linearControlTrajectory hT hA B x₀ u s) +
          Matrix.toEuclideanLin (B s) (u s))
        (Set.Ioo t₀ T) :=
      hAx_int.add hBu_int
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine ⟨hx_cont, hx_int, fun t ht ↦ ?_⟩
  have hf_int : IntegrableOn (fun s ↦ A s * Φ s) (Set.Ioo t₀ T) :=
    integrableOn_bilinear_of_memLp_top_integrableOn (mulLeftMatCLM n) hA
      (integrableOn_of_memLp_two (memLp_two_of_memLp_top (memLp_top_of_continuousOn hΦ_cont)))
  have hfib := bilinear_eq_of_eq_add_integral (mulVecMatCLM n n) hΦ_cont hQ_cont hf_int hg_int
    (fun s hs ↦ linFundMatrix_eq_add_integral hT hA hs) (fun _ _ ↦ rfl) t ht
  rw [linearControlTrajectory_def]
  change (mulVecMatCLM n n (Φ t)) (Q t) = _
  rw [hfib]
  have h1 : ∀ v : EuclideanSpace ℝ (Fin n),
      mulVecMatCLM n n (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
    intro v
    ext i
    simp
  rw [h1]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
  have hΦΨ : Φ s * linFundMatrixInv hT hA s = 1 := linFundMatrix_mul_linFundMatrixInv hT hA hsT
  simp only [mulVecMatCLM_apply]
  rw [toEuclideanLin_mul, linearControlTrajectory_def]
  dsimp only [g, Φ]
  rw [toEuclideanLin_mul, ← toEuclideanLin_mul (linFundMatrix hT hA s), hΦΨ]
  have h1' : ∀ v : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := fun v ↦ by ext i; simp
  rw [h1']

/-- Uniqueness of Carathéodory solutions on `[t₀, T]`: every solution satisfying
`Dynamics.IsLinearControlSolOn A B t₀ T x₀ u x` equals `Dynamics.linearControlTrajectory`
on `[t₀, T]`. -/
theorem IsLinearControlSolOn.eq_linearControlTrajectory {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) (hA : MemLp A ⊤ (volume.restrict (Set.Ioo t₀ T)))
    (hB : MemLp B ⊤ (volume.restrict (Set.Ioo t₀ T)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo t₀ T)))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsLinearControlSolOn A B t₀ T x₀ u x) :
    Set.EqOn x (linearControlTrajectory hT hA B x₀ u) (Set.Icc t₀ T) := by
  have htraj := isLinearControlSolOn_linearControlTrajectory hT hA hB x₀ hu
  have hbd := ae_bound_clm_of_memLp_top (mulVecMatCLM n n) hA
  have hF : IntegrableOn (fun s ↦ Matrix.toEuclideanLin (B s) (u s)) (Set.Ioo t₀ T) :=
    integrableOn_bilinear_of_memLp_top_integrableOn (mulVecMatCLM n m) hB
      (integrableOn_of_memLp_two hu)
  exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard
    (M := fun s ↦ mulVecMatCLM n n (A s)) (F := fun s ↦ Matrix.toEuclideanLin (B s) (u s))
    (a := t₀) (b := T) (x₀ := x₀) hbd.1 hbd.2.choose_spec hF hx.continuousOn htraj.continuousOn
    (fun s hs ↦ by simpa [ODE.picard_apply] using hx.eq_add_integral hs)
    (fun s hs ↦ by simpa [ODE.picard_apply] using htraj.eq_add_integral hs)

end FundamentalMatrix

end Papers.arxiv_2403_08690.Dynamics

end
