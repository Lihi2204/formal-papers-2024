module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundations for Linear Systems with $L^1$-Norm Control Cost

Canonical definitions and basic structural properties for finite- and infinite-horizon $L^1$-optimal
stabilization of continuous-time linear control systems
\[
  \dot{x}(t) = A x(t) + B u(t), \qquad x(t) \in \mathbb{R}^n,\quad \|u(t)\| \le 1,
\]
stated on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `Papers.«arxiv-2404.07913».matCLM`, `Papers.«arxiv-2404.07913».IsAdmissibleControl`,
  `Papers.«arxiv-2404.07913».stateTrajectory`, `Papers.«arxiv-2404.07913».costFinite`,
  `Papers.«arxiv-2404.07913».attainableSet`, `Papers.«arxiv-2404.07913».optCostFinite`:
  matrix action on Euclidean space, finite-horizon admissible controls, Cauchy solution formula,
  $L^1$ control cost, controllable set $\mathcal{A}_T$, and optimal value $\mu_T(x_0)$.
- `Papers.«arxiv-2404.07913».normalHamiltonian`, `Papers.«arxiv-2404.07913».abnormalHamiltonian`,
  `Papers.«arxiv-2404.07913».adjointTrajectory`, `Papers.«arxiv-2404.07913».IsNormalExtremal`,
  `Papers.«arxiv-2404.07913».IsAbnormalExtremal`: normal and abnormal Pontryagin Hamiltonians,
  costate evolution, and extremal control predicates.
- `Papers.«arxiv-2404.07913».IsAdmissibleControlInf`, `Papers.«arxiv-2404.07913».costInf`,
  `Papers.«arxiv-2404.07913».attainableSetInf`, `Papers.«arxiv-2404.07913».optCostInf`:
  infinite-horizon admissible $L^1$ controls, $L^1$ cost, global controllable set
  $\mathcal{A}_\infty$, and optimal value $\mu_\infty(x_0)$.
- `Papers.«arxiv-2404.07913».convex_attainableSet`,
  `Papers.«arxiv-2404.07913».neg_mem_attainableSet`,
  `Papers.«arxiv-2404.07913».attainableSet_mono`,
  `Papers.«arxiv-2404.07913».attainableSet_add_time`: convexity, central symmetry, horizon
  monotonicity, and semigroup decomposition $\mathcal{A}_{T + \varepsilon} = \mathcal{A}_T +
  e^{-TA}\mathcal{A}_\varepsilon$.

## Source correspondence

Formalizes Section 2 (`\section{Finite Horizon}`, lines 43–85, 125–142, 252–258) and
Section 3 (`\section{Infinite Horizon}`, lines 364–375) of Andrei Agrachev and Bettina Kazandjian,
*Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Matrix Continuous Linear Maps on Euclidean Space -/

section MatrixCLM

variable {n m k : ℕ}

/-- Continuous linear map on `EuclideanSpace ℝ` induced by a rectangular real matrix `M`. -/
noncomputable def matCLM (M : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Evaluation of `matCLM M` on `x`. -/
@[simp]
theorem matCLM_apply (M : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) :=
  rfl

/-- `matCLM` sends the identity matrix to the identity continuous linear map. -/
@[simp]
theorem matCLM_one :
    matCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp

/-- `matCLM` sends the zero matrix to zero. -/
@[simp]
theorem matCLM_zero : matCLM (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext x i
  simp

/-- `matCLM` respects matrix multiplication as composition. -/
theorem matCLM_mul (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matCLM (M * N) x = matCLM M (matCLM N x) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- `matCLM` depends continuously on the matrix `M`. -/
theorem continuous_matCLM :
    Continuous (fun M : Matrix (Fin n) (Fin m) ℝ ↦ matCLM M) := by
  let L : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := matCLM
      map_add' := fun M₁ M₂ ↦ by ext x i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext x i; simp [Matrix.smul_mulVec] }
  exact L.toContinuousLinearMap.continuous

end MatrixCLM

/-! ### Finite-Horizon Control System, Trajectories, and Attainable Sets -/

section FiniteHorizonDefs

variable {n m : ℕ}

/-- A control function `u : ℝ → EuclideanSpace ℝ (Fin m)` is **admissible on `[0, T]`** if it is
Bochner measurable on `[0, T]` and takes values in the closed Euclidean unit ball (`‖u t‖ ≤ 1`) for
all `t ∈ [0, T]`. -/
def IsAdmissibleControl (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControl T u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1) :=
  rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissibleControl T u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1 :=
  Iff.rfl

/-- The identically zero control is admissible on `[0, T]`. -/
theorem isAdmissibleControl_zero (T : ℝ) :
    IsAdmissibleControl T (0 : ℝ → EuclideanSpace ℝ (Fin m)) :=
  ⟨aestronglyMeasurable_zero, fun _ _ ↦ by simp⟩

/-- Negating an admissible control preserves admissibility. -/
theorem IsAdmissibleControl.neg {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) :
    IsAdmissibleControl T (fun t ↦ -u t) :=
  ⟨hu.1.neg, fun t ht ↦ by simpa using hu.2 t ht⟩

/-- Convex combinations of admissible controls are admissible. -/
theorem IsAdmissibleControl.convex_comb {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {u v : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u)
    (hv : IsAdmissibleControl T v) :
    IsAdmissibleControl T (fun t ↦ a • u t + b • v t) := by
  refine ⟨(hu.1.const_smul a).add (hv.1.const_smul b), fun t ht ↦ ?_⟩
  calc ‖a • u t + b • v t‖
      ≤ ‖a • u t‖ + ‖b • v t‖ := norm_add_le _ _
    _ = a * ‖u t‖ + b * ‖v t‖ := by
        simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hu.2 t ht
        · exact hv.2 t ht
    _ = 1 := by linarith

/-- Restricting an admissible control on `[0, T']` to `[0, T]` (`T ≤ T'`) preserves admissibility.
-/
theorem IsAdmissibleControl.mono_horizon {T T' : ℝ} (hTT' : T ≤ T')
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T' u) :
    IsAdmissibleControl T u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hTT') le_rfl),
    fun t ht ↦ hu.2 t (Icc_subset_Icc_right hTT' ht)⟩

/-- Extending a control on `[0, T]` by `0` on `(T, ∞)`. -/
noncomputable def extendControlByZero (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  if t ≤ T then u t else 0

/-- Evaluation of `extendControlByZero` on `t ≤ T`. -/
@[simp]
theorem extendControlByZero_of_le {T t : ℝ} (ht : t ≤ T) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    extendControlByZero T u t = u t := by
  simp [extendControlByZero, ht]

/-- Evaluation of `extendControlByZero` on `T < t`. -/
@[simp]
theorem extendControlByZero_of_gt {T t : ℝ} (ht : T < t) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    extendControlByZero T u t = 0 := by
  simp [extendControlByZero, not_le.mpr ht]

/-- Zero-extension of an admissible control on `[0, T]` is admissible on `[0, T']`. -/
theorem IsAdmissibleControl.extendControlByZero {T T' : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    IsAdmissibleControl T' (Papers.arxiv_2404_07913.extendControlByZero T u) := by
  classical
  have hmeas : AEStronglyMeasurable (Papers.arxiv_2404_07913.extendControlByZero T u)
      (volume.restrict (Icc 0 T')) := by
    have heq : Papers.arxiv_2404_07913.extendControlByZero T u =
        (Iic T).indicator u := by
      ext t; simp [Papers.arxiv_2404_07913.extendControlByZero, Set.indicator]
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    refine hu.1.mono_measure (Measure.restrict_mono ?_ le_rfl)
    intro t ht
    exact ⟨ht.2.1, ht.1⟩
  refine ⟨hmeas, fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T
  · rw [extendControlByZero_of_le htT]
    exact hu.2 t ⟨ht.1, htT⟩
  · rw [extendControlByZero_of_gt (not_le.mp htT)]
    simp

/-- Any admissible control on `[0, T]` (`0 ≤ T`) is interval-integrable on `0..T`. -/
theorem IsAdmissibleControl.intervalIntegrable {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    IntervalIntegrable u volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
  exact IntegrableOn.of_bound measure_Icc_lt_top hu.1 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht)

/-- The **Cauchy trajectory** of the linear control system `x' = A x + B u` starting at `x₀` at
time `t = 0`:
`x(t; x₀, u) = exp(t A) (x₀ + ∫_0^t exp(-τ A) B u(τ) dτ)`. -/
noncomputable def stateTrajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  matCLM (exp (t • A))
    (x₀ + ∫ τ in (0 : ℝ)..t, matCLM (exp ((-τ) • A) * B) (u τ))

/-- Definitional unfolding of `stateTrajectory`. -/
theorem stateTrajectory_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    stateTrajectory A B x₀ u t =
      matCLM (exp (t • A))
        (x₀ + ∫ τ in (0 : ℝ)..t, matCLM (exp ((-τ) • A) * B) (u τ)) :=
  rfl

/-- At `t = 0`, `stateTrajectory` equals the initial state `x₀`. -/
@[simp]
theorem stateTrajectory_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    stateTrajectory A B x₀ u 0 = x₀ := by
  simp [stateTrajectory]

/-- Equivalence `stateTrajectory A B x₀ u T = 0 ↔ x₀ = -∫_0^T exp(-τ A) B u(τ) dτ`. -/
theorem stateTrajectory_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) :
    stateTrajectory A B x₀ u T = 0 ↔
      x₀ = -∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u τ) := by
  rw [stateTrajectory_def]
  constructor
  · intro h
    have h1 := congrArg (matCLM (exp ((-T) • A))) h
    have hcomm : Commute ((-T) • A) (T • A) :=
      ((Commute.refl A).smul_left (-T)).smul_right T
    rw [← matCLM_mul, ← Matrix.exp_add_of_commute _ _ hcomm,
      ← add_smul, neg_add_cancel, zero_smul, exp_zero, matCLM_one, ContinuousLinearMap.id_apply,
      map_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · intro h
    rw [h, neg_add_cancel, map_zero]

/-- **Finite-horizon $L^1$ control cost** `J_T(u) = ∫_0^T ‖u(t)‖ dt`. -/
noncomputable def costFinite (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖u t‖

/-- Definitional unfolding of `costFinite`. -/
theorem costFinite_def (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    costFinite T u = ∫ t in (0 : ℝ)..T, ‖u t‖ :=
  rfl

/-- At `T = 0`, `costFinite 0 u = 0`. -/
@[simp]
theorem costFinite_zero (u : ℝ → EuclideanSpace ℝ (Fin m)) : costFinite 0 u = 0 := by
  simp [costFinite]

/-- For `0 ≤ T`, `costFinite T u` is nonnegative. -/
theorem costFinite_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ costFinite T u :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _

/-- For `0 ≤ T` and an admissible control `u`, `costFinite T u ≤ T`. -/
theorem costFinite_le_horizon {T : ℝ} (hT : 0 ≤ T) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) :
    costFinite T u ≤ T := by
  calc costFinite T u
      ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT (hu.intervalIntegrable hT).norm
          intervalIntegrable_const fun t ht ↦ hu.2 t ht
    _ = T := by simp

/-- Negating a control preserves its finite-horizon $L^1$ cost. -/
@[simp]
theorem costFinite_neg (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    costFinite T (fun t ↦ -u t) = costFinite T u := by
  simp [costFinite]

/-- The **finite-horizon controllable (attainable) set** `𝒜_T(A, B)` of initial states `x₀` that
can be steered to `0` in time `T` by an admissible control `u`. -/
def attainableSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ | ∃ u, IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0}

/-- Definitional unfolding of `attainableSet`. -/
theorem attainableSet_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    attainableSet A B T =
      {x₀ | ∃ u, IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0} :=
  rfl

/-- Membership characterization for `attainableSet`. -/
@[simp, grind =]
theorem mem_attainableSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ attainableSet A B T ↔
      ∃ u, IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 :=
  Iff.rfl

/-- Integral representation `x₀ ∈ 𝒜_T ↔ ∃ u admissible, x₀ = ∫_0^T exp(-τ A) B u(τ) dτ`. -/
theorem mem_attainableSet_iff_integral {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ attainableSet A B T ↔
      ∃ u, IsAdmissibleControl T u ∧
        x₀ = ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u τ) := by
  constructor
  · rintro ⟨u, hu, hx⟩
    refine ⟨fun t ↦ -u t, hu.neg, ?_⟩
    rw [stateTrajectory_eq_zero_iff] at hx
    simp only [map_neg, intervalIntegral.integral_neg, hx]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun t ↦ -u t, hu.neg, ?_⟩
    rw [stateTrajectory_eq_zero_iff]
    simp only [map_neg, intervalIntegral.integral_neg, neg_neg]

/-- The origin always belongs to `attainableSet A B T`. -/
theorem zero_mem_attainableSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ attainableSet A B T :=
  ⟨0, isAdmissibleControl_zero T, by simp [stateTrajectory]⟩

/-- `attainableSet A B T` is symmetric with respect to the origin. -/
theorem neg_mem_attainableSet {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx : x₀ ∈ attainableSet A B T) :
    -x₀ ∈ attainableSet A B T := by
  obtain ⟨u, hu, hx0⟩ := hx
  refine ⟨fun t ↦ -u t, hu.neg, ?_⟩
  rw [stateTrajectory_eq_zero_iff] at hx0 ⊢
  simp only [map_neg, intervalIntegral.integral_neg, hx0]

/-- Continuity of `τ ↦ matCLM (exp ((-τ) • A) * B)`. -/
theorem continuous_exp_neg_smul_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (fun τ : ℝ ↦ matCLM (exp ((-τ) • A) * B)) := by
  refine continuous_matCLM.comp ?_
  have hexp : Continuous fun τ : ℝ ↦ exp ((-τ) • A) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_exp_smul_const A (-τ)).continuousAt.comp continuous_neg.continuousAt
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  have hcoord : ∀ k : Fin n, Continuous fun τ : ℝ ↦ exp ((-τ) • A) i k * B k j := fun k ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hexp)).mul continuous_const
  fun_prop

/-- Interval integrability of `τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)` on `0..T` for
`0 ≤ T` and admissible `u`. -/
theorem intervalIntegrable_exp_mul_control {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
  have hcont := continuous_exp_neg_smul_mul A B
  have haes : AEStronglyMeasurable
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) (volume.restrict (Icc 0 T)) := by
    have hsum : (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) =
        fun τ ↦ ∑ j : Fin m, (u τ).ofLp j •
          matCLM (exp ((-τ) • A) * B) (EuclideanSpace.single j 1) := by
      ext τ i
      simp [matCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hj_meas : AEStronglyMeasurable (fun τ ↦ (u τ).ofLp j) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
        ).comp_aestronglyMeasurable hu.1
    have hj_cont : Continuous fun τ : ℝ ↦
        matCLM (exp ((-τ) • A) * B) (EuclideanSpace.single j 1) :=
      hcont.clm_apply continuous_const
    exact hj_meas.smul hj_cont.aestronglyMeasurable
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
    (continuous_norm.comp hcont)).bddAbove
  refine IntegrableOn.of_bound measure_Icc_lt_top haes (max C 0)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
  calc ‖matCLM (exp ((-τ) • A) * B) (u τ)‖
      ≤ ‖matCLM (exp ((-τ) • A) * B)‖ * ‖u τ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        · exact hu.2 τ hτ
    _ = max C 0 := mul_one _

/-- `attainableSet A B T` is convex for `0 ≤ T`. -/
theorem convex_attainableSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    Convex ℝ (attainableSet A B T) := by
  rintro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨u₁, hu₁, rfl⟩ := mem_attainableSet_iff_integral.mp hx₁
  obtain ⟨u₂, hu₂, rfl⟩ := mem_attainableSet_iff_integral.mp hx₂
  refine mem_attainableSet_iff_integral.mpr ⟨fun t ↦ a • u₁ t + b • u₂ t,
    hu₁.convex_comb ha hb hab hu₂, ?_⟩
  have h1 := (intervalIntegrable_exp_mul_control (A := A) (B := B) hT hu₁).smul a
  have h2 := (intervalIntegrable_exp_mul_control (A := A) (B := B) hT hu₂).smul b
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add
      (f := fun x ↦ a • matCLM (exp ((-x) • A) * B) (u₁ x))
      (g := fun x ↦ b • matCLM (exp ((-x) • A) * B) (u₂ x)) h1 h2]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp [map_add, map_smul]

/-- Monotonicity of `attainableSet A B T` with respect to the horizon `T` (`0 ≤ T ≤ T'`). -/
theorem attainableSet_mono (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T') :
    attainableSet A B T ⊆ attainableSet A B T' := by
  intro x₀ hx₀
  obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hx₀
  refine mem_attainableSet_iff_integral.mpr
    ⟨extendControlByZero T u, hu.extendControlByZero, ?_⟩
  have hT' : 0 ≤ T' := le_trans hT hTT'
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT' hu.extendControlByZero
  have hint1 : IntervalIntegrable
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (extendControlByZero T u τ)) volume 0 T :=
    hint.mono_set (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le hT']; exact Icc_subset_Icc_right hTT')
  have hint2 : IntervalIntegrable
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (extendControlByZero T u τ)) volume T T' :=
    hint.mono_set (by rw [Set.uIcc_of_le hTT', Set.uIcc_of_le hT']; exact Icc_subset_Icc_left hT)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft :
      (∫ τ in (0 : ℝ)..T,
        matCLM (exp ((-τ) • A) * B) (extendControlByZero T u τ)) =
      ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hT] at hτ
    rw [extendControlByZero_of_le hτ.2]
  have hright :
      (∫ τ in T..T',
        matCLM (exp ((-τ) • A) * B) (extendControlByZero T u τ)) = 0 := by
    rw [intervalIntegral.integral_of_le hTT']
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [extendControlByZero_of_gt hτ.1, map_zero]
  rw [hleft, hright, add_zero]

/-- Helper: shifting an admissible control on `[T, T + ε]` to `[0, ε]`. -/
private theorem isAdmissibleControl_shift {T ε : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl (T + ε) u) :
    IsAdmissibleControl ε (fun s ↦ u (T + s)) := by
  refine ⟨?_, fun s hs ↦ hu.2 (T + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ T + s)
      (volume.restrict (Icc 0 ε)) (volume.restrict (Icc T (T + ε))) := by
    have hm : Measurable (fun s : ℝ ↦ T + s) := measurable_const_add T
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
    rw [Measure.restrict_apply hs] at hzero
    have hpre : (fun r : ℝ ↦ T + r) ⁻¹' s ∩ Icc 0 ε =
        (fun r : ℝ ↦ T + r) ⁻¹' (s ∩ Icc T (T + ε)) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨hr, h0, hε⟩ ↦ ⟨hr, by linarith, by linarith⟩,
        fun ⟨hr, h1, h2⟩ ↦ ⟨hr, by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (measurePreserving_add_left volume T).map_eq, hzero]
  exact (hu.1.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_left hT) le_rfl)).comp_quasiMeasurePreserving hqmp

/-- Semigroup decomposition `𝒜_{T + ε} = 𝒜_T + exp(-T A) 𝒜_ε` for `0 ≤ T` and `0 ≤ ε`. -/
theorem attainableSet_add_time (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    attainableSet A B (T + ε) =
      attainableSet A B T +
        (matCLM (exp ((-T) • A))) '' attainableSet A B ε := by
  ext x₀
  have hTε : 0 ≤ T + ε := by linarith
  constructor
  · intro hx₀
    obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hx₀
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hTε hu
    have hint1 : IntervalIntegrable
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume 0 T :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hT, Set.uIcc_of_le hTε]; exact Icc_subset_Icc_right (by linarith))
    have hint2 : IntervalIntegrable
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume T (T + ε) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hTε]; exact Icc_subset_Icc_left hT)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hu_shift := isAdmissibleControl_shift hT hu
    refine ⟨_, mem_attainableSet_iff_integral.mpr ⟨u, hu.mono_horizon (by linarith), rfl⟩,
      _, ⟨_, mem_attainableSet_iff_integral.mpr ⟨fun s ↦ u (T + s), hu_shift, rfl⟩, ?_⟩, rfl⟩
    rw [← (matCLM (exp ((-T) • A))).intervalIntegral_comp_comm
      (intervalIntegrable_exp_mul_control (A := A) (B := B) hε hu_shift)]
    have hcomp_add := intervalIntegral.integral_comp_add_left
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) T (a := 0) (b := ε)
    simp only [add_zero] at hcomp_add
    rw [← hcomp_add]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← matCLM_mul]
    congr 2
    have hcomm : Commute ((-T) • A) ((-s) • A) :=
      ((Commute.refl A).smul_left (-T)).smul_right (-s)
    rw [neg_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]
  · rintro ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨u₁, hu₁, rfl⟩ := mem_attainableSet_iff_integral.mp hy
    obtain ⟨u₂, hu₂, rfl⟩ := mem_attainableSet_iff_integral.mp hz
    let u : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t ≤ T then u₁ t else u₂ (t - T)
    have hu_adm : IsAdmissibleControl (T + ε) u := by
      classical
      have hu₂_shift : AEStronglyMeasurable (fun t ↦ u₂ (t - T))
          (volume.restrict (Icc T (T + ε))) := by
        have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t - T)
            (volume.restrict (Icc T (T + ε))) (volume.restrict (Icc 0 ε)) := by
          have hm : Measurable (fun t : ℝ ↦ t - T) := measurable_sub_const T
          refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
          rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
          rw [Measure.restrict_apply hs] at hzero
          have hpre : (fun r : ℝ ↦ r - T) ⁻¹' s ∩ Icc T (T + ε) =
              (fun r : ℝ ↦ r - T) ⁻¹' (s ∩ Icc 0 ε) := by
            ext r; simp only [mem_inter_iff, mem_preimage, mem_Icc]
            exact ⟨fun ⟨hr, h1, h2⟩ ↦ ⟨hr, by linarith, by linarith⟩,
              fun ⟨hr, h0, hε⟩ ↦ ⟨hr, by linarith, by linarith⟩⟩
          rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
            (measurePreserving_sub_right volume T).map_eq, hzero]
        exact hu₂.1.comp_quasiMeasurePreserving hqmp
      have hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 (T + ε))) := by
        have heq : u = (Iic T).indicator u₁ + (Ioi T).indicator (fun t ↦ u₂ (t - T)) := by
          ext t i
          by_cases ht : t ≤ T
          · simp [u, ht, Set.indicator_of_mem]
          · have hgt : t ∈ Ioi T := lt_of_not_ge ht
            simp [u, ht, Set.indicator_of_mem hgt]
        rw [heq]
        refine AEStronglyMeasurable.add ?_ ?_
        · rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic]
          refine hu₁.1.mono_measure (Measure.restrict_mono ?_ le_rfl)
          intro t (ht : t ∈ Iic T ∩ Icc 0 (T + ε))
          exact ⟨ht.2.1, ht.1⟩
        · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
            Measure.restrict_restrict measurableSet_Ioi]
          refine hu₂_shift.mono_measure (Measure.restrict_mono ?_ le_rfl)
          intro t (ht : t ∈ Ioi T ∩ Icc 0 (T + ε))
          exact ⟨le_of_lt ht.1, ht.2.2⟩
      refine ⟨hmeas, fun t ht ↦ ?_⟩
      by_cases htT : t ≤ T
      · simp only [u, htT, ↓reduceIte]
        exact hu₁.2 t ⟨ht.1, htT⟩
      · simp only [u, htT, ↓reduceIte]
        exact hu₂.2 (t - T) ⟨by linarith, by linarith [ht.2]⟩
    refine mem_attainableSet_iff_integral.mpr ⟨u, hu_adm, ?_⟩
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hTε hu_adm
    have hint1 : IntervalIntegrable
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume 0 T :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hT, Set.uIcc_of_le hTε]; exact Icc_subset_Icc_right (by linarith))
    have hint2 : IntervalIntegrable
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume T (T + ε) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hTε]; exact Icc_subset_Icc_left hT)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    congr 1
    · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hT] at hτ
      simp [u, hτ.2]
    · rw [← (matCLM (exp ((-T) • A))).intervalIntegral_comp_comm
        (intervalIntegrable_exp_mul_control (A := A) (B := B) hε hu₂)]
      have hcomp_add := intervalIntegral.integral_comp_add_left
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) T (a := 0) (b := ε)
      simp only [add_zero] at hcomp_add
      rw [← hcomp_add, intervalIntegral.integral_of_le hε, intervalIntegral.integral_of_le hε]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hgt : ¬ (T + s ≤ T) := by linarith [hs.1]
      simp only [u, hgt, ↓reduceIte, add_sub_cancel_left]
      rw [← matCLM_mul]
      congr 2
      have hcomm : Commute ((-T) • A) ((-s) • A) :=
        ((Commute.refl A).smul_left (-T)).smul_right (-s)
      rw [show -(T + s) = -T + -s by ring, add_smul,
        Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]

/-- The **finite-horizon optimal cost** `μ_T(x₀; A, B) = inf { J_T(u) : u ∈ 𝒰_T, x(T; x₀, u) = 0 }`.
-/
noncomputable def optCostFinite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {costFinite T u | (u : ℝ → EuclideanSpace ℝ (Fin m))
    (_ : IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0)}

/-- Definitional unfolding of `optCostFinite`. -/
theorem optCostFinite_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostFinite A B T x₀ =
      sInf {costFinite T u | (u : ℝ → EuclideanSpace ℝ (Fin m))
        (_ : IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0)} :=
  rfl

/-- Nonnegativity of `optCostFinite A B T x₀` for `0 ≤ T`. -/
theorem optCostFinite_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ optCostFinite A B T x₀ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact costFinite_nonneg hT u

/-- Any steering admissible control gives an upper bound on `optCostFinite A B T x₀`. -/
theorem optCostFinite_le_costFinite {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u)
    (hx : stateTrajectory A B x₀ u T = 0) :
    optCostFinite A B T x₀ ≤ costFinite T u :=
  csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact costFinite_nonneg hT v⟩ ⟨u, ⟨hu, hx⟩, rfl⟩

/-- For `0 ≤ T` and `x₀ ∈ attainableSet A B T`, `optCostFinite A B T x₀ ≤ T`. -/
theorem optCostFinite_le_horizon {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ attainableSet A B T) :
    optCostFinite A B T x₀ ≤ T := by
  obtain ⟨u, hu, hx⟩ := hx₀
  exact (optCostFinite_le_costFinite hT hu hx).trans (costFinite_le_horizon hT hu)

/-- `T ↦ optCostFinite A B T x₀` is antitone (non-increasing) on `[T₁, ∞)` for
`x₀ ∈ attainableSet A B T₁` (`0 ≤ T₁ ≤ T₂`). -/
theorem optCostFinite_antitone_horizon {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ attainableSet A B T₁) :
    optCostFinite A B T₂ x₀ ≤ optCostFinite A B T₁ x₀ := by
  refine le_csInf ?_ ?_
  · obtain ⟨u, hu, hx⟩ := hx₀
    exact ⟨costFinite T₁ u, u, ⟨hu, hx⟩, rfl⟩
  · rintro _ ⟨u, ⟨hu, hx⟩, rfl⟩
    have hT₂ : 0 ≤ T₂ := le_trans hT₁ hT₁₂
    have hu' : IsAdmissibleControl T₂ (extendControlByZero T₁ u) := hu.extendControlByZero
    have hx' : stateTrajectory A B x₀ (extendControlByZero T₁ u) T₂ = 0 := by
      rw [stateTrajectory_eq_zero_iff] at hx ⊢
      have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT₂ hu'
      have hint1 : IntervalIntegrable
          (fun τ ↦ matCLM (exp ((-τ) • A) * B) (extendControlByZero T₁ u τ)) volume 0 T₁ :=
        hint.mono_set (by
          rw [Set.uIcc_of_le hT₁, Set.uIcc_of_le hT₂]; exact Icc_subset_Icc_right hT₁₂)
      have hint2 : IntervalIntegrable
          (fun τ ↦ matCLM (exp ((-τ) • A) * B) (extendControlByZero T₁ u τ)) volume T₁ T₂ :=
        hint.mono_set (by
          rw [Set.uIcc_of_le hT₁₂, Set.uIcc_of_le hT₂]; exact Icc_subset_Icc_left hT₁)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hleft :
          (∫ τ in (0 : ℝ)..T₁,
            matCLM (exp ((-τ) • A) * B) (extendControlByZero T₁ u τ)) =
          ∫ τ in (0 : ℝ)..T₁, matCLM (exp ((-τ) • A) * B) (u τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hT₁] at hτ
        rw [extendControlByZero_of_le hτ.2]
      have hright :
          (∫ τ in T₁..T₂,
            matCLM (exp ((-τ) • A) * B) (extendControlByZero T₁ u τ)) = 0 := by
        rw [intervalIntegral.integral_of_le hT₁₂]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        rw [extendControlByZero_of_gt hτ.1, map_zero]
      rw [hleft, hright, add_zero, hx]
    have hcost : costFinite T₂ (extendControlByZero T₁ u) = costFinite T₁ u := by
      have hnorm := (hu'.intervalIntegrable hT₂).norm
      have hn1 : IntervalIntegrable (fun τ ↦ ‖extendControlByZero T₁ u τ‖) volume 0 T₁ :=
        hnorm.mono_set (by
          rw [Set.uIcc_of_le hT₁, Set.uIcc_of_le hT₂]; exact Icc_subset_Icc_right hT₁₂)
      have hn2 : IntervalIntegrable (fun τ ↦ ‖extendControlByZero T₁ u τ‖) volume T₁ T₂ :=
        hnorm.mono_set (by
          rw [Set.uIcc_of_le hT₁₂, Set.uIcc_of_le hT₂]; exact Icc_subset_Icc_left hT₁)
      rw [costFinite_def, ← intervalIntegral.integral_add_adjacent_intervals hn1 hn2]
      have hleft : (∫ τ in (0 : ℝ)..T₁, ‖extendControlByZero T₁ u τ‖) = costFinite T₁ u := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hT₁] at hτ
        rw [extendControlByZero_of_le hτ.2]
      have hright : (∫ τ in T₁..T₂, ‖extendControlByZero T₁ u τ‖) = 0 := by
        rw [intervalIntegral.integral_of_le hT₁₂]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        rw [extendControlByZero_of_gt hτ.1, norm_zero]
      rw [hleft, hright, add_zero]
    rw [← hcost]
    exact optCostFinite_le_costFinite hT₂ hu' hx'

/-! ### Pontryagin Hamiltonians and Extremal Controls -/

/-- The **normal Pontryagin Hamiltonian** `h_u(p, x) = ⟨p, A x + B u⟩ - ‖u‖`. -/
noncomputable def normalHamiltonian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ p (matCLM A x + matCLM B u) - ‖u‖

/-- Definitional unfolding of `normalHamiltonian`. -/
theorem normalHamiltonian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    normalHamiltonian A B p x u = inner ℝ p (matCLM A x + matCLM B u) - ‖u‖ :=
  rfl

/-- The **abnormal Pontryagin Hamiltonian** `h_u^0(p, x) = ⟨p, A x + B u⟩`. -/
noncomputable def abnormalHamiltonian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ p (matCLM A x + matCLM B u)

/-- Definitional unfolding of `abnormalHamiltonian`. -/
theorem abnormalHamiltonian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    abnormalHamiltonian A B p x u = inner ℝ p (matCLM A x + matCLM B u) :=
  rfl

/-- The **adjoint (costate) trajectory** `p(t) = exp(-t Aᵀ) p₀` solving `p'(t) = -Aᵀ p(t)`. -/
noncomputable def adjointTrajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  matCLM (exp ((-t) • Aᵀ)) p₀

/-- Definitional unfolding of `adjointTrajectory`. -/
theorem adjointTrajectory_def (A : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    adjointTrajectory A p₀ t = matCLM (exp ((-t) • Aᵀ)) p₀ :=
  rfl

/-- An admissible control `u` on `[0, T]` is a **normal extremal control** for `(A, B, x₀)` if
`x(T; x₀, u) = 0` and there exists `p₀ ∈ ℝ^n` such that for a.e. `t ∈ [0, T]`, `u(t)` maximizes
`v ↦ normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v` over the
closed unit ball `‖v‖ ≤ 1`. -/
def IsNormalExtremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
    ∃ p₀ : EuclideanSpace ℝ (Fin n), ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
        normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (u t)

/-- Definitional unfolding of `IsNormalExtremal`. -/
theorem isNormalExtremal_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNormalExtremal A B T x₀ u =
      (IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        ∃ p₀ : EuclideanSpace ℝ (Fin n), ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
            normalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) v ≤
            normalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) (u t)) :=
  rfl

/-- Characterization of `IsNormalExtremal`. -/
theorem isNormalExtremal_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNormalExtremal A B T x₀ u ↔
      IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        ∃ p₀ : EuclideanSpace ℝ (Fin n), ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
            normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
              normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (u t) :=
  Iff.rfl

/-- An admissible control `u` on `[0, T]` is an **abnormal extremal control** for `(A, B, x₀)` if
`x(T; x₀, u) = 0` and there exists a nonzero `p₀ ∈ ℝ^n` (`p₀ ≠ 0`) such that for a.e.
`t ∈ [0, T]`, `u(t)` maximizes `v ↦ abnormalHamiltonian A B (adjointTrajectory A p₀ t)
(stateTrajectory A B x₀ u t) v` over the closed unit ball `‖v‖ ≤ 1`. -/
def IsAbnormalExtremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
    ∃ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
        abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
          abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (u t)

/-- Definitional unfolding of `IsAbnormalExtremal`. -/
theorem isAbnormalExtremal_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAbnormalExtremal A B T x₀ u =
      (IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        ∃ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
            abnormalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) v ≤
            abnormalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) (u t)) :=
  rfl

/-- Characterization of `IsAbnormalExtremal`. -/
theorem isAbnormalExtremal_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAbnormalExtremal A B T x₀ u ↔
      IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        ∃ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
            abnormalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) v ≤
            abnormalHamiltonian A B (adjointTrajectory A p₀ t)
              (stateTrajectory A B x₀ u t) (u t) :=
  Iff.rfl

/-! ### Infinite-Horizon Control System, Attainable Set, and Optimal Cost -/

/-- A control `u : ℝ → EuclideanSpace ℝ (Fin m)` belongs to `𝒰_∞` if it is Bochner integrable on
`[0, ∞)` and satisfies `‖u t‖ ≤ 1` for all `t ≥ 0`. -/
def IsAdmissibleControlInf (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IntegrableOn u (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ 1

/-- Definitional unfolding of `IsAdmissibleControlInf`. -/
theorem isAdmissibleControlInf_def (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControlInf u = (IntegrableOn u (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ 1) :=
  rfl

/-- Characterization of `IsAdmissibleControlInf`. -/
@[simp, grind =]
theorem isAdmissibleControlInf_iff {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissibleControlInf u ↔ IntegrableOn u (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ 1 :=
  Iff.rfl

/-- The **infinite-horizon $L^1$ control cost** `J_∞(u) = ∫_0^∞ ‖u(t)‖ dt`. -/
noncomputable def costInf (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ t in Ici (0 : ℝ), ‖u t‖

/-- Definitional unfolding of `costInf`. -/
theorem costInf_def (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    costInf u = ∫ t in Ici (0 : ℝ), ‖u t‖ :=
  rfl

/-- Nonnegativity of `costInf u`. -/
theorem costInf_nonneg (u : ℝ → EuclideanSpace ℝ (Fin m)) : 0 ≤ costInf u :=
  setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _

/-- The **infinite-horizon controllable set** `𝒜_∞(A, B) = ⋃_{T > 0} 𝒜_T(A, B)`. -/
def attainableSetInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ (T : ℝ) (_ : 0 < T), attainableSet A B T

/-- Definitional unfolding of `attainableSetInf`. -/
theorem attainableSetInf_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    attainableSetInf A B = ⋃ (T : ℝ) (_ : 0 < T), attainableSet A B T :=
  rfl

/-- Membership characterization for `attainableSetInf`. -/
@[simp, grind =]
theorem mem_attainableSetInf_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ attainableSetInf A B ↔ ∃ T > 0, x₀ ∈ attainableSet A B T := by
  simp [attainableSetInf]

/-- The **infinite-horizon optimal cost**
`μ_∞(x₀; A, B) = inf { J_∞(u) : u ∈ 𝒰_∞, lim_{t → ∞} x(t; x₀, u) = 0 }`. -/
noncomputable def optCostInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {costInf u | (u : ℝ → EuclideanSpace ℝ (Fin m))
    (_ : IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0))}

/-- Definitional unfolding of `optCostInf`. -/
theorem optCostInf_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostInf A B x₀ =
      sInf {costInf u | (u : ℝ → EuclideanSpace ℝ (Fin m))
        (_ : IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0))} :=
  rfl

/-- Nonnegativity of `optCostInf A B x₀`. -/
theorem optCostInf_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ optCostInf A B x₀ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact costInf_nonneg u

/-- Any stabilizing control in `𝒰_∞` gives an upper bound on `optCostInf A B x₀`. -/
theorem optCostInf_le_costInf {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControlInf u)
    (hx : Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0)) :
    optCostInf A B x₀ ≤ costInf u :=
  csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact costInf_nonneg v⟩ ⟨u, ⟨hu, hx⟩, rfl⟩

end FiniteHorizonDefs

end Papers.arxiv_2404_07913
