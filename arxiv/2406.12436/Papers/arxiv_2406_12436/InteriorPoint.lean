module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2406_12436.AugmentedLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Interior-Point Barrier Scheme and Nonlinear Mixed-Integer Joint Witness

This module formalizes the sequential interior-point barrier method on the nonnegative
orthant `ProperCone.nonnegOrthant`, logarithmic barrier regularity, convergence of accumulation
points to feasible AKKT-critical points, and a nonlinearly constrained mixed-integer joint
non-vacuity witness under standard Lean axioms.

## Main declarations

- Coordinatewise normal-cone complementarity `mem_normalCone_nonnegOrthant_iff` on
  `ProperCone.nonnegOrthant`, together with logarithmic barrier regularity (`contDiffOn_neg_log`,
  `deriv_neg_log_nonpos`).
- Barrier objective `MixedIntegerNLP.barrierObj`, induced dual multiplier
  `MixedIntegerNLP.barrierMultiplier`, and primal gradient identity
  `MixedIntegerNLP.gradient_barrierObj_eq_lagrangian`.
- Interior-point iterate trace `IPTrace` and asymptotic KKT convergence
  `IPTrace.isFeasible_and_isAKKTCritical`.
- Nonlinearly constrained mixed-integer program `jointWitnessMINLP`, concrete traces
  `jointWitnessALMTrace` and `jointWitnessIPTrace`, and joint non-vacuity theorem
  `intended_domain_alm_ip_joint_witness`.

## Source correspondence

- Section 3.3 `\label{sec:OtherSchemes}`, Equation `\eqref{eq:ipsubproblem}`, and Algorithm 3.2
  `\label{alg:AbstractIP}` (`main.tex:975-1038`, `arXiv:2406.12436`):
  `mem_normalCone_nonnegOrthant_iff`, `contDiffOn_neg_log`, `deriv_neg_log_nonpos`,
  `MixedIntegerNLP.barrierObj`, `MixedIntegerNLP.barrierMultiplier`,
  `MixedIntegerNLP.gradient_barrierObj_eq_lagrangian`, `IPTrace`,
  `IPTrace.isFeasible_and_isAKKTCritical`, `jointWitnessMINLP`, `jointWitnessALMTrace`,
  `jointWitnessIPTrace`, `intended_domain_alm_ip_joint_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient

/-! ### Private convergence and polyhedral helpers -/

private lemma tendsto_clm_apply_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℕ → F →L[ℝ] E} {AStar : F →L[ℝ] E}
    {r : ℕ → F} {rStar : F} (hA : Filter.Tendsto A Filter.atTop (𝓝 AStar))
    (hr : Filter.Tendsto r Filter.atTop (𝓝 rStar)) :
    Filter.Tendsto (fun k ↦ A k (r k)) Filter.atTop (𝓝 (AStar rStar)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hr ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using ((hA.mul hr).add (hA.mul_const ‖rStar‖)).add (hr.const_mul ‖AStar‖))
  have hSplit : A k (r k) - AStar rStar =
      (A k - AStar) (r k - rStar) + (A k - AStar) rStar + AStar (r k - rStar) := by
    simp only [sub_apply, map_sub]; abel
  rw [hSplit]
  calc
    ‖(A k - AStar) (r k - rStar) + (A k - AStar) rStar + AStar (r k - rStar)‖ ≤
        ‖(A k - AStar) (r k - rStar)‖ + ‖(A k - AStar) rStar‖ + ‖AStar (r k - rStar)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A k - AStar‖ * ‖r k - rStar‖ + ‖A k - AStar‖ * ‖rStar‖ + ‖AStar‖ * ‖r k - rStar‖ :=
      add_le_add (add_le_add (ContinuousLinearMap.le_opNorm _ _)
        (ContinuousLinearMap.le_opNorm _ _)) (ContinuousLinearMap.le_opNorm _ _)

private lemma tendsto_adjoint_seq {n m : ℕ}
    {L : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {LStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : Filter.Tendsto L Filter.atTop (𝓝 LStar)) :
    Filter.Tendsto (fun k ↦ (L k).adjoint) Filter.atTop (𝓝 LStar.adjoint) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL ⊢
  exact hL.congr fun k ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma tendsto_euclidean_of_forall_coord {m : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i, Filter.Tendsto (fun k ↦ u k i) Filter.atTop (𝓝 (v i))) :
    Filter.Tendsto u Filter.atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSqSum : ∀ s : Finset (Fin m),
      Filter.Tendsto (fun k ↦ ∑ i ∈ s, ‖(u k - v) i‖ ^ 2) Filter.atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hSub : Filter.Tendsto (fun k ↦ (u k - v) i) Filter.atTop (𝓝 0) := by
        simpa [PiLp.sub_apply] using (h i).sub_const (v i)
      simpa [Finset.sum_insert hi] using (hSub.norm.pow 2).add ih
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp (hSqSum Finset.univ)
  rw [Real.sqrt_zero] at hSqrt
  exact hSqrt.congr fun k ↦ (EuclideanSpace.norm_eq (u k - v)).symm

private def linearSubConstAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toAffineMap := L.toLinearMap.toAffineMap - AffineMap.const ℝ E c
  cont := L.continuous.sub continuous_const

private lemma isConvexPolyhedron_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) : TauCeti.IsConvexPolyhedron {x : E | L x ≤ c} := by
  have hEq : {x : E | L x ≤ c} = {x : E | linearSubConstAffine L c x ≤ 0} := by
    ext x; exact sub_nonpos.symm
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_le (linearSubConstAffine L c)

private noncomputable def projFin2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private lemma tendsto_half_pow_succ :
    Filter.Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) Filter.atTop (𝓝 0) := by
  simpa [pow_succ'] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)

private lemma bddBelow_augLagrangian_of_obj_nonneg {n m : ℕ} (P : MixedIntegerNLP n m)
    (hObj : ∀ w, 0 ≤ P.obj w) {μ : ℝ} (hμ : 0 < μ) (yH : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun w ↦ P.augLagrangian μ w yH) '' P.mixedIntSet) := by
  refine ⟨-(μ / 2) * ‖yH‖ ^ 2, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  dsimp only; rw [MixedIntegerNLP.augLagrangian_apply]
  have hPen : 0 ≤ (1 / (2 * μ)) * Metric.infDist (P.constr w + μ • yH) P.constrSet ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith [hObj w]

/-! ### Interior-point barrier scheme on the nonnegative orthant -/

/-- Coordinatewise complementarity characterization of the normal cone to
`ProperCone.nonnegOrthant (Fin m)`. -/
theorem mem_normalCone_nonnegOrthant_iff {m : ℕ} {z y : EuclideanSpace ℝ (Fin m)} :
    y ∈ Optimization.normalCone
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) z ↔
      (∀ i, 0 ≤ z i) ∧ (∀ i, y i ≤ 0) ∧ ∀ i, y i * z i = 0 := by
  rw [Optimization.mem_normalCone_cone_iff
    (K := (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))
    (SetLike.mem_coe.mpr (ProperCone.nonnegOrthant (Fin m)).zero_mem)
    (fun c hc w hw i ↦ mul_nonneg hc (ProperCone.mem_nonnegOrthant_iff.mp hw i))]
  simp only [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨hz, hyPol, hyz⟩ ↦ ?_, fun ⟨hz, hy, hComp⟩ ↦ ⟨hz, ?_, ?_⟩⟩
  · have hPol : ∀ i, y i ≤ 0 := fun i ↦ by
      have hMem : EuclideanSpace.single i (1 : ℝ) ∈
          (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) :=
        SetLike.mem_coe.mpr (ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by
          rcases eq_or_ne j i with rfl | hne <;> simp [*])
      simpa [PiLp.inner_apply] using Optimization.mem_polarCone_iff.mp hyPol _ hMem
    refine ⟨hz, hPol, fun i ↦ ?_⟩
    rw [PiLp.inner_apply] at hyz
    have hSumZero : ∑ j : Fin m, -(y j * z j) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]; simpa [mul_comm] using hyz
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hPol j) (hz j))).mp hSumZero i
      (Finset.mem_univ i))
  · exact Optimization.mem_polarCone_iff.mpr fun w hw ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (ProperCone.mem_nonnegOrthant_iff.mp hw i) (hy i)
  · rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simpa [mul_comm] using hComp i

/-- Classical logarithmic barrier $t \mapsto -\log t$ is $C^1$ on $(0, \infty)$. -/
theorem contDiffOn_neg_log : ContDiffOn ℝ 1 (fun t : ℝ ↦ -Real.log t) (Set.Ioi 0) :=
  (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht).neg

/-- Nonpositivity of the derivative of $t \mapsto -\log t$ on $(0, \infty)$. -/
theorem deriv_neg_log_nonpos {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ -Real.log s) t ≤ 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-t⁻¹) t := (Real.hasDerivAt_log ht.ne').neg
  rw [h.deriv]
  exact neg_nonpos.mpr (inv_nonneg.mpr ht.le)

namespace MixedIntegerNLP

/-- Barrier subproblem objective $\mathcal{B}_\mu(x) = f(x) + \mu \sum_{i=1}^m b(c_i(x))$. -/
noncomputable def barrierObj {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x + μ * ∑ i : Fin m, b (P.constr x i)

/-- Unapplied definition of `barrierObj`. -/
lemma barrierObj_def {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ) :
    P.barrierObj b μ = fun x ↦ P.obj x + μ * ∑ i : Fin m, b (P.constr x i) := by rfl

/-- Pointwise evaluation of `barrierObj`. -/
@[simp, grind =]
lemma barrierObj_apply {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.barrierObj b μ x = P.obj x + μ * ∑ i : Fin m, b (P.constr x i) := by rfl

/-- Dual multiplier estimate $y_i = \mu b'(c_i(x))$ induced by the barrier parameter $\mu$. -/
noncomputable def barrierMultiplier {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ μ * deriv b (P.constr x i)

/-- Unapplied definition of `barrierMultiplier`. -/
lemma barrierMultiplier_def {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ) :
    P.barrierMultiplier b μ =
      fun x ↦ WithLp.toLp 2 fun i ↦ μ * deriv b (P.constr x i) := by rfl

/-- Coordinatewise evaluation of `barrierMultiplier`. -/
@[simp, grind =]
lemma barrierMultiplier_apply {n m : ℕ} (P : MixedIntegerNLP n m) (b : ℝ → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    P.barrierMultiplier b μ x i = μ * deriv b (P.constr x i) := by
  rw [barrierMultiplier_def]

/-- `HasGradientAt` formula for `barrierObj` at strictly feasible points $c(x) > 0$. -/
theorem hasGradientAt_barrierObj {n m : ℕ} (P : MixedIntegerNLP n m) (hSmooth : P.IsSmooth)
    {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Set.Ioi 0)) (μ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hxPos : ∀ i, 0 < P.constr x i) :
    HasGradientAt (P.barrierObj b μ)
      (∇ P.obj x + (fderiv ℝ P.constr x).adjoint (P.barrierMultiplier b μ x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, barrierObj_def]
  have hObj := hasGradientAt_iff_hasFDerivAt.mp (hSmooth.differentiable_obj x).hasGradientAt
  let projCoord : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) i
  have hTerm : ∀ i : Fin m, HasFDerivAt (fun w ↦ b (P.constr w i))
      (deriv b (P.constr x i) • (projCoord i).comp (fderiv ℝ P.constr x)) x := fun i ↦ by
    have hbDiff : DifferentiableAt ℝ b (P.constr x i) :=
      (hb.contDiffAt (isOpen_Ioi.mem_nhds (hxPos i))).differentiableAt one_ne_zero
    have hcCoord : HasFDerivAt (fun w ↦ P.constr w i)
        ((projCoord i).comp (fderiv ℝ P.constr x)) x :=
      (projCoord i).hasFDerivAt.comp x (hSmooth.differentiable_constr x).hasFDerivAt
    exact hbDiff.hasDerivAt.comp_hasFDerivAt x hcCoord
  have hEqFn : (∑ i : Fin m, fun w : EuclideanSpace ℝ (Fin n) ↦ b (P.constr w i)) =
      fun w ↦ ∑ i : Fin m, b (P.constr w i) := by ext w; simp
  have hSum : HasFDerivAt (fun w ↦ ∑ i : Fin m, b (P.constr w i))
      (∑ i : Fin m, deriv b (P.constr x i) • (projCoord i).comp (fderiv ℝ P.constr x)) x :=
    hEqFn ▸ HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hTerm i
  have hScaled := hSum.const_mul μ
  have hLinEq : μ • (∑ i : Fin m,
        deriv b (P.constr x i) • (projCoord i).comp (fderiv ℝ P.constr x)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((fderiv ℝ P.constr x).adjoint (P.barrierMultiplier b μ x)) := by
    ext u
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, barrierMultiplier_apply,
      smul_eq_mul, Finset.mul_sum, projCoord, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact hObj.fun_add (hLinEq ▸ hScaled)

/-- Primal gradient identity $\nabla_x \mathcal{B}_\mu(x) = \nabla_x \mathcal{L}(x, y)$ where
$y = \mu b'(c(x))$ at strictly feasible points $c(x) > 0$. -/
theorem gradient_barrierObj_eq_lagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Set.Ioi 0)) (μ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hxPos : ∀ i, 0 < P.constr x i) :
    ∇ (P.barrierObj b μ) x =
      ∇ (fun w ↦ P.lagrangian w (P.barrierMultiplier b μ x)) x := by
  rw [(P.hasGradientAt_barrierObj hSmooth hb μ hxPos).gradient,
    P.gradient_lagrangian_primal hSmooth x (P.barrierMultiplier b μ x)]

end MixedIntegerNLP

/-- Infinite iterate trace generated by the abstract interior-point barrier method on
$\mathcal{C} = \mathbb{R}_+^m$. -/
structure IPTrace {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars) where
  /-- Scalar barrier function $b : \mathbb{R} \to \mathbb{R}$ evaluated on $(0, \infty)$. -/
  b : ℝ → ℝ
  /-- Barrier parameter contraction factor $\kappa_\mu \in (0, 1)$. -/
  κμ : ℝ
  /-- Primal iterate sequence $\{x^j\}$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Barrier dual multiplier sequence $\{y^j\}$. -/
  y : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Barrier parameter sequence $\{\mu_j\}$. -/
  μ : ℕ → ℝ
  /-- Subproblem criticality tolerance sequence $\{\varepsilon_j\}$. -/
  ε : ℕ → ℝ
  /-- Constraint-set specialization $\mathcal{C} = \mathbb{R}_+^m$. -/
  constrSet_eq :
    P.constrSet = (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))
  /-- $C^1$ regularity of `b` on $(0, \infty)$. -/
  contDiffOn_b : ContDiffOn ℝ 1 b (Set.Ioi 0)
  /-- Monotone nonincreasing barrier property $b'(t) \le 0$ for all $t > 0$. -/
  deriv_b_nonpos : ∀ t > 0, deriv b t ≤ 0
  /-- Positivity of initial barrier parameter. -/
  μ_zero_pos : 0 < μ 0
  /-- Positivity of initial criticality tolerance. -/
  ε_zero_pos : 0 < ε 0
  /-- Positivity of $\kappa_\mu$. -/
  κμ_pos : 0 < κμ
  /-- Strict contraction bound $\kappa_\mu < 1$. -/
  κμ_lt_one : κμ < 1
  /-- Strict interior feasibility $c_i(x^j) > 0$ at every outer iteration. -/
  constr_pos : ∀ j i, 0 < P.constr (x j) i
  /-- Approximate criticality of $x^j$ for $\mathcal{B}_{\mu_j}$ over `P.mixedIntSet`. -/
  x_isEpsCritical : ∀ j, IsEpsCritical N (P.barrierObj b (μ j)) P.mixedIntSet (ε j) (x j)
  /-- Barrier multiplier assignment $y_i^j = \mu_j b'(c_i(x^j))$. -/
  y_eq : ∀ j, y j = P.barrierMultiplier b (μ j) (x j)
  /-- Geometric barrier update $\mu_{j+1} = \kappa_\mu \mu_j$. -/
  μ_succ : ∀ j, μ (j + 1) = κμ * μ j
  /-- Nonnegativity of inner criticality tolerances. -/
  ε_nonneg : ∀ j, 0 ≤ ε j
  /-- Convergence of inner criticality tolerances to zero. -/
  tendsto_ε : Filter.Tendsto ε Filter.atTop (𝓝 0)

namespace IPTrace

variable {n m : ℕ} {P : MixedIntegerNLP n m} {N : PLNorm n P.intVars}

/-- Closed-form geometric formula $\mu_j = \kappa_\mu^j \mu_0$. -/
lemma μ_eq_pow_mul (T : IPTrace P N) (j : ℕ) : T.μ j = T.κμ ^ j * T.μ 0 := by
  induction j with
  | zero => simp
  | succ k ih => rw [T.μ_succ k, ih, pow_succ', mul_assoc]

/-- Positivity $\mu_j > 0$ at every outer iteration. -/
theorem μ_pos (T : IPTrace P N) (j : ℕ) : 0 < T.μ j := by
  rw [T.μ_eq_pow_mul j]; exact mul_pos (pow_pos T.κμ_pos j) T.μ_zero_pos

/-- Vanishing barrier parameter limit $\mu_j \to 0$. -/
theorem tendsto_μ (T : IPTrace P N) : Filter.Tendsto T.μ Filter.atTop (𝓝 0) := by
  rw [funext T.μ_eq_pow_mul]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one T.κμ_pos.le T.κμ_lt_one).mul_const (T.μ 0)

/-- Primal feasibility of every iterate `T.x j`. -/
theorem x_isFeasible (T : IPTrace P N) (j : ℕ) : P.IsFeasible (T.x j) := by
  rw [P.isFeasible_iff, T.constrSet_eq, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
  exact ⟨((isEpsCritical_iff _ _ _ _ _).mp (T.x_isEpsCritical j)).1,
    fun i ↦ (T.constr_pos j i).le⟩

/-- Coordinatewise nonpositivity $y_i^j \le 0$ of the barrier multipliers. -/
lemma y_coord_nonpos (T : IPTrace P N) (j : ℕ) (i : Fin m) : T.y j i ≤ 0 := by
  rw [T.y_eq j, P.barrierMultiplier_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (T.μ_pos j).le (T.deriv_b_nonpos _ (T.constr_pos j i))

/-- Under the standing MINLP assumptions, every accumulation point of `T.x` along a subsequence
`φ` is both feasible and AKKT-critical. -/
theorem isFeasible_and_isAKKTCritical (T : IPTrace P N) (hStd : P.IsStandardMINLP)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Filter.Tendsto (T.x ∘ φ) Filter.atTop (𝓝 xStar)) :
    P.IsFeasible xStar ∧ P.IsAKKTCritical N xStar := by
  classical
  have hSmooth := hStd.isSmooth
  have hInt := hStd.isIntegerBounded
  have hxMem : ∀ j, T.x j ∈ P.mixedIntSet := fun j ↦ (P.isFeasible_iff.mp (T.x_isFeasible j)).1
  have hcMem : ∀ j, P.constr (T.x j) ∈ P.constrSet :=
    fun j ↦ (P.isFeasible_iff.mp (T.x_isFeasible j)).2
  have hxStar : xStar ∈ P.mixedIntSet := P.isClosed_mixedIntSet.mem_of_tendsto hxLim
    (Filter.Eventually.of_forall fun k ↦ hxMem (φ k))
  have hConstrLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k))) Filter.atTop
      (𝓝 (P.constr xStar)) := (hSmooth.continuous_constr.tendsto xStar).comp hxLim
  have hcStar : P.constr xStar ∈ P.constrSet := P.isClosed_constrSet.mem_of_tendsto hConstrLim
    (Filter.Eventually.of_forall fun k ↦ hcMem (φ k))
  have hcStarNonneg : ∀ i, 0 ≤ P.constr xStar i :=
    ProperCone.mem_nonnegOrthant_iff.mp (SetLike.mem_coe.mp (T.constrSet_eq ▸ hcStar))
  refine ⟨P.isFeasible_iff.mpr ⟨hxStar, hcStar⟩, ?_⟩
  have hCritLag : ∀ j, ∃ Δ > 0,
      psiMeas N (fun w ↦ P.lagrangian w (T.y j)) P.mixedIntSet (T.x j) Δ ≤ T.ε j := fun j ↦ by
    obtain ⟨_, Δ, hΔPos, hPsi⟩ := (isEpsCritical_iff _ _ _ _ _).mp (T.x_isEpsCritical j)
    have hGrad : ∇ (P.barrierObj T.b (T.μ j)) (T.x j) =
        ∇ (fun w ↦ P.lagrangian w (T.y j)) (T.x j) := by
      rw [T.y_eq j]
      exact P.gradient_barrierObj_eq_lagrangian hSmooth T.contDiffOn_b (T.μ j) (T.constr_pos j)
    exact ⟨Δ, hΔPos, (psiMeas_congr_gradient N P.mixedIntSet Δ hGrad) ▸ hPsi⟩
  choose ΔSeq hΔPos hPsiLe using hCritLag
  let ΔTilde : ℕ → ℝ := fun k ↦ min (ΔSeq (φ k)) 1
  have hΔTildePos : ∀ k, 0 < ΔTilde k := fun k ↦ lt_min (hΔPos (φ k)) zero_lt_one
  let yTilde : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ if P.constr xStar i = 0 then T.y (φ k) i else 0
  let zTilde : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ if P.constr xStar i = 0 then 0 else P.constr (T.x (φ k)) i
  have hzTildeMem : ∀ k, zTilde k ∈ P.constrSet := fun k ↦ by
    rw [T.constrSet_eq, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]; intro i
    change 0 ≤ (if P.constr xStar i = 0 then (0 : ℝ) else P.constr (T.x (φ k)) i)
    split_ifs <;> [exact le_rfl; exact (T.constr_pos (φ k) i).le]
  have hyTildeCone : ∀ k, yTilde k ∈ Optimization.normalCone P.constrSet (zTilde k) := fun k ↦ by
    rw [T.constrSet_eq, mem_normalCone_nonnegOrthant_iff]
    refine ⟨ProperCone.mem_nonnegOrthant_iff.mp
      (SetLike.mem_coe.mp (T.constrSet_eq ▸ hzTildeMem k)), fun i ↦ ?_, fun i ↦ ?_⟩
    · change (if P.constr xStar i = 0 then T.y (φ k) i else 0) ≤ 0
      split_ifs <;> [exact T.y_coord_nonpos (φ k) i; exact le_rfl]
    · change (if P.constr xStar i = 0 then T.y (φ k) i else 0) *
        (if P.constr xStar i = 0 then 0 else P.constr (T.x (φ k)) i) = 0
      split_ifs <;> simp
  have hViolLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k)) - zTilde k)
      Filter.atTop (𝓝 0) := by
    refine tendsto_euclidean_of_forall_coord fun i ↦ ?_
    have hCoordLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k)) i) Filter.atTop
        (𝓝 (P.constr xStar i)) := ((PiLp.continuous_apply 2 _ i).tendsto _).comp hConstrLim
    by_cases hZero : P.constr xStar i = 0
    · simp only [PiLp.sub_apply, zTilde, hZero, ↓reduceIte, sub_zero, PiLp.zero_apply]
      simpa [hZero] using hCoordLim
    · simp only [PiLp.sub_apply, zTilde, hZero, ↓reduceIte, sub_self, PiLp.zero_apply]
      exact tendsto_const_nhds
  have hyDiffLim : Filter.Tendsto (fun k ↦ yTilde k - T.y (φ k)) Filter.atTop (𝓝 0) := by
    refine tendsto_euclidean_of_forall_coord fun i ↦ ?_
    by_cases hZero : P.constr xStar i = 0
    · simp only [PiLp.sub_apply, yTilde, hZero, ↓reduceIte, sub_self, PiLp.zero_apply]
      exact tendsto_const_nhds
    · have hcPosStar : 0 < P.constr xStar i := lt_of_le_of_ne (hcStarNonneg i) (Ne.symm hZero)
      have hCoordLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k)) i) Filter.atTop
          (𝓝 (P.constr xStar i)) := ((PiLp.continuous_apply 2 _ i).tendsto _).comp hConstrLim
      have hContDeriv : ContinuousAt (deriv T.b) (P.constr xStar i) :=
        (T.contDiffOn_b.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
          (isOpen_Ioi.mem_nhds hcPosStar)
      have hProdLim : Filter.Tendsto
          (fun k ↦ -(T.μ (φ k) * deriv T.b (P.constr (T.x (φ k)) i))) Filter.atTop (𝓝 0) := by
        simpa using ((T.tendsto_μ.comp hφ.tendsto_atTop).mul
          (hContDeriv.tendsto.comp hCoordLim)).neg
      exact hProdLim.congr fun k ↦ by simp [yTilde, hZero, T.y_eq (φ k)]
  have hPlConv : Filter.Tendsto (fun k ↦ N (T.x (φ k) - xStar)) Filter.atTop (𝓝 0) := by
    have hSub : Filter.Tendsto (fun k ↦ T.x (φ k) - xStar) Filter.atTop (𝓝 0) := by
      simpa using hxLim.sub_const xStar
    simpa only [Function.comp_def, N.map_zero] using
      ((continuous_plNorm N).tendsto (0 : EuclideanSpace ℝ (Fin n))).comp hSub
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun k ↦ N (T.x (φ k) - xStar)) hPlConv)
  let R := 1 + max B₀ 0
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (P.isCompact_mixedIntSet_inter_plBall hInt N xStar R).isBounded
  let D := max (2 * M) 0
  have hDiam : ∀ (k : ℕ), ∀ w ∈ P.mixedIntSet ∩ plBall N (T.x (φ k)) (ΔTilde k),
      ‖T.x (φ k) - w‖ ≤ D := fun k w hw ↦ by
    have hNkLe : N (T.x (φ k) - xStar) ≤ max B₀ 0 := by
      have hNorm := hB₀ (N (T.x (φ k) - xStar)) ⟨k, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (N.apply_nonneg _)] at hNorm
      exact hNorm.trans (le_max_left B₀ 0)
    have hxkIn : T.x (φ k) ∈ P.mixedIntSet ∩ plBall N xStar R :=
      ⟨hxMem (φ k), mem_plBall_iff.mpr (by linarith)⟩
    have hwIn : w ∈ P.mixedIntSet ∩ plBall N xStar R := by
      refine ⟨hw.1, mem_plBall_iff.mpr ?_⟩
      have hSplit : w - xStar = (w - T.x (φ k)) + (T.x (φ k) - xStar) := by abel
      calc
        N (w - xStar) = N ((w - T.x (φ k)) + (T.x (φ k) - xStar)) := by rw [hSplit]
        _ ≤ N (w - T.x (φ k)) + N (T.x (φ k) - xStar) := N.map_add_le_add _ _
        _ ≤ 1 + max B₀ 0 := add_le_add ((mem_plBall_iff.mp hw.2).trans (min_le_right _ _)) hNkLe
    exact ((norm_sub_le _ _).trans (by linarith [hM (T.x (φ k)) hxkIn, hM w hwIn])).trans
      (le_max_left _ _)
  have hAdjLim := tendsto_adjoint_seq ((hSmooth.continuous_fderiv_constr.tendsto xStar).comp hxLim)
  have hGradDiffLim : Filter.Tendsto
      (fun k ↦ ‖∇ (fun w ↦ P.lagrangian w (yTilde k)) (T.x (φ k)) -
        ∇ (fun w ↦ P.lagrangian w (T.y (φ k))) (T.x (φ k))‖)
      Filter.atTop (𝓝 0) := by
    have hVecLim : Filter.Tendsto
        (fun k ↦ (fderiv ℝ P.constr (T.x (φ k))).adjoint (yTilde k - T.y (φ k)))
        Filter.atTop (𝓝 0) := by simpa using tendsto_clm_apply_seq hAdjLim hyDiffLim
    have hNormLim := hVecLim.norm; rw [norm_zero] at hNormLim
    refine hNormLim.congr fun k ↦ ?_
    rw [P.gradient_lagrangian_primal hSmooth (T.x (φ k)) (yTilde k),
      P.gradient_lagrangian_primal hSmooth (T.x (φ k)) (T.y (φ k)),
      add_sub_add_left_eq_sub, ← map_sub]
  rw [P.isAKKTCritical_iff N xStar]
  refine ⟨hxStar, T.x ∘ φ, yTilde, zTilde, ΔTilde, fun k ↦ hxMem (φ k), hzTildeMem, hΔTildePos,
    hxLim, ?_, hyTildeCone, hViolLim⟩
  have hUpperLim : Filter.Tendsto
      (fun k ↦ T.ε (φ k) +
        ‖∇ (fun w ↦ P.lagrangian w (yTilde k)) (T.x (φ k)) -
          ∇ (fun w ↦ P.lagrangian w (T.y (φ k))) (T.x (φ k))‖ * D)
      Filter.atTop (𝓝 0) := by
    simpa using (T.tendsto_ε.comp hφ.tendsto_atTop).add (hGradDiffLim.mul_const D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperLim
    (fun k ↦ psiMeas_nonneg N _
      (P.isCompact_mixedIntSet_inter_plBall hInt N (T.x (φ k)) (ΔTilde k))
      (hxMem (φ k)) (hΔTildePos k).le)
    fun k ↦ ?_
  have hPert := psiMeas_le_add_norm_gradient_sub N
    (fun w ↦ P.lagrangian w (yTilde k)) (fun w ↦ P.lagrangian w (T.y (φ k)))
    (P.isCompact_mixedIntSet_inter_plBall hInt N (T.x (φ k)) (ΔTilde k))
    (hxMem (φ k)) (hΔTildePos k).le (hDiam k)
  have hMono := psiMeas_mono_delta N (fun w ↦ P.lagrangian w (T.y (φ k)))
    (hxMem (φ k)) (hΔTildePos k).le (min_le_left _ _)
    (P.isCompact_mixedIntSet_inter_plBall hInt N (T.x (φ k)) (ΔSeq (φ k)))
  exact hPert.trans (add_le_add (hMono.trans (hPsiLe (φ k))) le_rfl)

end IPTrace

/-! ### Intended-domain mixed-integer nonlinear joint non-vacuity witness -/

/-- Nonlinearly constrained mixed-integer problem minimizing $x_0^2 + x_1^2$ over $x_0 \in [0, 2]$
and $x_1 \in \{0, 1\}$ subject to $1 - x_0^2 \ge 0$. -/
noncomputable def jointWitnessMINLP : MixedIntegerNLP 2 1 where
  obj x := x 0 ^ 2 + x 1 ^ 2
  constr x := WithLp.toLp 2 ![1 - x 0 ^ 2]
  polySet := {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  intVars := {1}
  constrSet := (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1)))
  isConvexPolyhedron_polySet := by
    have h := ((isConvexPolyhedron_clm_le (-projFin2 0) 0).inter
      (isConvexPolyhedron_clm_le (projFin2 0) 2)).inter
      (isConvexPolyhedron_clm_le (-projFin2 1) 0) |>.inter
      (isConvexPolyhedron_clm_le (projFin2 1) 1)
    have hEq : {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} =
        {x | (-projFin2 0) x ≤ 0} ∩ {x | projFin2 0 x ≤ 2} ∩
          {x | (-projFin2 1) x ≤ 0} ∩ {x | projFin2 1 x ≤ 1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, projFin2, PiLp.proj_apply]
      exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨⟨by linarith, b⟩, by linarith⟩, d⟩,
        fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ ⟨by linarith, b, by linarith, d⟩⟩
    exact hEq ▸ h
  mixedIntSet_nonempty := ⟨0, ⟨by simp, by simp, by simp, by simp⟩,
    mem_mixedIntPoints_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩
  constrSet_nonempty := ⟨0, SetLike.mem_coe.mpr (ProperCone.nonnegOrthant (Fin 1)).zero_mem⟩
  isClosed_constrSet := (ProperCone.nonnegOrthant (Fin 1)).isClosed
  convex_constrSet := (ProperCone.nonnegOrthant (Fin 1)).convex

private lemma jointWitness_constr_eq :
    jointWitnessMINLP.constr =
      fun x ↦ (1 - projFin2 0 x ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext x i; fin_cases i; simp [jointWitnessMINLP, projFin2]

private lemma jointWitness_isSmooth : jointWitnessMINLP.IsSmooth := by
  rw [MixedIntegerNLP.isSmooth_iff]
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ projFin2 0 x ^ 2 + projFin2 1 x ^ 2)
    exact ((projFin2 0).contDiff.pow 2).add ((projFin2 1).contDiff.pow 2)
  · rw [jointWitness_constr_eq]
    exact (contDiff_const.sub ((projFin2 0).contDiff.pow 2)).smul contDiff_const

private lemma jointWitness_zero_mem_mixedIntSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ jointWitnessMINLP.mixedIntSet :=
  jointWitnessMINLP.mem_mixedIntSet_iff.mpr ⟨⟨by simp, by simp, by simp, by simp⟩,
    mem_mixedIntPoints_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩

private lemma jointWitness_constr_zero_mem :
    jointWitnessMINLP.constr 0 ∈ jointWitnessMINLP.constrSet := by
  change WithLp.toLp 2 ![1 - (0 : ℝ) ^ 2] ∈
    (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1)))
  rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i; simp

private lemma jointWitness_isStandardMINLP : jointWitnessMINLP.IsStandardMINLP := by
  rw [MixedIntegerNLP.isStandardMINLP_iff]
  refine ⟨?_, jointWitness_isSmooth, ?_⟩
  · rw [MixedIntegerNLP.isWellPosed_iff]
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [MixedIntegerNLP.mem_feasibleSet_iff, MixedIntegerNLP.isFeasible_iff]
      exact ⟨jointWitness_zero_mem_mixedIntSet, jointWitness_constr_zero_mem⟩
    · rintro _ ⟨x, _, rfl⟩; change 0 ≤ x 0 ^ 2 + x 1 ^ 2; positivity
  · rw [MixedIntegerNLP.isIntegerBounded_iff]
    intro i hi; rw [Set.mem_singleton_iff.mp hi]
    refine ⟨⟨0, fun a ⟨x, hx, hxa⟩ ↦ ?_⟩, ⟨1, fun a ⟨x, hx, hxa⟩ ↦ ?_⟩⟩
    · exact_mod_cast (hxa ▸ (jointWitnessMINLP.mem_mixedIntSet_iff.mp hx).1.2.2.1 : (0 : ℝ) ≤ a)
    · exact_mod_cast (hxa ▸ (jointWitnessMINLP.mem_mixedIntSet_iff.mp hx).1.2.2.2 : (a : ℝ) ≤ 1)

private lemma jointWitness_grad_obj_zero :
    ∇ jointWitnessMINLP.obj (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ projFin2 0 x ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [projFin2] using ((projFin2 0).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ projFin2 1 x ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [projFin2] using ((projFin2 1).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
  have hGrad : HasGradientAt jointWitnessMINLP.obj 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ projFin2 0 x ^ 2 + projFin2 1 x ^ 2) 0 0
    simpa using h0.fun_add h1
  exact hGrad.gradient

private lemma jointWitness_fderiv_constr_zero :
    fderiv ℝ jointWitnessMINLP.constr (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [jointWitness_constr_eq]
  have hSq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ projFin2 0 x ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [projFin2] using ((projFin2 0).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
  have hSub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - projFin2 0 x ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by simpa using hSq.const_sub (1 : ℝ)
  have hSmul : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 - projFin2 0 x ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    simpa using hSub.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  exact hSmul.fderiv

private lemma jointWitness_psiMeas_zero_of_grad_zero
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hGrad : ∇ φ 0 = 0) :
    psiMeas (plNormSup 2 jointWitnessMINLP.intVars) φ jointWitnessMINLP.mixedIntSet 0 1 = 0 := by
  rw [psiMeas_def, hGrad]
  have hImg : ((fun w ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), 0 - w⟫_ℝ) ''
      (jointWitnessMINLP.mixedIntSet ∩
        plBall (plNormSup 2 jointWitnessMINLP.intVars) 0 1)) = {0} := by
    simpa only [inner_zero_left] using
      (jointWitnessMINLP.mixedIntSet_inter_plBall_nonempty jointWitness_zero_mem_mixedIntSet
        (plNormSup 2 jointWitnessMINLP.intVars) zero_le_one).image_const (0 : ℝ)
  rw [hImg, csSup_singleton]

private lemma jointWitness_grad_augLagrangian_zero :
    ∇ (fun w ↦ jointWitnessMINLP.augLagrangian (1 / 2) w 0) 0 = 0 := by
  rw [jointWitnessMINLP.gradient_augLagrangian_primal jointWitness_isSmooth (by norm_num) 0 0,
    jointWitness_grad_obj_zero, jointWitness_fderiv_constr_zero]; simp

/-- Concrete `ALMTrace` on `jointWitnessMINLP` with `ε_j = 2^{-(j+1)}` and `η_j = 2^{-(j+1)}`. -/
noncomputable def jointWitnessALMTrace :
    ALMTrace jointWitnessMINLP (plNormSup 2 jointWitnessMINLP.intVars) where
  μBar := 1
  Ys := {0}
  κμ := 1 / 2
  θμ := 1 / 2
  x _ := 0
  yHat _ := 0
  z _ := jointWitnessMINLP.augSlack (1 / 2) 0 0
  v _ := jointWitnessMINLP.constr 0 - jointWitnessMINLP.augSlack (1 / 2) 0 0
  y _ := jointWitnessMINLP.augMultiplier (1 / 2) 0 0
  μ _ := 1 / 2
  ε j := (1 / 2 : ℝ) ^ (j + 1)
  η j := (1 / 2 : ℝ) ^ (j + 1)
  μBar_pos := zero_lt_one
  proxBounded_at_μBar := fun _ hμ _ yH _ ↦ bddBelow_augLagrangian_of_obj_nonneg jointWitnessMINLP
    (fun w ↦ by change 0 ≤ w 0 ^ 2 + w 1 ^ 2; positivity) hμ yH
  μ_zero_pos := by norm_num
  μ_zero_le := by norm_num
  ε_zero_pos := by norm_num
  η_zero_pos := by norm_num
  κμ_pos := by norm_num
  κμ_lt_one := by norm_num
  θμ_pos := by norm_num
  θμ_lt_one := by norm_num
  isBounded_Ys := Bornology.isBounded_singleton
  yHat_mem _ := Set.mem_singleton 0
  x_isEpsCritical _ := isEpsCritical_iff _ _ _ _ _ |>.mpr ⟨jointWitness_zero_mem_mixedIntSet, 1,
    zero_lt_one, by rw [jointWitness_psiMeas_zero_of_grad_zero
      jointWitness_grad_augLagrangian_zero]; positivity⟩
  z_eq _ := rfl
  v_eq _ := rfl
  y_eq _ := rfl
  μ_one_eq := rfl
  μ_succ_succ _ := by
    have hv0 : jointWitnessMINLP.constr 0 - jointWitnessMINLP.augSlack (1 / 2) 0 0 = 0 := by
      rw [MixedIntegerNLP.augSlack_apply, smul_zero, add_zero,
        Optimization.metricProj_eq_self jointWitness_constr_zero_mem, sub_self]
    exact ⟨fun _ ↦ rfl, fun hNot ↦ False.elim
      (hNot (by rw [hv0, norm_zero]; exact le_max_of_le_left (by positivity)))⟩
  ε_nonneg _ := by positivity
  η_nonneg _ := by positivity
  tendsto_η := tendsto_half_pow_succ

/-- Concrete `IPTrace` on `jointWitnessMINLP` with logarithmic barrier $b(t) = -\log t$. -/
noncomputable def jointWitnessIPTrace :
    IPTrace jointWitnessMINLP (plNormSup 2 jointWitnessMINLP.intVars) where
  b t := -Real.log t
  κμ := 1 / 2
  x _ := 0
  y j := jointWitnessMINLP.barrierMultiplier (fun t ↦ -Real.log t) ((1 / 2 : ℝ) ^ (j + 1)) 0
  μ j := (1 / 2 : ℝ) ^ (j + 1)
  ε j := (1 / 2 : ℝ) ^ (j + 1)
  constrSet_eq := rfl
  contDiffOn_b := contDiffOn_neg_log
  deriv_b_nonpos _ ht := deriv_neg_log_nonpos ht
  μ_zero_pos := by norm_num
  ε_zero_pos := by norm_num
  κμ_pos := by norm_num
  κμ_lt_one := by norm_num
  constr_pos _ i := by fin_cases i; simp [jointWitnessMINLP]
  x_isEpsCritical j := by
    have hcPos : ∀ i, 0 < jointWitnessMINLP.constr 0 i := fun i ↦ by
      fin_cases i; simp [jointWitnessMINLP]
    have hGrad0 : ∇ (jointWitnessMINLP.barrierObj (fun t ↦ -Real.log t)
        ((1 / 2 : ℝ) ^ (j + 1))) 0 = 0 := by
      rw [jointWitnessMINLP.gradient_barrierObj_eq_lagrangian jointWitness_isSmooth
        contDiffOn_neg_log _ hcPos,
        jointWitnessMINLP.gradient_lagrangian_primal jointWitness_isSmooth 0 _,
        jointWitness_grad_obj_zero, jointWitness_fderiv_constr_zero]; simp
    exact isEpsCritical_iff _ _ _ _ _ |>.mpr ⟨jointWitness_zero_mem_mixedIntSet, 1, zero_lt_one,
      by rw [jointWitness_psiMeas_zero_of_grad_zero hGrad0]; positivity⟩
  y_eq _ := rfl
  μ_succ _ := by ring
  ε_nonneg _ := by positivity
  tendsto_ε := tendsto_half_pow_succ

/-- Intended-domain joint non-vacuity witness: `jointWitnessMINLP` is a nonlinearly constrained
mixed-integer program with both continuous and integer variables, admits non-feasible points in
`mixedIntSet`, satisfies `IsStandardMINLP` and `IsProxBounded`, and simultaneously admits valid
augmented Lagrangian and logarithmic-barrier interior-point traces whose limit is feasible,
AKKT-critical, and critical for `feasibilityObj`. -/
theorem intended_domain_alm_ip_joint_witness :
    jointWitnessMINLP.IsStandardMINLP ∧
    jointWitnessMINLP.IsProxBounded {0} ∧
    (∃ xInfeas ∈ jointWitnessMINLP.mixedIntSet, ¬ jointWitnessMINLP.IsFeasible xInfeas) ∧
    jointWitnessMINLP.IsFeasible 0 ∧
    jointWitnessMINLP.IsAKKTCritical (plNormSup 2 jointWitnessMINLP.intVars) 0 ∧
    IsCriticalPoint (plNormSup 2 jointWitnessMINLP.intVars)
      jointWitnessMINLP.feasibilityObj jointWitnessMINLP.mixedIntSet 0 := by
  have hStd := jointWitness_isStandardMINLP
  have hInfeas : ∃ xInfeas ∈ jointWitnessMINLP.mixedIntSet,
      ¬ jointWitnessMINLP.IsFeasible xInfeas := by
    refine ⟨WithLp.toLp 2 ![2, 1], ?_, ?_⟩
    · rw [jointWitnessMINLP.mem_mixedIntSet_iff]
      refine ⟨by change 0 ≤ (2 : ℝ) ∧ _ ∧ _ ∧ _; norm_num,
        mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hi]; exact ⟨1, by simp⟩
    · rw [jointWitnessMINLP.isFeasible_iff]; rintro ⟨_, hc⟩
      have h0 := ProperCone.mem_nonnegOrthant_iff.mp (SetLike.mem_coe.mp hc) 0
      simp [jointWitnessMINLP] at h0
  have hIP := jointWitnessIPTrace.isFeasible_and_isAKKTCritical hStd strictMono_id
    tendsto_const_nhds
  have hALM := jointWitnessALMTrace.isAKKTCritical_of_isFeasible hStd tendsto_half_pow_succ
    strictMono_id tendsto_const_nhds hIP.1
  have hCritFeas := jointWitnessALMTrace.isCriticalPoint_feasibilityObj_of_uniformRadius hStd
    ⟨1, fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)⟩ strictMono_id tendsto_const_nhds
    ⟨1, zero_lt_one, fun k ↦ ⟨1, le_rfl, isEpsDeltaCritical_iff _ _ _ _ _ _ |>.mpr
      ⟨jointWitness_zero_mem_mixedIntSet, zero_lt_one, by
        change psiMeas _ (fun w ↦ jointWitnessMINLP.augLagrangian (1 / 2) w 0) _ 0 1 ≤
          (1 / 2 : ℝ) ^ (k + 1)
        rw [jointWitness_psiMeas_zero_of_grad_zero jointWitness_grad_augLagrangian_zero]
        positivity⟩⟩⟩
  exact ⟨hStd, jointWitnessALMTrace.isProxBounded, hInfeas, hIP.1, hALM, hCritFeas⟩

end Papers.arxiv_2406_12436
