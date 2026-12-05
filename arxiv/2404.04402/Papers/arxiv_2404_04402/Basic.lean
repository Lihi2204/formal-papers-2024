module

/- Source paper attribution (adapted work):
   Adapted from: Heinz H. Bauschke and Yuan Gao,
   "On a result by Baillon, Bruck, and Reich", arXiv:2404.04402 (2024-04-05),
   https://arxiv.org/abs/2404.04402. Copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0). Modifications:
   AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.InnerProductSpace.Contraction

/-!
# Foundations, Relaxed Operators, and Section 1 Results (`arxiv-2404.04402`)

This module formalizes Section 1 of Heinz H. Bauschke and Yuan Gao,
*"On a result by Baillon, Bruck, and Reich"* (`arXiv:2404.04402`, 2024-04-05):

- **Underrelaxation operators and iterations**: `relaxedOp R lam := krasnoselskiiAvg lam R`
  (`(1 - lam) x + lam R x`, equation `\label{e:Tlambda}`), `relaxedOpCLM` for continuous linear
  operators, `relaxedSeq` (`x_{n+1} = T_{\lambda_n, R} x_n`), and `relaxedSeq_const_eq_iterate`.
- **Linear nonexpansive operators**: `clmOfLinearNonexpansive` converting any linear `1`-Lipschitz
  map `R : X → X` on a real inner product space into `(R_op : X →L[ℝ] X)` with `‖R_op‖ ≤ 1`, and
  `fixProj` denoting `convexProjection (Function.fixedPoints R) x₀` (bridged to
  `((R_op : X →ₗ[ℝ] X).eqLocus 1).starProjection x₀`).
- **Fact (`\label{f:Reich}`)**: explicit counterexample (`not_reich_without_Icc`) showing that
  without `\lambda_n ∈ [0, 1]`, the condition `\sum (1 - \lambda_n)\lambda_n = +\infty` fails to
  preserve Fejér monotonicity (hence weak convergence in general); and the sharp repaired theorem
  (`reich_weak_convergence_repaired`) assuming `∀ n, lam n ∈ Set.Icc 0 1` and
  `¬ Summable (fun n ↦ (1 - lam n) * lam n)` (equivalently divergence to `+∞` of the partial sums
  of `(1 - lam n) * lam n`).
- **Fact (`\label{f:BBR}`)**: `baillon_bruck_reich_const`, strong convergence of constant-parameter
  averaged linear nonexpansive iterates `x_n → P_{Fix R} x₀`.

## Main declarations

- `relaxedOp`, `relaxedOp_def`, `relaxedOp_apply`, `relaxedOp_eq_krasnoselskiiAvg`,
  `relaxedOp_zero`, `relaxedOp_one`, `relaxedOp_eq_self_of_isFixedPt`,
  `relaxedOp_comm_of_isLinearMap`, `relaxedOp_sub_fixedPt_of_isLinearMap`
- `relaxedOpCLM`, `relaxedOpCLM_def`, `relaxedOpCLM_apply`, `relaxedOpCLM_eq_relaxedOp`,
  `relaxedOpCLM_comm`
- `relaxedSeq`, `relaxedSeq_def`, `relaxedSeq_zero`, `relaxedSeq_succ`,
  `relaxedSeq_const_eq_iterate`, `relaxedSeq_eq_krasnoselskiiMann`
- `clmOfLinearNonexpansive`, `clmOfLinearNonexpansive_apply`,
  `norm_clmOfLinearNonexpansive_le_one`, `fixProj`, `fixProj_def`,
  `fixProj_linear_eq_starProjection`
- `not_reich_without_Icc`, `reich_weak_convergence_repaired`
- `baillon_bruck_reich_const`, `baillon_bruck_reich_const_linear`

## Source correspondence

Anchored to `short.tex`:
- Equation (5): `relaxedOp`, `relaxedOpCLM`
- Fact 1.1: `not_reich_without_Icc`, `reich_weak_convergence_repaired`
- Fact 1.2: `baillon_bruck_reich_const`, `baillon_bruck_reich_const_linear`
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2404_04402

section RelaxedOperators

variable {X : Type*}

section ModuleOps

variable [AddCommGroup X] [Module ℝ X]

/-- The underrelaxation (averaged) operator `T_{lam, R} := (1 - lam) Id + lam R`
from `\label{e:Tlambda}`. -/
def relaxedOp (R : X → X) (lam : ℝ) : X → X :=
  krasnoselskiiAvg lam R

/-- Definitional equality for `relaxedOp`. -/
theorem relaxedOp_def (R : X → X) (lam : ℝ) :
    relaxedOp R lam = fun x ↦ (1 - lam) • x + lam • R x := rfl

/-- Pointwise evaluation formula for `relaxedOp`. -/
@[simp, grind =]
theorem relaxedOp_apply (R : X → X) (lam : ℝ) (x : X) :
    relaxedOp R lam x = (1 - lam) • x + lam • R x := rfl

/-- Compatibility with `krasnoselskiiAvg`. -/
theorem relaxedOp_eq_krasnoselskiiAvg (R : X → X) (lam : ℝ) :
    relaxedOp R lam = krasnoselskiiAvg lam R := rfl

/-- At parameter `0`, `relaxedOp R 0 = id`. -/
@[simp]
theorem relaxedOp_zero (R : X → X) : relaxedOp R 0 = id :=
  krasnoselskiiAvg_zero R

/-- At parameter `1`, `relaxedOp R 1 = R`. -/
@[simp]
theorem relaxedOp_one (R : X → X) : relaxedOp R 1 = R :=
  krasnoselskiiAvg_one R

/-- Nonhomogeneous relaxed iteration sequence `x_{n+1} = T_{lam n, R} x_n` starting from `x₀`. -/
def relaxedSeq (R : X → X) (lam : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => relaxedOp R (lam n) (relaxedSeq R lam x₀ n)

/-- Definitional equation for `relaxedSeq`. -/
theorem relaxedSeq_def (R : X → X) (lam : ℕ → ℝ) (x₀ : X) :
    ∀ n : ℕ, relaxedSeq R lam x₀ n =
      match n with
      | 0 => x₀
      | m + 1 => relaxedOp R (lam m) (relaxedSeq R lam x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term `relaxedSeq R lam x₀ 0 = x₀`. -/
@[simp, grind =]
theorem relaxedSeq_zero (R : X → X) (lam : ℕ → ℝ) (x₀ : X) :
    relaxedSeq R lam x₀ 0 = x₀ := rfl

/-- Recursive step `relaxedSeq R lam x₀ (n + 1) = relaxedOp R (lam n) (relaxedSeq R lam x₀ n)`. -/
@[simp, grind =]
theorem relaxedSeq_succ (R : X → X) (lam : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    relaxedSeq R lam x₀ (n + 1) = relaxedOp R (lam n) (relaxedSeq R lam x₀ n) := rfl

/-- Agreement of `relaxedSeq` with `krasnoselskiiMann`. -/
theorem relaxedSeq_eq_krasnoselskiiMann (R : X → X) (lam : ℕ → ℝ) (x₀ : X) :
    relaxedSeq R lam x₀ = krasnoselskiiMann R lam x₀ := by
  ext n
  induction n with
  | zero => rfl
  | succ k ih => rw [relaxedSeq_succ, krasnoselskiiMann_succ, ih, relaxedOp_apply]

/-- For a constant parameter `lam`, `relaxedSeq R (fun _ ↦ lam) x₀ n = (relaxedOp R lam)^[n] x₀`. -/
theorem relaxedSeq_const_eq_iterate (R : X → X) (lam : ℝ) (x₀ : X) (n : ℕ) :
    relaxedSeq R (fun _ ↦ lam) x₀ n = (relaxedOp R lam)^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [relaxedSeq_succ, ih, Function.iterate_succ_apply']

/-- Fixed points of `R` are fixed by `relaxedOp R lam`. -/
theorem relaxedOp_eq_self_of_isFixedPt {R : X → X} {y : X} (hy : y ∈ Function.fixedPoints R)
    (lam : ℝ) : relaxedOp R lam y = y :=
  (isFixedPt_krasnoselskiiAvg_of_isFixedPt hy lam).eq

/-- Any `T_{lam, R}` with linear `R` commutes with `T_{mu, R}` (`\label{l:1228}` abstractly). -/
theorem relaxedOp_comm_of_isLinearMap {R : X → X} (hRlin : IsLinearMap ℝ R) (lam mu : ℝ) :
    relaxedOp R lam ∘ relaxedOp R mu = relaxedOp R mu ∘ relaxedOp R lam := by
  ext x
  simp only [Function.comp_apply, relaxedOp_apply, hRlin.map_add, hRlin.map_smul]
  module

/-- For linear `R` and `y ∈ Fix R`, `relaxedOp R lam x - y = relaxedOp R lam (x - y)`. -/
theorem relaxedOp_sub_fixedPt_of_isLinearMap {R : X → X} (hRlin : IsLinearMap ℝ R) (lam : ℝ)
    {x y : X} (hy : y ∈ Function.fixedPoints R) :
    relaxedOp R lam x - y = relaxedOp R lam (x - y) := by
  have hRy : R y = y := hy
  simp only [relaxedOp_apply, hRlin.map_sub, hRy]
  module

end ModuleOps

section ContinuousLinearOps

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bundled continuous linear relaxation operator `(1 - lam) • 1 + lam • R`. -/
def relaxedOpCLM (R : X →L[ℝ] X) (lam : ℝ) : X →L[ℝ] X :=
  (1 - lam) • (1 : X →L[ℝ] X) + lam • R

/-- Definitional equality for `relaxedOpCLM`. -/
theorem relaxedOpCLM_def (R : X →L[ℝ] X) (lam : ℝ) :
    relaxedOpCLM R lam = (1 - lam) • (1 : X →L[ℝ] X) + lam • R := rfl

/-- Pointwise evaluation formula for `relaxedOpCLM`. -/
@[simp, grind =]
theorem relaxedOpCLM_apply (R : X →L[ℝ] X) (lam : ℝ) (x : X) :
    relaxedOpCLM R lam x = (1 - lam) • x + lam • R x := rfl

/-- Coercion equality `(relaxedOpCLM R lam : X → X) = relaxedOp R lam`. -/
@[simp]
theorem relaxedOpCLM_eq_relaxedOp (R : X →L[ℝ] X) (lam : ℝ) :
    (relaxedOpCLM R lam : X → X) = relaxedOp R lam := rfl

/-- Commutativity of `relaxedOpCLM R lam` and `relaxedOpCLM R mu` as continuous linear operators
(`\label{l:1228}`). -/
theorem relaxedOpCLM_comm (R : X →L[ℝ] X) (lam mu : ℝ) :
    (relaxedOpCLM R lam).comp (relaxedOpCLM R mu) =
      (relaxedOpCLM R mu).comp (relaxedOpCLM R lam) := by
  ext x
  exact congrFun (relaxedOp_comm_of_isLinearMap R.toLinearMap.isLinear lam mu) x

end ContinuousLinearOps

end RelaxedOperators

section FixedPointsStructure

/-- A `1`-Lipschitz map `R : X → X` on a normed additive commutative group has closed fixed-point
set. -/
theorem isClosed_fixedPoints_of_isNonexpansive {X : Type*} [NormedAddCommGroup X] {R : X → X}
    (hR : LipschitzWith 1 R) :
    IsClosed (Function.fixedPoints R) := by
  have hsub : Function.fixedPoints R = (fun x ↦ R x - x) ⁻¹' {0} := by
    ext x
    simp [Function.IsFixedPt, sub_eq_zero]
  rw [hsub]
  exact isClosed_singleton.preimage (hR.continuous.sub continuous_id)

/-- For a linear nonexpansive operator `R : X → X` on a real normed space,
`Function.fixedPoints R` is nonempty (contains `0`), closed, and convex. -/
theorem fixedPoints_nonempty_closed_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R) :
    (Function.fixedPoints R).Nonempty ∧ IsClosed (Function.fixedPoints R) ∧
      Convex ℝ (Function.fixedPoints R) := by
  refine ⟨⟨0, hRlin.map_zero⟩, isClosed_fixedPoints_of_isNonexpansive hR, ?_⟩
  intro x hx y hy a b _ _ _
  change R (a • x + b • y) = a • x + b • y
  have hx' : R x = x := hx
  have hy' : R y = y := hy
  rw [hRlin.map_add, hRlin.map_smul, hRlin.map_smul, hx', hy']

end FixedPointsStructure

section LinearNonexpansiveBridge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Upgrades a linear `1`-Lipschitz map `R : X → X` on a real inner product space into a
continuous linear operator `X →L[ℝ] X` with `‖clmOfLinearNonexpansive R hRlin hR‖ ≤ 1`. -/
noncomputable def clmOfLinearNonexpansive (R : X → X) (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) : X →L[ℝ] X :=
  (hRlin.mk' R).mkContinuous 1 fun x ↦ by
    have h0 : R 0 = 0 := hRlin.map_zero
    have hd := hR.dist_le_mul x 0
    simpa [h0, dist_zero_right, NNReal.coe_one, one_mul] using hd

/-- Pointwise agreement of `clmOfLinearNonexpansive` with `R`. -/
@[simp]
theorem clmOfLinearNonexpansive_apply (R : X → X) (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (x : X) :
    clmOfLinearNonexpansive R hRlin hR x = R x := rfl

/-- Operator norm bound `‖clmOfLinearNonexpansive R hRlin hR‖ ≤ 1`. -/
theorem norm_clmOfLinearNonexpansive_le_one (R : X → X) (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) : ‖clmOfLinearNonexpansive R hRlin hR‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The fixed-point projection `P_{Fix R}` onto `Function.fixedPoints R` in a real Hilbert space,
implemented via `convexProjection`. -/
noncomputable def fixProj [CompleteSpace X] (R : X → X) (x : X) : X :=
  convexProjection (Function.fixedPoints R) x

/-- Definitional equality for `fixProj`. -/
theorem fixProj_def [CompleteSpace X] (R : X → X) (x : X) :
    fixProj R x = convexProjection (Function.fixedPoints R) x := rfl

/-- For a continuous linear operator `R : X →L[ℝ] X`, `fixProj R x` equals
`((R : X →ₗ[ℝ] X).eqLocus 1).starProjection x`. -/
theorem fixProj_eq_starProjection [CompleteSpace X] (R : X →L[ℝ] X) (x : X) :
    have _ := hasOrthogonalProjection_eqLocus_one R
    fixProj R x = ((R : X →ₗ[ℝ] X).eqLocus 1).starProjection x := by
  have _ := hasOrthogonalProjection_eqLocus_one R
  rw [fixProj_def, fixedPoints_linearMap_eq_eqLocus R,
    convexProjection_submodule_eq_starProjection]

/-- For a linear `1`-Lipschitz map `R : X → X`, `fixProj R x` equals the orthogonal projection
onto the fixed-point subspace of `clmOfLinearNonexpansive R hRlin hR`. -/
theorem fixProj_linear_eq_starProjection [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (x : X) :
    have _ := hasOrthogonalProjection_eqLocus_one (clmOfLinearNonexpansive R hRlin hR)
    fixProj R x =
      ((clmOfLinearNonexpansive R hRlin hR : X →ₗ[ℝ] X).eqLocus 1).starProjection x := by
  have _ := hasOrthogonalProjection_eqLocus_one (clmOfLinearNonexpansive R hRlin hR)
  have hfix : Function.fixedPoints R =
      Function.fixedPoints (clmOfLinearNonexpansive R hRlin hR) := by
    ext z
    simp [Function.IsFixedPt]
  rw [fixProj_def, hfix]
  exact fixProj_eq_starProjection (clmOfLinearNonexpansive R hRlin hR) x

end LinearNonexpansiveBridge

section Section1Facts

/-- Counterexample on `ℝ` when the parameter-range condition `∀ n, lam n ∈ Set.Icc 0 1` is
omitted from Fact `\label{f:Reich}`: for the linear `1`-Lipschitz reflection `R x = -x`
(`(Function.fixedPoints R).Nonempty`), `x₀ = 1`, and `lam n = if n = 0 then 2 else 1 / 2`, the
partial sums `∑ n ∈ Finset.range N, (1 - lam n) * lam n` tend to `+∞`, yet `relaxedSeq R lam 1`
is not Fejér monotone with respect to `Function.fixedPoints R`. -/
theorem not_reich_without_Icc :
    ∃ (R : ℝ → ℝ) (lam : ℕ → ℝ) (x₀ : ℝ),
      LipschitzWith 1 R ∧ IsLinearMap ℝ R ∧ (Function.fixedPoints R).Nonempty ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 - lam n) * lam n) atTop atTop ∧
      ¬ Metric.IsFejerMonotone (Function.fixedPoints R) (relaxedSeq R lam x₀) := by
  let R : ℝ → ℝ := fun x ↦ -x
  let lam : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1 / 2
  refine ⟨R, lam, 1, lipschitzWith_one_neg_id, IsLinearMap.isLinearMap_neg,
    ⟨0, by simp [R, Function.IsFixedPt]⟩, ?_, ?_⟩
  · have hsum : ∀ N : ℕ, 1 ≤ N →
        ∑ n ∈ Finset.range N, (1 - lam n) * lam n = -2 + ((N : ℝ) - 1) / 4 := by
      intro N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
      induction k with
      | zero => simp [lam]; norm_num
      | succ m ih =>
        rw [Nat.add_right_comm]
        have hstep := ih (by omega)
        rw [Finset.sum_range_succ, hstep]
        have hlam : lam (m + 1) = 1 / 2 := by simp [lam]
        rw [hlam]
        push_cast
        ring
    have hev : ∀ᶠ N in atTop,
        ∑ n ∈ Finset.range N, (1 - lam n) * lam n = -2 + ((N : ℝ) - 1) / 4 :=
      eventually_atTop.mpr ⟨1, hsum⟩
    have hlin : Tendsto (fun N : ℕ ↦ -2 + ((N : ℝ) - 1) / 4) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
          (by norm_num : (0 : ℝ) < 4))
    exact hlin.congr' (hev.mono fun _ h ↦ h.symm)
  · intro hfejer
    have h0 : 0 ∈ Function.fixedPoints R := by simp [R, Function.IsFixedPt]
    have hstep := hfejer 0 h0 0
    have hx0 : relaxedSeq R lam 1 0 = 1 := rfl
    have hx1 : relaxedSeq R lam 1 1 = -3 := by
      rw [relaxedSeq_succ, hx0, relaxedOp_apply]
      have hlam0 : lam 0 = 2 := rfl
      rw [hlam0]
      norm_num [R]
    rw [hx0, hx1] at hstep
    norm_num at hstep

/-- For a sequence `μ : ℕ → ℝ` with `∀ n, μ n ∈ Set.Icc 0 1`, divergence of the partial sums
`∑ n ∈ Finset.range N, (1 - μ n) * μ n` to `+∞` is equivalent to
`¬ Summable (fun n ↦ μ n * (1 - μ n))`. -/
theorem tendsto_sum_atTop_iff_not_summable_of_Icc {μ : ℕ → ℝ}
    (hμ : ∀ n, μ n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 - μ n) * μ n) atTop atTop ↔
      ¬ Summable (fun n ↦ μ n * (1 - μ n)) := by
  have hnonneg : ∀ n, 0 ≤ μ n * (1 - μ n) :=
    fun n ↦ mul_nonneg (hμ n).1 (sub_nonneg.mpr (hμ n).2)
  have heq : (fun N ↦ ∑ n ∈ Finset.range N, (1 - μ n) * μ n) =
      fun N ↦ ∑ n ∈ Finset.range N, μ n * (1 - μ n) := by
    ext N
    refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [heq, summable_iff_not_tendsto_nat_atTop_of_nonneg hnonneg]
  exact not_not.symm

/-- **Fact (`\label{f:Reich}`, sharp repaired form)**: if `X` is a real Hilbert space, `R : X → X`
is nonexpansive (`LipschitzWith 1 R`) with `(Function.fixedPoints R).Nonempty`,
`lam : ℕ → ℝ` satisfies `∀ n, lam n ∈ Set.Icc 0 1` and
`Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 - lam n) * lam n) atTop atTop`, and `x₀ : X`, then
`x := relaxedSeq R lam x₀` converges weakly to a point `x_star ∈ Function.fixedPoints R`,
`x n - R (x n) → 0`, and `x` is Fejér monotone with respect to `Function.fixedPoints R`. -/
theorem reich_weak_convergence_repaired {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R : X → X} (hR : LipschitzWith 1 R)
    (hfix : (Function.fixedPoints R).Nonempty) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 - lam n) * lam n) atTop atTop) (x₀ : X) :
    (∃ x_star ∈ Function.fixedPoints R,
      Tendsto (fun n ↦ toWeakSpace ℝ X (relaxedSeq R lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ X x_star))) ∧
    Tendsto (fun n ↦ relaxedSeq R lam x₀ n - R (relaxedSeq R lam x₀ n)) atTop (𝓝 0) ∧
    Metric.IsFejerMonotone (Function.fixedPoints R) (relaxedSeq R lam x₀) := by
  have hnot : ¬ Summable (fun n ↦ lam n * (1 - lam n)) :=
    (tendsto_sum_atTop_iff_not_summable_of_Icc hlam).mp hdiv
  obtain ⟨hfejer, hres, x_star, ⟨hx_mem, hweak⟩, -⟩ :=
    reich_krasnoselskiiMann_weak hR hfix hlam hnot x₀
  rw [← relaxedSeq_eq_krasnoselskiiMann] at hfejer hres hweak
  exact ⟨⟨x_star, hx_mem, hweak⟩, hres, hfejer⟩

/-- In a real Hilbert space `X`, if `R : X →L[ℝ] X` satisfies `‖R‖ ≤ 1` and `lam ∈ Set.Ioo 0 1`,
then for any `x₀ : X`, `relaxedSeq R (fun _ ↦ lam) x₀` converges strongly to `fixProj R x₀`
(`\label{f:BBR}`). -/
theorem baillon_bruck_reich_const {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R : X →L[ℝ] X} (hR : ‖R‖ ≤ 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x₀ : X) :
    Tendsto (relaxedSeq R (fun _ ↦ lam) x₀) atTop (𝓝 (fixProj R x₀)) := by
  have hcongr : relaxedSeq R (fun _ ↦ lam) x₀ = fun n ↦ (krasnoselskiiAvg lam R)^[n] x₀ := by
    ext n
    rw [relaxedSeq_const_eq_iterate, relaxedOp_eq_krasnoselskiiAvg]
  rw [hcongr, fixProj_eq_starProjection R x₀]
  exact baillon_bruck_reich_tendsto_krasnoselskiiAvg hR hlam x₀

/-- In a real Hilbert space `X`, for linear nonexpansive `R : X → X` (`IsLinearMap ℝ R` and
`LipschitzWith 1 R`) and `lam ∈ Set.Ioo 0 1`, `relaxedSeq R (fun _ ↦ lam) x₀` converges strongly
to `fixProj R x₀` for any `x₀ : X` (`\label{f:BBR}`). -/
theorem baillon_bruck_reich_const_linear {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x₀ : X) :
    Tendsto (relaxedSeq R (fun _ ↦ lam) x₀) atTop (𝓝 (fixProj R x₀)) := by
  let Rop := clmOfLinearNonexpansive R hRlin hR
  have hRop : ‖Rop‖ ≤ 1 := norm_clmOfLinearNonexpansive_le_one R hRlin hR
  have hlim := baillon_bruck_reich_const hRop hlam x₀
  have hseq : relaxedSeq Rop (fun _ ↦ lam) x₀ = relaxedSeq R (fun _ ↦ lam) x₀ := by
    ext n
    induction n with
    | zero => rfl
    | succ k ih => simp [relaxedSeq_succ, relaxedOp_apply, ih, Rop]
  have hproj : fixProj Rop x₀ = fixProj R x₀ := by
    rw [fixProj_eq_starProjection Rop x₀, ← fixProj_linear_eq_starProjection hRlin hR x₀]
  rwa [hseq, hproj] at hlim

end Section1Facts

end Papers.arxiv_2404_04402
