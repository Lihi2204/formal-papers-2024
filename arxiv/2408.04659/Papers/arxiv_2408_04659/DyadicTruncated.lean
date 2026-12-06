module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A Mailybaev, "RG approach to the
   inviscid limit for shell models of turbulence", arXiv:2408.04659,
   https://arxiv.org/abs/2408.04659v2, DOI: https://doi.org/10.1088/1361-6544/adf407. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_04659.DyadicBasic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Truncated Eddy-Viscosity Regularizations, Global Well-Posedness, and RG Recursion

This module formalizes under standard Lean axioms the concrete truncated eddy-viscosity
canonical regularizations $\Phi^{(N, J)}$ of the Desnyansky--Novikov dyadic shell model of
turbulence, their telescoping energy-flux cancellation and global initial-boundary value problem
well-posedness on $[0, \infty)$, their canonical symmetry and exact renormalization group (RG)
recursion $\Phi^{(N+1, J)} = \mathcal{R}[\Phi^{(N, J)}]$, and the regular and rough benchmark
initial-boundary data from Alexei A. Mailybaev, *RG approach to the inviscid limit for shell
models of turbulence* (`arXiv:2408.04659`).

For cutoff level $N \ge 0$ and dissipation buffer $J \ge 0$, the finite-dimensional truncated
shell state lives on `EuclideanSpace ℝ (Fin (N + J))` (`0`-indexed shells $0, \ldots, N + J - 1$
representing positive shell numbers $n = 1, \ldots, N + J$), with sharp ultraviolet cutoff
$u_n(t) = 0$ for $n > N + J$ and $t > 0$.

## Main declarations

* **Truncated eddy-viscosity system and telescoping energy cancellation**:
  `truncPrev`, `truncNext`, `truncatedDyadicVecField`, `truncatedDyadicVecField_smul`,
  `sum_wavenumber_mul_truncCoupling`, `inner_truncatedDyadicVecField_of_eq_zero`,
  `inner_truncatedDyadicVecField_eq`, `inner_truncatedDyadicVecField_eq_boundary_sub_dissip`,
  `inner_truncatedDyadicVecField_le_sum`, `inner_truncatedDyadicVecField_le`,
  `hasDerivWithinAt_norm_truncatedDyadic`, `norm_deriv_truncatedDyadic_le`,
  `norm_le_add_integral_of_truncatedDyadicSol_Icc`.
* **Local Lipschitzness, global well-posedness on `[0, ∞)`, and `truncatedFlowMap`**:
  `truncBallLipConst`, `norm_truncatedDyadicVecField_sub_le`, `eqOn_truncatedDyadicODESol_Icc`,
  `existsUnique_truncatedDyadicODESol`, `truncProj`, `extendFinZero`, `truncatedODESol`,
  `truncatedFlowMap`, `dyadicTruncatedFlowMap`, `hasFiniteShellEnergy_truncatedFlowMap`.
* **Time-scale invariance, `$N$-level` property, renormalizability, and exact RG recursion**:
  `isTimeScaleInvariant_truncatedFlowMap`, `isNLevelRegularization_truncatedFlowMap`,
  `isRenormalizable_truncatedFlowMap`, `truncatedFlowMap_succ_eq_rgOp`,
  `isInfinitelyRenormalizable_truncatedFlowMap`, `isCanonicalRegularization_truncatedFlowMap`,
  `rgIter_truncatedFlowMap`.
* **Benchmark initial and boundary data and intended-domain non-vacuity**:
  `dyadicIC1`, `dyadicIC2`, `dyadicSimBC`, `hasFiniteShellEnergy_dyadicIC1`,
  `hasFiniteShellEnergy_dyadicIC2`, `contDiff_dyadicSimBC`, `continuousOn_dyadicSimBC`,
  `dyadicTruncated_sim_nonvacuity`, `dyadicTruncated_sim_models_123`.

## Source correspondence

* Section 3, Eqs. (3.8)--(3.9):
  `truncatedDyadicVecField`, `truncatedFlowMap`, `dyadicTruncatedFlowMap`,
  `isTimeScaleInvariant_truncatedFlowMap`, `isNLevelRegularization_truncatedFlowMap`,
  `truncatedFlowMap_succ_eq_rgOp`, and `isCanonicalRegularization_truncatedFlowMap`.
* Section 4, Eqs. (4.9)--(4.10):
  `dyadicIC1`, `dyadicIC2`, `dyadicSimBC`, `hasFiniteShellEnergy_dyadicIC1`,
  `hasFiniteShellEnergy_dyadicIC2`, `contDiff_dyadicSimBC`, and `dyadicTruncated_sim_nonvacuity`.
* Appendix (Section 9.1), Eqs. (9.1)--(9.4):
  `sum_wavenumber_mul_truncCoupling`, `inner_truncatedDyadicVecField_eq`,
  `inner_truncatedDyadicVecField_le`, `hasDerivWithinAt_norm_truncatedDyadic`,
  `norm_deriv_truncatedDyadic_le`, `norm_le_add_integral_of_truncatedDyadicSol_Icc`, and
  `existsUnique_truncatedDyadicODESol`.
* Appendix (Section 9.2):
  `isRenormalizable_truncatedFlowMap`, `truncatedFlowMap_succ_eq_rgOp`,
  `isCanonicalRegularization_truncatedFlowMap`, and `rgIter_truncatedFlowMap`.

## Formalization Notes

`truncatedFlowMap` and `dyadicTruncatedFlowMap` construct `ShellFlowMap` instances restricted to
finite-energy initial sequences `HasFiniteShellEnergy a` ($\ell^2$) and $C^1$ boundary functions
`ContDiffOn ℝ 1 b (Ici 0)`, matching Sections 2--3 and Appendix (Sections 9.1--9.2) of the source
paper.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set WithLp
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2408_04659

/-! ## Truncated Eddy-Viscosity System and Finite-Shell Neighbour Operators -/

/-- Predecessor shell value $u_{(i+1)-1}$ for a finite shell vector `x : EuclideanSpace ℝ (Fin M)`
with boundary value `b₀`: equal to `b₀` at shell `i.1 = 0` ($n = 1$) and `x ⟨i.1 - 1, _⟩` at
higher shells `i.1 ≥ 1`. -/
@[expose] def truncPrev {M : ℕ} (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) : ℝ :=
  if i.1 = 0 then b₀ else x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩

theorem truncPrev_def {M : ℕ} (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    truncPrev b₀ x i =
      if i.1 = 0 then b₀ else x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ := rfl

@[simp, grind =]
theorem truncPrev_zero {M : ℕ} (hM : 0 < M) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    truncPrev b₀ x ⟨0, hM⟩ = b₀ :=
  ite_eq_left rfl

@[simp, grind =]
theorem truncPrev_succ {M m : ℕ} (hm : m + 1 < M) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    truncPrev b₀ x ⟨m + 1, hm⟩ = x ⟨m, Nat.lt_of_succ_lt hm⟩ :=
  ite_eq_right (Nat.succ_ne_zero m)

@[simp]
theorem truncPrev_smul {M : ℕ} (α b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    truncPrev (α * b₀) (α • x) i = α * truncPrev b₀ x i := by
  rcases i with ⟨_ | m, hm⟩ <;> simp

/-- Successor shell value $u_{(i+1)+1}$ for a finite shell vector `x : EuclideanSpace ℝ (Fin M)`
under the sharp ultraviolet cutoff $u_n = 0$ for $n > M$: equal to `x ⟨i.1 + 1, _⟩` when
`i.1 + 1 < M` and `0` at the top shell `i.1 + 1 = M`. -/
@[expose] def truncNext {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) : ℝ :=
  if h : i.1 + 1 < M then x ⟨i.1 + 1, h⟩ else 0

theorem truncNext_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    truncNext x i = if h : i.1 + 1 < M then x ⟨i.1 + 1, h⟩ else 0 := rfl

@[simp, grind =]
theorem truncNext_of_lt {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) {i : Fin M} (h : i.1 + 1 < M) :
    truncNext x i = x ⟨i.1 + 1, h⟩ := dite_eq_left h

@[simp, grind =]
theorem truncNext_of_not_lt {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) {i : Fin M}
    (h : ¬ i.1 + 1 < M) : truncNext x i = 0 := dite_eq_right h

@[simp]
theorem truncNext_smul {M : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    truncNext (α • x) i = α * truncNext x i := by
  by_cases h : i.1 + 1 < M <;> simp [h]

/-- Truncated eddy-viscosity shell-model vector field on `EuclideanSpace ℝ (Fin (N + J))` with
ideal Desnyansky--Novikov coupling at shells `0 ≤ i.1 < N` ($n = 1, \ldots, N$), quadratic
eddy-viscosity damping `- |u_n| u_n` at buffer shells `N ≤ i.1 < N + J`
($n = N + 1, \ldots, N + J$), and sharp ultraviolet cutoff $u_n = 0$ for $n > N + J$. -/
@[expose] noncomputable def truncatedDyadicVecField (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) : EuclideanSpace ℝ (Fin (N + J)) :=
  toLp 2 fun i : Fin (N + J) ↦
    let f_i := dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i)
    wavenumber lam i.1 * (if i.1 < N then f_i else f_i - |x i| * x i)

theorem truncatedDyadicVecField_def (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    truncatedDyadicVecField lam N J b₀ x =
      toLp 2 fun i : Fin (N + J) ↦
        let f_i := dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i)
        wavenumber lam i.1 * (if i.1 < N then f_i else f_i - |x i| * x i) := rfl

@[simp, grind =]
theorem truncatedDyadicVecField_apply (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) (i : Fin (N + J)) :
    truncatedDyadicVecField lam N J b₀ x i =
      wavenumber lam i.1 *
        (if i.1 < N then dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i)
          else dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) - |x i| * x i) := rfl

theorem truncatedDyadicVecField_apply_of_lt (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) {i : Fin (N + J)} (hi : i.1 < N) :
    truncatedDyadicVecField lam N J b₀ x i =
      wavenumber lam i.1 * dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) := by
  rw [truncatedDyadicVecField_apply, ite_eq_left hi]

theorem truncatedDyadicVecField_apply_of_ge (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) {i : Fin (N + J)} (hi : N ≤ i.1) :
    truncatedDyadicVecField lam N J b₀ x i =
      wavenumber lam i.1 *
        (dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) - |x i| * x i) := by
  rw [truncatedDyadicVecField_apply, ite_eq_right (not_lt.mpr hi)]

/-- Quadratic homogeneity of `truncatedDyadicVecField` under nonnegative amplitude rescaling
`α ≥ 0`. -/
theorem truncatedDyadicVecField_smul (lam : ℝ) (N J : ℕ) {α : ℝ} (hα : 0 ≤ α) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    truncatedDyadicVecField lam N J (α * b₀) (α • x) =
      α ^ 2 • truncatedDyadicVecField lam N J b₀ x := by
  ext i
  simp only [truncatedDyadicVecField_apply, truncPrev_smul, truncNext_smul, PiLp.smul_apply,
    smul_eq_mul, dyadicCoupling_smul, abs_mul, abs_of_nonneg hα]
  split_ifs <;> ring

/-- Extension of a finite shell vector `x : EuclideanSpace ℝ (Fin M)` by zero to `ℕ → ℝ`. -/
@[expose] def extendFinZero {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) : ℕ → ℝ :=
  fun k ↦ if hk : k < M then x ⟨k, hk⟩ else 0

theorem extendFinZero_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    extendFinZero x k = if hk : k < M then x ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
theorem extendFinZero_of_lt {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : k < M) :
    extendFinZero x k = x ⟨k, hk⟩ := dite_eq_left hk

@[simp, grind =]
theorem extendFinZero_of_ge {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : M ≤ k) :
    extendFinZero x k = 0 := dite_eq_right (not_lt.mpr hk)

theorem extendFinZero_fin {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    extendFinZero x i.1 = x i := extendFinZero_of_lt x i.2

/-- Projection of an infinite shell sequence `a : ℕ → ℝ` onto `EuclideanSpace ℝ (Fin (N + J))`. -/
@[expose] noncomputable def truncProj (N J : ℕ) (a : ℕ → ℝ) : EuclideanSpace ℝ (Fin (N + J)) :=
  toLp 2 fun i : Fin (N + J) ↦ a i.1

theorem truncProj_def (N J : ℕ) (a : ℕ → ℝ) :
    truncProj N J a = toLp 2 fun i : Fin (N + J) ↦ a i.1 := rfl

@[simp, grind =]
theorem truncProj_apply (N J : ℕ) (a : ℕ → ℝ) (i : Fin (N + J)) : truncProj N J a i = a i.1 := rfl

@[simp]
theorem truncProj_extendFinZero (N J : ℕ) (x : EuclideanSpace ℝ (Fin (N + J))) :
    truncProj N J (extendFinZero x) = x := by ext i; simp

@[simp]
theorem truncProj_smul (N J : ℕ) (α : ℝ) (a : ℕ → ℝ) :
    truncProj N J (α • a) = α • truncProj N J a := by ext i; simp

private lemma shellPrev_extendFinZero {M : ℕ} (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    shellPrev b₀ (extendFinZero x) i.1 = truncPrev b₀ x i := by
  rcases i with ⟨_ | m, hm⟩
  · simp
  · simp [extendFinZero_of_lt x (Nat.lt_of_succ_lt hm)]

private lemma extendFinZero_succ_eq_truncNext {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    extendFinZero x (i.1 + 1) = truncNext x i := rfl

/-! ## Telescoping Energy Cancellation and Global A Priori Norm Bound -/

private lemma sum_range_wavenumber_mul_coupling (lam b₀ : ℝ) (u : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      wavenumber lam k * u k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1))) =
      wavenumber lam 0 * b₀ ^ 2 * u 0 - wavenumber lam (m + 1) * (u m) ^ 2 * u (m + 1) := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, shellPrev_zero, dyadicCoupling_def,
      zero_add, wavenumber_succ]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, shellPrev_succ, dyadicCoupling_def, wavenumber_succ lam (m + 1)]
    ring

/-- **Telescoping coupling identity**: for `0 < N + J`, summing `k_{i+1} x_i f_i` across all
`N + J` active shells cancels every inter-shell transfer pair via $k_{m+1} = \lambda k_m$ and
leaves solely the boundary energy injection $k_1 b_0^2 x_1$. -/
theorem sum_wavenumber_mul_truncCoupling (lam b₀ : ℝ) {N J : ℕ} (hNJ : 0 < N + J)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    (∑ i : Fin (N + J),
      wavenumber lam i.1 * x i *
        dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i)) =
      wavenumber lam 0 * b₀ ^ 2 * x ⟨0, hNJ⟩ := by
  have hterm : ∀ i : Fin (N + J),
      wavenumber lam i.1 * x i * dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) =
        wavenumber lam i.1 * extendFinZero x i.1 *
          dyadicCoupling lam (shellPrev b₀ (extendFinZero x) i.1) (extendFinZero x i.1)
            (extendFinZero x (i.1 + 1)) := fun i ↦ by
    rw [shellPrev_extendFinZero, extendFinZero_succ_eq_truncNext, extendFinZero_fin]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ wavenumber lam k * extendFinZero x k *
    dyadicCoupling lam (shellPrev b₀ (extendFinZero x) k) (extendFinZero x k)
      (extendFinZero x (k + 1)))]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNJ.ne'
  have hm' : m + 1 = N + J := hm.symm
  have hsum := sum_range_wavenumber_mul_coupling lam b₀ (extendFinZero x) m
  rw [hm'] at hsum
  rw [hsum, extendFinZero_of_lt x hNJ, extendFinZero_of_ge x (le_rfl : N + J ≤ N + J),
    mul_zero, sub_zero]

/-- When `N + J = 0`, the Euclidean inner product with `truncatedDyadicVecField` vanishes. -/
theorem inner_truncatedDyadicVecField_of_eq_zero (lam : ℝ) {N J : ℕ} (hNJ : N + J = 0)
    (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin (N + J))) :
    ⟪x, truncatedDyadicVecField lam N J b₀ x⟫ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)

/-- **Exact inner-product / energy-rate decomposition**: the inner product
`⟪x, truncatedDyadicVecField lam N J b₀ x⟫` equals the total inviscid coupling flux minus the
cubic eddy-viscosity dissipation across shells `N ≤ i.1 < N + J`. -/
theorem inner_truncatedDyadicVecField_eq (lam : ℝ) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    ⟪x, truncatedDyadicVecField lam N J b₀ x⟫ =
      (∑ i : Fin (N + J),
        wavenumber lam i.1 * x i *
          dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i)) -
      ∑ i : Fin (N + J) with N ≤ i.1, wavenumber lam i.1 * |x i| ^ 3 := by
  rw [PiLp.inner_apply, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, truncatedDyadicVecField_apply]
  by_cases hi : i.1 < N
  · rw [ite_eq_left hi, ite_eq_right (not_le.mpr hi)]; ring
  · rw [ite_eq_right hi, ite_eq_left (not_lt.mp hi)]
    have hcube : x i * (|x i| * x i) = |x i| ^ 3 := by
      calc x i * (|x i| * x i) = |x i| * (x i) ^ 2 := by ring
        _ = |x i| * |x i| ^ 2 := by rw [sq_abs]
        _ = |x i| ^ 3 := by ring
    linarith [congr_arg (wavenumber lam i.1 * ·) hcube]

/-- **Exact boundary-flux minus dissipation identity** for `0 < N + J`. -/
theorem inner_truncatedDyadicVecField_eq_boundary_sub_dissip (lam : ℝ) {N J : ℕ}
    (hNJ : 0 < N + J) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin (N + J))) :
    ⟪x, truncatedDyadicVecField lam N J b₀ x⟫ =
      wavenumber lam 0 * b₀ ^ 2 * x ⟨0, hNJ⟩ -
        ∑ i : Fin (N + J) with N ≤ i.1, wavenumber lam i.1 * |x i| ^ 3 := by
  rw [inner_truncatedDyadicVecField_eq, sum_wavenumber_mul_truncCoupling lam b₀ hNJ x]

/-- Dropping the nonnegative cubic dissipative terms (`0 < lam`) bounds the inner product by the
inviscid coupling sum. -/
theorem inner_truncatedDyadicVecField_le_sum {lam : ℝ} (hlam : 0 < lam) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    ⟪x, truncatedDyadicVecField lam N J b₀ x⟫ ≤
      ∑ i : Fin (N + J),
        wavenumber lam i.1 * x i *
          dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) := by
  rw [inner_truncatedDyadicVecField_eq]
  have hdiss : 0 ≤ ∑ i : Fin (N + J) with N ≤ i.1, wavenumber lam i.1 * |x i| ^ 3 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (wavenumber_pos hlam i.1).le (pow_nonneg (abs_nonneg _) 3)
  linarith

/-- **Pointwise energy-input bound**: for `0 < lam` and all `N, J`,
`⟪x, truncatedDyadicVecField lam N J b₀ x⟫ ≤ k_1 b_0^2 ‖x‖`. -/
theorem inner_truncatedDyadicVecField_le {lam : ℝ} (hlam : 0 < lam) (N J : ℕ) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + J))) :
    ⟪x, truncatedDyadicVecField lam N J b₀ x⟫ ≤ wavenumber lam 0 * b₀ ^ 2 * ‖x‖ := by
  rcases Nat.eq_zero_or_pos (N + J) with hzero | hpos
  · rw [inner_truncatedDyadicVecField_of_eq_zero lam hzero b₀ x]
    exact mul_nonneg (mul_nonneg (wavenumber_pos hlam 0).le (sq_nonneg b₀)) (norm_nonneg x)
  · refine (inner_truncatedDyadicVecField_le_sum hlam N J b₀ x).trans ?_
    rw [sum_wavenumber_mul_truncCoupling lam b₀ hpos x]
    have hx0 : x ⟨0, hpos⟩ ≤ ‖x‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, hpos⟩)
    exact mul_le_mul_of_nonneg_left hx0 (mul_nonneg (wavenumber_pos hlam 0).le (sq_nonneg b₀))

/-- Along any curve `x` on `Icc 0 T` solving the truncated dyadic ODE at `t` with `x t ≠ 0`, the
Euclidean norm `s ↦ ‖x s‖` has derivative
`⟪x t, truncatedDyadicVecField lam N J (b t) (x t)⟫ / ‖x t‖` within `Icc 0 T` at `t`. -/
theorem hasDerivWithinAt_norm_truncatedDyadic {lam : ℝ} {N J : ℕ} {b : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (N + J))} {T t : ℝ} (hx_ne : x t ≠ 0)
    (hd : HasDerivWithinAt x (truncatedDyadicVecField lam N J (b t) (x t)) (Icc 0 T) t) :
    HasDerivWithinAt (fun s ↦ ‖x s‖)
      (⟪x t, truncatedDyadicVecField lam N J (b t) (x t)⟫ / ‖x t‖) (Icc 0 T) t := by
  refine ((TauCeti.hasFDerivAt_norm_of_ne hx_ne).comp_hasDerivWithinAt t hd).congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- Pointwise norm-derivative inequalities at `u ≠ 0`: dropping dissipative terms and applying
telescoping cancellation bounds `⟪u, truncatedDyadicVecField lam N J b₀ u⟫ / ‖u‖` by the inviscid
coupling quotient and by `k_1 b_0^2`. -/
theorem norm_deriv_truncatedDyadic_le {lam : ℝ} (hlam : 0 < lam) {N J : ℕ} (b₀ : ℝ)
    {u : EuclideanSpace ℝ (Fin (N + J))} (hu : u ≠ 0) :
    ⟪u, truncatedDyadicVecField lam N J b₀ u⟫ / ‖u‖ ≤
        (∑ i : Fin (N + J),
          wavenumber lam i.1 * u i *
            dyadicCoupling lam (truncPrev b₀ u i) (u i) (truncNext u i)) / ‖u‖ ∧
      ⟪u, truncatedDyadicVecField lam N J b₀ u⟫ / ‖u‖ ≤ wavenumber lam 0 * b₀ ^ 2 := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  exact ⟨div_le_div_of_nonneg_right (inner_truncatedDyadicVecField_le_sum hlam N J b₀ u) hnorm.le,
    (div_le_iff₀ hnorm).mpr (inner_truncatedDyadicVecField_le hlam N J b₀ u)⟩

private lemma Icc_mem_nhdsWithin_Ici_lt {a b s : ℝ} (hs : s < b) : Icc a b ∈ 𝓝[Ici a] s :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hs)) fun _ hu ↦ ⟨hu.1, hu.2.le⟩

private lemma hasDerivWithinAt_integral_Ici_of_Icc {g : ℝ → ℝ} {T s : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g s) (Ici s) s := by
  have hmem : Icc 0 T ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
  have hint : IntervalIntegrable g volume 0 s :=
    (hg.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
  exact integral_hasDerivWithinAt_right hint
    ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
      (nhdsWithin_le_of_mem hmem))
    ((hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)

/-- **Global a priori Euclidean norm bound** on `[0, T]`: any trajectory `x` solving the truncated
eddy-viscosity ODE on `[0, T]` with continuous boundary forcing `b` satisfies
`‖x t‖ ≤ ‖x 0‖ + k_1 ∫_0^t b(s)^2 ds` for all `t ∈ [0, T]`. -/
theorem norm_le_add_integral_of_truncatedDyadicSol_Icc {lam : ℝ} (hlam : 0 < lam) {N J : ℕ}
    {T : ℝ} {b : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (N + J))}
    (hb : ContinuousOn b (Icc 0 T))
    (hx : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt x (truncatedDyadicVecField lam N J (b s) (x s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t‖ ≤ ‖x 0‖ + wavenumber lam 0 * ∫ s in (0 : ℝ)..t, (b s) ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx s hs).continuousWithinAt
  let g : ℝ → ℝ := fun s ↦ wavenumber lam 0 * (b s) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 T) := continuousOn_const.mul (hb.pow 2)
  let G : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, g u
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hI : IntegrableOn g (uIcc 0 T) := by rw [uIcc_of_le hT]; exact hg_cont.integrableOn_Icc
    simpa only [G, uIcc_of_le hT] using continuousOn_primitive_interval hI
  rw [← intervalIntegral.integral_const_mul (wavenumber lam 0) (fun s ↦ (b s) ^ 2)]
  change ‖x t‖ ≤ ‖x 0‖ + G t
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (‖x s‖ ^ 2 + ε ^ 2)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn ((hx_cont.norm.pow 2).add continuousOn_const)
  let V : ℝ → ℝ := fun s ↦ φ s - G s
  let V' : ℝ → ℝ := fun s ↦ ⟪x s, truncatedDyadicVecField lam N J (b s) (x s)⟫ / φ s - g s
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    (hφ_cont.sub hG_cont).mono (Icc_subset_Icc_right ht.2)
  have hV_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hxd : HasDerivWithinAt x (truncatedDyadicVecField lam N J (b s) (x s)) (Ici s) s :=
      ((hx s (Ico_subset_Icc_self hsT)).mono
        (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt hsT.2)
    have hsq := (ODE.hasDerivWithinAt_norm_sq hxd).add_const (ε ^ 2)
    have hφd : HasDerivWithinAt φ
        (⟪x s, truncatedDyadicVecField lam N J (b s) (x s)⟫ / φ s) (Ici s) s := by
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt s hsq).congr_deriv ?_
      have hne : φ s ≠ 0 := (hφ_pos s).ne'
      dsimp only [φ] at hne ⊢
      field_simp [hne]
    exact hφd.sub (hasDerivWithinAt_integral_Ici_of_Icc hg_cont hsT)
  have hV_le : ∀ s ∈ Ico 0 t, V' s ≤ -0 * V s := fun s _ ↦ by
    simp only [neg_zero, zero_mul, V']
    have hnorm_le : ‖x s‖ ≤ φ s :=
      (Real.sqrt_sq (norm_nonneg (x s))).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
    have hdiv : ⟪x s, truncatedDyadicVecField lam N J (b s) (x s)⟫ / φ s ≤ g s :=
      (div_le_iff₀ (hφ_pos s)).mpr
        ((inner_truncatedDyadicVecField_le hlam N J (b s) (x s)).trans
          (mul_le_mul_of_nonneg_left hnorm_le
            (mul_nonneg (wavenumber_pos hlam 0).le (sq_nonneg _))))
    linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le
    ⟨ht.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, V, G, intervalIntegral.integral_same,
    sub_zero] at hcomp
  have hxt_le : ‖x t‖ ≤ φ t :=
    (Real.sqrt_sq (norm_nonneg (x t))).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
  have hφ0_le : φ 0 ≤ ‖x 0‖ + ε :=
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x 0)])).trans_eq
      (Real.sqrt_sq (add_nonneg (norm_nonneg (x 0)) hε.le))
  linarith

/-! ## Local Lipschitzness, Radial Clamping, and Global Well-Posedness on `[0, ∞)` -/

private lemma abs_abs_mul_self_sub_le (u v : ℝ) :
    |(|u| * u - |v| * v)| ≤ (|u| + |v|) * |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, show u * u - v * v = (u + v) * (u - v) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hu hv)]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (sub_nonneg.mpr (hv.trans hu)),
      abs_of_nonneg (by nlinarith : 0 ≤ u * u - (-v) * v)]
    nlinarith
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (sub_nonpos.mpr (hu.trans hv)),
      abs_of_nonpos (by nlinarith : (-u) * u - v * v ≤ 0)]
    nlinarith
  · rw [abs_of_nonpos hu, abs_of_nonpos hv,
      show (-u) * u - (-v) * v = (-u + -v) * (u - v) by ring,
      abs_mul, abs_of_nonneg (by linarith)]

private lemma abs_dyadicCoupling_sub_le (lam u₁ u₂ v₁ v₂ w₁ w₂ B R : ℝ)
    (hu₁ : |u₁| ≤ B) (hu₂ : |u₂| ≤ B) (hv₁ : |v₁| ≤ R) (hw₂ : |w₂| ≤ R) :
    |dyadicCoupling lam u₁ v₁ w₁ - dyadicCoupling lam u₂ v₂ w₂| ≤
      2 * B * |u₁ - u₂| + |lam| * R * (|v₁ - v₂| + |w₁ - w₂|) := by
  have hid : dyadicCoupling lam u₁ v₁ w₁ - dyadicCoupling lam u₂ v₂ w₂ =
      (u₁ + u₂) * (u₁ - u₂) - lam * (v₁ * (w₁ - w₂) + (v₁ - v₂) * w₂) := by
    simp only [dyadicCoupling_def]; ring
  rw [hid]
  have h1 : |(u₁ + u₂) * (u₁ - u₂)| ≤ 2 * B * |u₁ - u₂| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le u₁ u₂]) (abs_nonneg _)
  have h2 : |lam * (v₁ * (w₁ - w₂) + (v₁ - v₂) * w₂)| ≤
      |lam| * R * (|v₁ - v₂| + |w₁ - w₂|) := by
    rw [abs_mul]
    have hinner : |v₁ * (w₁ - w₂) + (v₁ - v₂) * w₂| ≤ R * (|v₁ - v₂| + |w₁ - w₂|) := by
      calc |v₁ * (w₁ - w₂) + (v₁ - v₂) * w₂|
          ≤ |v₁| * |w₁ - w₂| + |v₁ - v₂| * |w₂| := by
            simpa only [abs_mul] using abs_add_le (v₁ * (w₁ - w₂)) ((v₁ - v₂) * w₂)
        _ ≤ R * |w₁ - w₂| + |v₁ - v₂| * R :=
            add_le_add (mul_le_mul_of_nonneg_right hv₁ (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hw₂ (abs_nonneg _))
        _ = R * (|v₁ - v₂| + |w₁ - w₂|) := by ring
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq (by ring)
  have htri := abs_sub ((u₁ + u₂) * (u₁ - u₂)) (lam * (v₁ * (w₁ - w₂) + (v₁ - v₂) * w₂))
  linarith

/-- Explicit local Lipschitz constant for `truncatedDyadicVecField lam N J b₀` on `{x | ‖x‖ ≤ R}`.
-/
@[expose] noncomputable def truncBallLipConst (lam : ℝ) (N J : ℕ) (b₀ R : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (N + J), (wavenumber lam i.1) ^ 2) *
    (2 * max |b₀| R + (2 * |lam| + 2) * R)

theorem truncBallLipConst_def (lam : ℝ) (N J : ℕ) (b₀ R : ℝ) :
    truncBallLipConst lam N J b₀ R =
      Real.sqrt (∑ i : Fin (N + J), (wavenumber lam i.1) ^ 2) *
        (2 * max |b₀| R + (2 * |lam| + 2) * R) := rfl

theorem truncBallLipConst_nonneg (lam : ℝ) (N J : ℕ) {b₀ R : ℝ} (hR : 0 ≤ R) :
    0 ≤ truncBallLipConst lam N J b₀ R :=
  mul_nonneg (Real.sqrt_nonneg _) (by positivity)

private lemma truncBallLipConst_mono_abs_b (lam : ℝ) (N J : ℕ) {b₀ B R : ℝ} (hb : |b₀| ≤ B) :
    truncBallLipConst lam N J b₀ R ≤
      Real.sqrt (∑ i : Fin (N + J), (wavenumber lam i.1) ^ 2) *
        (2 * max B R + (2 * |lam| + 2) * R) :=
  mul_le_mul_of_nonneg_left (by linarith [max_le_max_right R hb]) (Real.sqrt_nonneg _)

/-- **Local spatial Lipschitz bound** for `truncatedDyadicVecField` on the closed ball of radius
`R ≥ 0` in `EuclideanSpace ℝ (Fin (N + J))`. -/
theorem norm_truncatedDyadicVecField_sub_le (lam : ℝ) (N J : ℕ) (b₀ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin (N + J))} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖truncatedDyadicVecField lam N J b₀ x - truncatedDyadicVecField lam N J b₀ y‖ ≤
      truncBallLipConst lam N J b₀ R * ‖x - y‖ := by
  let M_R : ℝ := 2 * max |b₀| R + (2 * |lam| + 2) * R
  have hM_nn : 0 ≤ M_R := by positivity
  have hcx : ∀ i, |x i| ≤ R := fun i ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx
  have hcy : ∀ i, |y i| ≤ R := fun i ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans hy
  have hcsub : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
  have hpx : ∀ i, |truncPrev b₀ x i| ≤ max |b₀| R := by
    rintro ⟨_ | m, hm⟩
    · simp
    · simp only [truncPrev_succ hm]; exact (hcx _).trans (le_max_right _ _)
  have hpy : ∀ i, |truncPrev b₀ y i| ≤ max |b₀| R := by
    rintro ⟨_ | m, hm⟩
    · simp
    · simp only [truncPrev_succ hm]; exact (hcy _).trans (le_max_right _ _)
  have hpsub : ∀ i, |truncPrev b₀ x i - truncPrev b₀ y i| ≤ ‖x - y‖ := by
    rintro ⟨_ | m, hm⟩
    · simp
    · simpa only [truncPrev_succ hm] using hcsub _
  have hny : ∀ i, |truncNext y i| ≤ R := fun i ↦ by
    by_cases h : i.1 + 1 < N + J
    · simpa only [truncNext_of_lt y h] using hcy _
    · simp [h, hR]
  have hnsub : ∀ i, |truncNext x i - truncNext y i| ≤ ‖x - y‖ := fun i ↦ by
    by_cases h : i.1 + 1 < N + J
    · simpa only [truncNext_of_lt x h, truncNext_of_lt y h] using hcsub _
    · simp [h]
  have hcomp : ∀ i : Fin (N + J),
      |truncatedDyadicVecField lam N J b₀ x i - truncatedDyadicVecField lam N J b₀ y i| ≤
        |wavenumber lam i.1| * (M_R * ‖x - y‖) := fun i ↦ by
    have hcoup := abs_dyadicCoupling_sub_le lam (truncPrev b₀ x i) (truncPrev b₀ y i)
      (x i) (y i) (truncNext x i) (truncNext y i) (max |b₀| R) R
      (hpx i) (hpy i) (hcx i) (hny i)
    have hcoup' :
        |dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) -
            dyadicCoupling lam (truncPrev b₀ y i) (y i) (truncNext y i)| ≤
          (2 * max |b₀| R + 2 * |lam| * R) * ‖x - y‖ := by
      have h1 : 2 * max |b₀| R * |truncPrev b₀ x i - truncPrev b₀ y i| ≤
          2 * max |b₀| R * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (hpsub i) (by positivity)
      have h2 : |lam| * R * (|x i - y i| + |truncNext x i - truncNext y i|) ≤
          2 * |lam| * R * ‖x - y‖ := by
        have hsum : |x i - y i| + |truncNext x i - truncNext y i| ≤ 2 * ‖x - y‖ := by
          linarith [hcsub i, hnsub i]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
      linarith
    have hdiss : |(|x i| * x i - |y i| * y i)| ≤ 2 * R * ‖x - y‖ :=
      (abs_abs_mul_self_sub_le (x i) (y i)).trans
        (mul_le_mul (by linarith [hcx i, hcy i]) (hcsub i) (abs_nonneg _) (by positivity))
    rw [truncatedDyadicVecField_apply, truncatedDyadicVecField_apply, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hi : i.1 < N
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact hcoup'.trans (mul_le_mul_of_nonneg_right (by dsimp [M_R]; linarith) (norm_nonneg _))
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hsub_eq :
          (dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) - |x i| * x i) -
              (dyadicCoupling lam (truncPrev b₀ y i) (y i) (truncNext y i) - |y i| * y i) =
            (dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) -
              dyadicCoupling lam (truncPrev b₀ y i) (y i) (truncNext y i)) -
              (|x i| * x i - |y i| * y i) := by ring
      rw [hsub_eq]
      have htri := abs_sub
        (dyadicCoupling lam (truncPrev b₀ x i) (x i) (truncNext x i) -
          dyadicCoupling lam (truncPrev b₀ y i) (y i) (truncNext y i))
        (|x i| * x i - |y i| * y i)
      exact htri.trans (by dsimp [M_R]; linarith)
  have hsq : ‖truncatedDyadicVecField lam N J b₀ x - truncatedDyadicVecField lam N J b₀ y‖ ^ 2 ≤
      (truncBallLipConst lam N J b₀ R * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, truncBallLipConst_def, mul_assoc, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, ← sq_abs]
    simpa only [mul_pow, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcomp i)
  exact le_of_sq_le_sq hsq (mul_nonneg (truncBallLipConst_nonneg lam N J hR) (norm_nonneg _))

private noncomputable def radialClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (u : E) : E := (R / max R ‖u‖) • u

private lemma radialClamp_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {u : E} (hu : ‖u‖ ≤ R) : radialClamp R u = u := by
  simp [radialClamp, max_eq_left hu, div_self hR.ne']

private lemma norm_radialClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (u : E) : ‖radialClamp R u‖ ≤ R := by
  have hm : 0 < max R ‖u‖ := hR.trans_le (le_max_left _ _)
  rw [radialClamp, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right R ‖u‖) hR.le

private lemma abs_max_sub_max_le (R a b : ℝ) : |max R a - max R b| ≤ |a - b| := by
  rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

private lemma norm_radialClamp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (u v : E) :
    ‖radialClamp R u - radialClamp R v‖ ≤ 2 * ‖u - v‖ := by
  let mu := max R ‖u‖
  let mv := max R ‖v‖
  have hmu : 0 < mu := hR.trans_le (le_max_left _ _)
  have hmv : 0 < mv := hR.trans_le (le_max_left _ _)
  have hdecomp : radialClamp R u - radialClamp R v =
      (R / mu) • (u - v) + (R / mu - R / mv) • v := by
    dsimp only [radialClamp, mu, mv]; rw [smul_sub, sub_smul, sub_add_sub_cancel]
  rw [hdecomp]
  have h1 : ‖(R / mu) • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmu.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmu).mpr (le_max_left R ‖u‖))
  have h2 : ‖(R / mu - R / mv) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show R / mu - R / mv = (R / mu) * (mv - mu) / mv by field_simp [hmu.ne', hmv.ne'],
      abs_div, abs_mul, abs_of_pos (div_pos hR hmu), abs_of_pos hmv, div_mul_eq_mul_div,
      show R / mu * |mv - mu| * ‖v‖ / mv = (R / mu) * (‖v‖ / mv) * |mv - mu| by ring]
    have hp : (R / mu) * (‖v‖ / mv) ≤ 1 :=
      (mul_le_mul ((div_le_one hmu).mpr (le_max_left R ‖u‖))
        ((div_le_one hmv).mpr (le_max_right R ‖v‖)) (div_nonneg (norm_nonneg v) hmv.le)
        zero_le_one).trans_eq (one_mul 1)
    have hmv_mu : |mv - mu| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact (abs_max_sub_max_le R ‖u‖ ‖v‖).trans (abs_norm_sub_norm_le u v)
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hmv_mu
  linarith [norm_add_le ((R / mu) • (u - v)) ((R / mu - R / mv) • v)]

private lemma continuousOn_truncatedDyadicVecField_time (lam : ℝ) (N J : ℕ)
    {b : ℝ → ℝ} {s : Set ℝ} (hb : ContinuousOn b s) (y : EuclideanSpace ℝ (Fin (N + J))) :
    ContinuousOn (fun t ↦ truncatedDyadicVecField lam N J (b t) y) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  have hprev : ContinuousOn (fun t ↦ truncPrev (b t) y i) s := by
    rcases i with ⟨_ | m, hm⟩
    · simpa only [truncPrev_zero hm] using hb
    · simp only [truncPrev_succ hm]; exact continuousOn_const
  have hcoup : ContinuousOn
      (fun t ↦ dyadicCoupling lam (truncPrev (b t) y i) (y i) (truncNext y i)) s := by
    simp only [dyadicCoupling_def]; exact (hprev.pow 2).sub continuousOn_const
  dsimp only [truncatedDyadicVecField_apply]
  split_ifs
  · exact continuousOn_const.mul hcoup
  · exact continuousOn_const.mul (hcoup.sub continuousOn_const)

/-- **Uniqueness on `[0, T]`** for solutions of the truncated eddy-viscosity ODE whose boundary
inputs coincide on `[0, T]`. -/
theorem eqOn_truncatedDyadicODESol_Icc (lam : ℝ) (N J : ℕ) {T : ℝ}
    {b₁ b₂ : ℝ → ℝ} {x y : ℝ → EuclideanSpace ℝ (Fin (N + J))}
    (hb₁ : ContinuousOn b₁ (Icc 0 T)) (hb_eq : EqOn b₁ b₂ (Icc 0 T)) (hx₀ : x 0 = y 0)
    (hx : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt x (truncatedDyadicVecField lam N J (b₁ s) (x s)) (Icc 0 T) s)
    (hy : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt y (truncatedDyadicVecField lam N J (b₂ s) (y s)) (Icc 0 T) s) :
    EqOn x y (Icc 0 T) := by
  intro t ht
  have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hy s hs).continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₁
  let R : ℝ := max (max Rx Ry) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx_le : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R := fun s hs ↦
    (hRx s hs).trans ((le_max_left Rx Ry).trans (le_max_left _ 1))
  have hy_le : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ R := fun s hs ↦
    (hRy s hs).trans ((le_max_right Rx Ry).trans (le_max_left _ 1))
  let B₀ : ℝ := max B 0
  let K : ℝ := 2 * (Real.sqrt (∑ i : Fin (N + J), (wavenumber lam i.1) ^ 2) *
    (2 * max B₀ R + (2 * |lam| + 2) * R))
  have hK_nn : 0 ≤ K := by positivity
  let fClamp : ℝ → EuclideanSpace ℝ (Fin (N + J)) → EuclideanSpace ℝ (Fin (N + J)) :=
    fun s u ↦ truncatedDyadicVecField lam N J (b₁ s) (radialClamp R u)
  have hLip : ∀ s ∈ Ico 0 T, LipschitzOnWith K.toNNReal (fClamp s) univ := fun s hs ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK_nn]
      have hbs : |b₁ s| ≤ B₀ :=
        (by simpa [Real.norm_eq_abs] using hB s (Ico_subset_Icc_self hs) : |b₁ s| ≤ B).trans
          (le_max_left B 0)
      have h1 := norm_truncatedDyadicVecField_sub_le lam N J (b₁ s) hR_pos.le
        (norm_radialClamp_le hR_pos u) (norm_radialClamp_le hR_pos v)
      have h2 := truncBallLipConst_mono_abs_b lam N J hbs (R := R)
      have h3 := norm_radialClamp_sub_le hR_pos u v
      calc ‖fClamp s u - fClamp s v‖
          ≤ truncBallLipConst lam N J (b₁ s) R * (2 * ‖u - v‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 (truncBallLipConst_nonneg lam N J hR_pos.le))
        _ ≤ (Real.sqrt (∑ i : Fin (N + J), (wavenumber lam i.1) ^ 2) *
              (2 * max B₀ R + (2 * |lam| + 2) * R)) * (2 * ‖u - v‖) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = K * ‖u - v‖ := by dsimp [K]; ring
  have hxd : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (fClamp s (x s)) (Ici s) s := fun s hs ↦ by
    have hs_cc := Ico_subset_Icc_self hs
    rw [show fClamp s (x s) = truncatedDyadicVecField lam N J (b₁ s) (x s) by
      simp [fClamp, radialClamp_of_le hR_pos (hx_le s hs_cc)]]
    exact ((hx s hs_cc).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_lt hs.2)
  have hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (fClamp s (y s)) (Ici s) s := fun s hs ↦ by
    have hs_cc := Ico_subset_Icc_self hs
    rw [show fClamp s (y s) = truncatedDyadicVecField lam N J (b₂ s) (y s) by
      simp [fClamp, hb_eq hs_cc, radialClamp_of_le hR_pos (hy_le s hs_cc)]]
    exact ((hy s hs_cc).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_lt hs.2)
  have hdist := dist_le_of_trajectories_ODE_of_mem hLip hx_cont hxd (fun _ _ ↦ trivial)
    hy_cont hyd (fun _ _ ↦ trivial) (by rw [hx₀, dist_self]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

private theorem exists_truncatedDyadicODESol_Icc {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin (N + J)),
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      ∀ s ∈ Icc 0 T,
        HasDerivWithinAt x (truncatedDyadicVecField lam N J (b s) (x s)) (Icc 0 T) s := by
  have hb_T : ContinuousOn b (Icc 0 T) := hb.mono Icc_subset_Ici_self
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (b s) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg (b s)
  let R : ℝ := ‖x₀‖ + wavenumber lam 0 * (∫ s in (0 : ℝ)..T, (b s) ^ 2) + 1
  have hR_pos : 0 < R := by have hw := wavenumber_pos hlam 0; positivity
  let fClamp : ℝ → EuclideanSpace ℝ (Fin (N + J)) → EuclideanSpace ℝ (Fin (N + J)) :=
    fun t u ↦ truncatedDyadicVecField lam N J (b t) (radialClamp R u)
  let L : ℝ → ℝ := fun t ↦ 2 * truncBallLipConst lam N J (b t) R
  have hL_cont : ContinuousOn L (Ici 0) := by
    unfold L truncBallLipConst
    exact continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_const.mul
        ((continuous_abs.comp_continuousOn hb).sup continuousOn_const)).add
        continuousOn_const))
  have hf_cont : ∀ u, ContinuousOn (fun t ↦ fClamp t u) (Ici 0) := fun u ↦
    continuousOn_truncatedDyadicVecField_time lam N J hb (radialClamp R u)
  have hf_lip : ∀ t ∈ Ici 0, ∀ u v, ‖fClamp t u - fClamp t v‖ ≤ L t * ‖u - v‖ := fun t _ u v ↦
    ((norm_truncatedDyadicVecField_sub_le lam N J (b t) hR_pos.le
        (norm_radialClamp_le hR_pos u) (norm_radialClamp_le hR_pos v)).trans
      (mul_le_mul_of_nonneg_left (norm_radialClamp_sub_le hR_pos u v)
        (truncBallLipConst_nonneg lam N J hR_pos.le))).trans_eq (by dsimp [L]; ring)
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalODESolutionIci hL_cont hf_cont hf_lip x₀
  have hstay : ∀ t ∈ Icc 0 T, ‖x t‖ < R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu_mem, hRu⟩ := hnot
    let S : Set ℝ := {s ∈ Icc 0 T | R ≤ ‖x s‖}
    have hS_closed : IsClosed S :=
      (hx.continuousOn_Icc T).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have ht_mem : tstar ∈ S := hS_closed.csInf_mem ⟨u, hu_mem, hRu⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hx0_lt : ‖x 0‖ < R := by
      rw [hx.apply_zero]; have hw := wavenumber_pos hlam 0; dsimp [R]; nlinarith
    have ht_pos : 0 < tstar :=
      lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by linarith [h0 ▸ ht_mem.2, hx0_lt]
    have hlt_before : ∀ s ∈ Ico 0 tstar, ‖x s‖ < R := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, not_lt.mp hge⟩)
    have hle_tstar : ‖x tstar‖ ≤ R := by
      have hcont : ContinuousWithinAt (fun s ↦ ‖x s‖) (Ico 0 tstar) tstar :=
        ((hx.continuousOn_Icc T).norm tstar ht_mem.1).mono
          fun s hs ↦ ⟨hs.1, hs.2.le.trans ht_mem.1.2⟩
      have : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_before s hs).le)
    have hle_on : ∀ s ∈ Icc 0 tstar, ‖x s‖ ≤ R := fun s hs ↦
      hs.2.eq_or_lt.elim (fun h ↦ h ▸ hle_tstar) fun hlt ↦ (hlt_before s ⟨hs.1, hlt⟩).le
    have hx_unclamped : ∀ s ∈ Icc 0 tstar,
        HasDerivWithinAt x (truncatedDyadicVecField lam N J (b s) (x s)) (Icc 0 tstar) s := by
      intro s hs
      have hd := hx.hasDerivWithinAt_Icc tstar hs
      rwa [show fClamp s (x s) = truncatedDyadicVecField lam N J (b s) (x s) by
        simp [fClamp, radialClamp_of_le hR_pos (hle_on s hs)]] at hd
    have hapriori := norm_le_add_integral_of_truncatedDyadicSol_Icc hlam
      (hb_T.mono (Icc_subset_Icc_right ht_mem.1.2)) hx_unclamped ⟨ht_pos.le, le_rfl⟩
    have hint_le : ∫ s in (0 : ℝ)..tstar, (b s) ^ 2 ≤ ∫ s in (0 : ℝ)..T, (b s) ^ 2 := by
      have hint1 : IntervalIntegrable (fun s ↦ (b s) ^ 2) volume 0 tstar :=
        (hb_T.pow 2).mono (by rw [uIcc_of_le ht_pos.le]; exact Icc_subset_Icc_right ht_mem.1.2)
          |>.intervalIntegrable
      have hint2 : IntervalIntegrable (fun s ↦ (b s) ^ 2) volume tstar T :=
        (hb_T.pow 2).mono (by rw [uIcc_of_le ht_mem.1.2]; exact Icc_subset_Icc_left ht_pos.le)
          |>.intervalIntegrable
      have htail : 0 ≤ ∫ s in tstar..T, (b s) ^ 2 :=
        intervalIntegral.integral_nonneg ht_mem.1.2 fun s _ ↦ sq_nonneg (b s)
      linarith [integral_add_adjacent_intervals hint1 hint2]
    rw [hx.apply_zero] at hapriori
    have hmul := mul_le_mul_of_nonneg_left hint_le (wavenumber_pos hlam 0).le
    exact (not_lt_of_ge ht_mem.2) (by dsimp [R]; linarith)
  refine ⟨x, hx.continuousOn_Icc T, hx.apply_zero, fun s hs ↦ ?_⟩
  have hd := hx.hasDerivWithinAt_Icc T hs
  rwa [show fClamp s (x s) = truncatedDyadicVecField lam N J (b s) (x s) by
    simp [fClamp, radialClamp_of_le hR_pos (hstay s hs).le]] at hd

/-- **Global well-posedness of the truncated eddy-viscosity IBVP on `[0, ∞)`**: for `0 < lam`,
all `N, J : ℕ`, initial state `x₀ : EuclideanSpace ℝ (Fin (N + J))`, and boundary forcing `b`
continuous on `[0, ∞)`, there exists a unique global solution `x` on `[0, ∞)` satisfying the
a priori norm bound `‖x t‖ ≤ ‖x₀‖ + k_1 ∫_0^t b(s)^2 ds` for all `t ≥ 0`. -/
theorem existsUnique_truncatedDyadicODESol {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin (N + J)),
      ODE.IsGlobalODESolutionIci (fun t u ↦ truncatedDyadicVecField lam N J (b t) u) x₀ x ∧
      (∀ t ∈ Ici 0, ‖x t‖ ≤ ‖x₀‖ + wavenumber lam 0 * ∫ s in (0 : ℝ)..t, (b s) ^ 2) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin (N + J)),
        ODE.IsGlobalODESolutionIci (fun t u ↦ truncatedDyadicVecField lam N J (b t) u) x₀ y →
          EqOn y x (Ici 0) := by
  classical
  choose xM hxM_cont hxM_zero hxM_deriv using
    fun M : ℕ ↦ exists_truncatedDyadicODESol_Icc hlam N J x₀ hb (Nat.cast_nonneg M)
  have hagree : ∀ {M K : ℕ}, M ≤ K → EqOn (xM M) (xM K) (Icc 0 M) := fun {M K} hMK ↦
    eqOn_truncatedDyadicODESol_Icc lam N J (hb.mono Icc_subset_Ici_self) (eqOn_refl b _)
      ((hxM_zero M).trans (hxM_zero K).symm) (hxM_deriv M)
      (fun s hs ↦ (hxM_deriv K s ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hMK)⟩).mono
        (Icc_subset_Icc_right (Nat.cast_le.mpr hMK)))
  let x : ℝ → EuclideanSpace ℝ (Fin (N + J)) := fun t ↦ xM (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (M : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) M → x t = xM M t := fun M t ht ↦ by
    let K : ℕ := ⌈max t 0⌉₊ + 1
    have htK : t ∈ Icc (0 : ℝ) K :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    exact (le_total K M).elim (fun hKM ↦ hagree hKM htK) fun hMK ↦ (hagree hMK ht).symm
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hx_sol : ODE.IsGlobalODESolutionIci
      (fun t u ↦ truncatedDyadicVecField lam N J (b t) u) x₀ x := by
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · let M : ℕ := ⌈t⌉₊ + 1
      have htlt : t < (M : ℝ) := hlt_ceil t
      exact ((hxM_cont M t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq M hs)
        (hx_eq M ⟨ht, htlt.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt htlt)
    · rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, hxM_zero 0]
    · let M : ℕ := ⌈t⌉₊ + 1
      have htlt : t < (M : ℝ) := hlt_ceil t
      have hxt : x t = xM M t := hx_eq M ⟨ht, htlt.le⟩
      rw [hxt]
      exact ((hxM_deriv M t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq M hs) hxt).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici_lt htlt)
  refine ⟨x, hx_sol, fun t ht ↦ ?_, fun y hy s hs ↦ ?_⟩
  · have hbound := norm_le_add_integral_of_truncatedDyadicSol_Icc hlam
      (hb.mono Icc_subset_Ici_self) (fun r hr ↦ hx_sol.hasDerivWithinAt_Icc t hr) ⟨ht, le_rfl⟩
    rwa [hx_sol.apply_zero] at hbound
  · exact eqOn_truncatedDyadicODESol_Icc lam N J (hb.mono Icc_subset_Ici_self) (eqOn_refl b _)
      (hy.apply_zero.trans hx_sol.apply_zero.symm)
      (fun r hr ↦ hy.hasDerivWithinAt_Icc s hr) (fun r hr ↦ hx_sol.hasDerivWithinAt_Icc s hr)
      ⟨hs, le_rfl⟩

/-- Selected global ODE trajectory on `EuclideanSpace ℝ (Fin (N + J))` for `0 < lam`, normalized to
the constant curve `x₀` when `b` is not continuous on `[0, ∞)`. -/
@[expose] noncomputable def truncatedODESol (lam : ℝ) (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) (b : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin (N + J)) := by
  classical
  exact if hb : ContinuousOn b (Ici 0) then
    (existsUnique_truncatedDyadicODESol hlam N J x₀ hb).choose else fun _ ↦ x₀

theorem truncatedODESol_spec {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) :
    ODE.IsGlobalODESolutionIci (fun t u ↦ truncatedDyadicVecField lam N J (b t) u) x₀
      (truncatedODESol lam hlam N J x₀ b) := by
  unfold truncatedODESol; rw [dite_eq_left hb]
  exact (existsUnique_truncatedDyadicODESol hlam N J x₀ hb).choose_spec.1

theorem truncatedODESol_norm_le {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    ‖truncatedODESol lam hlam N J x₀ b t‖ ≤
      ‖x₀‖ + wavenumber lam 0 * ∫ s in (0 : ℝ)..t, (b s) ^ 2 := by
  unfold truncatedODESol; rw [dite_eq_left hb]
  exact (existsUnique_truncatedDyadicODESol hlam N J x₀ hb).choose_spec.2.1 t ht

theorem truncatedODESol_unique {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0))
    {y : ℝ → EuclideanSpace ℝ (Fin (N + J))}
    (hy : ODE.IsGlobalODESolutionIci (fun t u ↦ truncatedDyadicVecField lam N J (b t) u) x₀ y) :
    EqOn y (truncatedODESol lam hlam N J x₀ b) (Ici 0) := by
  unfold truncatedODESol; rw [dite_eq_left hb]
  exact (existsUnique_truncatedDyadicODESol hlam N J x₀ hb).choose_spec.2.2 y hy

@[simp]
theorem truncatedODESol_zero {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (N + J))) (b : ℝ → ℝ) :
    truncatedODESol lam hlam N J x₀ b 0 = x₀ := by
  classical
  by_cases hb : ContinuousOn b (Ici 0)
  · exact (truncatedODESol_spec hlam N J x₀ hb).apply_zero
  · unfold truncatedODESol; rw [dite_eq_right hb]

/-! ## Construction of `truncatedFlowMap` ($\Phi^{(N, J)}$) and Finite Energy -/

/-- Flow map $\Phi^{(N, J)}$ of the truncated eddy-viscosity IBVP for `0 < lam` and `N, J : ℕ`,
returning `a` at `t = 0`, and at `t > 0` (for `a ∈ ℓ^2` and `b ∈ C^1`) returning the active
finite-dimensional ODE trajectory on shells `0 ≤ k < N + J` and `0` on shells `k ≥ N + J`. -/
@[expose] noncomputable def truncatedFlowMap (lam : ℝ) (hlam : 0 < lam) (N J : ℕ) :
    ShellFlowMap :=
  ShellFlowMap.ofRawFlow
    (fun t a b ↦
      if t = 0 then a else extendFinZero (truncatedODESol lam hlam N J (truncProj N J a) b t))
    (fun {_} _ {_} _ ↦ ite_eq_left rfl)
    (fun {t} ht {a} ha {b} _ ↦ by
      rcases ht.eq_or_lt with rfl | hgt
      · simpa [ite_eq_left rfl] using ha
      · rw [ite_eq_right hgt.ne', hasFiniteShellEnergy_iff]
        refine summable_of_ne_finset_zero (s := Finset.range (N + J)) fun k hk ↦ ?_
        rw [extendFinZero_of_ge _ (not_lt.mp (Finset.mem_range.not.mp hk)), zero_pow two_ne_zero])
    (fun {t} ht {a} _ {b₁ b₂} hb₁ hb₂ heq ↦ by
      rcases ht.eq_or_lt with rfl | hgt
      · rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hgt.ne', ite_eq_right hgt.ne']
        congr 1
        have hx₁ := truncatedODESol_spec hlam N J (truncProj N J a) hb₁.continuousOn
        have hx₂ := truncatedODESol_spec hlam N J (truncProj N J a) hb₂.continuousOn
        exact eqOn_truncatedDyadicODESol_Icc lam N J
          (hb₁.continuousOn.mono Icc_subset_Ici_self) heq
          (hx₁.apply_zero.trans hx₂.apply_zero.symm)
          (fun r hr ↦ hx₁.hasDerivWithinAt_Icc t hr)
          (fun r hr ↦ hx₂.hasDerivWithinAt_Icc t hr) ⟨ht, le_rfl⟩)
    (fun {t s} ht hs {a} _ {b} hb ↦ by
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp [zero_add]
      · rcases hs.eq_or_lt with rfl | hs_pos
        · simp [add_zero]
        · have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
          rw [ite_eq_right hts_pos.ne', ite_eq_right ht_pos.ne', ite_eq_right hs_pos.ne',
            truncProj_extendFinZero]
          congr 1
          set x := truncatedODESol lam hlam N J (truncProj N J a) b
          have hx := truncatedODESol_spec hlam N J (truncProj N J a) hb.continuousOn
          have hshift_sol : ODE.IsGlobalODESolutionIci
              (fun τ u ↦ truncatedDyadicVecField lam N J (timeShiftBoundary t b τ) u)
              (x t) (fun τ ↦ x (t + τ)) := by
            refine ⟨hx.continuousOn.comp (continuousOn_const.add continuousOn_id)
                (fun τ hτ ↦ add_nonneg ht hτ),
              by simp, fun τ hτ ↦ ?_⟩
            have hmaps : MapsTo (fun r ↦ t + r) (Ici 0) (Ici 0) := fun r hr ↦ add_nonneg ht hr
            have hinner : HasDerivWithinAt (fun r ↦ t + r) 1 (Ici 0) τ := by
              simpa using (hasDerivWithinAt_id τ (Ici 0)).const_add t
            simpa [Function.comp_def, one_smul] using
              (hx.hasDerivWithinAt (add_nonneg ht hτ)).scomp τ hinner hmaps
          exact truncatedODESol_unique hlam N J (x t)
            (contDiffOn_timeShiftBoundary ht hb).continuousOn hshift_sol hs)

/-- Dyadic ($\lambda = 2$) truncated eddy-viscosity flow map $\Phi^{(N, J)}$. -/
noncomputable abbrev dyadicTruncatedFlowMap (N J : ℕ) : ShellFlowMap :=
  truncatedFlowMap 2 two_pos N J

/-- On every active shell `k < N + J` and for all `t ≥ 0` (including `t = 0`),
`(truncatedFlowMap lam hlam N J).flow t a b k` agrees with coordinate `⟨k, hk⟩` of
`truncatedODESol` for `a ∈ ℓ^2` and `b ∈ C^1`. -/
@[simp, grind =]
theorem truncatedFlowMap_apply_lt {lam : ℝ} (hlam : 0 < lam) (N J : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    {k : ℕ} (hk : k < N + J) :
    (truncatedFlowMap lam hlam N J).flow t a b k =
      truncatedODESol lam hlam N J (truncProj N J a) b t ⟨k, hk⟩ := by
  rw [truncatedFlowMap, ShellFlowMap.ofRawFlow_apply_nonneg _ (fun {_} _ {_} _ ↦ ite_eq_left rfl)
    _ _ _ ht ha hb]
  rcases ht.eq_or_lt with rfl | hgt
  · simp
  · rw [ite_eq_right hgt.ne', extendFinZero_of_lt _ hk]

/-- For `t > 0`, `a ∈ ℓ^2`, `b ∈ C^1`, and `k ≥ N + J`,
`(truncatedFlowMap lam hlam N J).flow t a b k = 0`. -/
@[simp, grind =]
theorem truncatedFlowMap_apply_ge_of_pos {lam : ℝ} (hlam : 0 < lam) (N J : ℕ) {t : ℝ}
    (ht : 0 < t) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) {k : ℕ} (hk : N + J ≤ k) :
    (truncatedFlowMap lam hlam N J).flow t a b k = 0 := by
  rw [truncatedFlowMap, ShellFlowMap.ofRawFlow_apply_nonneg _ (fun {_} _ {_} _ ↦ ite_eq_left rfl)
    _ _ _ ht.le ha hb, ite_eq_right ht.ne', extendFinZero_of_ge _ hk]

/-- Any finite-energy initial state `a` produces a finite-energy trajectory under
`truncatedFlowMap lam hlam N J` at all times `t ≥ 0` and $C^1$ boundary functions `b`. -/
theorem hasFiniteShellEnergy_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N J : ℕ)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasFiniteShellEnergy ((truncatedFlowMap lam hlam N J).flow t a b) :=
  (truncatedFlowMap lam hlam N J).energy ht ha hb

/-! ## Time-Scale Invariance, `$N$-Level` Property, Renormalizability, and RG Recursion -/

private lemma hasDerivWithinAt_coordinatewise_iff {M : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin M)}
    {v : EuclideanSpace ℝ (Fin M)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x v s t ↔ ∀ i : Fin M, HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t := by
  refine ⟨fun h i ↦
    (PiLp.proj (p := 2) (β := fun _ : Fin M ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h,
    fun h ↦ ?_⟩
  let e : Fin M → EuclideanSpace ℝ (Fin M) := fun i ↦ toLp 2 (Pi.single i (1 : ℝ))
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (A := fun i τ ↦ x τ i • e i) (A' := fun i ↦ v i • e i) fun i _ ↦ (h i).smul_const (e i)
  have heq : ∀ w : EuclideanSpace ℝ (Fin M), (∑ i : Fin M, w i • e i) = w := fun w ↦ by
    ext j; simp [e, Pi.single_apply]
  simpa only [heq] using hsum

private lemma continuousOn_euclidean_iff {M : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin M)} {s : Set ℝ} :
    ContinuousOn x s ↔ ∀ i : Fin M, ContinuousOn (fun τ ↦ x τ i) s :=
  ⟨fun h i ↦ (PiLp.continuous_apply 2 _ i).comp_continuousOn h,
    fun h ↦ (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr h)⟩

/-- **Time-scale invariance** of `truncatedFlowMap lam hlam N J` for `0 < lam` and all `N, J : ℕ`.
-/
theorem isTimeScaleInvariant_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N J : ℕ) :
    IsTimeScaleInvariant (truncatedFlowMap lam hlam N J) := by
  rw [isTimeScaleInvariant_def]
  intro α hα t ht a ha b hb
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [zero_div, smul_smul, inv_mul_cancel₀ hα.ne']
  · have hta_pos : 0 < t / α := div_pos ht_pos hα
    have hb_α : ContDiffOn ℝ 1 (timeScaleBoundary α b) (Ici 0) :=
      contDiffOn_timeScaleBoundary hα.le hb
    set x := truncatedODESol lam hlam N J (truncProj N J a) b
    have hx : ODE.IsGlobalODESolutionIci
        (fun s u ↦ truncatedDyadicVecField lam N J (b s) u) (truncProj N J a) x :=
      truncatedODESol_spec hlam N J (truncProj N J a) hb.continuousOn
    let x_α : ℝ → EuclideanSpace ℝ (Fin (N + J)) := fun s ↦ α • x (α * s)
    have hx_α_sol : ODE.IsGlobalODESolutionIci
        (fun s u ↦ truncatedDyadicVecField lam N J (timeScaleBoundary α b s) u)
        (truncProj N J (α • a)) x_α := by
      refine ⟨(continuous_const_smul α).comp_continuousOn
          (hx.continuousOn.comp (continuousOn_const.mul continuousOn_id)
            (fun s hs ↦ mul_nonneg hα.le hs)),
        by simp [x_α, hx.apply_zero], fun s hs ↦ ?_⟩
      have hmaps : MapsTo (fun τ ↦ α * τ) (Ici 0) (Ici 0) := fun τ hτ ↦ mul_nonneg hα.le hτ
      have hinner : HasDerivWithinAt (fun τ ↦ α * τ) α (Ici 0) s := by
        simpa using (hasDerivWithinAt_id s (Ici 0)).const_mul α
      have hcomp := ((hx.hasDerivWithinAt (mul_nonneg hα.le hs)).scomp s hinner hmaps).const_smul α
      refine hcomp.congr_deriv ?_
      simp only [x_α, timeScaleBoundary_apply, truncatedDyadicVecField_smul lam N J hα.le,
        smul_smul]
      ring_nf
    have huniq := truncatedODESol_unique hlam N J (truncProj N J (α • a)) hb_α.continuousOn
      hx_α_sol hta_pos.le
    ext k
    by_cases hk : k < N + J
    · simp only [Pi.smul_apply, smul_eq_mul,
        truncatedFlowMap_apply_lt hlam N J ht_pos.le ha hb hk,
        truncatedFlowMap_apply_lt hlam N J hta_pos.le (ha.smul α) hb_α hk, ← huniq]
      dsimp only [x_α, x]
      simp [mul_div_cancel₀ t hα.ne', inv_mul_cancel_left₀ hα.ne']
    · have hge : N + J ≤ k := not_lt.mp hk
      simp [truncatedFlowMap_apply_ge_of_pos hlam N J ht_pos ha hb hge,
        truncatedFlowMap_apply_ge_of_pos hlam N J hta_pos (ha.smul α) hb_α hge]

/-- **`$N$-level regularization` property**: for `0 < lam`, `N : ℕ`, and `1 ≤ J`,
`truncatedFlowMap lam hlam N J` satisfies the ideal dyadic equations at all shells `0 ≤ k < N` on
`[0, ∞)`. -/
theorem isNLevelRegularization_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) :
    IsNLevelRegularization lam N (truncatedFlowMap lam hlam N J) := by
  rw [isNLevelRegularization_iff]
  intro a ha b hb k hk
  rw [isIdealDyadicShellAt_iff]
  intro t ht
  have hkNJ : k < N + J := by omega
  have hk1NJ : k + 1 < N + J := by omega
  set x := truncatedODESol lam hlam N J (truncProj N J a) b
  have hx : ODE.IsGlobalODESolutionIci
      (fun s u ↦ truncatedDyadicVecField lam N J (b s) u) (truncProj N J a) x :=
    truncatedODESol_spec hlam N J (truncProj N J a) hb.continuousOn
  have hcoord : HasDerivWithinAt (fun s ↦ x s ⟨k, hkNJ⟩)
      (truncatedDyadicVecField lam N J (b t) (x t) ⟨k, hkNJ⟩) (Ici 0) t :=
    (hasDerivWithinAt_coordinatewise_iff.mp (hx.hasDerivWithinAt ht)) ⟨k, hkNJ⟩
  have hprev : shellPrev (b t) ((truncatedFlowMap lam hlam N J).traj a b t) k =
      truncPrev (b t) (x t) ⟨k, hkNJ⟩ := by
    cases k with
    | zero => simp
    | succ m =>
      have hm : m < N + J := Nat.lt_of_succ_lt hkNJ
      simp [ShellFlowMap.traj_apply, truncatedFlowMap_apply_lt hlam N J ht ha hb hm, x]
  have hcurr : (truncatedFlowMap lam hlam N J).traj a b t k = x t ⟨k, hkNJ⟩ := by
    simp [ShellFlowMap.traj_apply, truncatedFlowMap_apply_lt hlam N J ht ha hb hkNJ, x]
  have hnext : (truncatedFlowMap lam hlam N J).traj a b t (k + 1) =
      truncNext (x t) ⟨k, hkNJ⟩ := by
    rw [ShellFlowMap.traj_apply, truncatedFlowMap_apply_lt hlam N J ht ha hb hk1NJ,
      truncNext_of_lt (x t) (i := ⟨k, hkNJ⟩) hk1NJ]
  have hrhs : dyadicShellField lam (b t) ((truncatedFlowMap lam hlam N J).traj a b t) k =
      truncatedDyadicVecField lam N J (b t) (x t) ⟨k, hkNJ⟩ := by
    rw [dyadicShellField_def, hprev, hcurr, hnext,
      truncatedDyadicVecField_apply_of_lt lam N J (b t) (x t) hk]
  rw [hrhs]
  refine hcoord.congr (fun s hs ↦ ?_) hcurr
  simp [ShellFlowMap.traj_apply, truncatedFlowMap_apply_lt hlam N J hs ha hb hkNJ, x]

private lemma truncatedDyadicVecField_succ_zero {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) (b₀ : ℝ) (w : EuclideanSpace ℝ (Fin (N + 1 + J))) :
    truncatedDyadicVecField lam (N + 1) J b₀ w ⟨0, by omega⟩ =
      wavenumber lam 0 *
        dyadicCoupling lam b₀ (w ⟨0, by omega⟩) ((lam * w ⟨1, by omega⟩) / lam) := by
  have h0 : (0 : ℕ) < N + 1 := Nat.zero_lt_succ N
  have h1 : (0 : ℕ) + 1 < N + 1 + J := by omega
  rw [truncatedDyadicVecField_apply_of_lt lam (N + 1) J b₀ w (i := ⟨0, by omega⟩) h0,
    truncPrev_zero, truncNext_of_lt w (i := ⟨0, by omega⟩) h1, mul_div_cancel_left₀ _ hlam]

private lemma truncatedDyadicVecField_scaleUp_tail {lam : ℝ} (hlam : 0 ≤ lam) (N J : ℕ) (b₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin (N + 1 + J))) (i : Fin (N + J)) :
    let wTilde : EuclideanSpace ℝ (Fin (N + J)) :=
      toLp 2 fun m : Fin (N + J) ↦ lam * w ⟨m.1 + 1, by omega⟩
    truncatedDyadicVecField lam N J (lam * w ⟨0, by omega⟩) wTilde i =
      lam * truncatedDyadicVecField lam (N + 1) J b₀ w ⟨i.1 + 1, by omega⟩ := by
  intro wTilde
  set j : Fin (N + 1 + J) := ⟨i.1 + 1, by omega⟩
  have hprev : truncPrev (lam * w ⟨0, by omega⟩) wTilde i = lam * truncPrev b₀ w j := by
    rcases i with ⟨_ | m, hm⟩ <;> simp [j, wTilde]
  have hcurr : wTilde i = lam * w j := rfl
  have hnext : truncNext wTilde i = lam * truncNext w j := by
    by_cases h : i.1 + 1 < N + J
    · have hj : j.1 + 1 < N + 1 + J := by dsimp [j]; omega
      simp [truncNext_of_lt wTilde h, truncNext_of_lt w hj, wTilde, j]
    · have hj : ¬ j.1 + 1 < N + 1 + J := by dsimp [j]; omega
      simp [truncNext_of_not_lt wTilde h, truncNext_of_not_lt w hj]
  have hcoup :
      dyadicCoupling lam (truncPrev (lam * w ⟨0, by omega⟩) wTilde i) (wTilde i)
          (truncNext wTilde i) =
        lam ^ 2 * dyadicCoupling lam (truncPrev b₀ w j) (w j) (truncNext w j) := by
    rw [hprev, hcurr, hnext, dyadicCoupling_smul]
  have hdiss : |wTilde i| * wTilde i = lam ^ 2 * (|w j| * w j) := by
    rw [hcurr, abs_mul, abs_of_nonneg hlam]; ring
  rw [truncatedDyadicVecField_apply, truncatedDyadicVecField_apply, hcoup, hdiss,
    show j.1 = i.1 + 1 from rfl, wavenumber_succ]
  by_cases hi : i.1 < N
  · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]; ring
  · rw [ite_eq_right hi, ite_eq_right (fun hlt ↦ hi (Nat.lt_of_succ_lt_succ hlt))]; ring

private theorem isRGShellOneSol_truncated_firstShell {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    let x := truncatedODESol lam hlam (N + 1) J (truncProj (N + 1) J a) b
    let u₁ : ℝ → ℝ := fun t ↦ x t ⟨0, by omega⟩
    let xTilde : ℝ → EuclideanSpace ℝ (Fin (N + J)) :=
      fun t ↦ toLp 2 fun i : Fin (N + J) ↦ lam * x t ⟨i.1 + 1, by omega⟩
    IsRGShellOneSol lam (truncatedFlowMap lam hlam N J) a b u₁ ∧
      EqOn xTilde
        (truncatedODESol lam hlam N J (truncProj N J (scaleUp lam a)) (fun s ↦ lam * u₁ s))
        (Ici 0) := by
  intro x u₁ xTilde
  have hx := truncatedODESol_spec hlam (N + 1) J (truncProj (N + 1) J a) hb.continuousOn
  have hlam_u₁_cd : ContDiffOn ℝ 1 (fun s ↦ lam * u₁ s) (Ici 0) := by
    refine contDiffOn_one_const_mul lam (contDiffOn_one_of_hasDerivWithinAt
      (fun t ht ↦ (hasDerivWithinAt_coordinatewise_iff.mp (hx.hasDerivWithinAt ht)) ⟨0, by omega⟩)
      ?_)
    have h1 : (0 : ℕ) < N + 1 := Nat.zero_lt_succ N
    have h2 : (0 : ℕ) + 1 < N + 1 + J := by omega
    have hx_cont := continuousOn_euclidean_iff.mp hx.continuousOn
    have hrew : ∀ t, truncatedDyadicVecField lam (N + 1) J (b t) (x t) ⟨0, by omega⟩ =
        wavenumber lam 0 * ((b t) ^ 2 - lam * x t ⟨0, by omega⟩ * x t ⟨1, h2⟩) := fun t ↦ by
      rw [truncatedDyadicVecField_apply_of_lt lam (N + 1) J (b t) (x t) (i := ⟨0, by omega⟩) h1,
        truncPrev_zero, truncNext_of_lt (x t) (i := ⟨0, by omega⟩) h2, dyadicCoupling_def]
    have hrhs_cont0 : ContinuousOn (fun t ↦ wavenumber lam 0 *
        ((b t) ^ 2 - lam * x t ⟨0, by omega⟩ * x t ⟨1, h2⟩)) (Ici 0) :=
      continuousOn_const.mul ((hb.continuousOn.pow 2).sub
        ((continuousOn_const.mul (hx_cont ⟨0, by omega⟩)).mul (hx_cont ⟨1, h2⟩)))
    have hrhs_cont : ContinuousOn
        (fun t ↦ truncatedDyadicVecField lam (N + 1) J (b t) (x t) ⟨0, by omega⟩) (Ici 0) :=
      hrhs_cont0.congr fun t _ ↦ hrew t
    exact hrhs_cont
  have hu₁_cd : ContDiffOn ℝ 1 u₁ (Ici 0) := by
    have hdiv := contDiffOn_one_const_mul lam⁻¹ hlam_u₁_cd
    simpa only [inv_mul_cancel_left₀ hlam.ne'] using hdiv
  have hxTilde_sol : ODE.IsGlobalODESolutionIci
      (fun t u ↦ truncatedDyadicVecField lam N J (lam * u₁ t) u)
      (truncProj N J (scaleUp lam a)) xTilde := by
    refine ⟨continuousOn_euclidean_iff.mpr fun i ↦
        continuousOn_const.mul ((continuousOn_euclidean_iff.mp hx.continuousOn)
          ⟨i.1 + 1, by omega⟩),
      by ext i; simp [xTilde, x, scaleUp_apply],
      fun t ht ↦ hasDerivWithinAt_coordinatewise_iff.mpr fun i ↦ ?_⟩
    have hd_j := (hasDerivWithinAt_coordinatewise_iff.mp (hx.hasDerivWithinAt ht))
      ⟨i.1 + 1, by omega⟩
    have hscale := truncatedDyadicVecField_scaleUp_tail hlam.le N J (b t) (x t) i
    simpa only [xTilde, u₁, hscale] using hd_j.const_mul lam
  have hxTilde_eq := truncatedODESol_unique hlam N J (truncProj N J (scaleUp lam a))
    hlam_u₁_cd.continuousOn hxTilde_sol
  refine ⟨?_, hxTilde_eq⟩
  rw [isRGShellOneSol_iff]
  refine ⟨hu₁_cd, by simp [u₁, x], fun t ht ↦ ?_⟩
  have hd_0 := (hasDerivWithinAt_coordinatewise_iff.mp (hx.hasDerivWithinAt ht)) ⟨0, by omega⟩
  have h0NJ : 0 < N + J := by omega
  have hflow0 :
      (truncatedFlowMap lam hlam N J).flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) 0 =
        lam * x t ⟨1, by omega⟩ := by
    rw [truncatedFlowMap_apply_lt hlam N J ht (ha.scaleUp lam) hlam_u₁_cd h0NJ, ← hxTilde_eq ht]
  rw [hflow0, ← truncatedDyadicVecField_succ_zero hlam.ne' N hJ (b t) (x t)]
  exact hd_0

/-- **Renormalizability of `truncatedFlowMap`**: for `0 < lam`, `N : ℕ`, and `1 ≤ J`,
`truncatedFlowMap lam hlam N J` is renormalizable at inter-shell ratio `lam`. -/
theorem isRenormalizable_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) :
    IsRenormalizable lam (truncatedFlowMap lam hlam N J) := by
  rw [isRenormalizable_iff]
  intro a ha b hb
  let x := truncatedODESol lam hlam (N + 1) J (truncProj (N + 1) J a) b
  let u₁ : ℝ → ℝ := fun t ↦ x t ⟨0, by omega⟩
  obtain ⟨hu₁_sol, _⟩ := isRGShellOneSol_truncated_firstShell hlam N hJ ha hb
  refine ⟨u₁, hu₁_sol, fun v₁ hv₁ ↦ ?_⟩
  have hv₁_cd : ContDiffOn ℝ 1 (fun s ↦ lam * v₁ s) (Ici 0) :=
    contDiffOn_one_const_mul lam hv₁.contDiffOn
  set yTilde := truncatedODESol lam hlam N J (truncProj N J (scaleUp lam a)) (fun s ↦ lam * v₁ s)
  have hyTilde : ODE.IsGlobalODESolutionIci
      (fun t u ↦ truncatedDyadicVecField lam N J (lam * v₁ t) u)
      (truncProj N J (scaleUp lam a)) yTilde :=
    truncatedODESol_spec hlam N J (truncProj N J (scaleUp lam a)) hv₁_cd.continuousOn
  let y : ℝ → EuclideanSpace ℝ (Fin (N + 1 + J)) := fun t ↦
    toLp 2 fun j : Fin (N + 1 + J) ↦
      if hj : j.1 = 0 then v₁ t else yTilde t ⟨j.1 - 1, by omega⟩ / lam
  have hy_tail : ∀ t : ℝ,
      (toLp 2 fun i : Fin (N + J) ↦ lam * y t ⟨i.1 + 1, by omega⟩) = yTilde t := fun t ↦ by
    ext i; simp [y, mul_div_cancel₀ _ hlam.ne']
  have hy_sol : ODE.IsGlobalODESolutionIci
      (fun t u ↦ truncatedDyadicVecField lam (N + 1) J (b t) u)
      (truncProj (N + 1) J a) y := by
    refine ⟨continuousOn_euclidean_iff.mpr fun j ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · rcases j with ⟨_ | m, hm⟩
      · simpa [y] using hv₁.continuousOn
      · change ContinuousOn (fun τ ↦ yTilde τ ⟨m, by omega⟩ / lam) (Ici 0)
        exact ((continuousOn_euclidean_iff.mp hyTilde.continuousOn) ⟨m, by omega⟩).div_const lam
    · ext ⟨_ | m, hm⟩
      · simpa [y] using hv₁.2.1
      · simp [y, yTilde, scaleUp_apply, mul_div_cancel_left₀ _ hlam.ne']
    · refine hasDerivWithinAt_coordinatewise_iff.mpr fun j ↦ ?_
      rcases j with ⟨_ | m, hm⟩
      · have h0NJ : 0 < N + J := by omega
        have hflow0 :
            (truncatedFlowMap lam hlam N J).flow t (scaleUp lam a) (fun s ↦ lam * v₁ s) 0 =
              yTilde t ⟨0, h0NJ⟩ :=
          truncatedFlowMap_apply_lt hlam N J ht (ha.scaleUp lam) hv₁_cd h0NJ
        have hy1 : lam * y t ⟨1, by omega⟩ = yTilde t ⟨0, h0NJ⟩ := by
          simpa [y] using mul_div_cancel₀ (yTilde t ⟨0, h0NJ⟩) hlam.ne'
        have hrhs : truncatedDyadicVecField lam (N + 1) J (b t) (y t) ⟨0, hm⟩ =
            wavenumber lam 0 *
              dyadicCoupling lam (b t) (v₁ t)
                ((truncatedFlowMap lam hlam N J).flow t (scaleUp lam a) (fun s ↦ lam * v₁ s) 0 /
                  lam) := by
          rw [truncatedDyadicVecField_succ_zero hlam.ne' N hJ (b t) (y t), hy1, hflow0]; rfl
        rw [hrhs]
        exact (isRGShellOneSol_iff.mp hv₁).2.2 t ht
      · let i : Fin (N + J) := ⟨m, by omega⟩
        have hd_i := (hasDerivWithinAt_coordinatewise_iff.mp (hyTilde.hasDerivWithinAt ht)) i
        have hscale := truncatedDyadicVecField_scaleUp_tail hlam.le N J (b t) (y t) i
        have hy0 : y t ⟨0, by omega⟩ = v₁ t := rfl
        rw [hy_tail t, hy0] at hscale
        have hdiv := hd_i.const_mul lam⁻¹
        rw [hscale, inv_mul_cancel_left₀ hlam.ne'] at hdiv
        simpa [y, i, div_eq_inv_mul] using hdiv
  have hy_eq := truncatedODESol_unique hlam (N + 1) J (truncProj (N + 1) J a) hb.continuousOn
    hy_sol
  intro t ht
  exact congr_arg (fun w : EuclideanSpace ℝ (Fin (N + 1 + J)) ↦ w ⟨0, by omega⟩) (hy_eq ht)

/-- **Exact renormalization group recursion** $\Phi^{(N+1, J)} = \mathcal{R}[\Phi^{(N, J)}]$ for
`0 < lam`, `N : ℕ`, and `1 ≤ J`. -/
theorem truncatedFlowMap_succ_eq_rgOp {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    truncatedFlowMap lam hlam (N + 1) J =
      rgOp lam hlam.ne' (truncatedFlowMap lam hlam N J)
        (isRenormalizable_truncatedFlowMap hlam N hJ) := by
  refine ShellFlowMap.ext_of_pos fun {t} ht {a} ha {b} hb ↦ ?_
  let hRen : IsRenormalizable lam (truncatedFlowMap lam hlam N J) :=
    isRenormalizable_truncatedFlowMap hlam N hJ
  set x := truncatedODESol lam hlam (N + 1) J (truncProj (N + 1) J a) b
  let u₁ : ℝ → ℝ := fun s ↦ x s ⟨0, by omega⟩
  let xTilde : ℝ → EuclideanSpace ℝ (Fin (N + J)) :=
    fun s ↦ toLp 2 fun i : Fin (N + J) ↦ lam * x s ⟨i.1 + 1, by omega⟩
  obtain ⟨hu₁_sol, hxTilde_eq⟩ := isRGShellOneSol_truncated_firstShell hlam N hJ ha hb
  have hu₁_eq : EqOn u₁ (rgShellOneSol lam (truncatedFlowMap lam hlam N J) hRen a b) (Ici 0) :=
    rgShellOneSol_unique hRen ha hb hu₁_sol
  have hlam_u₁ : ContDiffOn ℝ 1 (fun s ↦ lam * u₁ s) (Ici 0) :=
    contDiffOn_one_const_mul lam hu₁_sol.contDiffOn
  have hlam_rg : ContDiffOn ℝ 1
      (fun s ↦ lam * rgShellOneSol lam (truncatedFlowMap lam hlam N J) hRen a b s) (Ici 0) :=
    contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hRen a b)
  have hflow_congr :
      (truncatedFlowMap lam hlam N J).flow t (scaleUp lam a)
          (fun s ↦ lam * rgShellOneSol lam (truncatedFlowMap lam hlam N J) hRen a b s) =
        (truncatedFlowMap lam hlam N J).flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) :=
    (truncatedFlowMap lam hlam N J).causal ht.le (ha.scaleUp lam) hlam_rg hlam_u₁
      fun s hs ↦ congr_arg (lam * ·) (hu₁_eq hs.1).symm
  rw [rgOp_apply hlam.ne' (truncatedFlowMap lam hlam N J) hRen ht.le ha hb,
    ← hu₁_eq ht.le, hflow_congr]
  ext (_ | m)
  · have h0 : 0 < N + 1 + J := by omega
    rw [prependShell_zero, truncatedFlowMap_apply_lt hlam (N + 1) J ht.le ha hb h0]
  · by_cases hm : m < N + J
    · have hm1 : m + 1 < N + 1 + J := by omega
      rw [prependShell_succ, truncatedFlowMap_apply_lt hlam (N + 1) J ht.le ha hb hm1,
        truncatedFlowMap_apply_lt hlam N J ht.le (ha.scaleUp lam) hlam_u₁ hm, ← hxTilde_eq ht.le]
      change x t ⟨m + 1, hm1⟩ = (lam * x t ⟨m + 1, hm1⟩) / lam
      rw [mul_div_cancel_left₀ _ hlam.ne']
    · have hge : N + J ≤ m := not_lt.mp hm
      have hge1 : N + 1 + J ≤ m + 1 := by omega
      rw [prependShell_succ, truncatedFlowMap_apply_ge_of_pos hlam (N + 1) J ht ha hb hge1,
        truncatedFlowMap_apply_ge_of_pos hlam N J ht (ha.scaleUp lam) hlam_u₁ hge, zero_div]

/-- Every `truncatedFlowMap lam hlam N J` with `0 < lam` and `1 ≤ J` is infinitely renormalizable.
-/
theorem isInfinitelyRenormalizable_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) :
    IsInfinitelyRenormalizable lam hlam.ne' (truncatedFlowMap lam hlam N J) :=
  isInfinitelyRenormalizable_of_tower hlam.ne' (fun K ↦ truncatedFlowMap lam hlam K J)
    (fun K ↦ isRenormalizable_truncatedFlowMap hlam K hJ)
    (fun K ↦ truncatedFlowMap_succ_eq_rgOp hlam K hJ) N

/-- **Canonical regularization theorem**: for `0 < lam`, `N : ℕ`, and `1 ≤ J`,
`truncatedFlowMap lam hlam N J` is a canonical regularization. -/
theorem isCanonicalRegularization_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) :
    IsCanonicalRegularization lam hlam.ne' (truncatedFlowMap lam hlam N J) :=
  isCanonicalRegularization_of_tower hlam.ne' (fun K ↦ truncatedFlowMap lam hlam K J)
    (isTimeScaleInvariant_truncatedFlowMap hlam 0 J)
    (fun K ↦ isRenormalizable_truncatedFlowMap hlam K hJ)
    (fun K ↦ truncatedFlowMap_succ_eq_rgOp hlam K hJ) N

/-- Iterating the RG operator `M` times on `truncatedFlowMap lam hlam N J` (`1 ≤ J`) produces
`truncatedFlowMap lam hlam (N + M) J`. -/
@[simp]
theorem rgIter_truncatedFlowMap {lam : ℝ} (hlam : 0 < lam) (N M : ℕ) {J : ℕ} (hJ : 1 ≤ J)
    (hInf : IsInfinitelyRenormalizable lam hlam.ne' (truncatedFlowMap lam hlam N J)) :
    rgIter lam hlam.ne' hInf M = truncatedFlowMap lam hlam (N + M) J := by
  have hirrel : hInf = isInfinitelyRenormalizable_truncatedFlowMap hlam N hJ :=
    Subsingleton.elim _ _
  rw [hirrel]
  exact rgIter_of_tower hlam.ne' (fun K ↦ truncatedFlowMap lam hlam K J)
    (fun K ↦ isRenormalizable_truncatedFlowMap hlam K hJ)
    (fun K ↦ truncatedFlowMap_succ_eq_rgOp hlam K hJ) N M

/-! ## Concrete Benchmark Initial & Boundary Data and Intended-Domain Non-Vacuity -/

/-- Regular benchmark initial shell sequence $\mathrm{IC}_1$: $a_n = 2^{-k_n}$ (`0`-indexed by
`k` for shell $n = k + 1$). -/
@[expose] noncomputable def dyadicIC1 (k : ℕ) : ℝ := (2 : ℝ) ^ (-(dyadicWavenumber k))

theorem dyadicIC1_def (k : ℕ) : dyadicIC1 k = (2 : ℝ) ^ (-(dyadicWavenumber k)) := rfl

@[simp, grind =]
theorem dyadicIC1_apply (k : ℕ) : dyadicIC1 k = (2 : ℝ) ^ (-(dyadicWavenumber k)) := rfl

theorem dyadicIC1_pos (k : ℕ) : 0 < dyadicIC1 k := Real.rpow_pos_of_pos two_pos _

/-- Rough power-law benchmark initial shell sequence $\mathrm{IC}_2$:
$a_n = k_n^{-1/4} (2 - \sin n)$ (`0`-indexed by `k` for shell $n = k + 1$). -/
@[expose] noncomputable def dyadicIC2 (k : ℕ) : ℝ :=
  (dyadicWavenumber k) ^ (-(1 / 4 : ℝ)) * (2 - Real.sin (k + 1))

theorem dyadicIC2_def (k : ℕ) :
    dyadicIC2 k = (dyadicWavenumber k) ^ (-(1 / 4 : ℝ)) * (2 - Real.sin (k + 1)) := rfl

@[simp, grind =]
theorem dyadicIC2_apply (k : ℕ) :
    dyadicIC2 k = (dyadicWavenumber k) ^ (-(1 / 4 : ℝ)) * (2 - Real.sin (k + 1)) := rfl

theorem dyadicIC2_pos (k : ℕ) : 0 < dyadicIC2 k :=
  mul_pos (Real.rpow_pos_of_pos (dyadicWavenumber_pos k) _)
    (by linarith [Real.sin_le_one (k + 1 : ℝ)])

/-- Benchmark smooth non-constant boundary forcing $b(t) = 2 - \cos t$. -/
@[expose] noncomputable def dyadicSimBC (t : ℝ) : ℝ := 2 - Real.cos t

theorem dyadicSimBC_def (t : ℝ) : dyadicSimBC t = 2 - Real.cos t := rfl

@[simp, grind =]
theorem dyadicSimBC_apply (t : ℝ) : dyadicSimBC t = 2 - Real.cos t := rfl

theorem dyadicSimBC_zero : dyadicSimBC 0 = 1 := by
  rw [dyadicSimBC_def, Real.cos_zero]; norm_num

theorem dyadicSimBC_pos (t : ℝ) : 0 < dyadicSimBC t := by
  rw [dyadicSimBC_def]; linarith [Real.cos_le_one t]

/-- Finite shell kinetic energy $\sum_{n \ge 1} a_n^2 < \infty$ of the regular state `dyadicIC1`.
-/
theorem hasFiniteShellEnergy_dyadicIC1 : HasFiniteShellEnergy dyadicIC1 := by
  rw [hasFiniteShellEnergy_iff]
  have hdom : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ)) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)).congr
      fun k ↦ (pow_succ' _ k).symm
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  have hk_real : ((k + 1 : ℕ) : ℝ) ≤ dyadicWavenumber k := by
    rw [dyadicWavenumber_eq]; exact_mod_cast (k + 1).lt_two_pow_self.le
  have hle_ic : dyadicIC1 k ≤ ((1 / 2 : ℝ)) ^ (k + 1) := by
    rw [dyadicIC1_def]
    calc (2 : ℝ) ^ (-(dyadicWavenumber k))
        ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hk_real)
      _ = ((2 : ℝ) ^ (k + 1))⁻¹ := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
      _ = ((1 / 2 : ℝ)) ^ (k + 1) := by rw [one_div, inv_pow]
  calc (dyadicIC1 k) ^ 2
      ≤ (((1 / 2 : ℝ)) ^ (k + 1)) ^ 2 :=
        (sq_le_sq₀ (dyadicIC1_pos k).le (by positivity)).mpr hle_ic
    _ = ((1 / 4 : ℝ)) ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Finite shell kinetic energy $\sum_{n \ge 1} a_n^2 < \infty$ of the rough state `dyadicIC2`. -/
theorem hasFiniteShellEnergy_dyadicIC2 : HasFiniteShellEnergy dyadicIC2 := by
  rw [hasFiniteShellEnergy_iff]
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg two_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hdom : Summable (fun k : ℕ ↦ 9 * r ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (9 * r)).congr fun k ↦ by
      rw [pow_succ']; ring
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  have hsin_low : 0 ≤ 2 - Real.sin (k + 1) := by linarith [Real.sin_le_one (k + 1 : ℝ)]
  have hsin_up : 2 - Real.sin (k + 1) ≤ 3 := by linarith [Real.neg_one_le_sin (k + 1 : ℝ)]
  have hsin_sq : (2 - Real.sin (k + 1)) ^ 2 ≤ 9 := by
    calc (2 - Real.sin (k + 1)) ^ 2 ≤ (3 : ℝ) ^ 2 := (sq_le_sq₀ hsin_low (by norm_num)).mpr hsin_up
      _ = 9 := by norm_num
  have hrpow_sq : ((dyadicWavenumber k) ^ (-(1 / 4 : ℝ))) ^ 2 = r ^ (k + 1) := by
    rw [dyadicWavenumber_eq, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
    dsimp only [r]
    rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul two_pos.le]
    congr 1; ring
  rw [dyadicIC2_def, mul_pow, hrpow_sq, mul_comm]
  exact mul_le_mul_of_nonneg_right hsin_sq (pow_nonneg hr0 _)

/-- The benchmark boundary function `dyadicSimBC` is $C^1$ on `ℝ`. -/
theorem contDiff_dyadicSimBC : ContDiff ℝ 1 dyadicSimBC :=
  contDiff_const.sub Real.contDiff_cos

/-- Continuity of `dyadicSimBC` on `[0, ∞)`. -/
theorem continuousOn_dyadicSimBC : ContinuousOn dyadicSimBC (Ici 0) :=
  contDiff_dyadicSimBC.continuous.continuousOn

/-- **Joint intended-domain non-vacuity theorem**: for every buffer width `1 ≤ J` and cutoff level
`N : ℕ`, `dyadicTruncatedFlowMap N J` is a canonical regularization satisfying the exact RG
recursion `dyadicTruncatedFlowMap (N + 1) J = rgOp 2 two_ne_zero (dyadicTruncatedFlowMap N J) _`,
and on both positive non-degenerate benchmark states `(dyadicIC1, dyadicSimBC)` and
`(dyadicIC2, dyadicSimBC)` its trajectories satisfy the ideal dyadic equations at all shells
`k < N` and have finite shell kinetic energy at every `t ≥ 0`. -/
theorem dyadicTruncated_sim_nonvacuity {J : ℕ} (hJ : 1 ≤ J) (N : ℕ) :
    IsCanonicalRegularization 2 two_ne_zero (dyadicTruncatedFlowMap N J) ∧
      dyadicTruncatedFlowMap (N + 1) J =
        rgOp 2 two_ne_zero (dyadicTruncatedFlowMap N J)
          (isRenormalizable_truncatedFlowMap two_pos N hJ) ∧
      0 < dyadicIC1 0 ∧ 0 < dyadicIC2 0 ∧ 0 < dyadicSimBC 0 ∧
      ContDiff ℝ 1 dyadicSimBC ∧
      HasFiniteShellEnergy dyadicIC1 ∧ HasFiniteShellEnergy dyadicIC2 ∧
      (∀ k < N,
        IsIdealDyadicShellAt 2 dyadicSimBC
          ((dyadicTruncatedFlowMap N J).traj dyadicIC1 dyadicSimBC) k ∧
        IsIdealDyadicShellAt 2 dyadicSimBC
          ((dyadicTruncatedFlowMap N J).traj dyadicIC2 dyadicSimBC) k) ∧
      ∀ t ∈ Ici 0,
        HasFiniteShellEnergy ((dyadicTruncatedFlowMap N J).flow t dyadicIC1 dyadicSimBC) ∧
        HasFiniteShellEnergy ((dyadicTruncatedFlowMap N J).flow t dyadicIC2 dyadicSimBC) := by
  have hN : IsNLevelRegularization 2 N (dyadicTruncatedFlowMap N J) :=
    isNLevelRegularization_truncatedFlowMap two_pos N hJ
  rw [isNLevelRegularization_iff] at hN
  have hbc : ContDiffOn ℝ 1 dyadicSimBC (Ici 0) := contDiff_dyadicSimBC.contDiffOn
  exact ⟨isCanonicalRegularization_truncatedFlowMap two_pos N hJ,
    truncatedFlowMap_succ_eq_rgOp two_pos N hJ,
    dyadicIC1_pos 0, dyadicIC2_pos 0, dyadicSimBC_pos 0, contDiff_dyadicSimBC,
    hasFiniteShellEnergy_dyadicIC1, hasFiniteShellEnergy_dyadicIC2,
    fun k hk ↦ ⟨hN hasFiniteShellEnergy_dyadicIC1 hbc k hk,
      hN hasFiniteShellEnergy_dyadicIC2 hbc k hk⟩,
    fun t ht ↦
      ⟨hasFiniteShellEnergy_truncatedFlowMap two_pos N J hasFiniteShellEnergy_dyadicIC1 hbc ht,
        hasFiniteShellEnergy_truncatedFlowMap two_pos N J hasFiniteShellEnergy_dyadicIC2 hbc ht⟩⟩

/-- Specialization of `dyadicTruncated_sim_nonvacuity` to the three numerical-simulation models
`J ∈ {1, 2, 3}` across all cutoff levels `N : ℕ`. -/
theorem dyadicTruncated_sim_models_123 :
    ∀ J ∈ ({1, 2, 3} : Finset ℕ), ∀ N : ℕ, ∃ hJ : 1 ≤ J,
      IsCanonicalRegularization 2 two_ne_zero (dyadicTruncatedFlowMap N J) ∧
        dyadicTruncatedFlowMap (N + 1) J =
          rgOp 2 two_ne_zero (dyadicTruncatedFlowMap N J)
            (isRenormalizable_truncatedFlowMap two_pos N hJ) ∧
        (∀ k < N,
          IsIdealDyadicShellAt 2 dyadicSimBC
            ((dyadicTruncatedFlowMap N J).traj dyadicIC1 dyadicSimBC) k ∧
          IsIdealDyadicShellAt 2 dyadicSimBC
            ((dyadicTruncatedFlowMap N J).traj dyadicIC2 dyadicSimBC) k) ∧
        ∀ t ∈ Ici 0,
          HasFiniteShellEnergy ((dyadicTruncatedFlowMap N J).flow t dyadicIC1 dyadicSimBC) ∧
          HasFiniteShellEnergy ((dyadicTruncatedFlowMap N J).flow t dyadicIC2 dyadicSimBC) := by
  intro J hJmem N
  have hJ : 1 ≤ J := by simp at hJmem; omega
  obtain ⟨hCan, hRG, _, _, _, _, _, _, hIdeal, hE⟩ := dyadicTruncated_sim_nonvacuity hJ N
  exact ⟨hJ, hCan, hRG, hIdeal, hE⟩

end Papers.arxiv_2408_04659
