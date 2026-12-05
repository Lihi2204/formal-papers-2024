module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan, Rakesh
   Kumar, "Compact finite-difference scheme for some Sobolev type equations with Dirichlet
   boundary conditions", arXiv:2411.18445, https://arxiv.org/abs/2411.18445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2411_18445.Defs

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_18445.StencilOrder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Space-Time Local Truncation Error of the Compact6 Scheme

This module proves the space-time local truncation error theorem (`LRRmain.tex:322-324`,
) for the sixth-order compact finite-difference (`Compact6`) spatial
discretization paired with forward Euler time stepping from Salian, Rathan, and Kumar
(`arXiv:2411.18445`), in both stencil residual form and $\mathcal{A}_1^{-1}, \mathcal{A}_2^{-1}$
differentiation-matrix operator form, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_18445.forwardEuler_sobolev_truncation_isBigO`: $O(\tau)$ temporal truncation
  error for the forward Euler approximation of $u_t - \delta u_{xxt}$.
* `Papers.arxiv_2411_18445.compact6_local_truncation_error_sub` and
  `Papers.arxiv_2411_18445.compact6_local_truncation_error`: stencil residual form of the
  $O(|\tau| + |h|^6)$ space-time local truncation error (`LRRmain.tex:322-324`).
* `Papers.arxiv_2411_18445.compact6FirstGhostRhs` and
  `Papers.arxiv_2411_18445.compact6SecondGhostRhs`: exact-boundary right-hand-side grid vectors
  for the tridiagonal systems $\mathcal{A}_1 \mathbf{u}' = \frac{1}{h} \mathcal{B}_1 \mathbf{u}$
  and $\mathcal{A}_2 \mathbf{u}'' = \frac{1}{h^2} \mathcal{B}_2 \mathbf{u}$.
* `Papers.arxiv_2411_18445.compact6_matrix_local_truncation_error`: matrix-operator form of the
  $O(|\tau| + |h|^6)$ local truncation error using $\mathcal{A}_1^{-1}$ and $\mathcal{A}_2^{-1}$
  in the $\ell^\infty$ grid norm (`LRRmain.tex:315-324`, ,
  ).

## Source correspondence

* `LRRmain.tex:303-324`: semi-discrete and fully
  discrete matrix equations and local truncation error of order $\mathcal{O}(\tau + h^6)$.
-/

public section

open Filter Topology
open scoped Asymptotics Matrix Nat

namespace Papers.arxiv_2411_18445

/-! ### Forward Euler Temporal Truncation Error & Stencil Residual Form -/

private lemma taylorWithinEval_one_univ (f : ℝ → ℝ) (a b : ℝ) :
    taylorWithinEval f 1 Set.univ a b = f a + deriv f a * (b - a) := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    smul_eq_mul]
  rw [iteratedDeriv_one]
  ring

private lemma forwardEuler_isBigO {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    (fun τ : ℝ ↦ (g (t + τ) - g t) / τ - deriv g t) =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ) := by
  have hev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 g s := hg.eventually (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hev
  have hcont_at : ContinuousAt (iteratedDeriv 2 g) t := by
    have hcd : ContinuousAt (iteratedFDeriv ℝ 2 g) t := hg.continuousAt_iteratedFDeriv (by simp)
    have hcomp :=
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.continuousAt.comp hcd
    rwa [← iteratedDeriv_eq_equiv_comp] at hcomp
  have hnorm_lt : ∀ᶠ s in 𝓝 t, |iteratedDeriv 2 g s| < |iteratedDeriv 2 g t| + 1 :=
    (continuous_abs.continuousAt.comp hcont_at).tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hnorm_lt
  set R : ℝ := min r₀ r₁
  have hR_pos : 0 < R := lt_min hr₀_pos hr₁_pos
  set M : ℝ := |iteratedDeriv 2 g t| + 1
  refine Asymptotics.isBigO_iff.mpr ⟨M / 2, ?_⟩
  have hp : {τ : ℝ | |τ| < R ∧ τ ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (0 : ℝ) R, Metric.ball_mem_nhds 0 hR_pos, fun τ hτ ↦ ?_⟩
    exact ⟨by simpa [Real.dist_eq] using hτ.1, hτ.2⟩
  filter_upwards [hp] with τ ⟨hτ_lt, hτ_ne⟩
  have huIcc_sub : Set.uIcc t (t + τ) ⊆ Metric.ball t R := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : |s - t| ≤ |(t + τ) - t| := Set.abs_sub_left_of_mem_uIcc hs
    rw [add_sub_cancel_left] at hle
    exact hle.trans_lt hτ_lt
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 1) (M := M) (x₀ := t)
    (x := t + τ)
    (fun s hs ↦ hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) (huIcc_sub hs)))
    (fun s hs ↦ le_of_lt (hr₁_ball (Metric.ball_subset_ball (min_le_right _ _)
      (huIcc_sub (Set.uIoo_subset_uIcc_self hs)))))
  rw [taylorWithinEval_one_univ, add_sub_cancel_left] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hdiv_eq : |(g (t + τ) - g t) / τ - deriv g t| =
      |g (t + τ) - (g t + deriv g t * τ)| / |τ| := by
    rw [← abs_div]
    congr 1
    field_simp [hτ_ne]
    ring
  rw [hdiv_eq, div_le_iff₀ (abs_pos.mpr hτ_ne)]
  calc
    |g (t + τ) - (g t + deriv g t * τ)| ≤ M * |τ| ^ 2 / ((2 : ℕ) ! : ℝ) := hrem
    _ = M / 2 * |τ| * |τ| := by rw [mul_assoc, ← sq]; norm_num [Nat.factorial]; ring

/-- First-order forward Euler temporal truncation error for the dispersive Sobolev combination
$u_t - \delta u_{xxt}$ when $u(x, \cdot)$ and $u_{xx}(x, \cdot)$ are $C^2$ near $t$. -/
theorem forwardEuler_sobolev_truncation_isBigO {u : ℝ → ℝ → ℝ} {x t δ : ℝ}
    (ht_u : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (ht_uxx : ContDiffAt ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t) :
    (fun τ : ℝ ↦
      (u x (t + τ) - u x t) / τ -
        δ * ((iteratedDeriv 2 (fun y ↦ u y (t + τ)) x -
          iteratedDeriv 2 (fun y ↦ u y t) x) / τ) -
        (deriv (fun s ↦ u x s) t -
          δ * deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t))
      =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ) := by
  have h1 := forwardEuler_isBigO ht_u
  have h2 := (forwardEuler_isBigO ht_uxx).const_mul_left δ
  refine (h1.sub h2).congr_left fun τ ↦ ?_
  ring

/-- **Theorem 2.1 (`LRRmain.tex:322-324`, , stencil residual difference)**
without assuming the PDE residual vanishes: comparing forward-Euler time stepping and the Compact6
spatial stencils against `quasiLinearSobolevResidual` yields an $O(|\tau| + |h|^6)$ error as
$(\tau, h) \to (0, 0)$ with $\tau \ne 0, h \ne 0$. -/
theorem compact6_local_truncation_error_sub (f' : ℝ → ℝ) (γ δ : ℝ) (g u : ℝ → ℝ → ℝ)
    {x t : ℝ} (hu_x : ContDiffAt ℝ 8 (fun y ↦ u y t) x)
    (hu_t : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hu_xxt : ContDiffAt ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t) :
    (fun p : ℝ × ℝ ↦
      (u x (t + p.1) - u x t) / p.1 -
        δ * ((iteratedDeriv 2 (fun y ↦ u y (t + p.1)) x -
          iteratedDeriv 2 (fun y ↦ u y t) x) / p.1) +
        f' (u x t) * (deriv (fun y ↦ u y t) x +
          (compact6FirstLhs (deriv (fun y ↦ u y t)) x p.2 -
            compact6FirstRhs (fun y ↦ u y t) x p.2)) -
        γ * (iteratedDeriv 2 (fun y ↦ u y t) x +
          (compact6SecondLhs (iteratedDeriv 2 (fun y ↦ u y t)) x p.2 -
            compact6SecondRhs (fun y ↦ u y t) x p.2)) -
        g x t -
      quasiLinearSobolevResidual f' γ δ g u
        (fun y s ↦ deriv (fun r ↦ u y r) s)
        (fun y s ↦ deriv (fun z ↦ u z s) y)
        (fun y s ↦ iteratedDeriv 2 (fun z ↦ u z s) y)
        (fun y s ↦ deriv (fun r ↦ iteratedDeriv 2 (fun z ↦ u z r) y) s) x t)
      =O[𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)] (fun p : ℝ × ℝ ↦ |p.1| + |p.2| ^ 6) := by
  have hτ : (fun τ : ℝ ↦
      (u x (t + τ) - u x t) / τ -
        δ * ((iteratedDeriv 2 (fun y ↦ u y (t + τ)) x -
          iteratedDeriv 2 (fun y ↦ u y t) x) / τ) -
        (deriv (fun s ↦ u x s) t -
          δ * deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t))
      =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ) :=
    forwardEuler_sobolev_truncation_isBigO hu_t hu_xxt
  have hh1 := (compact6First_truncation_isBigO (hu_x.of_le (by norm_num))).const_mul_left
    (f' (u x t))
  have hh2 := (compact6Second_truncation_isBigO hu_x).const_mul_left γ
  have hh : (fun h : ℝ ↦
      f' (u x t) * (compact6FirstLhs (deriv (fun y ↦ u y t)) x h -
        compact6FirstRhs (fun y ↦ u y t) x h) -
      γ * (compact6SecondLhs (iteratedDeriv 2 (fun y ↦ u y t)) x h -
        compact6SecondRhs (fun y ↦ u y t) x h))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) :=
    hh1.sub hh2
  have hsum :=
    (hτ.comp_tendsto (Filter.tendsto_fst (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).add_add
      (hh.comp_tendsto (Filter.tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))))
  refine hsum.congr ?_ ?_
  · intro p
    rw [quasiLinearSobolevResidual_def]
    dsimp only [Function.comp_def]
    ring
  · intro p
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]

/-- **Theorem 2.1 (`LRRmain.tex:322-324`, , stencil residual form)**:
when $u$ solves the quasi-linear Sobolev-type PDE (`quasiLinearSobolevResidual = 0`) at $(x, t)$
with $C^8$ spatial regularity and $C^2$ temporal regularity, the combined Compact6 + forward Euler
local truncation error is $O(|\tau| + |h|^6)$. -/
theorem compact6_local_truncation_error {f' : ℝ → ℝ} {γ δ : ℝ} {g u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hu_x : ContDiffAt ℝ 8 (fun y ↦ u y t) x)
    (hu_t : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hu_xxt : ContDiffAt ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t)
    (hpde : quasiLinearSobolevResidual f' γ δ g u
      (fun y s ↦ deriv (fun r ↦ u y r) s)
      (fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun y s ↦ iteratedDeriv 2 (fun z ↦ u z s) y)
      (fun y s ↦ deriv (fun r ↦ iteratedDeriv 2 (fun z ↦ u z r) y) s) x t = 0) :
    (fun p : ℝ × ℝ ↦
      (u x (t + p.1) - u x t) / p.1 -
        δ * ((iteratedDeriv 2 (fun y ↦ u y (t + p.1)) x -
          iteratedDeriv 2 (fun y ↦ u y t) x) / p.1) +
        f' (u x t) * (deriv (fun y ↦ u y t) x +
          (compact6FirstLhs (deriv (fun y ↦ u y t)) x p.2 -
            compact6FirstRhs (fun y ↦ u y t) x p.2)) -
        γ * (iteratedDeriv 2 (fun y ↦ u y t) x +
          (compact6SecondLhs (iteratedDeriv 2 (fun y ↦ u y t)) x p.2 -
            compact6SecondRhs (fun y ↦ u y t) x p.2)) -
        g x t)
      =O[𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)] (fun p : ℝ × ℝ ↦ |p.1| + |p.2| ^ 6) := by
  simpa only [hpde, sub_zero] using
    compact6_local_truncation_error_sub f' γ δ g u hu_x hu_t hu_xxt

/-! ### Matrix-Operator Form of the Local Truncation Error -/

/-- Exact-boundary right-hand-side vector for the $N \times N$ tridiagonal Compact6
first-derivative system on the grid $x_j = x_0 + j h$ ($0 \le j < N$), incorporating the boundary
derivative terms at $x_0 - h$ and $x_0 + N h$. -/
noncomputable def compact6FirstGhostRhs (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun j ↦ compact6FirstRhs u (x₀ + (j : ℝ) * h) h -
    (if (j : ℕ) = 0 then (1 / 3 : ℝ) * deriv u (x₀ - h) else 0) -
    (if (j : ℕ) + 1 = N then (1 / 3 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0)

theorem compact6FirstGhostRhs_def (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) (j : Fin N) :
    compact6FirstGhostRhs u x₀ h N j =
      compact6FirstRhs u (x₀ + (j : ℝ) * h) h -
        (if (j : ℕ) = 0 then (1 / 3 : ℝ) * deriv u (x₀ - h) else 0) -
        (if (j : ℕ) + 1 = N then (1 / 3 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0) := by
  simp only [compact6FirstGhostRhs]

/-- Exact-boundary right-hand-side vector for the $N \times N$ tridiagonal Compact6
second-derivative system on the grid $x_j = x_0 + j h$ ($0 \le j < N$), incorporating the boundary
second-derivative terms at $x_0 - h$ and $x_0 + N h$. -/
noncomputable def compact6SecondGhostRhs (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun j ↦ compact6SecondRhs u (x₀ + (j : ℝ) * h) h -
    (if (j : ℕ) = 0 then (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ - h) else 0) -
    (if (j : ℕ) + 1 = N then (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (N : ℝ) * h) else 0)

theorem compact6SecondGhostRhs_def (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) (j : Fin N) :
    compact6SecondGhostRhs u x₀ h N j =
      compact6SecondRhs u (x₀ + (j : ℝ) * h) h -
        (if (j : ℕ) = 0 then (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ - h) else 0) -
        (if (j : ℕ) + 1 = N then (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (N : ℝ) * h) else 0) := by
  simp only [compact6SecondGhostRhs]

private lemma compact6A1_mulVec_sub_ghostRhs (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) (j : Fin N) :
    (compact6A1 N *ᵥ (fun k ↦ deriv u (x₀ + (k : ℝ) * h)) -
      compact6FirstGhostRhs u x₀ h N) j =
      compact6FirstLhs (deriv u) (x₀ + (j : ℝ) * h) h -
        compact6FirstRhs u (x₀ + (j : ℝ) * h) h := by
  rw [Pi.sub_apply, compact6FirstLhs_def, compact6FirstGhostRhs_def]
  have hmul : (compact6A1 N *ᵥ (fun k ↦ deriv u (x₀ + (k : ℝ) * h))) j =
      deriv u (x₀ + (j : ℝ) * h) +
        (if (j : ℕ) = 0 then 0 else (1 / 3 : ℝ) * deriv u (x₀ + (j : ℝ) * h - h)) +
        (if (j : ℕ) + 1 = N then 0 else (1 / 3 : ℝ) * deriv u (x₀ + (j : ℝ) * h + h)) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [compact6A1_apply]
    have hsplit : ∑ k : Fin N,
        (if j = k then (1 : ℝ)
          else if (j : ℕ) + 1 = k ∨ (k : ℕ) + 1 = j then 1 / 3 else 0) *
          deriv u (x₀ + (k : ℝ) * h) =
        (∑ k : Fin N, if k = j then deriv u (x₀ + (k : ℝ) * h) else 0) +
          (∑ k : Fin N, if (k : ℕ) + 1 = j then (1 / 3 : ℝ) * deriv u (x₀ + (k : ℝ) * h) else 0) +
          (∑ k : Fin N, if (k : ℕ) = (j : ℕ) + 1 then
            (1 / 3 : ℝ) * deriv u (x₀ + (k : ℝ) * h) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hkj : k ≠ j := Ne.symm hjk
        by_cases hpred : (k : ℕ) + 1 = (j : ℕ)
        · have hsucc : ¬((j : ℕ) + 1 = (k : ℕ)) := by omega
          have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
          simp [hjk, hkj, hpred, hsucc, hne]
        · by_cases hsucc : (j : ℕ) + 1 = (k : ℕ)
          · have hkeq : (k : ℕ) = (j : ℕ) + 1 := Eq.symm hsucc
            simp only [hjk, hkj, hpred, ↓reduceIte]
            simp [hkeq]
          · have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
            simp [hjk, hkj, hpred, hsucc, hne]
    rw [hsplit]
    congr 1
    · congr 1
      · simp [Finset.sum_ite_eq']
      · by_cases hj0 : (j : ℕ) = 0
        · simp [hj0]
        · have hlt : (j : ℕ) - 1 < N := by omega
          let k₀ : Fin N := ⟨(j : ℕ) - 1, hlt⟩
          have heq : (Finset.univ.sum fun k : Fin N ↦
              if (k : ℕ) + 1 = (j : ℕ) then
                (1 / 3 : ℝ) * deriv u (x₀ + (k : ℝ) * h) else 0) =
              (1 / 3 : ℝ) * deriv u (x₀ + (k₀ : ℝ) * h) := by
            rw [Finset.sum_eq_single k₀]
            · simp [k₀, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            · intro k _ hk
              have hne : (k : ℕ) + 1 ≠ (j : ℕ) := by
                intro h
                apply hk
                exact Fin.ext (by dsimp [k₀]; omega)
              simp [hne]
            · intro hk
              exact absurd (Finset.mem_univ k₀) hk
          simp only [heq, hj0, ↓reduceIte]
          have hcast : (k₀ : ℝ) = (j : ℝ) - 1 := by
            simp [k₀, Nat.cast_sub (Nat.pos_of_ne_zero hj0)]
          rw [hcast]
          ring
    · by_cases hjN : (j : ℕ) + 1 = N
      · simp only [hjN]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkN : (k : ℕ) ≠ N := by omega
        simp [hkN]
      · have hlt : (j : ℕ) + 1 < N := by omega
        let k₁ : Fin N := ⟨(j : ℕ) + 1, hlt⟩
        have heq : (Finset.univ.sum fun k : Fin N ↦
            if (k : ℕ) = (j : ℕ) + 1 then (1 / 3 : ℝ) * deriv u (x₀ + (k : ℝ) * h) else 0) =
            (1 / 3 : ℝ) * deriv u (x₀ + (k₁ : ℝ) * h) := by
          rw [Finset.sum_eq_single k₁]
          · simp [k₁]
          · intro k _ hk
            have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by
              intro h
              apply hk
              exact Fin.ext (by dsimp [k₁]; omega)
            simp [hne]
          · intro hk
            exact absurd (Finset.mem_univ k₁) hk
        simp only [heq, hjN, ↓reduceIte]
        have hcast : (k₁ : ℝ) = (j : ℝ) + 1 := by simp [k₁]
        rw [hcast]
        ring
  rw [hmul]
  by_cases h0 : (j : ℕ) = 0
  · by_cases hN : (j : ℕ) + 1 = N
    · have h1N : (N : ℝ) = 1 := by exact_mod_cast (by omega : N = 1)
      simp only [h0, zero_add] at hN
      simp only [h0, zero_add, hN, h1N, ↓reduceIte]
      ring
    · simp only [h0, zero_add] at hN
      simp only [h0, zero_add, hN, ↓reduceIte]
      ring
  · by_cases hN : (j : ℕ) + 1 = N
    · have hjN : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
      simp only [h0, hN, ↓reduceIte]
      have hex : x₀ + (j : ℝ) * h + h = x₀ + (N : ℝ) * h := by linear_combination h * hjN
      rw [hex]
      ring
    · simp only [h0, hN, ↓reduceIte]
      ring

private lemma compact6A2_mulVec_sub_ghostRhs (u : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) (j : Fin N) :
    (compact6A2 N *ᵥ (fun k ↦ iteratedDeriv 2 u (x₀ + (k : ℝ) * h)) -
      compact6SecondGhostRhs u x₀ h N) j =
      compact6SecondLhs (iteratedDeriv 2 u) (x₀ + (j : ℝ) * h) h -
        compact6SecondRhs u (x₀ + (j : ℝ) * h) h := by
  rw [Pi.sub_apply, compact6SecondLhs_def, compact6SecondGhostRhs_def]
  have hmul : (compact6A2 N *ᵥ (fun k ↦ iteratedDeriv 2 u (x₀ + (k : ℝ) * h))) j =
      iteratedDeriv 2 u (x₀ + (j : ℝ) * h) +
        (if (j : ℕ) = 0 then 0 else
          (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (j : ℝ) * h - h)) +
        (if (j : ℕ) + 1 = N then 0 else
          (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (j : ℝ) * h + h)) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [compact6A2_apply]
    have hsplit : ∑ k : Fin N,
        (if j = k then (1 : ℝ)
          else if (j : ℕ) + 1 = k ∨ (k : ℕ) + 1 = j then 2 / 11 else 0) *
          iteratedDeriv 2 u (x₀ + (k : ℝ) * h) =
        (∑ k : Fin N, if k = j then iteratedDeriv 2 u (x₀ + (k : ℝ) * h) else 0) +
          (∑ k : Fin N, if (k : ℕ) + 1 = j then
            (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k : ℝ) * h) else 0) +
          (∑ k : Fin N, if (k : ℕ) = (j : ℕ) + 1 then
            (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k : ℝ) * h) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hkj : k ≠ j := Ne.symm hjk
        by_cases hpred : (k : ℕ) + 1 = (j : ℕ)
        · have hsucc : ¬((j : ℕ) + 1 = (k : ℕ)) := by omega
          have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
          simp [hjk, hkj, hpred, hsucc, hne]
        · by_cases hsucc : (j : ℕ) + 1 = (k : ℕ)
          · have hkeq : (k : ℕ) = (j : ℕ) + 1 := Eq.symm hsucc
            simp only [hjk, hkj, hpred, ↓reduceIte]
            simp [hkeq]
          · have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
            simp [hjk, hkj, hpred, hsucc, hne]
    rw [hsplit]
    congr 1
    · congr 1
      · simp [Finset.sum_ite_eq']
      · by_cases hj0 : (j : ℕ) = 0
        · simp [hj0]
        · have hlt : (j : ℕ) - 1 < N := by omega
          let k₀ : Fin N := ⟨(j : ℕ) - 1, hlt⟩
          have heq : (Finset.univ.sum fun k : Fin N ↦
              if (k : ℕ) + 1 = (j : ℕ) then
                (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k : ℝ) * h) else 0) =
              (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k₀ : ℝ) * h) := by
            rw [Finset.sum_eq_single k₀]
            · simp [k₀, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            · intro k _ hk
              have hne : (k : ℕ) + 1 ≠ (j : ℕ) := by
                intro h
                apply hk
                exact Fin.ext (by dsimp [k₀]; omega)
              simp [hne]
            · intro hk
              exact absurd (Finset.mem_univ k₀) hk
          simp only [heq, hj0, ↓reduceIte]
          have hcast : (k₀ : ℝ) = (j : ℝ) - 1 := by
            simp [k₀, Nat.cast_sub (Nat.pos_of_ne_zero hj0)]
          rw [hcast]
          ring
    · by_cases hjN : (j : ℕ) + 1 = N
      · simp only [hjN]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkN : (k : ℕ) ≠ N := by omega
        simp [hkN]
      · have hlt : (j : ℕ) + 1 < N := by omega
        let k₁ : Fin N := ⟨(j : ℕ) + 1, hlt⟩
        have heq : (Finset.univ.sum fun k : Fin N ↦
            if (k : ℕ) = (j : ℕ) + 1 then
              (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k : ℝ) * h) else 0) =
            (2 / 11 : ℝ) * iteratedDeriv 2 u (x₀ + (k₁ : ℝ) * h) := by
          rw [Finset.sum_eq_single k₁]
          · simp [k₁]
          · intro k _ hk
            have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by
              intro h
              apply hk
              exact Fin.ext (by dsimp [k₁]; omega)
            simp [hne]
          · intro hk
            exact absurd (Finset.mem_univ k₁) hk
        simp only [heq, hjN, ↓reduceIte]
        have hcast : (k₁ : ℝ) = (j : ℝ) + 1 := by simp [k₁]
        rw [hcast]
        ring
  rw [hmul]
  by_cases h0 : (j : ℕ) = 0
  · by_cases hN : (j : ℕ) + 1 = N
    · have h1N : (N : ℝ) = 1 := by exact_mod_cast (by omega : N = 1)
      simp only [h0, zero_add] at hN
      simp only [h0, zero_add, hN, h1N, ↓reduceIte]
      ring
    · simp only [h0, zero_add] at hN
      simp only [h0, zero_add, hN, ↓reduceIte]
      ring
  · by_cases hN : (j : ℕ) + 1 = N
    · have hjN : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
      simp only [h0, hN, ↓reduceIte]
      have hex : x₀ + (j : ℝ) * h + h = x₀ + (N : ℝ) * h := by linear_combination h * hjN
      rw [hex]
      ring
    · simp only [h0, hN, ↓reduceIte]
      ring

private lemma isBigO_of_norm_le_mul {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {l : Filter α}
    {f : α → E} {g : α → F} {h : α → ℝ} {c : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ c * ‖g x‖) (hg : g =O[l] h) : f =O[l] h :=
  (Asymptotics.isBigO_iff.mpr ⟨c, Filter.Eventually.of_forall hf⟩).trans hg

private lemma isBigO_pi_of_forall {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}
    {f : α → ι → ℝ} {g : α → ℝ} (h : ∀ j : ι, (fun x ↦ f x j) =O[l] g) :
    f =O[l] g := by
  choose C hC using fun j ↦ (h j).exists_nonneg
  set M : ℝ := ∑ j : ι, C j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ (hC j).1
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  have h_all : ∀ᶠ x in l, ∀ j : ι, ‖f x j‖ ≤ M * ‖g x‖ := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(hC j).2.bound] with x hx
    have hle : C j ≤ M := Finset.single_le_sum (fun i _ ↦ (hC i).1) (Finset.mem_univ j)
    exact hx.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  filter_upwards [h_all] with x hx
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr hx

private lemma contDiffAt_iteratedDeriv2_joint {u : ℝ → ℝ → ℝ} {x₀ t : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 2 : ℕ) (Function.uncurry u) (x₀, t)) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ u y q.2) q.1) (x₀, t) := by
  let G : ℝ × ℝ → ℝ := fun q ↦ u q.2 q.1
  have hG : ContDiffAt ℝ (n + 2 : ℕ) G (t, x₀) :=
    hu.comp (t, x₀) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have h1 : ContDiffAt ℝ (n + 1 : ℕ)
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ G (q.1, y)) q.2 (1 : ℝ)) (t, x₀) :=
    hG.fderiv_snd_apply (by norm_cast) 1
  have h2 : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ G (q.1, z)) y (1 : ℝ)) q.2 (1 : ℝ))
      (t, x₀) :=
    h1.fderiv_snd_apply (by norm_cast) 1
  have h2' := h2.comp (x₀, t) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  refine h2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_def, G]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [fderiv_apply_one_eq_deriv]

private lemma unif_forwardEuler_shifted_isBigO {F : ℝ × ℝ → ℝ} {x₀ t : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, t)) (c : ℝ) :
    (fun p : ℝ × ℝ ↦
      (F (x₀ + c * p.2, t + p.1) - F (x₀ + c * p.2, t)) / p.1 -
        deriv (fun s ↦ F (x₀ + c * p.2, s)) t)
      =O[𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1) := by
  have hev : ∀ᶠ q in 𝓝 (x₀, t), ContDiffAt ℝ 2 F q := hF.eventually (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hev
  have hcont_f2 : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ F) q (0, 1) (0, 1)) (x₀, t) := by
    have hf2 : ContinuousAt (fderiv ℝ (fderiv ℝ F)) (x₀, t) :=
      ((hF.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero)
    exact ((hf2.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hnorm_lt : ∀ᶠ q in 𝓝 (x₀, t),
      |fderiv ℝ (fderiv ℝ F) q (0, 1) (0, 1)| <
        |fderiv ℝ (fderiv ℝ F) (x₀, t) (0, 1) (0, 1)| + 1 :=
    (continuous_abs.continuousAt.comp hcont_f2).tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hnorm_lt
  set R : ℝ := min r₀ r₁
  have hR_pos : 0 < R := lt_min hr₀_pos hr₁_pos
  set M : ℝ := |fderiv ℝ (fderiv ℝ F) (x₀, t) (0, 1) (0, 1)| + 1
  have hM_nonneg : 0 ≤ M := by positivity
  set δ₁ : ℝ := R / 2
  set δ₂ : ℝ := R / (2 * (|c| + 1))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨M / 2, ?_⟩
  have hp1 : {τ : ℝ | |τ| < δ₁ ∧ τ ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (0 : ℝ) δ₁, Metric.ball_mem_nhds 0 hδ₁_pos, fun τ hτ ↦ ?_⟩
    exact ⟨by simpa [Real.dist_eq] using hτ.1, hτ.2⟩
  have hp2 : {h : ℝ | |h| < δ₂ ∧ h ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (0 : ℝ) δ₂, Metric.ball_mem_nhds 0 hδ₂_pos, fun h hh ↦ ?_⟩
    exact ⟨by simpa [Real.dist_eq] using hh.1, hh.2⟩
  filter_upwards [Filter.prod_mem_prod hp1 hp2] with p ⟨⟨hτ_lt, hτ_ne⟩, ⟨hh_lt, _⟩⟩
  have hch_lt : |c * p.2| < R / 2 := by
    rw [abs_mul]
    calc
      |c| * |p.2| ≤ |c| * δ₂ := by gcongr
      _ < (|c| + 1) * δ₂ := by gcongr; linarith
      _ = R / 2 := by
        dsimp only [δ₂]
        have hne : |c| + 1 ≠ 0 := by positivity
        field_simp [hne]
  have hmem_ball : ∀ s ∈ Set.uIcc t (t + p.1), (x₀ + c * p.2, s) ∈ Metric.ball (x₀, t) R := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    have hs_le : |s - t| ≤ |(t + p.1) - t| := Set.abs_sub_left_of_mem_uIcc hs
    rw [add_sub_cancel_left] at hs_le
    exact max_lt (hch_lt.trans (by linarith))
      (hs_le.trans_lt (hτ_lt.trans (by dsimp only [δ₁]; linarith)))
  have hcd : ∀ s ∈ Set.uIcc t (t + p.1),
      ContDiffAt ℝ (2 + 1 - 1 : ℕ) (fun r ↦ F (x₀ + c * p.2, r)) s := by
    intro s hs
    have hFs := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) (hmem_ball s hs))
    exact hFs.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hbound : ∀ s ∈ Set.uIoo t (t + p.1),
      |iteratedDeriv 2 (fun r ↦ F (x₀ + c * p.2, r)) s| ≤ M := by
    intro s hs
    have hmem := hmem_ball s (Set.uIoo_subset_uIcc_self hs)
    have hFs := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hmem)
    have hderiv2 : iteratedDeriv 2 (fun r ↦ F (x₀ + c * p.2, r)) s =
        fderiv ℝ (fderiv ℝ F) (x₀ + c * p.2, s) (0, 1) (0, 1) := by
      have hcomp := TauCeti.iteratedDeriv_two_comp (f := F) (γ := fun r : ℝ ↦ (x₀ + c * p.2, r))
        (t := s) hFs (contDiffAt_const.prodMk contDiffAt_id)
      have hγ1 : deriv (fun r : ℝ ↦ (x₀ + c * p.2, r)) s = (0, 1) := by
        have hd : HasDerivAt (fun r : ℝ ↦ (x₀ + c * p.2, r)) (0, 1) s :=
          (hasDerivAt_const s (x₀ + c * p.2)).prodMk (hasDerivAt_id s)
        exact hd.deriv
      have hγ2 : iteratedDeriv 2 (fun r : ℝ ↦ (x₀ + c * p.2, r)) s = (0, 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hfun : deriv (fun r : ℝ ↦ (x₀ + c * p.2, r)) = fun _ : ℝ ↦ (0, (1 : ℝ)) := by
          funext r
          have hd : HasDerivAt (fun r : ℝ ↦ (x₀ + c * p.2, r)) (0, 1) r :=
            (hasDerivAt_const r (x₀ + c * p.2)).prodMk (hasDerivAt_id r)
          exact hd.deriv
        rw [hfun]
        exact deriv_const s (0, (1 : ℝ))
      simp only [hγ1, hγ2, Prod.mk_zero_zero, map_zero, add_zero] at hcomp
      exact hcomp
    rw [hderiv2]
    exact le_of_lt (hr₁_ball (Metric.ball_subset_ball (min_le_right _ _) hmem))
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := fun r ↦ F (x₀ + c * p.2, r))
    (n := 1) (M := M) (x₀ := t) (x := t + p.1) hcd hbound
  have hpoly : taylorWithinEval (fun r ↦ F (x₀ + c * p.2, r)) 1 Set.univ t (t + p.1) =
      F (x₀ + c * p.2, t) + deriv (fun r ↦ F (x₀ + c * p.2, r)) t * p.1 := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      add_sub_cancel_left, smul_eq_mul]
    rw [iteratedDeriv_one]
    ring
  rw [hpoly, add_sub_cancel_left] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hdiv_eq : |(F (x₀ + c * p.2, t + p.1) - F (x₀ + c * p.2, t)) / p.1 -
      deriv (fun s ↦ F (x₀ + c * p.2, s)) t| =
      |F (x₀ + c * p.2, t + p.1) - (F (x₀ + c * p.2, t) +
        deriv (fun r ↦ F (x₀ + c * p.2, r)) t * p.1)| / |p.1| := by
    rw [← abs_div]
    congr 1
    field_simp [hτ_ne]
    ring
  rw [hdiv_eq, div_le_iff₀ (abs_pos.mpr hτ_ne)]
  calc
    |F (x₀ + c * p.2, t + p.1) - (F (x₀ + c * p.2, t) +
        deriv (fun r ↦ F (x₀ + c * p.2, r)) t * p.1)|
      ≤ M * |p.1| ^ 2 / ((2 : ℕ) ! : ℝ) := hrem
    _ = M / 2 * |p.1| * |p.1| := by
      rw [mul_assoc, ← sq]
      norm_num [Nat.factorial]
      ring

private lemma compact6SecondRhs_timeErr_isBigO {u : ℝ → ℝ → ℝ} {x₀ t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x₀, t)) (c : ℝ) :
    (fun p : ℝ × ℝ ↦
      compact6SecondRhs (fun y ↦ (u y (t + p.1) - u y t) / p.1 -
        deriv (fun s ↦ u y s) t) (x₀ + c * p.2) p.2)
      =O[𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1) := by
  let Uxx : ℝ × ℝ → ℝ := fun q ↦ iteratedDeriv 2 (fun y ↦ u y q.2) q.1
  have hUxx : ContDiffAt ℝ 2 Uxx (x₀, t) := contDiffAt_iteratedDeriv2_joint hu
  have hev_u : ∀ᶠ q in 𝓝 (x₀, t), ContDiffAt ℝ 4 (Function.uncurry u) q := hu.eventually (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hev_u
  have hcont_uxxtt : ContinuousAt
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ Uxx) q (0, 1) (0, 1)) (x₀, t) :=
    ((hUxx.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.clm_apply continuousAt_const
  have hnorm_lt : ∀ᶠ q in 𝓝 (x₀, t),
      |fderiv ℝ (fderiv ℝ Uxx) q (0, 1) (0, 1)| <
        |fderiv ℝ (fderiv ℝ Uxx) (x₀, t) (0, 1) (0, 1)| + 1 :=
    (continuous_abs.continuousAt.comp hcont_uxxtt).tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hnorm_lt
  set R : ℝ := min r₀ r₁
  have hR_pos : 0 < R := lt_min hr₀_pos hr₁_pos
  set M : ℝ := |fderiv ℝ (fderiv ℝ Uxx) (x₀, t) (0, 1) (0, 1)| + 1
  have hM_nonneg : 0 ≤ M := by positivity
  set δ₁ : ℝ := R / 2
  set δ₂ : ℝ := R / (2 * (|c| + 3))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨(15 / 22 : ℝ) * M, ?_⟩
  have hp1 : {τ : ℝ | |τ| < δ₁ ∧ τ ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (0 : ℝ) δ₁, Metric.ball_mem_nhds 0 hδ₁_pos, fun τ hτ ↦ ?_⟩
    exact ⟨by simpa [Real.dist_eq] using hτ.1, hτ.2⟩
  have hp2 : {h : ℝ | |h| < δ₂ ∧ h ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (0 : ℝ) δ₂, Metric.ball_mem_nhds 0 hδ₂_pos, fun h hh ↦ ?_⟩
    exact ⟨by simpa [Real.dist_eq] using hh.1, hh.2⟩
  filter_upwards [Filter.prod_mem_prod hp1 hp2] with p ⟨⟨hτ_lt, hτ_ne⟩, ⟨hh_lt, hh_ne⟩⟩
  set τ : ℝ := p.1
  set h : ℝ := p.2
  set z : ℝ := x₀ + c * h
  let w : ℝ → ℝ := fun y ↦ (u y (t + τ) - u y t) / τ - deriv (fun s ↦ u y s) t
  have hball_y : ∀ y ∈ Set.uIcc (z - 2 * h) (z + 2 * h),
      ∀ s ∈ Set.uIcc t (t + τ), (y, s) ∈ Metric.ball (x₀, t) R := by
    intro y hy s hs
    have hy_le : |y - x₀| < R / 2 := by
      have hzw : |y - z| ≤ 2 * |h| := by
        have h1 : y ∈ Set.Icc (min (z - 2 * h) (z + 2 * h)) (max (z - 2 * h) (z + 2 * h)) := hy
        rw [Set.mem_Icc] at h1
        have ha : z - 2 * |h| ≤ z - 2 * h := by linarith [neg_abs_le h, le_abs_self h]
        have hb : z + 2 * h ≤ z + 2 * |h| := by linarith [neg_abs_le h, le_abs_self h]
        have ha' : z - 2 * |h| ≤ z + 2 * h := by linarith [neg_abs_le h, le_abs_self h]
        have hb' : z - 2 * h ≤ z + 2 * |h| := by linarith [neg_abs_le h, le_abs_self h]
        have hmin : z - 2 * |h| ≤ min (z - 2 * h) (z + 2 * h) := le_min ha ha'
        have hmax : max (z - 2 * h) (z + 2 * h) ≤ z + 2 * |h| := max_le hb' hb
        rw [abs_le]
        constructor <;> linarith
      calc
        |y - x₀| = |(y - z) + c * h| := by dsimp only [z]; ring_nf
        _ ≤ |y - z| + |c * h| := abs_add_le _ _
        _ ≤ 2 * |h| + |c| * |h| := by rw [abs_mul]; gcongr
        _ = (|c| + 2) * |h| := by ring
        _ ≤ (|c| + 2) * δ₂ := by gcongr
        _ < (|c| + 3) * δ₂ := by gcongr; linarith
        _ = R / 2 := by
          dsimp only [δ₂]
          have hne : |c| + 3 ≠ 0 := by positivity
          field_simp [hne]
    have hs_le : |s - t| ≤ |(t + τ) - t| := Set.abs_sub_left_of_mem_uIcc hs
    rw [add_sub_cancel_left] at hs_le
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hy_le.trans (by linarith))
      (hs_le.trans_lt (hτ_lt.trans (by dsimp only [δ₁]; linarith)))
  have hy_cd : ∀ y ∈ Set.uIcc (z - 2 * h) (z + 2 * h), ContDiffAt ℝ 2 w y := by
    intro y hy
    have h1 := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _)
      (hball_y y hy (t + τ) Set.right_mem_uIcc))
    have h2 := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _)
      (hball_y y hy t Set.left_mem_uIcc))
    have h1' : ContDiffAt ℝ (4 : ℕ) (Function.uncurry u) (y, t + τ) := h1
    have h2' : ContDiffAt ℝ (4 : ℕ) (Function.uncurry u) (y, t) := h2
    have hcd1 : ContDiffAt ℝ 2 (fun y' ↦ u y' (t + τ)) y :=
      (h1'.comp y (contDiff_prodMk_left (t + τ)).contDiffAt).of_le (by norm_num)
    have hcd2 : ContDiffAt ℝ 2 (fun y' ↦ u y' t) y :=
      (h2'.comp y (contDiff_prodMk_left t).contDiffAt).of_le (by norm_num)
    have hcd3 : ContDiffAt ℝ 2 (fun y' ↦ deriv (fun s ↦ u y' s) t) y := by
      have hswap : ContDiffAt ℝ ((2 : WithTop ℕ∞) + 1)
          (fun q : ℝ × ℝ ↦ Function.uncurry u (q.2, q.1)) (t, y) :=
        (h2'.comp (t, y) (contDiff_snd.prodMk contDiff_fst).contDiffAt).of_le (by norm_num)
      exact TauCeti.contDiffAt_deriv_slice_left hswap
    exact ((hcd1.sub hcd2).div_const τ).sub hcd3
  have hw2_bound : ∀ y ∈ Set.uIcc (z - 2 * h) (z + 2 * h), |iteratedDeriv 2 w y| ≤ M / 2 * |τ| := by
    intro y hy
    have hmem_t : ∀ s ∈ Set.uIcc t (t + τ), (y, s) ∈ Metric.ball (x₀, t) R :=
      fun s hs ↦ hball_y y hy s hs
    have h1 := hr₀_ball
      (Metric.ball_subset_ball (min_le_left _ _) (hmem_t (t + τ) Set.right_mem_uIcc))
    have h2 := hr₀_ball
      (Metric.ball_subset_ball (min_le_left _ _) (hmem_t t Set.left_mem_uIcc))
    have h1' : ContDiffAt ℝ (4 : ℕ) (Function.uncurry u) (y, t + τ) := h1
    have h2' : ContDiffAt ℝ (4 : ℕ) (Function.uncurry u) (y, t) := h2
    have hcd1_near : ContDiffAt ℝ 2 (fun y' ↦ u y' (t + τ)) y :=
      (h1'.comp y (contDiff_prodMk_left (t + τ)).contDiffAt).of_le (by norm_num)
    have hcd2_near : ContDiffAt ℝ 2 (fun y' ↦ u y' t) y :=
      (h2'.comp y (contDiff_prodMk_left t).contDiffAt).of_le (by norm_num)
    have hcd3_near : ContDiffAt ℝ 2 (fun y' ↦ deriv (fun s ↦ u y' s) t) y := by
      have hswap : ContDiffAt ℝ ((2 : WithTop ℕ∞) + 1)
          (fun q : ℝ × ℝ ↦ Function.uncurry u (q.2, q.1)) (t, y) :=
        (h2'.comp (t, y) (contDiff_snd.prodMk contDiff_fst).contDiffAt).of_le (by norm_num)
      exact TauCeti.contDiffAt_deriv_slice_left hswap
    have hw_eq : iteratedDeriv 2 w y =
        (Uxx (y, t + τ) - Uxx (y, t)) / τ - deriv (fun s ↦ Uxx (y, s)) t := by
      have hw_split : w = ((fun y' ↦ (u y' (t + τ) - u y' t) / τ) -
          fun y' ↦ deriv (fun s ↦ u y' s) t) := rfl
      rw [hw_split, iteratedDeriv_sub ((hcd1_near.sub hcd2_near).div_const τ) hcd3_near]
      have hlin : iteratedDeriv 2 (fun y' ↦ (u y' (t + τ) - u y' t) / τ) y =
          (Uxx (y, t + τ) - Uxx (y, t)) / τ := by
        have heq : (fun y' ↦ (u y' (t + τ) - u y' t) / τ) =
            fun y' ↦ τ⁻¹ * (u y' (t + τ) - u y' t) := by
          ext y'; ring
        have hsub2 : iteratedDeriv 2 (fun y' ↦ u y' (t + τ) - u y' t) y =
            Uxx (y, t + τ) - Uxx (y, t) := iteratedDeriv_sub hcd1_near hcd2_near
        rw [heq, iteratedDeriv_const_mul_field, hsub2]
        dsimp only [Uxx]
        ring
      have hcomm : iteratedDeriv 2 (fun y' ↦ deriv (fun s ↦ u y' s) t) y =
          deriv (fun s ↦ Uxx (y, s)) t := by
        have hswap3 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, y) :=
          (h2'.comp (t, y) (contDiff_snd.prodMk contDiff_fst).contDiffAt).of_le (by norm_num)
        have hswap_near : ∀ᶠ z' in 𝓝 y, ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, z') :=
          (continuousAt_const.prodMk continuousAt_id).eventually
            ((hswap3.of_le (by norm_num)).eventually (by simp))
        have hd1_comm : (fun z' ↦ deriv (fun w' ↦ deriv (fun s ↦ u w' s) t) z') =ᶠ[𝓝 y]
            fun z' ↦ deriv (fun s ↦ deriv (fun w' ↦ u w' s) z') t := by
          filter_upwards [hswap_near] with z' hz'
          have hz3 : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, z') := by
            simpa using hz'
          exact (deriv_deriv_comm hz3).symm
        have hF1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ deriv (fun w' ↦ u w' q.1) q.2) (t, y) := by
          have h1 := hswap3.fderiv_snd_apply (m := 2) (by norm_num) 1
          refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
          exact fderiv_apply_one_eq_deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_comm.deriv_eq]
        have hcomm2 := deriv_deriv_comm (g := fun q : ℝ × ℝ ↦ deriv (fun w' ↦ u w' q.1) q.2)
          (t := t) (x := y) (by simpa using hF1)
        rw [← hcomm2]
        congr 1
        ext s
        dsimp only [Uxx]
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hlin, hcomm]
    rw [hw_eq]
    have hU_s : ∀ s ∈ Set.uIcc t (t + τ), ContDiffAt ℝ 2 (fun r ↦ Uxx (y, r)) s := by
      intro s hs
      have hUs := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) (hmem_t s hs))
      exact (contDiffAt_iteratedDeriv2_joint (n := 2) hUs).comp s
        (contDiffAt_const.prodMk contDiffAt_id)
    have hU2_bound : ∀ s ∈ Set.uIoo t (t + τ),
        |iteratedDeriv 2 (fun r ↦ Uxx (y, r)) s| ≤ M := by
      intro s hs
      have hmem := hmem_t s (Set.uIoo_subset_uIcc_self hs)
      have hUs := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hmem)
      have hUxx_s : ContDiffAt ℝ 2 Uxx (y, s) := contDiffAt_iteratedDeriv2_joint (n := 2) hUs
      have hcomp := TauCeti.iteratedDeriv_two_comp (f := Uxx) (γ := fun r : ℝ ↦ (y, r)) (t := s)
        hUxx_s (contDiffAt_const.prodMk contDiffAt_id)
      have hγ1 : deriv (fun r : ℝ ↦ (y, r)) s = (0, 1) := by
        have hd : HasDerivAt (fun r : ℝ ↦ (y, r)) (0, 1) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact hd.deriv
      have hγ2 : iteratedDeriv 2 (fun r : ℝ ↦ (y, r)) s = (0, 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hfun : deriv (fun r : ℝ ↦ (y, r)) = fun _ : ℝ ↦ (0, (1 : ℝ)) := by
          funext r
          have hd : HasDerivAt (fun r : ℝ ↦ (y, r)) (0, 1) r :=
            (hasDerivAt_const r y).prodMk (hasDerivAt_id r)
          exact hd.deriv
        rw [hfun]
        exact deriv_const s (0, (1 : ℝ))
      simp only [Function.comp_def, hγ1, hγ2, Prod.mk_zero_zero, map_zero, add_zero] at hcomp
      rw [hcomp]
      exact le_of_lt (hr₁_ball (Metric.ball_subset_ball (min_le_right _ _) hmem))
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := fun r ↦ Uxx (y, r))
      (n := 1) (M := M) (x₀ := t) (x := t + τ) hU_s hU2_bound
    have hpoly : taylorWithinEval (fun r ↦ Uxx (y, r)) 1 Set.univ t (t + τ) =
        Uxx (y, t) + deriv (fun r ↦ Uxx (y, r)) t * τ := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        add_sub_cancel_left, smul_eq_mul]
      rw [iteratedDeriv_one]
      ring
    rw [hpoly, add_sub_cancel_left] at hrem
    have hdiv_eq : |(Uxx (y, t + τ) - Uxx (y, t)) / τ - deriv (fun s ↦ Uxx (y, s)) t| =
        |Uxx (y, t + τ) - (Uxx (y, t) + deriv (fun r ↦ Uxx (y, r)) t * τ)| / |τ| := by
      rw [← abs_div]
      congr 1
      field_simp [hτ_ne]
      ring
    rw [hdiv_eq, div_le_iff₀ (abs_pos.mpr hτ_ne)]
    calc
      |Uxx (y, t + τ) - (Uxx (y, t) + deriv (fun r ↦ Uxx (y, r)) t * τ)|
        ≤ M * |τ| ^ 2 / ((2 : ℕ) ! : ℝ) := hrem
      _ = M / 2 * |τ| * |τ| := by
        rw [mul_assoc, ← sq]
        norm_num [Nat.factorial]
        ring
  have hw_taylor (c' : ℝ) (hc' : |c'| ≤ 2) :
      |w (z + c' * h) - (w z + deriv w z * (c' * h))| ≤ (M / 4 * |τ|) * (c' * h) ^ 2 := by
    have hsub_uIcc : Set.uIcc z (z + c' * h) ⊆ Set.uIcc (z - 2 * h) (z + 2 * h) := by
      have ha : min (z - 2 * h) (z + 2 * h) ≤ z := by
        rcases le_total 0 h with hh0 | hh0
        · exact min_le_of_left_le (by linarith)
        · exact min_le_of_right_le (by linarith)
      have hb : z ≤ max (z - 2 * h) (z + 2 * h) := by
        rcases le_total 0 h with hh0 | hh0
        · exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (by linarith)
      have hc'h : |c' * h| ≤ 2 * |h| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hc' (abs_nonneg h)
      have ha2 : min (z - 2 * h) (z + 2 * h) ≤ z + c' * h := by
        have hmin_le : min (z - 2 * h) (z + 2 * h) = z - 2 * |h| := by
          rcases le_total 0 h with hh0 | hh0
          · rw [abs_of_nonneg hh0, min_eq_left (by linarith)]
          · rw [abs_of_nonpos hh0, min_eq_right (by linarith)]; ring
        rw [hmin_le]
        linarith [neg_abs_le (c' * h)]
      have hb2 : z + c' * h ≤ max (z - 2 * h) (z + 2 * h) := by
        have hmax_eq : max (z - 2 * h) (z + 2 * h) = z + 2 * |h| := by
          rcases le_total 0 h with hh0 | hh0
          · rw [abs_of_nonneg hh0, max_eq_right (by linarith)]
          · rw [abs_of_nonpos hh0, max_eq_left (by linarith)]; ring
        rw [hmax_eq]
        linarith [le_abs_self (c' * h)]
      intro y hy
      rw [Set.mem_uIcc] at hy ⊢
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rcases le_total (z - 2 * h) (z + 2 * h) with hle | hle
        · left; constructor <;> linarith [min_eq_left hle, max_eq_right hle]
        · right; constructor <;> linarith [min_eq_right hle, max_eq_left hle]
      · rcases le_total (z - 2 * h) (z + 2 * h) with hle | hle
        · left; constructor <;> linarith [min_eq_left hle, max_eq_right hle]
        · right; constructor <;> linarith [min_eq_right hle, max_eq_left hle]
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := w) (n := 1) (M := M / 2 * |τ|)
      (x₀ := z) (x := z + c' * h)
      (fun y hy ↦ hy_cd y (hsub_uIcc hy))
      (fun y hy ↦ hw2_bound y (hsub_uIcc (Set.uIoo_subset_uIcc_self hy)))
    have hpoly : taylorWithinEval w 1 Set.univ z (z + c' * h) = w z + deriv w z * (c' * h) := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        add_sub_cancel_left, smul_eq_mul]
      rw [iteratedDeriv_one]
      ring
    rw [hpoly, add_sub_cancel_left, sq_abs] at hrem
    calc
      |w (z + c' * h) - (w z + deriv w z * (c' * h))|
        ≤ M / 2 * |τ| * (c' * h) ^ 2 / ((2 : ℕ) ! : ℝ) := hrem
      _ = M / 4 * |τ| * (c' * h) ^ 2 := by
        norm_num [Nat.factorial]
        ring
  have hm2 := hw_taylor (-2) (by norm_num)
  have hm1 := hw_taylor (-1) (by norm_num)
  have hp1' := hw_taylor 1 (by norm_num)
  have hp2' := hw_taylor 2 (by norm_num)
  have hexpr : compact6SecondRhs w z h = (1 / h ^ 2) *
      ((3 / 44 : ℝ) * (w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))) +
        (12 / 11 : ℝ) * (w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))) +
        (12 / 11 : ℝ) * (w (z + (1 : ℝ) * h) - (w z + deriv w z * ((1 : ℝ) * h))) +
        (3 / 44 : ℝ) * (w (z + (2 : ℝ) * h) - (w z + deriv w z * ((2 : ℝ) * h)))) := by
    rw [compact6SecondRhs_def]
    have hx1 : z + (-2 : ℝ) * h = z - 2 * h := by ring
    have hx2 : z + (-1 : ℝ) * h = z - h := by ring
    have hx3 : z + (1 : ℝ) * h = z + h := by ring
    have hx4 : z + (2 : ℝ) * h = z + 2 * h := by ring
    rw [hx1, hx2, hx3, hx4]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hexpr, abs_mul, abs_div, abs_one, abs_pow, sq_abs]
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh_ne
  calc
    1 / h ^ 2 *
        |(3 / 44 : ℝ) * (w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))) +
          (12 / 11 : ℝ) * (w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))) +
          (12 / 11 : ℝ) * (w (z + (1 : ℝ) * h) - (w z + deriv w z * ((1 : ℝ) * h))) +
          (3 / 44 : ℝ) * (w (z + (2 : ℝ) * h) - (w z + deriv w z * ((2 : ℝ) * h)))|
      ≤ 1 / h ^ 2 *
          ((3 / 44 : ℝ) * |w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))| +
            (12 / 11 : ℝ) * |w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))| +
            (12 / 11 : ℝ) * |w (z + (1 : ℝ) * h) - (w z + deriv w z * ((1 : ℝ) * h))| +
            (3 / 44 : ℝ) * |w (z + (2 : ℝ) * h) - (w z + deriv w z * ((2 : ℝ) * h))|) := by
        gcongr
        have htri := abs_add_le
          ((3 / 44 : ℝ) * (w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))) +
            (12 / 11 : ℝ) * (w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))) +
            (12 / 11 : ℝ) * (w (z + (1 : ℝ) * h) - (w z + deriv w z * ((1 : ℝ) * h))))
          ((3 / 44 : ℝ) * (w (z + (2 : ℝ) * h) - (w z + deriv w z * ((2 : ℝ) * h))))
        have htri2 := abs_add_le
          ((3 / 44 : ℝ) * (w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))) +
            (12 / 11 : ℝ) * (w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))))
          ((12 / 11 : ℝ) * (w (z + (1 : ℝ) * h) - (w z + deriv w z * ((1 : ℝ) * h))))
        have htri3 := abs_add_le
          ((3 / 44 : ℝ) * (w (z + (-2 : ℝ) * h) - (w z + deriv w z * ((-2 : ℝ) * h))))
          ((12 / 11 : ℝ) * (w (z + (-1 : ℝ) * h) - (w z + deriv w z * ((-1 : ℝ) * h))))
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 44),
          abs_of_pos (by norm_num : (0 : ℝ) < 12 / 11)] at htri htri2 htri3 ⊢
        linarith
    _ ≤ 1 / h ^ 2 *
          ((3 / 44 : ℝ) * (M / 4 * |τ| * ((-2 : ℝ) * h) ^ 2) +
            (12 / 11 : ℝ) * (M / 4 * |τ| * ((-1 : ℝ) * h) ^ 2) +
            (12 / 11 : ℝ) * (M / 4 * |τ| * ((1 : ℝ) * h) ^ 2) +
            (3 / 44 : ℝ) * (M / 4 * |τ| * ((2 : ℝ) * h) ^ 2)) := by
        gcongr
    _ = (15 / 22 : ℝ) * M * |τ| := by
        field_simp [hh_ne]
        ring

/-- **Theorem 2.1 (`LRRmain.tex:322-324`, , matrix operator form)**
combining the forward-Euler time stepping with the $\ell^\infty$ inverse bounds
`norm_inv_mulVec_compact6A1_le` ($\|\mathcal{A}_1^{-1}\|_\infty \le 3$) and
`norm_inv_mulVec_compact6A2_le` ($\|\mathcal{A}_2^{-1}\|_\infty \le 11/7$) on a uniform grid
$x_j = x_0 + j h$ ($0 \le j < N$): both the spatial differentiation errors and the fully-discrete
Compact6 + forward Euler PDE residual vector have $\ell^\infty$ order $O(|\tau| + |h|^6)$. -/
theorem compact6_matrix_local_truncation_error (N : ℕ) (f' : ℝ → ℝ) (γ δ : ℝ)
    (g u : ℝ → ℝ → ℝ) {x₀ t : ℝ}
    (hu_joint : ContDiffAt ℝ 4 (Function.uncurry u) (x₀, t))
    (hu_x : ContDiffAt ℝ 8 (fun y ↦ u y t) x₀)
    (hu_xt : ContDiffAt ℝ 8 (fun y ↦ deriv (fun s ↦ u y s) t) x₀)
    (hf' : ContinuousAt f' (u x₀ t))
    (hpde : ∀ᶠ q in 𝓝 (x₀, t), quasiLinearSobolevResidual f' γ δ g u
      (fun y s ↦ deriv (fun r ↦ u y r) s)
      (fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun y s ↦ iteratedDeriv 2 (fun z ↦ u z s) y)
      (fun y s ↦ deriv (fun r ↦ iteratedDeriv 2 (fun z ↦ u z r) y) s) q.1 q.2 = 0) :
    let uxApp : ℝ → ℝ → Fin N → ℝ := fun s h ↦
      (compact6A1 N)⁻¹ *ᵥ compact6FirstGhostRhs (fun y ↦ u y s) x₀ h N
    let uxxApp : ℝ → ℝ → Fin N → ℝ := fun s h ↦
      (compact6A2 N)⁻¹ *ᵥ compact6SecondGhostRhs (fun y ↦ u y s) x₀ h N
    (fun h : ℝ ↦ uxApp t h - fun j : Fin N ↦ deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) ∧
      (fun h : ℝ ↦
          uxxApp t h - fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y t) (x₀ + (j : ℝ) * h))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) ∧
      (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
        (u (x₀ + (j : ℝ) * p.2) (t + p.1) - u (x₀ + (j : ℝ) * p.2) t) / p.1 -
          δ * ((uxxApp (t + p.1) p.2 j - uxxApp t p.2 j) / p.1) +
          f' (u (x₀ + (j : ℝ) * p.2) t) * uxApp t p.2 j -
          γ * uxxApp t p.2 j -
          g (x₀ + (j : ℝ) * p.2) t)
        =O[𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)] (fun p : ℝ × ℝ ↦ |p.1| + |p.2| ^ 6) := by
  intro uxApp uxxApp
  let : Invertible (compact6A1 N) := (isUnit_compact6A1 N).invertible
  let : Invertible (compact6A2 N) := (isUnit_compact6A2 N).invertible
  have hux_id : ∀ s h, uxApp s h - (fun j : Fin N ↦ deriv (fun y ↦ u y s) (x₀ + (j : ℝ) * h)) =
      (compact6A1 N)⁻¹ *ᵥ
        (compact6FirstGhostRhs (fun y ↦ u y s) x₀ h N -
          compact6A1 N *ᵥ (fun j : Fin N ↦ deriv (fun y ↦ u y s) (x₀ + (j : ℝ) * h))) := by
    intro s h
    rw [Matrix.mulVec_sub]
    have hinv : (compact6A1 N)⁻¹ *ᵥ
        (compact6A1 N *ᵥ (fun j : Fin N ↦ deriv (fun y ↦ u y s) (x₀ + (j : ℝ) * h))) =
        fun j : Fin N ↦ deriv (fun y ↦ u y s) (x₀ + (j : ℝ) * h) :=
      Matrix.inv_mulVec_eq_vec rfl
    rw [hinv]
  have huxx_id : ∀ s h,
      uxxApp s h - (fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * h)) =
      (compact6A2 N)⁻¹ *ᵥ
        (compact6SecondGhostRhs (fun y ↦ u y s) x₀ h N -
          compact6A2 N *ᵥ
            (fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * h))) := by
    intro s h
    rw [Matrix.mulVec_sub]
    have hinv : (compact6A2 N)⁻¹ *ᵥ
        (compact6A2 N *ᵥ
          (fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * h))) =
        fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * h) :=
      Matrix.inv_mulVec_eq_vec rfl
    rw [hinv]
  have hux_err :
      (fun h : ℝ ↦ uxApp t h - fun j : Fin N ↦ deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hres : (fun h : ℝ ↦ compact6FirstGhostRhs (fun y ↦ u y t) x₀ h N -
        compact6A1 N *ᵥ (fun j : Fin N ↦ deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h)))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine isBigO_pi_of_forall fun j ↦ ?_
      have hs := compact6First_shifted_truncation_isBigO (hu_x.of_le (by norm_num)) (j : ℝ)
      refine hs.neg_left.congr_left fun h ↦ ?_
      have hrow := compact6A1_mulVec_sub_ghostRhs (fun y ↦ u y t) x₀ h N j
      simp only [Pi.sub_apply] at hrow ⊢
      linarith
    refine isBigO_of_norm_le_mul (c := 3) (fun h ↦ ?_) hres
    rw [hux_id t h]
    exact norm_inv_mulVec_compact6A1_le N _
  have huxx_err :
      (fun h : ℝ ↦
        uxxApp t h - fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y t) (x₀ + (j : ℝ) * h))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hres : (fun h : ℝ ↦ compact6SecondGhostRhs (fun y ↦ u y t) x₀ h N -
        compact6A2 N *ᵥ (fun j : Fin N ↦ iteratedDeriv 2 (fun y ↦ u y t) (x₀ + (j : ℝ) * h)))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine isBigO_pi_of_forall fun j ↦ ?_
      have hs := compact6Second_shifted_truncation_isBigO hu_x (j : ℝ)
      refine hs.neg_left.congr_left fun h ↦ ?_
      have hrow := compact6A2_mulVec_sub_ghostRhs (fun y ↦ u y t) x₀ h N j
      simp only [Pi.sub_apply] at hrow ⊢
      linarith
    refine isBigO_of_norm_le_mul (c := 11 / 7) (fun h ↦ ?_) hres
    rw [huxx_id t h]
    exact norm_inv_mulVec_compact6A2_le N _
  refine ⟨hux_err, huxx_err, ?_⟩
  set lProd : Filter (ℝ × ℝ) := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)
  set scale : ℝ × ℝ → ℝ := fun p ↦ |p.1| + |p.2| ^ 6
  have hτ_le_scale : (fun p : ℝ × ℝ ↦ p.1) =O[lProd] scale := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ ?_⟩
    have hnonneg : 0 ≤ |p.1| + |p.2| ^ 6 := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg, one_mul]
    linarith [pow_nonneg (abs_nonneg p.2) 6]
  have hh6_le_scale : (fun p : ℝ × ℝ ↦ p.2 ^ 6) =O[lProd] scale := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ ?_⟩
    have hnonneg : 0 ≤ |p.1| + |p.2| ^ 6 := by positivity
    rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg hnonneg, one_mul]
    linarith [abs_nonneg p.1]
  set u_t_fn : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u y s) t
  set utxxApp : ℝ → Fin N → ℝ := fun h ↦
    (compact6A2 N)⁻¹ *ᵥ compact6SecondGhostRhs u_t_fn x₀ h N
  have hiter_comm_near : ∀ᶠ y in 𝓝 x₀,
      iteratedDeriv 2 u_t_fn y = deriv (fun s ↦ iteratedDeriv 2 (fun z ↦ u z s) y) t := by
    have hev : ∀ᶠ q in 𝓝 (x₀, t), ContDiffAt ℝ 4 (Function.uncurry u) q :=
      hu_joint.eventually (by simp)
    have hev_y : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 4 (Function.uncurry u) (y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hev
    filter_upwards [hev_y] with y hy
    have hswap3 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, y) :=
      (hy.comp (t, y) (contDiff_snd.prodMk contDiff_fst).contDiffAt).of_le (by norm_num)
    have hswap_near : ∀ᶠ z' in 𝓝 y, ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, z') :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((hswap3.of_le (by norm_num)).eventually (by simp))
    have hd1_comm : (fun z' ↦ deriv (fun w' ↦ deriv (fun s ↦ u w' s) t) z') =ᶠ[𝓝 y]
        fun z' ↦ deriv (fun s ↦ deriv (fun w' ↦ u w' s) z') t := by
      filter_upwards [hswap_near] with z' hz'
      have hz3 : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, z') := by
        simpa using hz'
      exact (deriv_deriv_comm hz3).symm
    have hF1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ deriv (fun w' ↦ u w' q.1) q.2) (t, y) := by
      have h1 := hswap3.fderiv_snd_apply (m := 2) (by norm_num) 1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
      exact fderiv_apply_one_eq_deriv
    dsimp only [u_t_fn]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_comm.deriv_eq]
    have hcomm2 := deriv_deriv_comm (g := fun q : ℝ × ℝ ↦ deriv (fun w' ↦ u w' q.1) q.2)
      (t := t) (x := y) (by simpa using hF1)
    rw [← hcomm2]
    congr 1
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdisp_vec :
      (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
        (uxxApp (t + p.1) p.2 j - uxxApp t p.2 j) / p.1 -
          deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * p.2)) t)
      =O[lProd] scale := by
    have hghost_diff :
        (fun p : ℝ × ℝ ↦
          p.1⁻¹ • (compact6SecondGhostRhs (fun y ↦ u y (t + p.1)) x₀ p.2 N -
            compact6SecondGhostRhs (fun y ↦ u y t) x₀ p.2 N) -
            compact6SecondGhostRhs u_t_fn x₀ p.2 N)
        =O[lProd] (fun p : ℝ × ℝ ↦ p.1) := by
      refine isBigO_pi_of_forall fun j ↦ ?_
      have hrhs_j := compact6SecondRhs_timeErr_isBigO hu_joint (j : ℝ)
      let Uxx : ℝ × ℝ → ℝ := fun q ↦ iteratedDeriv 2 (fun y ↦ u y q.2) q.1
      have hUxx : ContDiffAt ℝ 2 Uxx (x₀, t) := contDiffAt_iteratedDeriv2_joint hu_joint
      have hb_m1 :
          (fun p : ℝ × ℝ ↦
            (2 / 11 : ℝ) * ((Uxx (x₀ + (-1 : ℝ) * p.2, t + p.1) -
              Uxx (x₀ + (-1 : ℝ) * p.2, t)) / p.1 -
              deriv (fun s ↦ Uxx (x₀ + (-1 : ℝ) * p.2, s)) t))
          =O[lProd] (fun p : ℝ × ℝ ↦ p.1) :=
        (unif_forwardEuler_shifted_isBigO hUxx (-1)).const_mul_left (2 / 11 : ℝ)
      have hb_N :
          (fun p : ℝ × ℝ ↦
            (2 / 11 : ℝ) * ((Uxx (x₀ + (N : ℝ) * p.2, t + p.1) -
              Uxx (x₀ + (N : ℝ) * p.2, t)) / p.1 -
              deriv (fun s ↦ Uxx (x₀ + (N : ℝ) * p.2, s)) t))
          =O[lProd] (fun p : ℝ × ℝ ↦ p.1) :=
        (unif_forwardEuler_shifted_isBigO hUxx (N : ℝ)).const_mul_left (2 / 11 : ℝ)
      have hev_m1 : ∀ᶠ p : ℝ × ℝ in lProd,
          deriv (fun s ↦ Uxx (x₀ + (-1 : ℝ) * p.2, s)) t =
            iteratedDeriv 2 u_t_fn (x₀ + (-1 : ℝ) * p.2) := by
        have hm1_tend : Tendsto (fun h : ℝ ↦ x₀ + (-1 : ℝ) * h) (𝓝[≠] (0 : ℝ)) (𝓝 x₀) := by
          have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + (-1 : ℝ) * h) 0 := by fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Filter.tendsto_snd.eventually (hm1_tend.eventually hiter_comm_near)]
          with p hp
        exact hp.symm
      have hev_N : ∀ᶠ p : ℝ × ℝ in lProd,
          deriv (fun s ↦ Uxx (x₀ + (N : ℝ) * p.2, s)) t =
            iteratedDeriv 2 u_t_fn (x₀ + (N : ℝ) * p.2) := by
        have hN_tend : Tendsto (fun h : ℝ ↦ x₀ + (N : ℝ) * h) (𝓝[≠] (0 : ℝ)) (𝓝 x₀) := by
          have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + (N : ℝ) * h) 0 := by fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Filter.tendsto_snd.eventually (hN_tend.eventually hiter_comm_near)]
          with p hp
        exact hp.symm
      by_cases hj0 : (j : ℕ) = 0
      · by_cases hjN : (j : ℕ) + 1 = N
        · have h1N : (1 : ℕ) = N := by omega
          refine ((hrhs_j.sub hb_m1).sub hb_N).congr' ?_ .rfl
          filter_upwards [hev_m1, hev_N] with p hp_m1 hp_N
          dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hp_m1, hp_N]
          simp only [u_t_fn, Uxx, compact6SecondGhostRhs_def,
            compact6SecondRhs_def, hj0, h1N, ↓reduceIte]
          rw [← h1N]
          norm_num
          ring
        · have h1N : (1 : ℕ) ≠ N := by omega
          refine (hrhs_j.sub hb_m1).congr' ?_ .rfl
          filter_upwards [hev_m1] with p hp_m1
          dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hp_m1]
          simp only [u_t_fn, Uxx, compact6SecondGhostRhs_def,
            compact6SecondRhs_def, hj0, h1N, ↓reduceIte]
          ring
      · by_cases hjN : (j : ℕ) + 1 = N
        · refine (hrhs_j.sub hb_N).congr' ?_ .rfl
          filter_upwards [hev_N] with p hp_N
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, compact6SecondGhostRhs_def,
            compact6SecondRhs_def, hj0, hjN, ↓reduceIte]
          rw [hp_N]
          ring
        · refine hrhs_j.congr' ?_ .rfl
          filter_upwards with p
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, compact6SecondGhostRhs_def,
            compact6SecondRhs_def, hj0, hjN, ↓reduceIte]
          ring
    have hpartA :
        (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
          (uxxApp (t + p.1) p.2 j - uxxApp t p.2 j) / p.1 - utxxApp p.2 j)
        =O[lProd] scale := by
      have hA_tau :
          (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
            (uxxApp (t + p.1) p.2 j - uxxApp t p.2 j) / p.1 - utxxApp p.2 j)
          =O[lProd] (fun p : ℝ × ℝ ↦ p.1) := by
        refine isBigO_of_norm_le_mul (c := 11 / 7) (fun p ↦ ?_) hghost_diff
        have hvec_eq :
            (fun j : Fin N ↦ (uxxApp (t + p.1) p.2 j - uxxApp t p.2 j) / p.1 - utxxApp p.2 j) =
              (compact6A2 N)⁻¹ *ᵥ
                (p.1⁻¹ • (compact6SecondGhostRhs (fun y ↦ u y (t + p.1)) x₀ p.2 N -
                  compact6SecondGhostRhs (fun y ↦ u y t) x₀ p.2 N) -
                  compact6SecondGhostRhs u_t_fn x₀ p.2 N) := by
          dsimp only [uxxApp, utxxApp]
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
          ext j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rw [hvec_eq]
        exact norm_inv_mulVec_compact6A2_le N _
      exact hA_tau.trans hτ_le_scale
    have hutxx_err_h :
        (fun h : ℝ ↦ utxxApp h - fun j : Fin N ↦ iteratedDeriv 2 u_t_fn (x₀ + (j : ℝ) * h))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      have hres : (fun h : ℝ ↦ compact6SecondGhostRhs u_t_fn x₀ h N -
          compact6A2 N *ᵥ (fun j : Fin N ↦ iteratedDeriv 2 u_t_fn (x₀ + (j : ℝ) * h)))
          =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
        refine isBigO_pi_of_forall fun j ↦ ?_
        have hs := compact6Second_shifted_truncation_isBigO hu_xt (j : ℝ)
        refine hs.neg_left.congr_left fun h ↦ ?_
        have hrow := compact6A2_mulVec_sub_ghostRhs u_t_fn x₀ h N j
        simp only [Pi.sub_apply] at hrow ⊢
        linarith
      refine isBigO_of_norm_le_mul (c := 11 / 7) (fun h ↦ ?_) hres
      have hid : utxxApp h - (fun j : Fin N ↦ iteratedDeriv 2 u_t_fn (x₀ + (j : ℝ) * h)) =
          (compact6A2 N)⁻¹ *ᵥ
            (compact6SecondGhostRhs u_t_fn x₀ h N -
              compact6A2 N *ᵥ (fun j : Fin N ↦ iteratedDeriv 2 u_t_fn (x₀ + (j : ℝ) * h))) := by
        dsimp only [utxxApp]
        rw [Matrix.mulVec_sub, Matrix.inv_mulVec_eq_vec rfl]
      rw [hid]
      exact norm_inv_mulVec_compact6A2_le N _
    have hpartB :
        (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
          utxxApp p.2 j - deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * p.2)) t)
        =O[lProd] scale := by
      have hcomp := (hutxx_err_h.comp_tendsto
        (Filter.tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).trans hh6_le_scale
      have hev_all : ∀ᶠ p : ℝ × ℝ in lProd, ∀ j : Fin N,
          iteratedDeriv 2 u_t_fn (x₀ + (j : ℝ) * p.2) =
            deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) (x₀ + (j : ℝ) * p.2)) t := by
        rw [Filter.eventually_all]
        intro j
        have hj_tend : Tendsto (fun h : ℝ ↦ x₀ + (j : ℝ) * h) (𝓝[≠] (0 : ℝ)) (𝓝 x₀) := by
          have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + (j : ℝ) * h) 0 := by fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact Filter.tendsto_snd.eventually (hj_tend.eventually hiter_comm_near)
      refine hcomp.congr' ?_ .rfl
      filter_upwards [hev_all] with p hp
      ext j
      simp only [Function.comp_def, Pi.sub_apply, hp j]
    refine (hpartA.add hpartB).congr_left fun p ↦ ?_
    ext j
    simp only [Pi.add_apply]
    ring
  have hfe_vec :
      (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
        (u (x₀ + (j : ℝ) * p.2) (t + p.1) - u (x₀ + (j : ℝ) * p.2) t) / p.1 -
          deriv (fun s ↦ u (x₀ + (j : ℝ) * p.2) s) t)
      =O[lProd] scale := by
    have hfe_tau :
        (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
          (u (x₀ + (j : ℝ) * p.2) (t + p.1) - u (x₀ + (j : ℝ) * p.2) t) / p.1 -
            deriv (fun s ↦ u (x₀ + (j : ℝ) * p.2) s) t)
        =O[lProd] (fun p : ℝ × ℝ ↦ p.1) := by
      refine isBigO_pi_of_forall fun j ↦ ?_
      simpa [Function.uncurry] using
        unif_forwardEuler_shifted_isBigO (hu_joint.of_le (by norm_num)) (j : ℝ)
    exact hfe_tau.trans hτ_le_scale
  have hf'_vec :
      (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
        f' (u (x₀ + (j : ℝ) * p.2) t) *
          (uxApp t p.2 j - deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * p.2)))
      =O[lProd] scale := by
    have hf'_h :
        (fun h : ℝ ↦ fun j : Fin N ↦
          f' (u (x₀ + (j : ℝ) * h) t) *
            (uxApp t h j - deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h)))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine isBigO_pi_of_forall fun j ↦ ?_
      have hu_cont : ContinuousAt (fun y ↦ u y t) x₀ := hu_x.continuousAt
      have hshift_tend : Tendsto (fun h : ℝ ↦ x₀ + (j : ℝ) * h) (𝓝[≠] (0 : ℝ)) (𝓝 x₀) := by
        have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + (j : ℝ) * h) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hf'_bdd : (fun h : ℝ ↦ f' (u (x₀ + (j : ℝ) * h) t)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
        ((hf'.comp (f := fun y ↦ u y t) hu_cont).isBigO).comp_tendsto hshift_tend
      have hux_j : (fun h : ℝ ↦ uxApp t h j - deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h))
          =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) :=
        (Asymptotics.isBigO_of_le (𝓝[≠] (0 : ℝ)) fun h ↦
          norm_le_pi_norm
            (uxApp t h - fun j : Fin N ↦ deriv (fun y ↦ u y t) (x₀ + (j : ℝ) * h)) j).trans
          hux_err
      simpa only [one_mul] using hf'_bdd.mul hux_j
    exact (hf'_h.comp_tendsto
      (Filter.tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).trans hh6_le_scale
  have huxx_prod :
      (fun p : ℝ × ℝ ↦ fun j : Fin N ↦
        uxxApp t p.2 j - iteratedDeriv 2 (fun y ↦ u y t) (x₀ + (j : ℝ) * p.2))
      =O[lProd] scale := by
    have hcomp := (huxx_err.comp_tendsto
      (Filter.tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).trans hh6_le_scale
    exact hcomp.congr_left fun _ ↦ rfl
  have hcomb := ((hfe_vec.sub (hdisp_vec.const_smul_left δ)).add hf'_vec).sub
    (huxx_prod.const_smul_left γ)
  have hpde_grid : ∀ᶠ p : ℝ × ℝ in lProd, ∀ j : Fin N,
      quasiLinearSobolevResidual f' γ δ g u
        (fun y s ↦ deriv (fun r ↦ u y r) s)
        (fun y s ↦ deriv (fun z ↦ u z s) y)
        (fun y s ↦ iteratedDeriv 2 (fun z ↦ u z s) y)
        (fun y s ↦ deriv (fun r ↦ iteratedDeriv 2 (fun z ↦ u z r) y) s)
        (x₀ + (j : ℝ) * p.2) t = 0 := by
    rw [Filter.eventually_all]
    intro j
    have hj_tend : Tendsto (fun h : ℝ ↦ (x₀ + (j : ℝ) * h, t)) (𝓝[≠] (0 : ℝ)) (𝓝 (x₀, t)) := by
      have hcont : ContinuousAt (fun h : ℝ ↦ (x₀ + (j : ℝ) * h, t)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact Filter.tendsto_snd.eventually (hj_tend.eventually hpde)
  refine hcomb.congr' ?_ .rfl
  filter_upwards [hpde_grid] with p hp
  ext j
  have hpj := hp j
  rw [quasiLinearSobolevResidual_def] at hpj
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end Papers.arxiv_2411_18445
