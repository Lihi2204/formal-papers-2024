/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.PrelimLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Switching-Topology Extension and Shared Lyapunov Helpers for Time-Invariant Optimization

Formalization of the dynamically changing (switching) topology extension of the time-invariant
predefined-time zero-gradient-sum method in Zhang, Guo, and Zhou (`arXiv:2412.16163v1`), together
with shared Bregman Lyapunov and sliding-manifold helpers reused by the disturbance-rejection and
time-base-generator extensions in `TimeInvariantRobustness.lean`, proved under standard Lean
axioms.

## Source correspondence

* Section IV-A (`bare_jrnl_Final_Revised_SGN.tex`, L860–861): `kappaFactor_mono_left`,
  `undirectedEdgeCount_le_choose_two`, `IsSwitchingUndirectedConnectedWeight`,
  `IsAlg1SwitchingSol`, `theorem_PT_Algorithm_switching_repaired`,
  `theorem_PT_Algorithm_switching_complete_bound`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Edge-Count Monotonicity of `\kappa(E, p)` and Combinatorial Edge Bound -/

private lemma mono_on_deriv {φ φ' : ℝ → ℝ} {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂)
    (hd : ∀ x ≥ x₁, HasDerivAt φ (φ' x) x) (hnn : ∀ x ∈ Ioo x₁ x₂, 0 ≤ φ' x) :
    φ x₁ ≤ φ x₂ :=
  monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂)
    (fun x hx ↦ (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x hx.1.le).deriv]; exact hnn x hx)
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

/-- The gain correction factor `kappaFactor E p` is monotone nondecreasing in the edge count
`E` for every `0 < p`. -/
theorem kappaFactor_mono_left {E₁ E₂ : ℕ} (h : E₁ ≤ E₂) {p : ℝ} (hp : 0 < p) :
    kappaFactor E₁ p ≤ kappaFactor E₂ p := by
  by_cases hE₁ : E₁ ≤ 1
  · nth_rw 1 [kappaFactor_def]; simp only [hE₁, ↓reduceIte]; exact one_le_kappaFactor E₂ hp
  · have h2₁ : 2 ≤ E₁ := by omega
    have hE₁_gt1 : (1 : ℝ) < (E₁ : ℝ) := by exact_mod_cast (by omega : 1 < E₁)
    have hE₁_pos : (0 : ℝ) < (E₁ : ℝ) := zero_lt_one.trans hE₁_gt1
    have hE₂_pos : (0 : ℝ) < (E₂ : ℝ) := hE₁_pos.trans_le (by exact_mod_cast h)
    have hx₁ := mul_pos hp (Real.log_pos hE₁_gt1)
    have hle := mul_le_mul_of_nonneg_left
      (Real.log_le_log hE₁_pos (by exact_mod_cast h : (E₁ : ℝ) ≤ E₂)) hp.le
    rw [kappaFactor_of_two_le h2₁, kappaFactor_of_two_le (h2₁.trans h),
      Real.rpow_def_of_pos hE₁_pos, Real.rpow_def_of_pos hE₂_pos]
    simpa only [mul_comm (Real.log _) p, mul_comm (Real.exp _) (p * Real.log _)] using
      mono_on_deriv (φ' := fun x ↦ Real.exp x * (Real.exp x - 1 - x) / (Real.exp x - 1) ^ 2) hle
        (fun x hx ↦ by
          have hden : Real.exp x - 1 ≠ 0 := by
            linarith [Real.add_one_lt_exp (hx₁.trans_le hx).ne']
          refine (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_exp x)).fun_div
            ((Real.hasDerivAt_exp x).sub_const 1) hden).congr_deriv ?_
          field_simp [hden]; ring)
        fun x _ ↦ by
          have : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
          positivity

/-- For any `N × N` matrix `A`, the number of undirected positive-weight edges is at most
`N * (N - 1) / 2`. -/
theorem undirectedEdgeCount_le_choose_two {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    undirectedEdgeCount A ≤ N * (N - 1) / 2 := by
  classical
  rw [undirectedEdgeCount_def]
  let U := Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2
  let L := Finset.univ.filter fun e : Fin N × Fin N ↦ e.2 < e.1
  have hUL : U.card = L.card := Finset.card_bij (fun e _ ↦ e.swap)
    (fun _ he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun b hb ↦ ⟨b.swap, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, Prod.swap_swap b⟩)
  have hc := congr_arg Finset.card (show U ∪ L = (Finset.univ : Finset (Fin N)).offDiag by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and, U, L, ne_iff_lt_or_gt])
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hU hL ↦
      lt_asymm (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hL).2),
    ← hUL, Finset.offDiag_card, Finset.card_fin] at hc
  refine (Finset.card_le_card fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.1⟩).trans ?_
  rw [show N * (N - 1) = 2 * U.card by rw [Nat.mul_sub_one, ← hc, two_mul]]
  exact Nat.le_of_eq (Nat.mul_div_right U.card two_pos).symm

/-! ### 2. Shared Lyapunov, Coupling, and Consensus Helpers -/

/-- Aggregate Bregman consensus Lyapunov function
`V(x) = \sum_i (f_i(x^*) - f_i(x_i) - \langle g_i(x_i), x^* - x_i\rangle)`. -/
def bregmanConsensusLyapunov {N n : ℕ} (f : Fin N → Euc n → ℝ) (g : Fin N → Euc n → Euc n)
    (xStar : Euc n) (x : Fin N → Euc n) : ℝ :=
  ∑ i : Fin N, (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫)

/-- Defining formula for `bregmanConsensusLyapunov`. -/
theorem bregmanConsensusLyapunov_def {N n : ℕ} (f : Fin N → Euc n → ℝ)
    (g : Fin N → Euc n → Euc n) (xStar : Euc n) (x : Fin N → Euc n) :
    bregmanConsensusLyapunov f g xStar x =
      ∑ i : Fin N, (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫) := by rfl

/-- The maximum smoothness parameter `maxParam Ψ` is strictly positive when `N > 0`. -/
theorem maxParam_pos {N : ℕ} (hN : 0 < N) {Ψ : Fin N → ℝ} (hΨ : ∀ i, 0 < Ψ i) :
    0 < maxParam Ψ := (hΨ ⟨0, hN⟩).trans_le (le_maxParam Ψ ⟨0, hN⟩)

/-- Derivative of the integral sliding variable `s_i(t) = g(x_i(t)) + ∫_0^t u(τ) dτ` at `t > 0`. -/
theorem hasDerivAt_sliding_of_integral {n : ℕ} {f : Euc n → ℝ} {g : Euc n → Euc n}
    {ψ Ψ : ℝ} (hf : IsStronglyConvexSmoothCost f g ψ Ψ) {xi si u uLoc : ℝ → Euc n}
    {dx : Euc n} {t : ℝ} (ht0 : 0 < t)
    (hs_eq : ∀ τ ≥ (0 : ℝ), si τ = g (xi τ) + ∫ r in (0 : ℝ)..τ, u r)
    (hu_int : IntervalIntegrable u volume 0 t) (hu_ev : u =ᶠ[𝓝 t] uLoc)
    (huLoc_cont : ContinuousOn uLoc (Ioi 0)) (hdx : HasDerivAt xi dx t) :
    HasDerivAt si (fderiv ℝ g (xi t) dx + u t) t := by
  obtain ⟨V, hV_sub, hV_open, htV⟩ := mem_nhds_iff.mp hu_ev
  have hint := intervalIntegral.integral_hasDerivAt_right hu_int
    (((huLoc_cont.mono inter_subset_right).congr
      fun _ hτ ↦ hV_sub hτ.1).stronglyMeasurableAtFilter (hV_open.inter isOpen_Ioi) t ⟨htV, ht0⟩)
    ((huLoc_cont.continuousAt (isOpen_Ioi.mem_nhds ht0)).congr hu_ev.symm)
  exact (((differentiable_grad_of_isStronglyConvexSmoothCost hf (xi t)).hasFDerivAt
    |>.comp_hasDerivAt t hdx).add hint).congr_of_eventuallyEq (by
      filter_upwards [Ici_mem_nhds ht0] with τ hτ; exact hs_eq τ hτ)

private lemma norm_sq_rpow_le_sum_abs_rpow {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (z : Euc n) : (‖z‖ ^ 2) ^ (1 - p) ≤ ⟪z, sigVec (1 - 2 * p) z⟫ := by
  rw [inner_sigVec (by linarith), show (1 - 2 * p) + 1 = 2 * (1 - p) by ring,
    show ∑ k : Fin n, |z k| ^ (2 * (1 - p)) = ∑ k : Fin n, (|z k| ^ 2) ^ (1 - p) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_natCast |z k| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_two],
    EuclideanSpace.norm_sq_eq, show ∑ k : Fin n, ‖z k‖ ^ 2 = ∑ k : Fin n, |z k| ^ 2 from
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs]]
  exact sum_rpow_ge_rpow_sum Finset.univ (fun _ _ ↦ sq_nonneg _) (by linarith) (by linarith)

/-- Predefined-time dissipation inequality for `⟪z, -algSlidingTerm η p Tm z⟫`. -/
theorem inner_neg_algSlidingTerm_le {n : ℕ} {η p Tm : ℝ}
    (hη : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm) (z : Euc n) :
    ⟪z, -algSlidingTerm η p Tm z⟫ ≤
      -(1 / (η * Tm)) * ODE.timeScalePsi (gammaExpTimeScale ((2 : ℝ) ^ p) p 1 (1 - p))
        ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  set v := (1 / 2 : ℝ) * ‖z‖ ^ 2
  by_cases hz : z = 0
  · subst hz; simp [v, ODE.timeScalePsi_zero]
  · have hv_pos : 0 < v := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
    have hnorm2 : ‖z‖ ^ 2 = 2 * v := by dsimp only [v]; ring
    have hexp_eq : ‖z‖ ^ (2 * p) = (2 : ℝ) ^ p * v ^ p := by
      rw [show (2 : ℝ) * p = (2 : ℕ) * p by norm_num, Real.rpow_mul (norm_nonneg z),
        Real.rpow_natCast, hnorm2, Real.mul_rpow two_pos.le hv_pos.le]
    have hmul := mul_le_mul_of_nonneg_left (norm_sq_rpow_le_sum_abs_rpow hp0 hp1 z)
      (show 0 ≤ 1 / (2 * p * η * Tm) * Real.exp (‖z‖ ^ (2 * p)) by positivity)
    rw [hnorm2, Real.mul_rpow two_pos.le hv_pos.le, hexp_eq] at hmul
    have hpsi : -(1 / (η * Tm)) *
        ODE.timeScalePsi (gammaExpTimeScale ((2 : ℝ) ^ p) p 1 (1 - p)) v =
        -(1 / ((2 : ℝ) ^ p * p * (η * Tm))) * Real.exp ((2 : ℝ) ^ p * v ^ p) * v ^ (1 - p) := by
      rw [ODE.timeScalePsi_of_pos hv_pos, gammaExpTimeScale_def,
        show (1 * (1 - p) - 1) / p = -1 by field_simp [hp0.ne']; ring,
        show (1 - 1 * (1 - p)) / p = 1 by field_simp [hp0.ne']; ring,
        Real.rpow_neg_one, Real.Gamma_one, mul_one, one_mul, mul_inv_rev, mul_inv_rev, inv_div,
        show -((2 : ℝ) ^ p) * v ^ p = -((2 : ℝ) ^ p * v ^ p) by ring,
        Real.exp_neg, inv_inv, Real.rpow_neg hv_pos.le, inv_inv]; ring
    rw [hpsi, algSlidingTerm_def, inner_neg_right, real_inner_smul_right, hexp_eq]
    have h2 : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ p = 2 := by
      rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    have h2p : (1 / (2 * p * η * Tm)) * (2 : ℝ) ^ (1 - p) =
        1 / ((2 : ℝ) ^ p * p * (η * Tm)) := by field_simp [hp0.ne', hη.ne', hTm.ne']; linarith
    have hlhs : 1 / (2 * p * η * Tm) * Real.exp ((2 : ℝ) ^ p * v ^ p) *
        ((2 : ℝ) ^ (1 - p) * v ^ (1 - p)) =
        (1 / ((2 : ℝ) ^ p * p * (η * Tm))) * Real.exp ((2 : ℝ) ^ p * v ^ p) * v ^ (1 - p) := by
      linear_combination Real.exp ((2 : ℝ) ^ p * v ^ p) * v ^ (1 - p) * h2p
    linarith

/-- Symmetrization of `∑_i ⟪y_i - x^*, ∑_j F_{ij}⟫` for skew-symmetric pairwise coupling `F`. -/
theorem sum_inner_sub_odd_coupling {N n : ℕ} {F : Fin N → Fin N → Euc n}
    (hF : ∀ i j, F j i = -F i j) (xStar : Euc n) (y : Fin N → Euc n) :
    ∑ i : Fin N, ⟪y i - xStar, ∑ j : Fin N, F i j⟫ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ⟪y i - y j, F i j⟫ := by
  have hstar : ∑ i : Fin N, ⟪xStar, ∑ j : Fin N, F i j⟫ = 0 := by
    rw [← inner_sum, sum_odd_coupling_eq_zero hF, inner_zero_right]
  rw [show ∑ i : Fin N, ⟪y i - xStar, ∑ j : Fin N, F i j⟫ =
      ∑ i : Fin N, ⟪y i, ∑ j : Fin N, F i j⟫ by
    simp only [inner_sub_left, Finset.sum_sub_distrib, hstar, sub_zero]]
  simp_rw [inner_sum]; exact sum_inner_odd_coupling_eq_half y hF

/-- Skew-symmetry of the pairwise coupling summands in `alg1Coupling` on symmetric weights. -/
theorem alg1Coupling_odd {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hsymm : A.IsSymm)
    (p : ℝ) (y : Fin N → Euc n) (i j : Fin N) :
    (Real.exp ((A j i * ‖y j - y i‖ ^ 2) ^ p) * A j i ^ (1 - p)) •
        sigVec (1 - 2 * p) (y j - y i) =
      -((Real.exp ((A i j * ‖y i - y j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
        sigVec (1 - 2 * p) (y i - y j)) := by
  rw [hsymm.apply i j, norm_sub_rev (y j) (y i), show y j - y i = -(y i - y j) by abel,
    sigVec_neg, smul_neg]

/-- Continuity of `τ ↦ alg1Coupling A p (x τ) i` along continuous agent trajectories. -/
theorem continuousOn_alg1Coupling_of_fixed {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {x : Fin N → ℝ → Euc n} {s : Set ℝ}
    (hx : ∀ j : Fin N, ContinuousOn (x j) s) (i : Fin N) :
    ContinuousOn (fun τ ↦ alg1Coupling A p (fun j ↦ x j τ) i) s := by
  simp only [alg1Coupling_def]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦ ((Real.continuous_exp.comp_continuousOn
    ((((continuousOn_const (c := A i j)).mul
      (((hx i).sub (hx j)).norm.pow 2)).rpow_const fun _ _ ↦ Or.inr hp0.le))).mul
    (continuousOn_const (c := A i j ^ (1 - p)))).smul
    ((continuous_sigVec (by linarith)).comp_continuousOn ((hx i).sub (hx j)))

/-- Quadratic lower bound on `bregmanConsensusLyapunov` from local strong convexity. -/
theorem bregmanConsensusLyapunov_ge_norm_sq {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : Euc n) (y : Fin N → Euc n) :
    ∑ i : Fin N, ψ i / 2 * ‖y i - xStar‖ ^ 2 ≤ bregmanConsensusLyapunov f g xStar y := by
  rw [bregmanConsensusLyapunov_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlow :=
    (isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.1.add_inner_add_half_le_of_hasFDerivAt
      ((isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.2.hasFDerivAt (y i)) xStar
  rw [norm_sub_rev xStar (y i)] at hlow; linarith

/-- Nonnegativity of `bregmanConsensusLyapunov`. -/
theorem bregmanConsensusLyapunov_nonneg {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : Euc n) (y : Fin N → Euc n) : 0 ≤ bregmanConsensusLyapunov f g xStar y :=
  (Finset.sum_nonneg fun i _ ↦ by
    have hψ := (isStronglyConvexSmoothCost_iff.mp (hf i)).1; positivity).trans
    (bregmanConsensusLyapunov_ge_norm_sq hf xStar y)

/-- Vanishing of `bregmanConsensusLyapunov` implies every agent state equals `xStar`. -/
theorem eq_xStar_of_bregmanConsensusLyapunov_eq_zero {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} {y : Fin N → Euc n}
    (h0 : bregmanConsensusLyapunov f g xStar y = 0) (i : Fin N) : y i = xStar := by
  have hψ := (isStronglyConvexSmoothCost_iff.mp (hf i)).1
  have hle := (Finset.single_le_sum (f := fun j : Fin N ↦ ψ j / 2 * ‖y j - xStar‖ ^ 2)
    (fun j _ ↦ by have hψj := (isStronglyConvexSmoothCost_iff.mp (hf j)).1; positivity)
    (Finset.mem_univ i)).trans ((bregmanConsensusLyapunov_ge_norm_sq hf xStar y).trans_eq h0)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith) (sq_nonneg _))))

/-- Upper bound on `bregmanConsensusLyapunov` on the zero-gradient-sum manifold in terms of
centered squared norm deviations. -/
theorem bregmanConsensusLyapunov_le_centered_sq {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {y : Fin N → Euc n} (hzgs : ∑ i : Fin N, g i (y i) = 0) :
    bregmanConsensusLyapunov f g xStar y ≤
      maxParam Ψ / 2 * ∑ i : Fin N, ‖y i - (N : ℝ)⁻¹ • ∑ k : Fin N, y k‖ ^ 2 := by
  set yBar : Euc n := (N : ℝ)⁻¹ • ∑ k : Fin N, y k
  have hid : (∑ i : Fin N, (f i yBar - f i (y i) - ⟪g i (y i), yBar - y i⟫)) -
      bregmanConsensusLyapunov f g xStar y =
        (∑ i : Fin N, f i yBar - ∑ i : Fin N, f i xStar) -
          ⟪∑ i : Fin N, g i (y i), yBar - xStar⟫ := by
    rw [bregmanConsensusLyapunov_def, ← Finset.sum_sub_distrib, sum_inner]
    simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : ⟪g i (y i), yBar - y i⟫ - ⟪g i (y i), xStar - y i⟫ =
        ⟪g i (y i), yBar - xStar⟫ := by rw [← inner_sub_right]; congr 1; abel
    linarith
  rw [hzgs, inner_zero_left, sub_zero] at hid
  have hdiff : bregmanConsensusLyapunov f g xStar y ≤
      ∑ i : Fin N, (f i yBar - f i (y i) - ⟪g i (y i), yBar - y i⟫) := by
    linarith [(isGlobalOptTimeInvariant_iff.mp hopt) yBar]
  refine hdiff.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum ..).symm)
  have hup := (isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.2
    |>.apply_le_add_inner_add_div_norm_sq (y i) yBar
  rw [norm_sub_rev yBar (y i)] at hup
  have hmax : Ψ i / 2 ≤ maxParam Ψ / 2 := div_le_div_of_nonneg_right (le_maxParam Ψ i) two_pos.le
  nlinarith [sq_nonneg ‖y i - yBar‖]

/-- Continuity of `bregmanConsensusLyapunov` along continuous agent trajectories. -/
theorem continuousOn_bregmanConsensusLyapunov {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : Euc n) {x : Fin N → ℝ → Euc n} {s : Set ℝ}
    (hx : ∀ i : Fin N, ContinuousOn (x i) s) :
    ContinuousOn (fun t ↦ bregmanConsensusLyapunov f g xStar (fun i ↦ x i t)) s := by
  simp only [bregmanConsensusLyapunov_def]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦ by
    obtain ⟨_, _, _, _, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
    exact (continuousOn_const.sub (hsmooth.continuous.comp_continuousOn (hx i))).sub
      ((hsmooth.continuous_grad.comp_continuousOn (hx i)).inner (continuousOn_const.sub (hx i)))

/-- Pointwise derivative of `bregmanConsensusLyapunov` along differentiable agent trajectories. -/
theorem hasDerivAt_bregmanConsensusLyapunov {N n : ℕ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : Euc n) {x : Fin N → ℝ → Euc n} {dx : Fin N → Euc n} {t : ℝ}
    (hdx : ∀ i : Fin N, HasDerivAt (x i) (dx i) t) :
    HasDerivAt (fun τ ↦ bregmanConsensusLyapunov f g xStar (fun i ↦ x i τ))
      (∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫) t := by
  simp only [bregmanConsensusLyapunov_def]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hdf := ((isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.2.hasFDerivAt (x i t))
    |>.comp_hasDerivAt t (hdx i)
  have hdg := ((differentiable_grad_of_isStronglyConvexSmoothCost (hf i) (x i t)).hasFDerivAt)
    |>.comp_hasDerivAt t (hdx i)
  refine (((hasDerivAt_const t (f i xStar)).sub hdf).sub
    (HasDerivAt.inner ℝ hdg ((hdx i).const_sub xStar))).congr_deriv ?_
  simp only [innerSL_apply_apply ℝ, Function.comp_apply, inner_neg_right]
  rw [real_inner_comm (xStar - x i t) (fderiv ℝ (g i) (x i t) (dx i)),
    show xStar - x i t = -(x i t - xStar) by abel, inner_neg_left]; ring

/-- Predefined-time reaching of the sliding manifold `s_i(t) = 0` for `t ≥ η T_m` under
piecewise-smooth dynamics with locally finite exceptional set `S`. -/
theorem sliding_eq_zero_of_piecewise {n : ℕ} {f : Euc n → ℝ} {g : Euc n → Euc n}
    {ψ Ψ : ℝ} (hf : IsStronglyConvexSmoothCost f g ψ Ψ) {S : Set ℝ}
    (hS_fin : ∀ b ≥ (0 : ℝ), (S ∩ Icc 0 b).Finite)
    {η p Tm : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    {xi si u : ℝ → Euc n} (hs_cont : ContinuousOn si (Ici 0))
    (hu_int : ∀ T > (0 : ℝ), IntervalIntegrable u volume 0 T)
    (hs_eq : ∀ t ≥ (0 : ℝ), si t = g (xi t) + ∫ τ in (0 : ℝ)..t, u τ)
    (hstep : ∀ t > (0 : ℝ), t ∉ S → ∃ dx : Euc n, ∃ uLoc : ℝ → Euc n,
      HasDerivAt xi dx t ∧ ContinuousOn uLoc (Ioi 0) ∧ u =ᶠ[𝓝 t] uLoc ∧
      fderiv ℝ g (xi t) dx = -(algSlidingTerm η p Tm (si t) + u t)) :
    ∀ t ≥ η * Tm, si t = 0 := by
  let vs : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖si t‖ ^ 2
  have hdecay := ODE.predefinedTime_scalar_decay_of_piecewise
    (isTimeScaleFunc_gammaExp (β := 1) (q := 1 - p) (Real.rpow_pos_of_pos two_pos p) hp0
      (by linarith))
    (mul_pos hη0 hTm) hS_fin (continuousOn_const.mul (hs_cont.norm.pow 2))
    (fun t _ ↦ show (0 : ℝ) ≤ vs t by dsimp only [vs]; positivity) fun t ⟨ht0, htS⟩ _ ↦ by
      obtain ⟨dx, uLoc, hdx, huLoc_cont, hev, hfderiv⟩ := hstep t ht0 htS
      have hds : HasDerivAt si (-algSlidingTerm η p Tm (si t)) t :=
        (hasDerivAt_sliding_of_integral hf ht0 hs_eq (hu_int t ht0) hev huLoc_cont hdx)
          |>.congr_deriv (by rw [hfderiv]; abel)
      exact ⟨_, ((hds.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv (by ring),
        inner_neg_algSlidingTerm_le hη0 hp0 hp1 hTm (si t)⟩
  intro t ht; have hv0 : vs t = 0 := hdecay.2.2.2 t (by linarith)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp only [vs] at hv0; linarith))

/-- Zero-gradient-sum identity `∑_i g_i(x_i(t)) = 0` on the sliding manifold for balanced
couplings `∑_i u_i(τ) = 0`. -/
theorem sum_grad_eq_zero_of_sliding {N n : ℕ}
    {g : Fin N → Euc n → Euc n} {x s u : Fin N → ℝ → Euc n} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hs_zero : ∀ i : Fin N, ∀ t ≥ t₀, s i t = 0)
    (hu_int : ∀ i : Fin N, ∀ T > (0 : ℝ), IntervalIntegrable (u i) volume 0 T)
    (hs_eq : ∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t, u i τ)
    (hu_sum : ∀ τ ≥ (0 : ℝ), ∑ i : Fin N, u i τ = 0) :
    ∀ t ≥ t₀, ∑ i : Fin N, g i (x i t) = 0 := fun t ht ↦ by
  have ht0 := ht₀.trans ht
  have hsum_s : ∑ i : Fin N, s i t = (∑ i : Fin N, g i (x i t)) +
      ∑ i : Fin N, ∫ τ in (0 : ℝ)..t, u i τ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hs_eq i t ht0
  have hint_zero : ∑ i : Fin N, (∫ τ in (0 : ℝ)..t, u i τ) = 0 := by
    rcases ht0.eq_or_lt with rfl | htp
    · simp
    · rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hu_int i t htp,
        intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : Euc n))
          (Filter.Eventually.of_forall fun τ hτ ↦ by
            rw [uIoc_of_le htp.le] at hτ; exact hu_sum τ hτ.1.le), intervalIntegral.integral_zero]
  rw [Finset.sum_eq_zero fun i _ ↦ hs_zero i t ht, hint_zero, add_zero] at hsum_s
  exact hsum_s.symm

private lemma edge_exp_term_antitone {E₁ E₂ : ℕ} (hE₁ : 1 ≤ E₁) (hle : E₁ ≤ E₂)
    {S p : ℝ} (hS : 0 ≤ S) (hp : 0 < p) :
    (E₂ : ℝ) ^ p * (Real.exp ((S / (E₂ : ℝ)) ^ p) - 1) ≤
      (E₁ : ℝ) ^ p * (Real.exp ((S / (E₁ : ℝ)) ^ p) - 1) := by
  rcases hS.eq_or_lt with rfl | hSp
  · simp [Real.zero_rpow hp.ne']
  · have h1p : (0 : ℝ) < (E₁ : ℝ) := by exact_mod_cast hE₁
    have h2p : (0 : ℝ) < (E₂ : ℝ) := h1p.trans_le (by exact_mod_cast hle)
    set x₁ := (S / (E₂ : ℝ)) ^ p; set x₂ := (S / (E₁ : ℝ)) ^ p
    have hx₁ := Real.rpow_pos_of_pos (div_pos hSp h2p) p
    have hmono := mono_on_deriv (φ' := fun x ↦ Real.exp x * (x - 1 + Real.exp (-x)) / x ^ 2)
      (Real.rpow_le_rpow (div_nonneg hSp.le h2p.le)
        (div_le_div_of_nonneg_left hSp.le h1p (by exact_mod_cast hle)) hp.le)
      (fun x hx ↦ by
        have hxp := hx₁.trans_le hx
        refine (((Real.hasDerivAt_exp x).sub_const 1).fun_div
          (hasDerivAt_id' x) hxp.ne').congr_deriv ?_
        have hcancel : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [hxp.ne']; linear_combination -hcancel)
      fun x hx ↦ by
        have hxp := hx₁.trans hx.1
        have hnn : 0 ≤ x - 1 + Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        positivity
    have hSne := (Real.rpow_pos_of_pos hSp p).ne'
    rw [show (E₂ : ℝ) ^ p * (Real.exp x₁ - 1) = S ^ p * ((Real.exp x₁ - 1) / x₁) by
        dsimp only [x₁]; rw [Real.div_rpow hSp.le h2p.le]
        field_simp [(Real.rpow_pos_of_pos h2p p).ne', hSne],
      show (E₁ : ℝ) ^ p * (Real.exp x₂ - 1) = S ^ p * ((Real.exp x₂ - 1) / x₂) by
        dsimp only [x₂]; rw [Real.div_rpow hSp.le h1p.le]
        field_simp [(Real.rpow_pos_of_pos h1p p).ne', hSne]]
    exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hSp.le p)

private lemma double_sum_eq_two_mul_undirected {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) {gPair : Fin N → Fin N → ℝ}
    (hsymm_g : ∀ i j, gPair i j = gPair j i) (hzero_g : ∀ i j, A i j = 0 → gPair i j = 0) :
    ∑ i : Fin N, ∑ j : Fin N, gPair i j = by
      classical
      exact 2 * ∑ e ∈ Finset.univ.filter (fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2),
        gPair e.1 e.2 := by
  classical
  obtain ⟨hdiag, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  let Eset := Finset.univ.filter (fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2)
  let Erev := Finset.univ.filter (fun e : Fin N × Fin N ↦ e.2 < e.1 ∧ 0 < A e.1 e.2)
  have hbij : ∑ e ∈ Erev, gPair e.1 e.2 = ∑ e ∈ Eset, gPair e.1 e.2 :=
    Finset.sum_bij (fun e _ ↦ e.swap)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1,
        by simpa [hsymm.apply e.1 e.2] using (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun b hb ↦ ⟨b.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hb).2.1,
        by simpa [hsymm.apply b.2 b.1] using (Finset.mem_filter.mp hb).2.2⟩, Prod.swap_swap b⟩)
      (fun e _ ↦ hsymm_g e.1 e.2)
  rw [← Fintype.sum_prod_type fun e : Fin N × Fin N ↦ gPair e.1 e.2,
    ← Finset.sum_subset (Finset.subset_univ (Eset ∪ Erev)),
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1), hbij, two_mul]
  intro ⟨i, j⟩ _ hnot
  by_cases hij0 : A i j = 0
  · exact hzero_g i j hij0
  · have hpos := lt_of_le_of_ne (hnn i j) (Ne.symm hij0)
    have hne : i ≠ j := fun h ↦ hij0 (h ▸ hdiag i)
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ False.elim (hnot (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hpos⟩))))
      (fun h ↦ False.elim (hnot (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hpos⟩))))

/-- Step-2 predefined-time Bregman dissipation rate under uniform connectivity and edge bounds. -/
theorem step2_bregman_decay_rate {N n Emax : ℕ} (hN : 2 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsUndirectedConnectedWeight B)
    {lam2Min : ℝ} (hlam0 : 0 < lam2Min) (hlam : lam2Min ≤ B.algebraicConnectivity)
    (hE : undirectedEdgeCount B ≤ Emax)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor Emax p * (maxParam Ψ / (4 * lam2Min)) ≤ c)
    {y : Fin N → Euc n} (hzgs : ∑ i : Fin N, g i (y i) = 0)
    (hv_pos : 0 < bregmanConsensusLyapunov f g xStar y) :
    -(2 * c / (p * (1 - η) * Tm)) * ∑ i : Fin N, ⟪y i - xStar, alg1Coupling B p y i⟫ ≤
      -(1 / ((1 - η) * Tm)) *
        ODE.timeScalePsi (repairedExpPowTimeScale Emax (4 * lam2Min / maxParam Ψ) p)
          (bregmanConsensusLyapunov f g xStar y) := by
  classical
  set v := bregmanConsensusLyapunov f g xStar y; set γ := 4 * lam2Min / maxParam Ψ
  have hΨ_pos := maxParam_pos (by omega) fun i ↦ (isStronglyConvexSmoothCost_iff.mp (hf i)).2.1
  have hγ_pos : 0 < γ := div_pos (by positivity) hΨ_pos
  have hEB_pos := undirectedEdgeCount_pos hN hB
  have hEmax_r : (0 : ℝ) < (Emax : ℝ) := by exact_mod_cast hEB_pos.trans hE
  let Eset := Finset.univ.filter (fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < B e.1 e.2)
  have hcard : Eset.card = undirectedEdgeCount B := by rw [undirectedEdgeCount_def]
  let u : Fin N × Fin N → ℝ := fun e ↦ B e.1 e.2 * ‖y e.1 - y e.2‖ ^ 2
  obtain ⟨_, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hB
  have hS_double := double_sum_eq_two_mul_undirected hB (gPair := fun i j ↦ u (i, j))
    (fun i j ↦ by dsimp only [u]; rw [hsymm.apply j i, norm_sub_rev])
    (fun i j hij ↦ by simp [u, hij])
  have hS_ge : (γ / 2) * v ≤ ∑ e ∈ Eset, u e := by
    have h1 : 2 * lam2Min * ∑ i : Fin N, ‖y i - (N : ℝ)⁻¹ • ∑ k : Fin N, y k‖ ^ 2 ≤
        2 * ∑ e ∈ Eset, u e :=
      (by gcongr : 2 * lam2Min * _ ≤ 2 * B.algebraicConnectivity * _).trans
        ((sum_weight_norm_sub_sq_ge_two_mul_algConn hnn y).trans_eq hS_double)
    have h2 := mul_le_mul_of_nonneg_right (bregmanConsensusLyapunov_le_centered_sq hf hopt hzgs)
      (div_nonneg two_pos.le hΨ_pos.le)
    rw [show maxParam Ψ / 2 * (∑ i : Fin N, ‖y i - (N : ℝ)⁻¹ • ∑ k : Fin N, y k‖ ^ 2) *
        (2 / maxParam Ψ) = ∑ i : Fin N, ‖y i - (N : ℝ)⁻¹ • ∑ k : Fin N, y k‖ ^ 2 by
      field_simp [hΨ_pos.ne']] at h2
    have h3 : 2 * lam2Min * (v * (2 / maxParam Ψ)) = γ * v := by
      dsimp only [γ]; field_simp [hΨ_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg two_pos.le hlam0.le)]
  have hexp_double := double_sum_eq_two_mul_undirected hB
    (gPair := fun i j ↦ Real.exp (u (i, j) ^ p) * u (i, j) ^ (1 - p))
    (fun i j ↦ by dsimp only [u]; rw [hsymm.apply j i, norm_sub_rev])
    (fun i j hij ↦ by simp [u, hij, Real.zero_rpow (by linarith : (1 : ℝ) - p ≠ 0)])
  have hps := sum_exp_rpow_mul_rpow_ge Eset (Finset.card_pos.mp (hcard ▸ hEB_pos))
    (fun (e : Fin N × Fin N) (_ : e ∈ Eset) ↦
      mul_nonneg (hnn e.1 e.2) (sq_nonneg ‖y e.1 - y e.2‖)) hp0 (by linarith)
  rw [hcard] at hps; set S := ∑ e ∈ Eset, u e
  have hS_pos : 0 < S := (mul_pos (half_pos hγ_pos) hv_pos).trans_le hS_ge
  have hinner_ge : (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      Real.exp (u (i, j) ^ p) * u (i, j) ^ (1 - p) ≤
        ∑ i : Fin N, ⟪y i - xStar, alg1Coupling B p y i⟫ := by
    simp only [alg1Coupling_def]; rw [sum_inner_sub_odd_coupling (alg1Coupling_odd hsymm p y)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    rw [real_inner_smul_right,
      show u (i, j) ^ (1 - p) = B i j ^ (1 - p) * (‖y i - y j‖ ^ 2) ^ (1 - p) from
        Real.mul_rpow (hnn i j) (sq_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sq_rpow_le_sum_abs_rpow hp0 hp1 (y i - y j))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hnn i j) _))
  have hmon2 : 1 + (Emax : ℝ) ^ p * (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1) ≤
      1 + (Emax : ℝ) ^ p * (Real.exp ((S / (Emax : ℝ)) ^ p) - 1) := by
    have : γ * v / (2 * (Emax : ℝ)) ≤ S / (Emax : ℝ) := by
      rw [show γ * v / (2 * (Emax : ℝ)) = ((γ / 2) * v) / (Emax : ℝ) by ring]
      exact div_le_div_of_nonneg_right hS_ge hEmax_r.le
    gcongr
  have hmon2_pos : 0 < 1 + (Emax : ℝ) ^ p * (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1) := by
    have hexp1 := sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg
      (show 0 ≤ γ * v / (2 * (Emax : ℝ)) by positivity) p))
    linarith [mul_nonneg (Real.rpow_nonneg hEmax_r.le p) hexp1]
  have hlow_sum : (γ / 2) ^ (1 - p) * v ^ (1 - p) *
      (1 + (Emax : ℝ) ^ p * (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1)) ≤
        ∑ i : Fin N, ⟪y i - xStar, alg1Coupling B p y i⟫ := by
    rw [← Real.mul_rpow (half_pos hγ_pos).le hv_pos.le]
    exact (mul_le_mul (Real.rpow_le_rpow (by positivity) hS_ge (by linarith)) hmon2 hmon2_pos.le
      (Real.rpow_nonneg hS_pos.le _)).trans <| (mul_le_mul_of_nonneg_left
        (by linarith [edge_exp_term_antitone hEB_pos hE hS_pos.le hp0])
        (Real.rpow_nonneg hS_pos.le _)).trans <| hps.trans <| (by linarith [hexp_double] :
          ∑ e ∈ Eset, Real.exp (u e ^ p) * u e ^ (1 - p) ≤
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              Real.exp (u (i, j) ^ p) * u (i, j) ^ (1 - p)).trans hinner_ge
  have h1mη := sub_pos.mpr hη1; have hkap_pos := kappaFactor_pos Emax hp0
  have hc_pos : 0 < c := (mul_pos hkap_pos (div_pos hΨ_pos (by positivity))).trans_le hc
  have hpref : (1 / ((1 - η) * Tm)) * (kappaFactor Emax p / (p * (γ / 2) ^ p)) ≤
      (2 * c / (p * (1 - η) * Tm)) * (γ / 2) ^ (1 - p) := by
    have hc_gamma : kappaFactor Emax p ≤ c * γ := by
      have hm := mul_le_mul_of_nonneg_right hc hγ_pos.le
      rwa [show kappaFactor Emax p * (maxParam Ψ / (4 * lam2Min)) * γ = kappaFactor Emax p by
        dsimp only [γ]; field_simp [hΨ_pos.ne', hlam0.ne']] at hm
    have hpow_comb : (γ / 2) ^ (1 - p) * (γ / 2) ^ p = γ / 2 := by
      rw [← Real.rpow_add (half_pos hγ_pos), sub_add_cancel, Real.rpow_one]
    rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
    refine hc_gamma.trans_eq ?_
    calc c * γ = 2 * c * ((γ / 2) ^ (1 - p) * (γ / 2) ^ p) := by rw [hpow_comb]; ring
      _ = 2 * c / (p * (1 - η) * Tm) * (γ / 2) ^ (1 - p) *
          ((1 - η) * Tm * (p * (γ / 2) ^ p)) := by field_simp [hp0.ne', h1mη.ne', hTm.ne']
  rw [ODE.timeScalePsi_of_pos hv_pos, repairedExpPowTimeScale_def,
    show -(1 / ((1 - η) * Tm)) * ((1 / kappaFactor Emax p * (p * (γ / 2) ^ p)) /
        (v ^ (1 - p) * (1 + (Emax : ℝ) ^ p *
          (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1))))⁻¹ =
      -((1 / ((1 - η) * Tm)) * (kappaFactor Emax p / (p * (γ / 2) ^ p))) *
        (v ^ (1 - p) * (1 + (Emax : ℝ) ^ p *
          (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1))) by
      rw [inv_div]
      field_simp [h1mη.ne', hTm.ne', hkap_pos.ne', hp0.ne',
        (Real.rpow_pos_of_pos (half_pos hγ_pos) p).ne']]
  have hstep := (mul_le_mul_of_nonneg_right hpref
    (mul_nonneg (Real.rpow_nonneg hv_pos.le (1 - p)) hmon2_pos.le)).trans
    ((by ring : (2 * c / (p * (1 - η) * Tm) * (γ / 2) ^ (1 - p)) *
        (v ^ (1 - p) * (1 + (Emax : ℝ) ^ p * (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1))) =
      2 * c / (p * (1 - η) * Tm) * ((γ / 2) ^ (1 - p) * v ^ (1 - p) *
        (1 + (Emax : ℝ) ^ p * (Real.exp ((γ * v / (2 * (Emax : ℝ))) ^ p) - 1)))) ▸
      mul_le_mul_of_nonneg_left hlow_sum (show 0 ≤ 2 * c / (p * (1 - η) * Tm) by positivity))
  rw [neg_mul, neg_mul]; exact neg_le_neg hstep

/-! ### 3. Switching Communication Topologies (`bare_jrnl_Final_Revised_SGN.tex`, L860–861) -/

/-- Piecewise-constant uniformly connected switching communication topology assumption on
`[0, ∞)`: the switching instant set `S` is locally finite on `[0, ∞)`, every `A(t)` is an
undirected connected weighted adjacency matrix with algebraic connectivity at least
`\lambda_{2,\min} > 0`, entries are uniformly bounded on `[0, ∞)`, and `A` is locally constant
outside `S` on `(0, ∞)`. -/
def IsSwitchingUndirectedConnectedWeight {N : ℕ}
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (S : Set ℝ) (lam2Min : ℝ) : Prop :=
  0 < lam2Min ∧ (∀ b ≥ (0 : ℝ), (S ∩ Set.Icc 0 b).Finite) ∧
  (∀ t ≥ (0 : ℝ), IsUndirectedConnectedWeight (A t) ∧ lam2Min ≤ (A t).algebraicConnectivity) ∧
  (∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ i j : Fin N, A t i j ≤ M) ∧
  (∀ t > (0 : ℝ), t ∉ S → ∀ᶠ τ in 𝓝 t, A τ = A t)

/-- Defining condition of `IsSwitchingUndirectedConnectedWeight`. -/
theorem isSwitchingUndirectedConnectedWeight_def {N : ℕ}
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (S : Set ℝ) (lam2Min : ℝ) :
    IsSwitchingUndirectedConnectedWeight A S lam2Min =
      (0 < lam2Min ∧ (∀ b ≥ (0 : ℝ), (S ∩ Set.Icc 0 b).Finite) ∧
      (∀ t ≥ (0 : ℝ), IsUndirectedConnectedWeight (A t) ∧
        lam2Min ≤ (A t).algebraicConnectivity) ∧
      (∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ i j : Fin N, A t i j ≤ M) ∧
      (∀ t > (0 : ℝ), t ∉ S → ∀ᶠ τ in 𝓝 t, A τ = A t)) := by rfl

/-- Characterization of `IsSwitchingUndirectedConnectedWeight`. -/
@[simp]
theorem isSwitchingUndirectedConnectedWeight_iff {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {S : Set ℝ} {lam2Min : ℝ} :
    IsSwitchingUndirectedConnectedWeight A S lam2Min ↔
      0 < lam2Min ∧ (∀ b ≥ (0 : ℝ), (S ∩ Set.Icc 0 b).Finite) ∧
      (∀ t ≥ (0 : ℝ), IsUndirectedConnectedWeight (A t) ∧
        lam2Min ≤ (A t).algebraicConnectivity) ∧
      (∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ i j : Fin N, A t i j ≤ M) ∧
      (∀ t > (0 : ℝ), t ∉ S → ∀ᶠ τ in 𝓝 t, A τ = A t) := by exact Iff.rfl

/-- Piecewise-`C^1` solution predicate for the time-invariant predefined-time distributed
optimization dynamics over a switching communication graph `A(t)` with switching set `S`. -/
def IsAlg1SwitchingSol {N n : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (S : Set ℝ)
    (g : Fin N → Euc n → Euc n) (η p Tm c : ℝ) (x s : Fin N → ℝ → Euc n) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ∀ T > (0 : ℝ), IntervalIntegrable
    (fun τ ↦ (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A τ) p (fun j ↦ x j τ) i) volume 0 T) ∧
  (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
    ∫ τ in (0 : ℝ)..t, (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A τ) p (fun j ↦ x j τ) i) ∧
  (∀ i : Fin N, ∀ t > (0 : ℝ), t ∉ S → ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
    fderiv ℝ (g i) (x i t) dx = -(algSlidingTerm η p Tm (s i t) +
      (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A t) p (fun j ↦ x j t) i))

/-- Defining condition of `IsAlg1SwitchingSol`. -/
theorem isAlg1SwitchingSol_def {N n : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (S : Set ℝ)
    (g : Fin N → Euc n → Euc n) (η p Tm c : ℝ) (x s : Fin N → ℝ → Euc n) :
    IsAlg1SwitchingSol A S g η p Tm c x s =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ∀ T > (0 : ℝ), IntervalIntegrable
        (fun τ ↦ (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A τ) p (fun j ↦ x j τ) i)
        volume 0 T) ∧
      (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
        ∫ τ in (0 : ℝ)..t,
          (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A τ) p (fun j ↦ x j τ) i) ∧
      (∀ i : Fin N, ∀ t > (0 : ℝ), t ∉ S → ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
        fderiv ℝ (g i) (x i t) dx = -(algSlidingTerm η p Tm (s i t) +
          (2 * c / (p * (1 - η) * Tm)) • alg1Coupling (A t) p (fun j ↦ x j t) i))) := by rfl

/-- Repaired predefined-time convergence over dynamically switching undirected connected
topologies: if `A(t)` satisfies `IsSwitchingUndirectedConnectedWeight A S lam2Min` with at most
`Emax` undirected edges at all times `t ≥ 0` and
`kappaFactor Emax p * (maxParam Ψ / (4 * lam2Min)) ≤ c`, then every `IsAlg1SwitchingSol` reaches
`xStar` at or before `Tm` and achieves predefined-time optimization. -/
theorem theorem_PT_Algorithm_switching_repaired {N n Emax : ℕ} (hN : 2 ≤ N)
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {S : Set ℝ} {lam2Min : ℝ}
    (hA : IsSwitchingUndirectedConnectedWeight A S lam2Min)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTm : 0 < Tm) (hE : ∀ t ≥ (0 : ℝ), undirectedEdgeCount (A t) ≤ Emax)
    (hc : kappaFactor Emax p * (maxParam Ψ / (4 * lam2Min)) ≤ c)
    {x s : Fin N → ℝ → Euc n} (hsol : IsAlg1SwitchingSol A S g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  obtain ⟨hlam0, hS_fin, hAt, _, hloc⟩ := isSwitchingUndirectedConnectedWeight_iff.mp hA
  obtain ⟨hx_cont, hs_cont, hint, hs_eq, hdx_all⟩ := hsol
  set K := 2 * c / (p * (1 - η) * Tm)
  have hs_zero : ∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0 := fun i ↦
    sliding_eq_zero_of_piecewise (hf i) hS_fin hη0 hp0 hp1 hTm (hs_cont i) (hint i) (hs_eq i)
      fun t ht0 htS ↦ by
        obtain ⟨dx, hdx, hfderiv⟩ := hdx_all i t ht0 htS
        refine ⟨dx, fun τ ↦ K • alg1Coupling (A t) p (fun j ↦ x j τ) i, hdx,
          (continuousOn_const (c := K)).smul (continuousOn_alg1Coupling_of_fixed (A t) hp0 hp1
            (fun j ↦ (hx_cont j).mono Ioi_subset_Ici_self) i), ?_, hfderiv⟩
        filter_upwards [hloc t ht0 htS] with τ hτ; simp [hτ]
  have hzgs := sum_grad_eq_zero_of_sliding (mul_pos hη0 hTm).le hs_zero hint hs_eq fun τ hτ ↦ by
    rw [← Finset.smul_sum]; simp only [alg1Coupling_def]
    rw [sum_odd_coupling_eq_zero (alg1Coupling_odd
      (isUndirectedConnectedWeight_iff.mp (hAt τ hτ).1).2.2.1 p _), smul_zero]
  have hΨ_pos := maxParam_pos (by omega) fun i ↦ (isStronglyConvexSmoothCost_iff.mp (hf i)).2.1
  have hΦ2 := isTimeScaleFunc_repairedExpPow
    ((undirectedEdgeCount_pos hN (hAt 0 le_rfl).1).trans (hE 0 le_rfl))
    (div_pos (by positivity : 0 < 4 * lam2Min) hΨ_pos) hp0
  have hdecay2 := ODE.predefinedTime_scalar_decay_of_piecewise hΦ2 (mul_pos (sub_pos.mpr hη1) hTm)
    (fun b hb ↦ (hS_fin b ((mul_pos hη0 hTm).le.trans hb)).subset
      (inter_subset_inter_right S (Icc_subset_Icc_left (mul_pos hη0 hTm).le)))
    (continuousOn_bregmanConsensusLyapunov hf xStar fun i ↦
      (hx_cont i).mono (Ici_subset_Ici.mpr (mul_pos hη0 hTm).le))
    (fun t _ ↦ bregmanConsensusLyapunov_nonneg hf xStar (fun i ↦ x i t))
    fun t ⟨ht_gt, htS⟩ hv_pos ↦ by
      have ht0 := (mul_pos hη0 hTm).trans ht_gt
      have hex_all : ∀ i : Fin N, ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
          fderiv ℝ (g i) (x i t) dx = (-K) • alg1Coupling (A t) p (fun j ↦ x j t) i := fun i ↦ by
        obtain ⟨dx, hdx, hfd⟩ := hdx_all i t ht0 htS
        rw [hs_zero i t ht_gt.le, algSlidingTerm_zero, zero_add, ← neg_smul] at hfd
        exact ⟨dx, hdx, hfd⟩
      choose dx hdx hfd using hex_all
      refine ⟨_, hasDerivAt_bregmanConsensusLyapunov hf xStar hdx, ?_⟩
      rw [show ∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫ =
          -K * ∑ i : Fin N, ⟪x i t - xStar, alg1Coupling (A t) p (fun j ↦ x j t) i⟫ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hfd i, real_inner_smul_right]]
      exact step2_bregman_decay_rate hN (hAt t ht0.le).1 hlam0 (hAt t ht0.le).2 (hE t ht0.le)
        hf hopt hη1 hp0 hp1 hTm hc (hzgs t ht_gt.le) hv_pos
  have hx_after : ∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar := fun i t ht ↦
    eq_xStar_of_bregmanConsensusLyapunov_eq_zero hf (hdecay2.2.2.2 t (by linarith)) i
  exact ⟨hx_after, achievesPredefinedTimeOpt_iff.mpr fun i ↦
    ⟨(by simp [hx_after i Tm le_rfl] : ‖x i Tm - xStar‖ = 0) ▸
      (((hx_cont i).continuousAt (Ici_mem_nhds hTm)).sub continuousAt_const).norm.tendsto,
      fun t ht ↦ by simp [hx_after i t ht.le]⟩⟩

/-- Universal complete-graph edge-bound specialization of
`theorem_PT_Algorithm_switching_repaired` using `Emax = N * (N - 1) / 2`. -/
theorem theorem_PT_Algorithm_switching_complete_bound {N n : ℕ} (hN : 2 ≤ N)
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {S : Set ℝ} {lam2Min : ℝ}
    (hA : IsSwitchingUndirectedConnectedWeight A S lam2Min)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (N * (N - 1) / 2) p * (maxParam Ψ / (4 * lam2Min)) ≤ c)
    {x s : Fin N → ℝ → Euc n} (hsol : IsAlg1SwitchingSol A S g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm :=
  theorem_PT_Algorithm_switching_repaired hN hA hf hopt hη0 hη1 hp0 hp1 hTm
    (fun t _ ↦ undirectedEdgeCount_le_choose_two (A t)) hc hsol


end Papers.arxiv_2412_16163
