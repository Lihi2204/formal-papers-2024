/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui
   Zhang, "Distributed Optimization Algorithm with Superlinear Convergence Rate",
   arXiv:2409.12392, https://arxiv.org/abs/2409.12392, DOI:
   https://doi.org/10.1007/s11432-025-4848-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Papers.arxiv_2409_12392.PenaltyObjective

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Penalty Hessian Spectrum, Strong Convexity, Smoothness, and Cubic Taylor Bounds

This module formalizes the spectral, strong-convexity, smoothness, Polyak–Łojasiewicz, operator
inversion, contraction, and cubic-Taylor foundations of Section IV of Xu–Guo–Lu–Zhang
(`arxiv-2409.12392`) for the distributed quadratic-penalty objective `Optimization.penaltyObj`:

1. **Bounded local Hessians (`Optimization.HasBoundedLocalHessians`)**: twice continuously
   differentiable local objectives `f i` with uniform Loewner bounds `m • 1 ≤ ∇² f_i(y) ≤ M • 1`
   (`0 < m ≤ M`), together with equivalent quadratic-form characterizations.
2. **Minimum diagonal weight and penalty smoothness constant (`Optimization.minDiagWeight`,
   `Optimization.penaltySmoothConst`)**: `w_min = min_i W_{ii}` (guarded by `[NeZero n]`) and
   `a = M + 2 * (1 - w_min) / lam`.
3. **Consensus Laplacian quadratic form and penalty Hessian spectrum**: the symmetric doubly
   stochastic energy identity `⟪(1 - Z) x, x⟫ = (1 / 2) * ∑ i, ∑ j, W_{ij} ‖x_i - x_j‖²`, the
   Loewner bounds `0 ≤ 1 - Z ≤ 2 * (1 - w_min) • 1` and `m • 1 ≤ ∇² F(x) ≤ a • 1`, and confinement
   of all `n * p` eigenvalues of `∇² F(x)` to `Set.Icc m a`.
4. **Quadratic sandwich, unique global minimizer, Polyak–Łojasiewicz bounds, and inverse Hessian**:
   `m`-strong convexity and `a`-smoothness of `F`, existence and uniqueness of `penaltyMinimizer`,
   two-sided gradient suboptimality bounds, the bundled continuous linear equivalence
   `Optimization.penaltyHessEquiv`, inverse quadratic-form and operator-norm bounds, and strict
   contraction `‖1 - eta • ∇² F(x)‖ < 1` for `0 < eta < 2 / a`.
5. **Lipschitz Hessians and cubic Taylor upper bound**: lifting local `L`-Lipschitz Hessians to
   `Optimization.networkHess` and `Optimization.penaltyObj`, yielding the global cubic upper bound.

## Main declarations

* `Optimization.HasBoundedLocalHessians`, `Optimization.hasBoundedLocalHessians_iff`,
  `Optimization.HasBoundedLocalHessians.inner_hessianOperator_ge`,
  `Optimization.HasBoundedLocalHessians.inner_hessianOperator_le`,
  `Optimization.HasBoundedLocalHessians.of_inner_bounds`.
* `Optimization.minDiagWeight`, `Optimization.le_minDiagWeight_iff`,
  `Optimization.minDiagWeight_pos_of_isConsensusWeight`,
  `Optimization.minDiagWeight_le_one_of_mem_doublyStochastic`,
  `Optimization.penaltySmoothConst`, `Optimization.le_penaltySmoothConst_of_mem_doublyStochastic`,
  `Optimization.HasBoundedLocalHessians.m_le_penaltySmoothConst`,
  `Optimization.HasBoundedLocalHessians.penaltySmoothConst_pos`.
* `Optimization.inner_one_sub_consensusMix_eq_half_sum`,
  `Optimization.one_sub_consensusMix_nonneg`, `Optimization.one_sub_consensusMix_le_smul_one`,
  `Optimization.networkHess_bounds`, `Optimization.isSelfAdjoint_hessianOperator_penaltyObj`,
  `Optimization.hessianOperator_penaltyObj_bounds_of_doublyStochastic`,
  `Optimization.hessianOperator_penaltyObj_bounds`, `Optimization.finrank_multiAgentSpace`,
  `Optimization.eigenvalues_hessianOperator_penaltyObj_mem_Icc`.
* `Optimization.strongConvexOn_penaltyObj`, `Optimization.hasLipschitzGrad_penaltyObj`,
  `Optimization.penaltyObj_ge_quad_lower`, `Optimization.penaltyObj_le_quad_upper`,
  `Optimization.existsUnique_isMinOn_penaltyObj`,
  `Optimization.isMinOn_penaltyObj_iff_gradient_eq_zero`, `Optimization.penaltyMinimizer`,
  `Optimization.penaltyObj_sub_div_two_mul_le_min`,
  `Optimization.two_mul_sub_le_norm_gradient_penaltyObj_sq`,
  `Optimization.min_le_penaltyObj_sub_div_two_smooth`,
  `Optimization.norm_gradient_penaltyObj_sq_le_two_mul_sub`.
* `Optimization.penaltyHessEquiv`, `Optimization.coe_penaltyHessEquiv`,
  `Optimization.isSelfAdjoint_penaltyHessEquiv_symm`,
  `Optimization.inner_penaltyHessEquiv_symm_bounds`, `Optimization.opNorm_penaltyHessEquiv_symm_le`,
  `Optimization.opNorm_one_sub_smul_hessianOperator_penaltyObj_le`,
  `Optimization.max_abs_one_sub_lt_one_of_lt_two_div`,
  `Optimization.opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one`.
* `Optimization.hasLipschitzHessian_iff_of_contDiff`, `Optimization.norm_networkHess_sub_le`,
  `Optimization.norm_hessianOperator_penaltyObj_sub_le`,
  `Optimization.hasLipschitzHessian_penaltyObj`, `Optimization.penaltyObj_cubic_upper_bound`.
* `Optimization.penaltySpectrum_twoAgent_witness`.

## Source correspondence

From `Superlinear_optimization_based_on_optimal_control.tex`:
* Assumption `\label{A1}` (lines 331–333): `Optimization.HasBoundedLocalHessians`,
  `Optimization.HasBoundedLocalHessians.of_inner_bounds`.
* Proposition `\label{pp1}` (lines 337–340): `Optimization.minDiagWeight`,
  `Optimization.penaltySmoothConst`, `Optimization.inner_one_sub_consensusMix_eq_half_sum`,
  `Optimization.hessianOperator_penaltyObj_bounds_of_doublyStochastic`,
  `Optimization.hessianOperator_penaltyObj_bounds`,
  `Optimization.eigenvalues_hessianOperator_penaltyObj_mem_Icc`.
* Equations `\label{mu}` and `\label{L}` and minimizer `x_*` (lines 341–345):
  `Optimization.penaltyObj_ge_quad_lower`, `Optimization.penaltyObj_le_quad_upper`,
  `Optimization.strongConvexOn_penaltyObj`, `Optimization.hasLipschitzGrad_penaltyObj`,
  `Optimization.existsUnique_isMinOn_penaltyObj`, `Optimization.penaltyMinimizer`.
* Contraction condition `‖I - η ∇² F(x)‖ < 1` for `0 < η < 2 / a` (lines 347–350, 367):
  `Optimization.opNorm_one_sub_smul_hessianOperator_penaltyObj_le`,
  `Optimization.max_abs_one_sub_lt_one_of_lt_two_div`,
  `Optimization.opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one`.
* Assumption `\label{A4}` and Lemma `\label{Lm4}` (lines 371–387):
  `Optimization.hasLipschitzHessian_iff_of_contDiff`, `Optimization.norm_networkHess_sub_le`,
  `Optimization.norm_hessianOperator_penaltyObj_sub_le`,
  `Optimization.hasLipschitzHessian_penaltyObj`, `Optimization.penaltyObj_cubic_upper_bound`.
* Equations `\label{key1}` and `\label{key2}` (lines 421–425):
  `Optimization.penaltyObj_sub_div_two_mul_le_min`,
  `Optimization.two_mul_sub_le_norm_gradient_penaltyObj_sq`,
  `Optimization.min_le_penaltyObj_sub_div_two_smooth`,
  `Optimization.norm_gradient_penaltyObj_sq_le_two_mul_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12392

open PaperLib PaperLib.Optimization PaperLib.Optimization.FirstOrder

open Finset Matrix
open scoped InnerProductSpace

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzHessian` (relocated from
`TauCeti`) so all public signatures remain unchanged. -/
abbrev TauCeti.HasLipschitzHessian := @PaperLib.Optimization.HasLipschitzHessian

namespace Optimization

/-! ### Uniformly Bounded Local Hessians -/

section LocalHessianBounds

/-- Uniform local strong convexity and smoothness at second order: `0 < m ≤ M`, every local cost
`f i` is `C²`, and every local Hessian operator satisfies `m • 1 ≤ ∇²(f i)(y) ≤ M • 1` in the
Loewner order on `EuclideanSpace ℝ (Fin p)`. -/
def HasBoundedLocalHessians {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
    ∀ i (y : EuclideanSpace ℝ (Fin p)),
      m • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤
          TauCeti.hessianOperator (f i) y ∧
        TauCeti.hessianOperator (f i) y ≤
          M • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))

/-- Definitional formula for `Optimization.HasBoundedLocalHessians`. -/
theorem hasBoundedLocalHessians_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (m M : ℝ) :
    HasBoundedLocalHessians f m M =
      (0 < m ∧ m ≤ M ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
        ∀ i (y : EuclideanSpace ℝ (Fin p)),
          m • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤
              TauCeti.hessianOperator (f i) y ∧
            TauCeti.hessianOperator (f i) y ≤
              M • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))) :=
  rfl

@[simp, grind =]
theorem hasBoundedLocalHessians_iff {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {m M : ℝ} :
    HasBoundedLocalHessians f m M ↔
      0 < m ∧ m ≤ M ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
        ∀ i (y : EuclideanSpace ℝ (Fin p)),
          m • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤
              TauCeti.hessianOperator (f i) y ∧
            TauCeti.hessianOperator (f i) y ≤
              M • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  Iff.rfl

namespace HasBoundedLocalHessians

variable {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {m M : ℝ}

/-- Strict positivity of the lower local Hessian bound `m`. -/
theorem m_pos (h : HasBoundedLocalHessians f m M) : 0 < m := h.1

/-- Ordering `m ≤ M` between the lower and upper local Hessian bounds. -/
theorem m_le_M (h : HasBoundedLocalHessians f m M) : m ≤ M := h.2.1

/-- Strict positivity of the upper local Hessian bound `M`. -/
theorem M_pos (h : HasBoundedLocalHessians f m M) : 0 < M := h.m_pos.trans_le h.m_le_M

/-- Twice continuous differentiability of each local objective `f i`. -/
theorem contDiff (h : HasBoundedLocalHessians f m M) (i : Fin n) :
    ContDiff ℝ 2 (f i) :=
  h.2.2.1 i

/-- Global Fréchet differentiability of each local objective `f i`. -/
theorem differentiable (h : HasBoundedLocalHessians f m M) (i : Fin n) :
    Differentiable ℝ (f i) :=
  (h.contDiff i).differentiable (by norm_num)

/-- Self-adjointness of each local Hessian operator `TauCeti.hessianOperator (f i) y`. -/
theorem isSelfAdjoint_hessianOperator (h : HasBoundedLocalHessians f m M) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin p)) :
    IsSelfAdjoint (TauCeti.hessianOperator (f i) y) :=
  (h.contDiff i).contDiffAt.isSelfAdjoint_hessianOperator

/-- Loewner lower bound `m • 1 ≤ TauCeti.hessianOperator (f i) y`. -/
theorem lower_le (h : HasBoundedLocalHessians f m M) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin p)) :
    m • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      TauCeti.hessianOperator (f i) y :=
  (h.2.2.2 i y).1

/-- Loewner upper bound `TauCeti.hessianOperator (f i) y ≤ M • 1`. -/
theorem le_upper (h : HasBoundedLocalHessians f m M) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin p)) :
    TauCeti.hessianOperator (f i) y ≤
      M • (1 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  (h.2.2.2 i y).2

/-- Quadratic-form lower bound `m * ‖v‖ ^ 2 ≤ ⟪∇²(f i)(y) v, v⟫_ℝ`. -/
theorem inner_hessianOperator_ge (h : HasBoundedLocalHessians f m M) (i : Fin n)
    (y v : EuclideanSpace ℝ (Fin p)) :
    m * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) y v, v⟫_ℝ := by
  have hlo := (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
    (h.isSelfAdjoint_hessianOperator i y)).mp (h.lower_le i y)
  simpa using (ContinuousLinearMap.lowerFormBoundOn_iff _ ⊤ m).mp hlo v Submodule.mem_top

/-- Quadratic-form upper bound `⟪∇²(f i)(y) v, v⟫_ℝ ≤ M * ‖v‖ ^ 2`. -/
theorem inner_hessianOperator_le (h : HasBoundedLocalHessians f m M) (i : Fin n)
    (y v : EuclideanSpace ℝ (Fin p)) :
    ⟪TauCeti.hessianOperator (f i) y v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  have hhi := (ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
    (h.isSelfAdjoint_hessianOperator i y)).mp (h.le_upper i y)
  simpa using (ContinuousLinearMap.upperFormBoundOn_iff _ ⊤ M).mp hhi v Submodule.mem_top

/-- Constructs `HasBoundedLocalHessians` from `C²` regularity and two-sided inner-product bounds
on every local Hessian quadratic form. -/
theorem of_inner_bounds (hm : 0 < m) (hmM : m ≤ M) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hbounds : ∀ i (y v : EuclideanSpace ℝ (Fin p)),
      m * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) y v, v⟫_ℝ ∧
        ⟪TauCeti.hessianOperator (f i) y v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    HasBoundedLocalHessians f m M := by
  refine ⟨hm, hmM, hf, fun i y ↦ ?_⟩
  rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
    (hf i).contDiffAt.isSelfAdjoint_hessianOperator m M,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  exact ⟨fun v _ ↦ by simpa using (hbounds i y v).1,
    fun v _ ↦ by simpa using (hbounds i y v).2⟩

end HasBoundedLocalHessians

end LocalHessianBounds

/-! ### Minimum Diagonal Weight and Penalty Smoothness Parameter -/

section MinDiagAndSmoothConst

/-- Minimum diagonal entry `min_i W_{ii}` of an `n × n` weight matrix `W` for `n ≠ 0`. -/
def minDiagWeight {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i i)

/-- Definitional formula for `Optimization.minDiagWeight`. -/
theorem minDiagWeight_def {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    minDiagWeight W = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i i) :=
  rfl

/-- `minDiagWeight W` bounds every diagonal entry `W i i` from below. -/
theorem minDiagWeight_le {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    minDiagWeight W ≤ W i i :=
  Finset.inf'_le (fun j ↦ W j j) (Finset.mem_univ i)

@[simp, grind =]
theorem le_minDiagWeight_iff {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} :
    c ≤ minDiagWeight W ↔ ∀ i : Fin n, c ≤ W i i := by
  rw [minDiagWeight_def, Finset.le_inf'_iff]
  simp

/-- Some agent attains `minDiagWeight W` on the diagonal. -/
theorem exists_eq_minDiagWeight {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i : Fin n, W i i = minDiagWeight W := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ W j j)
  exact ⟨i, hi.symm⟩

/-- Under `IsConsensusWeight G W` with `n ≠ 0`, `minDiagWeight W` is strictly positive. -/
theorem minDiagWeight_pos_of_isConsensusWeight {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) :
    0 < minDiagWeight W := by
  rw [minDiagWeight_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ hGW.diag_pos i

/-- For any doubly stochastic matrix `W` with `n ≠ 0`, `minDiagWeight W ≤ 1`. -/
theorem minDiagWeight_le_one_of_mem_doublyStochastic {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    minDiagWeight W ≤ 1 :=
  (minDiagWeight_le W 0).trans (le_one_of_mem_doublyStochastic hW)

/-- For any doubly stochastic matrix `W` with `n ≠ 0`, `0 ≤ 1 - minDiagWeight W`. -/
theorem sub_minDiagWeight_nonneg_of_mem_doublyStochastic {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    0 ≤ 1 - minDiagWeight W :=
  sub_nonneg.mpr (minDiagWeight_le_one_of_mem_doublyStochastic hW)

/-- Penalty smoothness parameter `a = M + 2 * (1 - minDiagWeight W) / lam` bounding the spectrum
of `∇² F(x)` from above. -/
def penaltySmoothConst {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (M lam : ℝ) : ℝ :=
  M + 2 * (1 - minDiagWeight W) / lam

/-- Curried definitional formula for `Optimization.penaltySmoothConst`. -/
theorem penaltySmoothConst_def {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    penaltySmoothConst W = fun M lam ↦ M + 2 * (1 - minDiagWeight W) / lam :=
  rfl

@[simp, grind =]
theorem penaltySmoothConst_apply {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (M lam : ℝ) :
    penaltySmoothConst W M lam = M + 2 * (1 - minDiagWeight W) / lam :=
  rfl

/-- For doubly stochastic `W` and `0 < lam`, `M ≤ penaltySmoothConst W M lam`. -/
theorem le_penaltySmoothConst_of_mem_doublyStochastic {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (M : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    M ≤ penaltySmoothConst W M lam := by
  rw [penaltySmoothConst_apply]
  have hnn : 0 ≤ 2 * (1 - minDiagWeight W) / lam :=
    div_nonneg (mul_nonneg zero_le_two (sub_minDiagWeight_nonneg_of_mem_doublyStochastic hW))
      hlam.le
  linarith

/-- Under `HasBoundedLocalHessians f m M`, doubly stochastic `W`, and `0 < lam`,
`m ≤ penaltySmoothConst W M lam`. -/
theorem HasBoundedLocalHessians.m_le_penaltySmoothConst {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {m M : ℝ}
    (h : HasBoundedLocalHessians f m M) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    m ≤ penaltySmoothConst W M lam :=
  h.m_le_M.trans (le_penaltySmoothConst_of_mem_doublyStochastic hW M hlam)

/-- Under `HasBoundedLocalHessians f m M`, doubly stochastic `W`, and `0 < lam`,
`0 < penaltySmoothConst W M lam`. -/
theorem HasBoundedLocalHessians.penaltySmoothConst_pos {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {m M : ℝ}
    (h : HasBoundedLocalHessians f m M) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    0 < penaltySmoothConst W M lam :=
  h.m_pos.trans_le (h.m_le_penaltySmoothConst hW hlam)

end MinDiagAndSmoothConst

/-! ### Consensus Laplacian Quadratic Form and Penalty Hessian Spectrum -/

section PenaltySpectrum

private lemma norm_sub_sq_le_two_mul_add_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsub := norm_sub_sq_real u v
  have hadd := norm_add_sq_real u v
  have hnn : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

/-- Consensus Dirichlet-energy identity for symmetric doubly stochastic `W`:
`⟪(1 - consensusMix W) x, x⟫_ℝ = (1 / 2) * ∑ i, ∑ j, W i j * ‖x i - x j‖ ^ 2`. -/
theorem inner_one_sub_consensusMix_eq_half_sum {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (x : MultiAgentSpace n p) :
    ⟪(1 - consensusMix W) x, x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i - x j‖ ^ 2 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hWds i, one_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x j‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : ∑ i : Fin n, W i j * ‖x j‖ ^ 2 = (∑ i : Fin n, W j i) * ‖x j‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hWsymm.apply i j]
    rw [hsym, sum_row_of_mem_doublyStochastic hWds j, one_mul]
  have hmid : ∑ i : Fin n, ∑ j : Fin n, W i j * (2 * ⟪x i, x j⟫_ℝ) =
      2 * ⟪consensusMix W x, x⟫_ℝ := by
    rw [inner_consensusMix_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (x j) (x i)]
    ring
  have hexp : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i - x j‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i‖ ^ 2) -
        (∑ i : Fin n, ∑ j : Fin n, W i j * (2 * ⟪x i, x j⟫_ℝ)) +
        (∑ i : Fin n, ∑ j : Fin n, W i j * ‖x j‖ ^ 2) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, norm_sub_sq_real]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, h1, h2, hmid, sub_apply, one_apply_eq_self, inner_sub_left,
    real_inner_self_eq_norm_sq]
  ring

/-- Nonnegativity of the consensus penalty quadratic form `⟪(1 - consensusMix W) x, x⟫_ℝ` for
symmetric doubly stochastic `W`. -/
theorem inner_one_sub_consensusMix_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (x : MultiAgentSpace n p) :
    0 ≤ ⟪(1 - consensusMix W) x, x⟫_ℝ := by
  rw [inner_one_sub_consensusMix_eq_half_sum hWsymm hWds x]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hWds) (sq_nonneg _)

/-- Self-adjointness of the consensus Laplacian `1 - consensusMix W` for symmetric `W`. -/
theorem isSelfAdjoint_one_sub_consensusMix {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) :
    IsSelfAdjoint ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - consensusMix W) :=
  (IsSelfAdjoint.one _).sub (isSelfAdjoint_consensusMix hWsymm)

/-- Loewner nonnegativity `0 ≤ 1 - consensusMix W` for symmetric doubly stochastic `W`. -/
theorem one_sub_consensusMix_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) :
    (0 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤ 1 - consensusMix W := by
  simpa only [zero_smul] using
    (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_one_sub_consensusMix (p := p) hWsymm) (a := 0)).mpr
      ((ContinuousLinearMap.lowerFormBoundOn_iff _ ⊤ 0).mpr fun x _ ↦ by
        simpa using inner_one_sub_consensusMix_nonneg hWsymm hWds x)

/-- Sharp quadratic-form upper bound
`⟪(1 - consensusMix W) x, x⟫_ℝ ≤ 2 * (1 - minDiagWeight W) * ‖x‖ ^ 2`
for symmetric doubly stochastic `W` with `n ≠ 0`. -/
theorem inner_one_sub_consensusMix_le {n p : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (x : MultiAgentSpace n p) :
    ⟪(1 - consensusMix W) x, x⟫_ℝ ≤ 2 * (1 - minDiagWeight W) * ‖x‖ ^ 2 := by
  rw [inner_one_sub_consensusMix_eq_half_sum hWsymm hWds x]
  have hterm : ∀ i j : Fin n,
      W i j * ‖x i - x j‖ ^ 2 ≤
        (if j = i then 0 else W i j) * (2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2) := fun i j ↦ by
    split_ifs with hji
    · subst hji; simp
    · exact mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_add_two_mul (x i) (x j))
        (nonneg_of_mem_doublyStochastic hWds)
  have hoff_row : ∀ i : Fin n,
      ∑ j : Fin n, (if j = i then (0 : ℝ) else W i j) ≤ 1 - minDiagWeight W := fun i ↦ by
    have heq : ∑ j : Fin n, (if j = i then (0 : ℝ) else W i j) =
        (∑ j : Fin n, W i j) - W i i := by
      have hsplit : ∀ j : Fin n,
          (if j = i then (0 : ℝ) else W i j) = W i j - (if j = i then W i i else 0) := fun j ↦ by
        split_ifs with hji <;> [subst hji; skip] <;> ring
      simp [hsplit, Finset.sum_sub_distrib]
    rw [heq, sum_row_of_mem_doublyStochastic hWds i]
    linarith [minDiagWeight_le W i]
  have hoff_col : ∀ j : Fin n,
      ∑ i : Fin n, (if j = i then (0 : ℝ) else W i j) ≤ 1 - minDiagWeight W := fun j ↦ by
    have hsym : ∑ i : Fin n, (if j = i then (0 : ℝ) else W i j) =
        ∑ i : Fin n, (if i = j then (0 : ℝ) else W j i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, hWsymm.apply i j]
    rw [hsym]
    exact hoff_row j
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i - x j‖ ^ 2 ≤
      4 * (1 - minDiagWeight W) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x i - x j‖ ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            (if j = i then (0 : ℝ) else W i j) * (2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (∑ i : Fin n, (∑ j : Fin n, (if j = i then (0 : ℝ) else W i j)) * (2 * ‖x i‖ ^ 2)) +
            (∑ j : Fin n, (∑ i : Fin n, (if j = i then (0 : ℝ) else W i j)) * (2 * ‖x j‖ ^ 2)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [Finset.sum_comm (f := fun i j ↦ (if j = i then (0 : ℝ) else W i j) * (2 * ‖x j‖ ^ 2))]
          simp only [← Finset.sum_mul]
      _ ≤ (∑ i : Fin n, (1 - minDiagWeight W) * (2 * ‖x i‖ ^ 2)) +
            (∑ j : Fin n, (1 - minDiagWeight W) * (2 * ‖x j‖ ^ 2)) :=
          add_le_add
            (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hoff_row i) (by positivity))
            (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hoff_col j) (by positivity))
      _ = 4 * (1 - minDiagWeight W) * ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [← Finset.mul_sum, ← mul_assoc]
          ring
  linarith

/-- Loewner upper bound `1 - consensusMix W ≤ (2 * (1 - minDiagWeight W)) • 1` for symmetric
doubly stochastic `W` with `n ≠ 0`. -/
theorem one_sub_consensusMix_le_smul_one {n p : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) :
    (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - consensusMix W ≤
      (2 * (1 - minDiagWeight W)) • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) := by
  rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
    (isSelfAdjoint_one_sub_consensusMix (p := p) hWsymm),
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro x _
  simpa using inner_one_sub_consensusMix_le hWsymm hWds x

/-- Two-sided inner-product bounds for the block-diagonal Hessian `networkHess f x` under
`HasBoundedLocalHessians f m M`. -/
theorem inner_networkHess_bounds {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {m M : ℝ}
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    m * ‖v‖ ^ 2 ≤ ⟪networkHess f x v, v⟫_ℝ ∧ ⟪networkHess f x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  rw [inner_networkHess_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ hA1.inner_hessianOperator_ge i (x i) (v i),
    Finset.sum_le_sum fun i _ ↦ hA1.inner_hessianOperator_le i (x i) (v i)⟩

/-- Two-sided Loewner bounds `m • 1 ≤ networkHess f x ≤ M • 1` under
`HasBoundedLocalHessians f m M`. -/
theorem networkHess_bounds {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {m M : ℝ}
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    m • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤ networkHess f x ∧
      networkHess f x ≤ M • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) := by
  rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
    (isSelfAdjoint_networkHess fun i ↦ (hA1.contDiff i).contDiffAt) m M,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  exact ⟨fun v _ ↦ by simpa using (inner_networkHess_bounds hA1 x v).1,
    fun v _ ↦ by simpa using (inner_networkHess_bounds hA1 x v).2⟩

/-- Self-adjointness of `TauCeti.hessianOperator (penaltyObj f W lam) x` when each `f i` is `C²`. -/
theorem isSelfAdjoint_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) :
    IsSelfAdjoint (TauCeti.hessianOperator (penaltyObj f W lam) x) :=
  (contDiff_penaltyObj W lam hf).contDiffAt.isSelfAdjoint_hessianOperator

/-- Quadratic-form lower bound `m * ‖v‖ ^ 2 ≤ ⟪∇² F(x) v, v⟫_ℝ` for symmetric doubly stochastic `W`
and `0 < lam`. -/
theorem inner_hessianOperator_penaltyObj_ge_of_doublyStochastic {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    m * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (penaltyObj f W lam) x v, v⟫_ℝ := by
  rw [hessianOperator_penaltyObj hWsymm lam hA1.contDiff x, add_apply, smul_apply,
    inner_add_left, real_inner_smul_left]
  have h1 := (inner_networkHess_bounds hA1 x v).1
  have h2 : 0 ≤ lam⁻¹ * ⟪(1 - consensusMix W) v, v⟫_ℝ :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (inner_one_sub_consensusMix_nonneg hWsymm hWds v)
  linarith

/-- Quadratic-form upper bound `⟪∇² F(x) v, v⟫_ℝ ≤ penaltySmoothConst W M lam * ‖v‖ ^ 2` for
symmetric doubly stochastic `W` and `0 < lam`. -/
theorem inner_hessianOperator_penaltyObj_le_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    ⟪TauCeti.hessianOperator (penaltyObj f W lam) x v, v⟫_ℝ ≤
      penaltySmoothConst W M lam * ‖v‖ ^ 2 := by
  rw [hessianOperator_penaltyObj hWsymm lam hA1.contDiff x, add_apply, smul_apply,
    inner_add_left, real_inner_smul_left, penaltySmoothConst_apply]
  have h1 := (inner_networkHess_bounds hA1 x v).2
  have h2 : lam⁻¹ * ⟪(1 - consensusMix W) v, v⟫_ℝ ≤
      (2 * (1 - minDiagWeight W) / lam) * ‖v‖ ^ 2 := by
    calc lam⁻¹ * ⟪(1 - consensusMix W) v, v⟫_ℝ
        ≤ lam⁻¹ * (2 * (1 - minDiagWeight W) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (inner_one_sub_consensusMix_le hWsymm hWds v)
            (inv_nonneg.mpr hlam.le)
      _ = (2 * (1 - minDiagWeight W) / lam) * ‖v‖ ^ 2 := by ring
  linarith

/-- Quadratic-form lower bound `m * ‖v‖ ^ 2 ≤ ⟪∇² F(x) v, v⟫_ℝ` under `IsConsensusWeight G W`. -/
theorem inner_hessianOperator_penaltyObj_ge {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (x v : MultiAgentSpace n p) :
    m * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (penaltyObj f W lam) x v, v⟫_ℝ :=
  inner_hessianOperator_penaltyObj_ge_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hA1 x v

/-- Quadratic-form upper bound `⟪∇² F(x) v, v⟫_ℝ ≤ penaltySmoothConst W M lam * ‖v‖ ^ 2` under
`IsConsensusWeight G W`. -/
theorem inner_hessianOperator_penaltyObj_le {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (x v : MultiAgentSpace n p) :
    ⟪TauCeti.hessianOperator (penaltyObj f W lam) x v, v⟫_ℝ ≤
      penaltySmoothConst W M lam * ‖v‖ ^ 2 :=
  inner_hessianOperator_penaltyObj_le_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hA1 x v

/-- Loewner lower bound `m • 1 ≤ ∇² F(x)` for symmetric doubly stochastic `W` and `0 < lam`. -/
theorem smul_one_le_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    m • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
      TauCeti.hessianOperator (penaltyObj f W lam) x := by
  rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro v _
  simpa using inner_hessianOperator_penaltyObj_ge_of_doublyStochastic hWsymm hWds hlam hA1 x v

/-- Two-sided Loewner bounds `m • 1 ≤ ∇² F(x) ≤ penaltySmoothConst W M lam • 1` for symmetric
doubly stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem hessianOperator_penaltyObj_bounds_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    m • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
        TauCeti.hessianOperator (penaltyObj f W lam) x ∧
      TauCeti.hessianOperator (penaltyObj f W lam) x ≤
        penaltySmoothConst W M lam • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) := by
  rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x) m
    (penaltySmoothConst W M lam),
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  exact ⟨fun v _ ↦ by
      simpa using inner_hessianOperator_penaltyObj_ge_of_doublyStochastic hWsymm hWds hlam hA1 x v,
    fun v _ ↦ by
      simpa using inner_hessianOperator_penaltyObj_le_of_doublyStochastic hWsymm hWds hlam hA1 x v⟩

/-- Uniform Loewner bounds `m • 1 ≤ ∇² F(x) ≤ penaltySmoothConst W M lam • 1` on the Hessian of
`penaltyObj f W lam` under `IsConsensusWeight G W`, `0 < lam`, and
`HasBoundedLocalHessians f m M`. -/
theorem hessianOperator_penaltyObj_bounds {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (x : MultiAgentSpace n p) :
    m • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
        TauCeti.hessianOperator (penaltyObj f W lam) x ∧
      TauCeti.hessianOperator (penaltyObj f W lam) x ≤
        penaltySmoothConst W M lam • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) :=
  hessianOperator_penaltyObj_bounds_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hA1 x

/-- Real dimension `Module.finrank ℝ (MultiAgentSpace n p) = n * p`. -/
theorem finrank_multiAgentSpace (n p : ℕ) :
    Module.finrank ℝ (MultiAgentSpace n p) = n * p := by
  rw [(PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype]

/-- Every eigenvalue of `∇² F(x)` lies in `Set.Icc m (penaltySmoothConst W M lam)` for symmetric
doubly stochastic `W` and `0 < lam`. -/
theorem eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) (k : Fin (n * p)) :
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x).isSymmetric.eigenvalues
        (finrank_multiAgentSpace n p) k ∈
      Set.Icc m (penaltySmoothConst W M lam) := by
  have hb := hessianOperator_penaltyObj_bounds_of_doublyStochastic hWsymm hWds hlam hA1 x
  rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_eigenvalues
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x)
    (finrank_multiAgentSpace n p)] at hb
  exact hb k

/-- Every eigenvalue of `∇² F(x)` lies in `Set.Icc m (penaltySmoothConst W M lam)` under
`IsConsensusWeight G W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem eigenvalues_hessianOperator_penaltyObj_mem_Icc {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (x : MultiAgentSpace n p) (k : Fin (n * p)) :
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x).isSymmetric.eigenvalues
        (finrank_multiAgentSpace n p) k ∈
      Set.Icc m (penaltySmoothConst W M lam) :=
  eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hA1 x k

end PenaltySpectrum

/-! ### Strong Convexity, Smoothness, Minimizer, PL Bounds, and Hessian Inversion -/

section StrongConvexSmoothAndInverse

/-- Global `m`-strong convexity of `penaltyObj f W lam` for symmetric doubly stochastic `W`,
`0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem strongConvexOn_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    StrongConvexOn Set.univ m (penaltyObj f W lam) := by
  have hcd : ContDiff ℝ 2 (penaltyObj f W lam) := contDiff_penaltyObj W lam hA1.contDiff
  have hg : ∀ z ∈ (Set.univ : Set (MultiAgentSpace n p)),
      HasGradientAt (penaltyObj f W lam) (gradient (penaltyObj f W lam) z) z :=
    fun z _ ↦ (differentiable_penaltyObj W lam hA1.differentiable z).hasGradientAt
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hg]
  intro x _ y _
  set v : MultiAgentSpace n p := y - x
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient (penaltyObj f W lam) (x + t • v), v⟫_ℝ - m * ‖v‖ ^ 2 * t
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (⟪TauCeti.hessianOperator (penaltyObj f W lam) (x + t • v) v, v⟫_ℝ -
        m * ‖v‖ ^ 2) t := fun t ↦ by
    have hseg : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hgrad : HasDerivAt (fun s : ℝ ↦ gradient (penaltyObj f W lam) (x + s • v))
        (TauCeti.hessianOperator (penaltyObj f W lam) (x + t • v) v) t :=
      (hcd.contDiffAt.hasFDerivAt_gradient).comp_hasDerivAt t hseg
    have hin : HasDerivAt (fun s : ℝ ↦ ⟪gradient (penaltyObj f W lam) (x + s • v), v⟫_ℝ)
        ⟪TauCeti.hessianOperator (penaltyObj f W lam) (x + t • v) v, v⟫_ℝ t := by
      simpa using hgrad.inner ℝ (hasDerivAt_const t v)
    have hlin : HasDerivAt (fun s : ℝ ↦ m * ‖v‖ ^ 2 * s) (m * ‖v‖ ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (m * ‖v‖ ^ 2)
    exact hin.sub hlin
  have hmono : Monotone φ := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    fun t ↦ by
      rw [(hderiv t).deriv, sub_nonneg]
      exact inner_hessianOperator_penaltyObj_ge_of_doublyStochastic hWsymm hWds hlam hA1
        (x + t • v) v
  have h01 : φ 0 ≤ φ 1 := hmono zero_le_one
  dsimp only [φ] at h01
  rw [zero_smul, add_zero, mul_zero, sub_zero, one_smul, mul_one, show x + v = y by simp [v]]
    at h01
  rw [inner_sub_left]
  linarith

/-- Global `penaltySmoothConst W M lam`-smoothness of `penaltyObj f W lam` for symmetric doubly
stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem hasLipschitzGrad_penaltyObj {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    TauCeti.HasLipschitzGrad (penaltySmoothConst W M lam) (penaltyObj f W lam)
      (gradient (penaltyObj f W lam)) := by
  rw [hasLipschitzGrad_gradient_iff]
  have ha : 0 ≤ penaltySmoothConst W M lam := (hA1.penaltySmoothConst_pos hWds hlam).le
  have hcd : ContDiff ℝ 2 (penaltyObj f W lam) := contDiff_penaltyObj W lam hA1.contDiff
  refine ⟨ha, differentiable_penaltyObj W lam hA1.differentiable, fun x y ↦ ?_⟩
  have hop : ∀ z : MultiAgentSpace n p,
      ‖TauCeti.hessianOperator (penaltyObj f W lam) z‖ ≤ penaltySmoothConst W M lam := fun z ↦ by
    have hb := hessianOperator_penaltyObj_bounds_of_doublyStochastic hWsymm hWds hlam hA1 z
    exact (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff z).opNorm_le_of_bounds
      hA1.m_pos.le (hA1.m_le_penaltySmoothConst hWds hlam) hb.1 hb.2
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ hcd.contDiffAt.hasFDerivAt_gradient.hasFDerivWithinAt)
    (fun z _ ↦ hop z) convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- Quadratic lower bound `F(x) + ⟪∇ F(x), y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ F(y)` for symmetric
doubly stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem penaltyObj_ge_quad_lower {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x y : MultiAgentSpace n p) :
    penaltyObj f W lam x + ⟪gradient (penaltyObj f W lam) x, y - x⟫_ℝ +
      (m / 2) * ‖y - x‖ ^ 2 ≤ penaltyObj f W lam y := by
  have hd : HasFDerivAt (penaltyObj f W lam)
      (innerSL ℝ (gradient (penaltyObj f W lam) x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (differentiable_penaltyObj W lam hA1.differentiable x).hasGradientAt
  exact (strongConvexOn_penaltyObj hWsymm hWds hlam hA1).add_inner_add_half_le_of_hasFDerivAt
    hd y

/-- Quadratic upper bound `F(y) ≤ F(x) + ⟪∇ F(x), y - x⟫_ℝ + (a / 2) * ‖y - x‖ ^ 2` with
`a = penaltySmoothConst W M lam` for symmetric doubly stochastic `W` and `0 < lam`. -/
theorem penaltyObj_le_quad_upper {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x y : MultiAgentSpace n p) :
    penaltyObj f W lam y ≤
      penaltyObj f W lam x + ⟪gradient (penaltyObj f W lam) x, y - x⟫_ℝ +
        (penaltySmoothConst W M lam / 2) * ‖y - x‖ ^ 2 :=
  (hasLipschitzGrad_penaltyObj hWsymm hWds hlam hA1).apply_le_add_inner_add_div_norm_sq x y

/-- Existence and uniqueness of the global minimizer of `penaltyObj f W lam` for symmetric doubly
stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem existsUnique_isMinOn_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    ∃! xStar : MultiAgentSpace n p, IsMinOn (penaltyObj f W lam) Set.univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn hA1.m_pos
    (strongConvexOn_penaltyObj hWsymm hWds hlam hA1)

/-- First-order optimality characterization `IsMinOn F Set.univ xStar ↔ gradient F xStar = 0` for
`penaltyObj f W lam`. -/
theorem isMinOn_penaltyObj_iff_gradient_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p} :
    IsMinOn (penaltyObj f W lam) Set.univ xStar ↔
      gradient (penaltyObj f W lam) xStar = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn
    ((strongConvexOn_penaltyObj hWsymm hWds hlam hA1).convexOn
      fun r ↦ mul_nonneg (div_nonneg hA1.m_pos.le zero_le_two) (sq_nonneg r))
    (fun z ↦ (differentiable_penaltyObj W lam hA1.differentiable z).hasGradientAt) xStar

/-- Unique global minimizer `x_*` of `penaltyObj f W lam` on `MultiAgentSpace n p`. -/
def penaltyMinimizer {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) : MultiAgentSpace n p :=
  (existsUnique_isMinOn_penaltyObj hWsymm hWds hlam hA1).choose

/-- Definitional formula for `Optimization.penaltyMinimizer`. -/
theorem penaltyMinimizer_def {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    penaltyMinimizer hWsymm hWds hlam hA1 =
      (existsUnique_isMinOn_penaltyObj hWsymm hWds hlam hA1).choose :=
  rfl

/-- `penaltyMinimizer` globally minimizes `penaltyObj f W lam` on `Set.univ`. -/
theorem isMinOn_penaltyMinimizer {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    IsMinOn (penaltyObj f W lam) Set.univ (penaltyMinimizer hWsymm hWds hlam hA1) :=
  (existsUnique_isMinOn_penaltyObj hWsymm hWds hlam hA1).choose_spec.1

/-- Uniqueness of `penaltyMinimizer`: any global minimizer of `penaltyObj f W lam` equals
`penaltyMinimizer`. -/
theorem eq_penaltyMinimizer_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) :
    xStar = penaltyMinimizer hWsymm hWds hlam hA1 :=
  (existsUnique_isMinOn_penaltyObj hWsymm hWds hlam hA1).choose_spec.2 xStar hxStar

/-- The gradient of `penaltyObj f W lam` vanishes at `penaltyMinimizer`. -/
@[simp]
theorem gradient_penaltyMinimizer {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) :
    gradient (penaltyObj f W lam) (penaltyMinimizer hWsymm hWds hlam hA1) = 0 :=
  (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp
    (isMinOn_penaltyMinimizer hWsymm hWds hlam hA1)

/-- Completed-square lower bound `F(x) - (1 / (2 * m)) * ‖∇ F(x)‖ ^ 2 ≤ F(y)` holding for every
`x, y : MultiAgentSpace n p`. -/
theorem penaltyObj_sub_div_two_mul_le {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x y : MultiAgentSpace n p) :
    penaltyObj f W lam x - (1 / (2 * m)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2 ≤
      penaltyObj f W lam y := by
  have hlow := penaltyObj_ge_quad_lower hWsymm hWds hlam hA1 x y
  set g := gradient (penaltyObj f W lam) x
  have hm : m ≠ 0 := hA1.m_pos.ne'
  have hsq : 0 ≤ (m / 2) * ‖(y - x) + m⁻¹ • g‖ ^ 2 :=
    mul_nonneg (div_nonneg hA1.m_pos.le zero_le_two) (sq_nonneg _)
  have hexp : (m / 2) * ‖(y - x) + m⁻¹ • g‖ ^ 2 =
      ⟪g, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 + (1 / (2 * m)) * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA1.m_pos.le),
      mul_pow, inner_smul_right, real_inner_comm (y - x) g]
    field_simp [hm]
    ring
  linarith

/-- Polyak–Łojasiewicz lower bound `F(x) - (1 / (2 * m)) * ‖∇ F(x)‖ ^ 2 ≤ F(x_*)` at any global
minimizer `x_*` of `penaltyObj f W lam`. -/
theorem penaltyObj_sub_div_two_mul_le_min {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (x : MultiAgentSpace n p) :
    penaltyObj f W lam x - (1 / (2 * m)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2 ≤
      penaltyObj f W lam xStar := by
  rw [eq_penaltyMinimizer_of_isMinOn hWsymm hWds hlam hA1 hxStar]
  exact penaltyObj_sub_div_two_mul_le hWsymm hWds hlam hA1 x
    (penaltyMinimizer hWsymm hWds hlam hA1)

/-- Polyak–Łojasiewicz gradient domination `2 * m * (F(x) - F(x_*)) ≤ ‖∇ F(x)‖ ^ 2` at any global
minimizer `x_*` of `penaltyObj f W lam`. -/
theorem two_mul_sub_le_norm_gradient_penaltyObj_sq {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (x : MultiAgentSpace n p) :
    2 * m * (penaltyObj f W lam x - penaltyObj f W lam xStar) ≤
      ‖gradient (penaltyObj f W lam) x‖ ^ 2 := by
  have h := penaltyObj_sub_div_two_mul_le_min hWsymm hWds hlam hA1 hxStar x
  have hm : 0 < 2 * m := mul_pos zero_lt_two hA1.m_pos
  have hmul : 2 * m * (penaltyObj f W lam x - penaltyObj f W lam xStar) ≤
      2 * m * ((1 / (2 * m)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hm.le
  rwa [← mul_assoc, mul_one_div_cancel hm.ne', one_mul] at hmul

/-- Smoothness self-bounding inequality `‖∇ F(x)‖ ^ 2 ≤ 2 * a * (F(x) - F(x_*))` with
`a = penaltySmoothConst W M lam` at any global minimizer `x_*` of `penaltyObj f W lam`. -/
theorem norm_gradient_penaltyObj_sq_le_two_mul_sub {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (x : MultiAgentSpace n p) :
    ‖gradient (penaltyObj f W lam) x‖ ^ 2 ≤
      2 * penaltySmoothConst W M lam * (penaltyObj f W lam x - penaltyObj f W lam xStar) :=
  (hasLipschitzGrad_penaltyObj hWsymm hWds hlam hA1).norm_grad_sq_le_two_mul_sub_of_isMin
    hxStar x

/-- Smoothness lower bound `F(x_*) ≤ F(x) - (1 / (2 * a)) * ‖∇ F(x)‖ ^ 2` with
`a = penaltySmoothConst W M lam` at any global minimizer `x_*` of `penaltyObj f W lam`. -/
theorem min_le_penaltyObj_sub_div_two_smooth {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (x : MultiAgentSpace n p) :
    penaltyObj f W lam xStar ≤
      penaltyObj f W lam x -
        (1 / (2 * penaltySmoothConst W M lam)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2 := by
  have h := norm_gradient_penaltyObj_sq_le_two_mul_sub hWsymm hWds hlam hA1 hxStar x
  have ha : 0 < 2 * penaltySmoothConst W M lam :=
    mul_pos zero_lt_two (hA1.penaltySmoothConst_pos hWds hlam)
  have hmul := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr ha.le)
  rw [← mul_assoc, one_div_mul_cancel ha.ne', one_mul] at hmul
  linarith

/-- Strict positivity of `TauCeti.hessianOperator (penaltyObj f W lam) x` for symmetric doubly
stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem isStrictlyPositive_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    IsStrictlyPositive (TauCeti.hessianOperator (penaltyObj f W lam) x) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x) hA1.m_pos
    (smul_one_le_hessianOperator_penaltyObj hWsymm hWds hlam hA1 x)

/-- Strictly positive penalty Hessian `∇² F(x)` bundled as a continuous linear equivalence
`MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p`, with inverse `(∇² F(x))⁻¹/² ∘L (∇² F(x))⁻¹/²`. -/
def penaltyHessEquiv {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p :=
  let H := TauCeti.hessianOperator (penaltyObj f W lam) x
  let hH := isStrictlyPositive_hessianOperator_penaltyObj hWsymm hWds hlam hA1 x
  ContinuousLinearEquiv.equivOfInverse H (H.invSqrt ∘L H.invSqrt)
    (fun v ↦ DFunLike.congr_fun (ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hH) v)
    (fun v ↦ DFunLike.congr_fun
      ((ContinuousLinearMap.comp_assoc H H.invSqrt H.invSqrt).symm.trans
        (ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hH)) v)

/-- Definitional formula for `Optimization.penaltyHessEquiv`. -/
theorem penaltyHessEquiv_def {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap =
      (TauCeti.hessianOperator (penaltyObj f W lam) x).invSqrt ∘L
        (TauCeti.hessianOperator (penaltyObj f W lam) x).invSqrt := by
  ext v
  rfl

/-- Coercion of `penaltyHessEquiv` to a continuous linear map recovers
`TauCeti.hessianOperator (penaltyObj f W lam) x`. -/
@[simp]
theorem coe_penaltyHessEquiv {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    (penaltyHessEquiv hWsymm hWds hlam hA1 x :
        MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) x := by
  ext v
  rfl

@[simp, grind =]
theorem penaltyHessEquiv_apply {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    penaltyHessEquiv hWsymm hWds hlam hA1 x v =
      TauCeti.hessianOperator (penaltyObj f W lam) x v :=
  rfl

@[simp]
theorem penaltyHessEquiv_symm_apply_hessianOperator {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm
        (TauCeti.hessianOperator (penaltyObj f W lam) x v) = v :=
  (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm_apply_apply v

@[simp]
theorem hessianOperator_apply_penaltyHessEquiv_symm {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    TauCeti.hessianOperator (penaltyObj f W lam) x
        ((penaltyHessEquiv hWsymm hWds hlam hA1 x).symm v) = v :=
  (penaltyHessEquiv hWsymm hWds hlam hA1 x).apply_symm_apply v

/-- Self-adjointness of the inverse Hessian `(penaltyHessEquiv ... x).symm`. -/
theorem isSelfAdjoint_penaltyHessEquiv_symm {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    IsSelfAdjoint (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap := by
  rw [penaltyHessEquiv_def]
  set R := (TauCeti.hessianOperator (penaltyObj f W lam) x).invSqrt
  have hR : IsSelfAdjoint R := ContinuousLinearMap.isSelfAdjoint_invSqrt _
  change star (R * R) = R * R
  rw [star_mul, hR.star_eq]

/-- Two-sided quadratic-form bounds `(1 / a) * ‖v‖ ^ 2 ≤ ⟪(∇² F(x))⁻¹ v, v⟫_ℝ ≤ (1 / m) * ‖v‖ ^ 2`
with `a = penaltySmoothConst W M lam`. -/
theorem inner_penaltyHessEquiv_symm_bounds {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    (1 / penaltySmoothConst W M lam) * ‖v‖ ^ 2 ≤
        ⟪(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm v, v⟫_ℝ ∧
      ⟪(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm v, v⟫_ℝ ≤ (1 / m) * ‖v‖ ^ 2 := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  set a := penaltySmoothConst W M lam
  have ha : 0 < a := hA1.penaltySmoothConst_pos hWds hlam
  have hH : IsStrictlyPositive H :=
    isStrictlyPositive_hessianOperator_penaltyObj hWsymm hWds hlam hA1 x
  have hb := hessianOperator_penaltyObj_bounds_of_doublyStochastic hWsymm hWds hlam hA1 x
  have heq : ⟪(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm v, v⟫_ℝ = ‖H.invSqrt v‖ ^ 2 := by
    change ⟪(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap v, v⟫_ℝ = _
    rw [penaltyHessEquiv_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_invSqrt,
      real_inner_self_eq_norm_sq]
  rw [heq]
  constructor
  · by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hlo := (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
        (ContinuousLinearMap.isSelfAdjoint_invSqrt H)).mp
        (ContinuousLinearMap.inv_sqrt_smul_one_le_invSqrt hH hb.2)
      have hin : (Real.sqrt a)⁻¹ * ‖v‖ ^ 2 ≤ ⟪H.invSqrt v, v⟫_ℝ := by
        simpa using (ContinuousLinearMap.lowerFormBoundOn_iff _ ⊤ (Real.sqrt a)⁻¹).mp hlo v
          Submodule.mem_top
      have hcs : (Real.sqrt a)⁻¹ * ‖v‖ * ‖v‖ ≤ ‖H.invSqrt v‖ * ‖v‖ := by
        calc (Real.sqrt a)⁻¹ * ‖v‖ * ‖v‖ = (Real.sqrt a)⁻¹ * ‖v‖ ^ 2 := by ring
          _ ≤ ⟪H.invSqrt v, v⟫_ℝ := hin
          _ ≤ ‖H.invSqrt v‖ * ‖v‖ := real_inner_le_norm _ _
      have hnorm : (Real.sqrt a)⁻¹ * ‖v‖ ≤ ‖H.invSqrt v‖ :=
        le_of_mul_le_mul_right hcs hvn
      have hsq : ((Real.sqrt a)⁻¹ * ‖v‖) ^ 2 ≤ ‖H.invSqrt v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm 2
      rwa [mul_pow, inv_pow, Real.sq_sqrt ha.le, ← one_div] at hsq
  · have hop : ‖H.invSqrt v‖ ≤ (Real.sqrt m)⁻¹ * ‖v‖ :=
      (H.invSqrt.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_invSqrt_le hA1.m_pos hb.1)
          (norm_nonneg v))
    have hsq : ‖H.invSqrt v‖ ^ 2 ≤ ((Real.sqrt m)⁻¹ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt hA1.m_pos.le, ← one_div] at hsq

/-- Operator-norm bound `‖(∇² F(x))⁻¹‖ ≤ 1 / m` on the inverse penalty Hessian. -/
theorem opNorm_penaltyHessEquiv_symm_le {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p) :
    ‖(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap‖ ≤ 1 / m := by
  rw [penaltyHessEquiv_def]
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  have hlo := smul_one_le_hessianOperator_penaltyObj hWsymm hWds hlam hA1 x
  have hinv : ‖H.invSqrt‖ ≤ (Real.sqrt m)⁻¹ :=
    ContinuousLinearMap.opNorm_invSqrt_le hA1.m_pos hlo
  calc ‖H.invSqrt ∘L H.invSqrt‖
      ≤ ‖H.invSqrt‖ * ‖H.invSqrt‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ :=
        mul_le_mul hinv hinv (norm_nonneg _) (by positivity)
    _ = 1 / m := by
        rw [← mul_inv, Real.mul_self_sqrt hA1.m_pos.le, one_div]

/-- Operator-norm bound `‖1 - eta • ∇² F(x)‖ ≤ max |1 - eta * m| |1 - eta * a|` for `0 ≤ eta`,
where `a = penaltySmoothConst W M lam`. -/
theorem opNorm_one_sub_smul_hessianOperator_penaltyObj_le {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p)
    {eta : ℝ} (heta : 0 ≤ eta) :
    ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x‖ ≤
      max |1 - eta * m| |1 - eta * penaltySmoothConst W M lam| := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  set a := penaltySmoothConst W M lam
  set b := max |1 - eta * m| |1 - eta * a|
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have hsaH : IsSelfAdjoint H := isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x
  have hsaT : IsSelfAdjoint
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H) := by
    refine (IsSelfAdjoint.one _).sub ?_
    rw [IsSelfAdjoint, star_smul, star_trivial, hsaH.star_eq]
  rw [hsaT.opNorm_le_iff_smul_one_bounds hb0,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsaT (-b) b,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  have hba : -b ≤ 1 - eta * a := by
    have hle : |1 - eta * a| ≤ b := le_max_right _ _
    linarith [(abs_le.mp hle).1]
  have hbm : 1 - eta * m ≤ b := (le_abs_self _).trans (le_max_left _ _)
  constructor
  · intro v _
    have hhi := inner_hessianOperator_penaltyObj_le_of_doublyStochastic hWsymm hWds hlam hA1 x v
    change -b * ‖v‖ ^ 2 ≤ ⟪((1 - eta • H) v), v⟫_ℝ
    rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]
  · intro v _
    have hlo := inner_hessianOperator_penaltyObj_ge_of_doublyStochastic hWsymm hWds hlam hA1 x v
    change ⟪((1 - eta • H) v), v⟫_ℝ ≤ b * ‖v‖ ^ 2
    rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]

/-- Scalar contraction bound `max |1 - eta * m| |1 - eta * a| < 1` whenever `0 < m ≤ a`,
`0 < eta`, and `eta < 2 / a`. -/
theorem max_abs_one_sub_lt_one_of_lt_two_div {m a eta : ℝ} (hm : 0 < m) (hma : m ≤ a)
    (heta0 : 0 < eta) (heta : eta < 2 / a) :
    max |1 - eta * m| |1 - eta * a| < 1 := by
  have ha : 0 < a := hm.trans_le hma
  have hetaa : eta * a < 2 := (lt_div_iff₀ ha).mp heta
  have hetam_pos : 0 < eta * m := mul_pos heta0 hm
  have hetaa_pos : 0 < eta * a := mul_pos heta0 ha
  have hetam : eta * m ≤ eta * a := mul_le_mul_of_nonneg_left hma heta0.le
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Strict operator-norm contraction `‖1 - eta • ∇² F(x)‖ < 1` whenever `0 < eta` and
`eta < 2 / penaltySmoothConst W M lam`. -/
theorem opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p)
    {eta : ℝ} (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam) :
    ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x‖ < 1 :=
  (opNorm_one_sub_smul_hessianOperator_penaltyObj_le hWsymm hWds hlam hA1 x heta0.le).trans_lt
    (max_abs_one_sub_lt_one_of_lt_two_div hA1.m_pos (hA1.m_le_penaltySmoothConst hWds hlam)
      heta0 heta)

end StrongConvexSmoothAndInverse

/-! ### Lipschitz Hessians and Cubic Taylor Upper Bound -/

section LipschitzHessianAndCubicTaylor

/-- For a `C²` scalar function `g` on a real Hilbert space and `0 ≤ L`,
`TauCeti.HasLipschitzHessian L g` is equivalent to `L`-Lipschitzness of
`TauCeti.hessianOperator g`. -/
theorem hasLipschitzHessian_iff_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {L : ℝ}
    (hf : ContDiff ℝ 2 g) (hL : 0 ≤ L) :
    TauCeti.HasLipschitzHessian L g ↔
      ∀ x y : E, ‖TauCeti.hessianOperator g x - TauCeti.hessianOperator g y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.HasLipschitzHessian, hasLipschitzHessian_iff]
  exact ⟨fun h ↦ h.2.2.2, fun hlip ↦
    ⟨hL, hf.differentiable (by norm_num),
      fun x ↦ hf.contDiffAt.hasFDerivAt_gradient.differentiableAt, hlip⟩⟩

/-- Block-diagonal operator-norm Lipschitz bound `‖networkHess f y - networkHess f x‖ ≤ L * ‖y - x‖`
when each local cost `f i` has `L`-Lipschitz Hessian. -/
theorem norm_networkHess_sub_le {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {L : ℝ}
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (x y : MultiAgentSpace n p) :
    ‖networkHess f y - networkHess f x‖ ≤ L * ‖y - x‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hxy : y = x := Subsingleton.elim y x
    simp [hxy]
  · have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hL0 : 0 ≤ L := (hL i₀).nonneg
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL0 (norm_nonneg (y - x))) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg hL0 (norm_nonneg (y - x))) (norm_nonneg v))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : (networkHess f y - networkHess f x) v i =
        (TauCeti.hessianOperator (f i) (y i) - TauCeti.hessianOperator (f i) (x i)) (v i) := by
      simp
    rw [happ]
    have hstep : ‖(TauCeti.hessianOperator (f i) (y i) -
        TauCeti.hessianOperator (f i) (x i)) (v i)‖ ≤ L * ‖y - x‖ * ‖v i‖ := by
      calc ‖(TauCeti.hessianOperator (f i) (y i) -
              TauCeti.hessianOperator (f i) (x i)) (v i)‖
          ≤ ‖TauCeti.hessianOperator (f i) (y i) -
              TauCeti.hessianOperator (f i) (x i)‖ * ‖v i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖y i - x i‖) * ‖v i‖ :=
            mul_le_mul_of_nonneg_right ((hL i).lipschitz_hessian (y i) (x i)) (norm_nonneg _)
        _ ≤ (L * ‖y - x‖) * ‖v i‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ hL0) (norm_nonneg _)
            simpa using PiLp.norm_apply_le (y - x) i
    exact (pow_le_pow_left₀ (norm_nonneg _) hstep 2).trans_eq (mul_pow _ _ 2)

/-- Global `L`-Lipschitz bound `‖∇² F(y) - ∇² F(x)‖ ≤ L * ‖y - x‖` for `penaltyObj f W lam`
when `W` is symmetric and each `f i` is `C²` with `L`-Lipschitz Hessian. -/
theorem norm_hessianOperator_penaltyObj_sub_le {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (x y : MultiAgentSpace n p) :
    ‖TauCeti.hessianOperator (penaltyObj f W lam) y -
        TauCeti.hessianOperator (penaltyObj f W lam) x‖ ≤ L * ‖y - x‖ := by
  rw [hessianOperator_penaltyObj hW lam hf y, hessianOperator_penaltyObj hW lam hf x,
    add_sub_add_right_eq_sub]
  exact norm_networkHess_sub_le hL x y

/-- `penaltyObj f W lam` has `L`-Lipschitz Hessian whenever `0 ≤ L`, `W` is symmetric, and each
`f i` is `C²` with `L`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_penaltyObj_of_nonneg {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) :
    TauCeti.HasLipschitzHessian L (penaltyObj f W lam) :=
  (hasLipschitzHessian_iff_of_contDiff (contDiff_penaltyObj W lam hf) hL0).mpr
    fun x y ↦ norm_hessianOperator_penaltyObj_sub_le hW lam hf hL y x

/-- `penaltyObj f W lam` has `L`-Lipschitz Hessian for `n ≠ 0`, symmetric `W`, and `C²` local
objectives with `L`-Lipschitz Hessians. -/
theorem hasLipschitzHessian_penaltyObj {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) :
    TauCeti.HasLipschitzHessian L (penaltyObj f W lam) :=
  hasLipschitzHessian_penaltyObj_of_nonneg (hL 0).nonneg hW lam hf hL

/-- Cubic Taylor upper bound for `penaltyObj f W lam` under symmetric `W`,
`HasBoundedLocalHessians f m M`, and local `L`-Lipschitz Hessians. -/
theorem penaltyObj_cubic_upper_bound_of_isSymm {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L : ℝ}
    (hW : W.IsSymm) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (x y : MultiAgentSpace n p) :
    penaltyObj f W lam y ≤
      penaltyObj f W lam x + ⟪gradient (penaltyObj f W lam) x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator (penaltyObj f W lam) x (y - x), y - x⟫_ℝ +
        (L / 6) * ‖y - x‖ ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hxy : y = x := Subsingleton.elim y x
    simp [hxy]
  · let _ : NeZero n := ⟨hn⟩
    exact (hasLipschitzHessian_penaltyObj hW lam hA1.contDiff
      hL).apply_le_add_inner_add_half_hessian_add_cubic x y

/-- Cubic Taylor upper bound for `penaltyObj f W lam` under `IsConsensusWeight G W`,
`HasBoundedLocalHessians f m M`, and local `L`-Lipschitz Hessians. -/
theorem penaltyObj_cubic_upper_bound {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L : ℝ}
    (hGW : IsConsensusWeight G W) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (x y : MultiAgentSpace n p) :
    penaltyObj f W lam y ≤
      penaltyObj f W lam x + ⟪gradient (penaltyObj f W lam) x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator (penaltyObj f W lam) x (y - x), y - x⟫_ℝ +
        (L / 6) * ‖y - x‖ ^ 3 :=
  penaltyObj_cubic_upper_bound_of_isSymm hGW.isSymm hA1 hL x y

end LipschitzHessianAndCubicTaylor

/-! ### Joint Non-Vacuity Witness -/

section Witnesses

/-- Concrete heterogeneous two-agent network witness on `⊤ : SimpleGraph (Fin 2)` over
`EuclideanSpace ℝ (Fin 1)` with local costs `(2 * (‖y‖ ^ 2 / 2), 4 * (‖y‖ ^ 2 / 2))` and lazy
consensus matrix `W = [[1/2, 1/2], [1/2, 1/2]]`, jointly inhabiting `IsConsensusWeight`,
`HasBoundedLocalHessians f 2 4`, `HasLipschitzHessian 0 (f i)`, `minDiagWeight W = 1 / 2`,
`penaltySmoothConst W 4 1 = 5`, and strict contraction `‖1 - (1 / 5) • ∇² F(x)‖ < 1`. -/
theorem penaltySpectrum_twoAgent_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i y ↦ (if i = 0 then (2 : ℝ) else 4) * (‖y‖ ^ 2 / 2)
    IsConsensusWeight G W ∧
      HasBoundedLocalHessians f 2 4 ∧
      (∀ i, TauCeti.HasLipschitzHessian 0 (f i)) ∧
      minDiagWeight W = 1 / 2 ∧
      penaltySmoothConst W 4 1 = 5 ∧
      ∀ x : MultiAgentSpace 2 1,
        ‖(1 : MultiAgentSpace 2 1 →L[ℝ] MultiAgentSpace 2 1) -
            (1 / 5 : ℝ) • TauCeti.hessianOperator (penaltyObj f W 1) x‖ < 1 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  set c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 4
  set q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i y ↦ c i * q y
  have hGW : IsConsensusWeight G W := by
    refine ⟨by ext i j; simp [W], ?_, fun _ ↦ by norm_num [W], fun i j hij ↦ ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun _ _ ↦ by norm_num [W], fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> norm_num [W, Fin.sum_univ_two]
      · fin_cases j <;> norm_num [W, Fin.sum_univ_two]
    · exact ⟨fun h0 ↦ by exfalso; revert h0; norm_num [W],
        fun hnot ↦ False.elim (hnot ((SimpleGraph.mem_neighborSet G i j).mpr hij.symm))⟩
  have hq_cd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).div_const 2
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ contDiff_const.mul hq_cd
  have hH : ∀ i (y : EuclideanSpace ℝ (Fin 1)),
      TauCeti.hessianOperator (f i) y =
        c i • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := fun i y ↦ by
    have hgd : DifferentiableAt ℝ (gradient q) y :=
      hq_cd.contDiffAt.hasFDerivAt_gradient.differentiableAt
    rw [hessianOperator_const_mul (c i) hgd, hessianOperator_half_norm_sq]
    rfl
  have hA1 : HasBoundedLocalHessians f 2 4 := by
    refine HasBoundedLocalHessians.of_inner_bounds (by norm_num) (by norm_num) hf_cd fun i y v ↦ ?_
    rw [hH i y, smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hci : 2 ≤ c i ∧ c i ≤ 4 := by fin_cases i <;> norm_num [c]
    exact ⟨mul_le_mul_of_nonneg_right hci.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right hci.2 (sq_nonneg _)⟩
  have hL : ∀ i, TauCeti.HasLipschitzHessian 0 (f i) := fun i ↦
    (hasLipschitzHessian_iff_of_contDiff (hf_cd i) le_rfl).mpr fun x y ↦ by
      simp [hH i x, hH i y]
  have hwmin : minDiagWeight W = 1 / 2 := by
    refine le_antisymm (minDiagWeight_le W 0) ?_
    rw [le_minDiagWeight_iff]
    intro i
    fin_cases i <;> norm_num [W]
  have hsmooth : penaltySmoothConst W 4 1 = 5 := by
    rw [penaltySmoothConst_apply, hwmin]
    norm_num
  refine ⟨hGW, hA1, hL, hwmin, hsmooth, fun x ↦ ?_⟩
  refine opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one
    hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1 x (by norm_num) ?_
  rw [hsmooth]
  norm_num

end Witnesses

end Optimization

end Papers.arxiv_2409_12392

end
