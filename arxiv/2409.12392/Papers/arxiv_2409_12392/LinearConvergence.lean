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

public import Papers.arxiv_2409_12392.ControlAlgorithm
public import Papers.arxiv_2409_12392.PenaltySpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Linear Convergence of DOBOC-`K`

Formalization of Section IV (`Lemma 5` and `Theorem 2`, lines 389–463) of Xu–Guo–Lu–Zhang
(`arxiv-2409.12392`), plus compiling counterexamples for Erratum 5 and a three-agent sparse
non-quadratic joint witness:

1. **Spectral filter and inverse-Hessian step operators**: self-adjointness, two-sided Loewner
   bounds `(m * eta) • 1 ≤ 1 - (1 - eta • ∇² F(x)) ^ K ≤ (a * eta * K) • 1`, commutativity with
   `(∇² F(x))⁻¹`, and strict positivity of `eta • ∑ j ∈ range K, (1 - eta • ∇² F(x)) ^ j` and
   `∇² F(x) ∘L (1 - (1 - eta • ∇² F(x)) ^ K)`.
2. **Step descent and Lemma 5 suboptimality bound**: quadratic-plus-cubic gradient descent for
   `dobocKStep` and one-step suboptimality recurrences for `dobocKStep` and `dobocKIter` under
   `eta < min 1 (min (1 / a) (2 * m / (a ^ 2 * K ^ 2)))`.
3. **Contraction rate `dobocKLinearRate` and Theorem 2 global linear convergence**: factorized
   contraction `(1 - β_k) * (F(x_k) - F(x_*))`, a division-free global linear convergence theorem
   covering `L = 0` and `x₀ = x_*`, and the guarded quotient theorem (`0 < L`, `x₀ ≠ x_*`) giving
   `0 < ε < 1`, `ε ≤ β_k ≤ β_{k+1} < 1`, `(1 - ε) ^ k` decay, `F(x_k) → F(x_*)`, and `x_k → x_*`.
4. **Erratum 5 disproofs and sparse witness**: two-agent non-quadratic refutation of the printed
   `(2 * a) ^ (2 / 3)` exponent, degeneracy certificate for `L = 0 ∨ F(x₀) = F(x_*)`, and a
   connected 3-agent path-graph (`0 — 1 — 2`) non-quadratic witness with `K = 2`.

## Main declarations

* `Optimization.isSelfAdjoint_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj`,
  `Optimization.one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds_of_doublyStochastic`,
  `Optimization.one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds`,
  `Optimization.isStrictlyPositive_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj`,
  `Optimization.smul_sum_pow_one_sub_hessianOperator_eq_comp_inv`,
  `Optimization.isSelfAdjoint_smul_sum_pow_one_sub_hessianOperator_penaltyObj`,
  `Optimization.smul_sum_pow_one_sub_hessianOperator_bounds_of_doublyStochastic`,
  `Optimization.isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator_of_doublyStochastic`,
  `Optimization.isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator`,
  `Optimization.isStrictlyPositive_hessianOperator_comp_one_sub_pow`,
  `Optimization.penaltyObj_dobocKStep_le_of_doublyStochastic`,
  `Optimization.penaltyObj_dobocKStep_le`, `Optimization.dobocKStep_sub_min_le_of_doublyStochastic`,
  `Optimization.dobocKStep_sub_min_le`, `Optimization.dobocKIter_sub_min_le_of_doublyStochastic`,
  `Optimization.dobocKIter_sub_min_le`, `Optimization.dobocKLinearRate`,
  `Optimization.dobocKLinearRate_def`, `Optimization.dobocKLinearRate_apply`,
  `Optimization.dobocKLinearRate_le_of_le`, `Optimization.dobocKLinearRate_lt_one`,
  `Optimization.dobocKLinearRate_pos_of_mul_sq_lt`,
  `Optimization.dobocKStep_sub_min_le_one_sub_rate_of_doublyStochastic`,
  `Optimization.dobocKStep_sub_min_le_one_sub_rate`,
  `Optimization.dobocKIter_sub_min_le_one_sub_rate_of_doublyStochastic`,
  `Optimization.dobocKIter_sub_min_le_one_sub_rate`,
  `Optimization.dobocKIter_linear_convergence_of_mul_sq_lt_of_doublyStochastic`,
  `Optimization.dobocKIter_linear_convergence_of_mul_sq_lt`,
  `Optimization.dobocKIter_linear_convergence_of_doublyStochastic`,
  `Optimization.dobocKIter_linear_convergence`,
  `Optimization.exists_dobocKLinearRate_neg_of_two_thirds_exponent`,
  `Optimization.dobocKStepBound_eq_zero_and_not_exists_pos_of_degenerate`,
  `Optimization.linearConvergence_threeAgent_sparse_witness`.

## Source correspondence

From `Superlinear_optimization_based_on_optimal_control.tex`:
* Lemma `\label{Lm5}` and `\label{f}`–`\label{ddgx}` (lines 389–430):
  `one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds`,
  `smul_sum_pow_one_sub_hessianOperator_eq_comp_inv`,
  `isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator`,
  `isStrictlyPositive_hessianOperator_comp_one_sub_pow`, `penaltyObj_dobocKStep_le`,
  `dobocKStep_sub_min_le`, `dobocKIter_sub_min_le`.
* Theorem `\label{Th1}` and `\label{beta}` (lines 432–462):
  `dobocKLinearRate`, `dobocKIter_sub_min_le_one_sub_rate`,
  `dobocKIter_linear_convergence_of_mul_sq_lt`, `dobocKIter_linear_convergence`.

## Formalization Notes

* Erratum 5a (Theorem `\label{Th1}`, lines 435 & 461): prints `(2 * a) ^ (2 / 3)` instead of
  `(2 * a) ^ (3 / 2)` in the step-size denominator, allowing `ε < 0`
  (`exists_dobocKLinearRate_neg_of_two_thirds_exponent`).
* Erratum 5b (Theorem `\label{Th1}`, lines 435 & 461): quotient denominator vanishes when `L = 0`
  or `x₀ = x_*` (`dobocKStepBound_eq_zero_and_not_exists_pos_of_degenerate`); proved in both
  division-free (`dobocKIter_linear_convergence_of_mul_sq_lt`) and guarded (`0 < L`, `x₀ ≠ xStar`)
  (`dobocKIter_linear_convergence`) forms.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_12392

open PaperLib PaperLib.Optimization PaperLib.Optimization.FirstOrder

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Spectral Filter Bounds and One-Step Suboptimality Inequality -/

section SpectralFilterAndStepDescent

private lemma one_sub_mul_le_one_sub_pow {s : ℝ} (hs1 : s ≤ 1) (K : ℕ) :
    1 - (K : ℝ) * s ≤ (1 - s) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hs1)
    have hsq : 0 ≤ (K : ℝ) * s ^ 2 := mul_nonneg (Nat.cast_nonneg K) (sq_nonneg s)
    linarith [show (1 - (K : ℝ) * s) * (1 - s) = 1 - ((K : ℝ) + 1) * s + (K : ℝ) * s ^ 2 by ring]

private lemma spectral_filter_scalar_bounds {m a eta μ : ℝ} {K : ℕ} (hm : 0 < m) (hK : 1 ≤ K)
    (heta0 : 0 < eta) (hetaa : eta * a < 1) (hμ_lo : m ≤ μ) (hμ_hi : μ ≤ a) :
    m * eta ≤ 1 - (1 - eta * μ) ^ K ∧ 1 - (1 - eta * μ) ^ K ≤ a * eta * (K : ℝ) := by
  have hs0 : 0 ≤ eta * μ := mul_nonneg heta0.le (hm.le.trans hμ_lo)
  have hs1 : eta * μ ≤ 1 := (mul_le_mul_of_nonneg_left hμ_hi heta0.le).trans hetaa.le
  refine ⟨?_, ?_⟩
  · have hpow : (1 - eta * μ) ^ K ≤ 1 - eta * μ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (sub_nonneg.mpr hs1) (by linarith) hK
    have hm_le : m * eta ≤ eta * μ := by rw [mul_comm m eta]; gcongr
    linarith
  · have hbern := one_sub_mul_le_one_sub_pow hs1 K
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_hi heta0.le)
      (Nat.cast_nonneg K)]

private lemma repr_apply_of_diag {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (T : E →L[ℝ] E) (τ : Fin d → ℝ)
    (hT : ∀ r : Fin d, T (b r) = τ r • b r) (v : E) (r : Fin d) :
    b.repr (T v) r = τ r * b.repr v r := by
  suffices ∀ w : EuclideanSpace ℝ (Fin d),
      T (b.repr.symm w) = b.repr.symm (WithLp.toLp 2 fun i ↦ τ i * w i) by
    simpa using congr(b.repr $(this (b.repr v)) r)
  intro w; simp_rw [← OrthonormalBasis.sum_repr_symm, map_sum, map_smul, hT]
  exact Fintype.sum_congr _ _ fun j ↦ by rw [smul_smul, mul_comm]

private lemma inner_apply_eq_sum_of_diag {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin d) ℝ E)
    (T : E →L[ℝ] E) (τ : Fin d → ℝ) (hT : ∀ r : Fin d, T (b r) = τ r • b r) (v w : E) :
    ⟪T v, w⟫_ℝ = ∑ r : Fin d, τ r * b.repr v r * b.repr w r := by
  rw [← b.repr.inner_map_map (T v) w, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [repr_apply_of_diag b T τ hT v r]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_apply_eq_sum_of_diag {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin d) ℝ E)
    (T : E →L[ℝ] E) (τ : Fin d → ℝ) (hT : ∀ r : Fin d, T (b r) = τ r • b r) (v : E) :
    ‖T v‖ ^ 2 = ∑ r : Fin d, (τ r) ^ 2 * (b.repr v r) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map (T v) (T v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [repr_apply_of_diag b T τ hT v r]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_eq_sum_repr {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (v : E) :
    ‖v‖ ^ 2 = ∑ r : Fin d, (b.repr v r) ^ 2 := by
  rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

private lemma loewner_bounds_of_diag {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis (Fin d) ℝ E) {T : E →L[ℝ] E} (hTsa : IsSelfAdjoint T) (τ : Fin d → ℝ)
    (hT : ∀ r : Fin d, T (b r) = τ r • b r) {c₁ c₂ : ℝ} (hlo : ∀ r, c₁ ≤ τ r)
    (hhi : ∀ r, τ r ≤ c₂) :
    c₁ • (1 : E →L[ℝ] E) ≤ T ∧ T ≤ c₂ • (1 : E →L[ℝ] E) := by
  rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hTsa c₁ c₂,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
  · change c₁ * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ
    rw [norm_sq_eq_sum_repr b v, Finset.mul_sum, inner_apply_eq_sum_of_diag b T τ hT v v]
    exact Finset.sum_le_sum fun r _ ↦ by
      simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right (hlo r) (sq_nonneg (b.repr v r))
  · change ⟪T v, v⟫_ℝ ≤ c₂ * ‖v‖ ^ 2
    rw [norm_sq_eq_sum_repr b v, Finset.mul_sum, inner_apply_eq_sum_of_diag b T τ hT v v]
    exact Finset.sum_le_sum fun r _ ↦ by
      simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right (hhi r) (sq_nonneg (b.repr v r))

private lemma pow_one_sub_smul_apply_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E →L[ℝ] E) (eta μ : ℝ) {u : E} (hu : H u = μ • u) (j : ℕ) :
    (((1 : E →L[ℝ] E) - eta • H) ^ j) u = (1 - eta * μ) ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      sub_apply, one_apply_eq_self, smul_apply, hu, smul_smul, ← one_smul ℝ u, smul_smul]
    simp only [one_mul, ← sub_smul, smul_smul, mul_comm, pow_succ']; congr 1; ring

private lemma sum_range_pow_comm_one_sub {R : Type*} [Ring R] (B : R) (K : ℕ) :
    (∑ j ∈ Finset.range K, B ^ j) * (1 - B) = 1 - B ^ K ∧
      (1 - B) * (∑ j ∈ Finset.range K, B ^ j) = 1 - B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    exact ⟨by rw [Finset.sum_range_succ, add_mul, ih.1, mul_sub, mul_one, ← pow_succ]; abel,
      by rw [Finset.sum_range_succ, mul_add, ih.2, sub_mul, one_mul, ← pow_succ']; abel⟩

private lemma sum_geom_one_sub_mul {eta μ : ℝ} (hμ : μ ≠ 0) (K : ℕ) :
    eta * (∑ j ∈ Finset.range K, (1 - eta * μ) ^ j) = (1 - (1 - eta * μ) ^ K) / μ := by
  have htele := (sum_range_pow_comm_one_sub (1 - eta * μ) K).1
  rw [show 1 - (1 - eta * μ) = eta * μ by ring] at htele; rw [eq_div_iff hμ]; linarith

private lemma isSelfAdjoint_one_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsSelfAdjoint H) (eta : ℝ) :
    IsSelfAdjoint ((1 : E →L[ℝ] E) - eta • H) :=
  (IsSelfAdjoint.one _).sub (by rw [IsSelfAdjoint, star_smul, star_trivial, hH.star_eq])

private lemma isSelfAdjoint_smul_sum_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E} (hB : IsSelfAdjoint B) (eta : ℝ) (K : ℕ) :
    IsSelfAdjoint (eta • ∑ j ∈ Finset.range K, B ^ j) := by
  have hsum : IsSelfAdjoint (∑ j ∈ Finset.range K, B ^ j) := by
    induction K with
    | zero => rw [Finset.range_zero, Finset.sum_empty, IsSelfAdjoint, star_zero]
    | succ K ih => rw [Finset.sum_range_succ]; exact ih.add (hB.pow K)
  rw [IsSelfAdjoint, star_smul, star_trivial, hsum.star_eq]

private lemma smul_sum_pow_apply_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E →L[ℝ] E) (eta μ : ℝ) (hμ : μ ≠ 0) (K : ℕ) {u : E}
    (hu : H u = μ • u) :
    (eta • ∑ j ∈ Finset.range K, ((1 : E →L[ℝ] E) - eta • H) ^ j) u =
      ((1 - (1 - eta * μ) ^ K) / μ) • u := by
  have hsum : (∑ j ∈ Finset.range K, (((1 : E →L[ℝ] E) - eta • H) ^ j) u) =
      (∑ j ∈ Finset.range K, (1 - eta * μ) ^ j) • u := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ pow_one_sub_smul_apply_eigenvector H eta μ hu j
  rw [smul_apply, sum_apply, hsum, smul_smul, sum_geom_one_sub_mul hμ K]

/-- Self-adjointness of `1 - (1 - eta • ∇² F(x)) ^ K` for `C²` local objectives. -/
theorem isSelfAdjoint_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ)
    (K : ℕ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) :
    IsSelfAdjoint ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K) :=
  (IsSelfAdjoint.one _).sub
    ((isSelfAdjoint_one_sub_smul (isSelfAdjoint_hessianOperator_penaltyObj W lam hf x) eta).pow K)

/-- Two-sided Loewner bounds `(m * eta) • 1 ≤ 1 - (1 - eta • ∇² F(x)) ^ K ≤ (a * eta * K) • 1`
under symmetric doubly stochastic `W`, `0 < lam`, `1 ≤ K`, `HasBoundedLocalHessians f m M`, and
`0 < eta < 1 / penaltySmoothConst W M lam`. -/
theorem one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds_of_doublyStochastic {n p : ℕ}
    [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n))
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    (m * eta) • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
        (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K ∧
      (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K ≤
        (penaltySmoothConst W M lam * eta * (K : ℝ)) •
          (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  have hetaa : eta * penaltySmoothConst W M lam < 1 :=
    (lt_div_iff₀ (hA1.penaltySmoothConst_pos hWds hlam)).mp heta
  set hH := isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x
  set b := hH.isSymmetric.eigenvectorBasis (finrank_multiAgentSpace n p)
  set μ := hH.isSymmetric.eigenvalues (finrank_multiAgentSpace n p)
  have hh_eig : ∀ r : Fin (n * p),
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - (1 - eta • H) ^ K) (b r) =
        (1 - (1 - eta * μ r) ^ K) • b r := fun r ↦ by
    rw [sub_apply, one_apply_eq_self, pow_one_sub_smul_apply_eigenvector H eta (μ r)
      (hH.isSymmetric.apply_eigenvectorBasis (finrank_multiAgentSpace n p) r) K, sub_smul, one_smul]
  refine loewner_bounds_of_diag b
    (isSelfAdjoint_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj W lam eta K hA1.contDiff x)
    (fun r ↦ 1 - (1 - eta * μ r) ^ K) hh_eig (fun r ↦ ?_) (fun r ↦ ?_)
  · obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    exact (spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi).1
  · obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    exact (spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi).2

/-- Two-sided Loewner bounds `(m * eta) • 1 ≤ 1 - (1 - eta • ∇² F(x)) ^ K ≤ (a * eta * K) • 1`
under `IsConsensusWeight G W`. -/
theorem one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    (m * eta) • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
        (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K ∧
      (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K ≤
        (penaltySmoothConst W M lam * eta * (K : ℝ)) •
          (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) :=
  one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1 heta0 heta x

/-- Strict positivity of `1 - (1 - eta • ∇² F(x)) ^ K` under `IsConsensusWeight G W`. -/
theorem isStrictlyPositive_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    IsStrictlyPositive ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (isSelfAdjoint_one_sub_pow_one_sub_smul_hessianOperator_penaltyObj W lam eta K hA1.contDiff x)
    (mul_pos hA1.m_pos heta0)
    (one_sub_pow_one_sub_smul_hessianOperator_penaltyObj_bounds hGW hlam hK hA1 heta0 heta x).1

/-- Truncated Neumann sum factorization and inverse-Hessian commutativity:
`eta • ∑ j ∈ range K, (1 - eta • ∇² F(x)) ^ j = (1 - (1 - eta • ∇² F(x)) ^ K) ∘L (∇² F(x))⁻¹ =`
`(∇² F(x))⁻¹ ∘L (1 - (1 - eta • ∇² F(x)) ^ K)`. -/
theorem smul_sum_pow_one_sub_hessianOperator_eq_comp_inv {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) (K : ℕ) (x : MultiAgentSpace n p) :
    eta • (∑ j ∈ Finset.range K, ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) =
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K) ∘L
        (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap ∧
    ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K) ∘L
      (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap =
      (penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap ∘L
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K) := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  set e := penaltyHessEquiv hWsymm hWds hlam hA1 x
  set B : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - eta • H
  set S : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := eta • ∑ j ∈ Finset.range K, B ^ j
  have h1sub : (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - B = eta • H := by simp [B]
  obtain ⟨htele_r, htele_l⟩ := sum_range_pow_comm_one_sub B K
  have hS_right : S = (1 - B ^ K) ∘L e.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext fun v ↦ ?_
    have happ := DFunLike.congr_fun htele_r (e.symm v)
    change (∑ j ∈ Finset.range K, B ^ j) ((1 - B) (e.symm v)) = (1 - B ^ K) (e.symm v) at happ
    rw [h1sub, smul_apply,
      hessianOperator_apply_penaltyHessEquiv_symm hWsymm hWds hlam hA1 x v, map_smul] at happ
    rw [ContinuousLinearMap.comp_apply]; exact happ
  have hS_left : S = e.symm.toContinuousLinearMap ∘L (1 - B ^ K) := by
    apply ContinuousLinearMap.ext fun v ↦ e.injective ?_
    change H (S v) = H (e.symm ((1 - B ^ K) v))
    rw [hessianOperator_apply_penaltyHessEquiv_symm hWsymm hWds hlam hA1 x]
    have happ := DFunLike.congr_fun htele_l v
    change (1 - B) ((∑ j ∈ Finset.range K, B ^ j) v) = (1 - B ^ K) v at happ
    rw [h1sub, smul_apply, ← map_smul] at happ; exact happ
  exact ⟨hS_right, hS_right.symm.trans hS_left⟩

/-- Self-adjointness of `eta • ∑ j ∈ Finset.range K, (1 - eta • ∇² F(x)) ^ j` for `C²` local
objectives. -/
theorem isSelfAdjoint_smul_sum_pow_one_sub_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ)
    (K : ℕ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) :
    IsSelfAdjoint (eta • ∑ j ∈ Finset.range K,
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) :=
  isSelfAdjoint_smul_sum_pow
    (isSelfAdjoint_one_sub_smul (isSelfAdjoint_hessianOperator_penaltyObj W lam hf x) eta) eta K

/-- Two-sided Loewner bounds
`(m * eta / a) • 1 ≤ eta • ∑ j ∈ range K, (1 - eta • ∇² F(x)) ^ j ≤ (a * eta * K / m) • 1`
under symmetric doubly stochastic `W`. -/
theorem smul_sum_pow_one_sub_hessianOperator_bounds_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    (m * eta / penaltySmoothConst W M lam) • (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) ≤
        eta • (∑ j ∈ Finset.range K, ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) ∧
      eta • (∑ j ∈ Finset.range K, ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) ≤
        (penaltySmoothConst W M lam * eta * (K : ℝ) / m) •
          (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  have hetaa : eta * penaltySmoothConst W M lam < 1 :=
    (lt_div_iff₀ (hA1.penaltySmoothConst_pos hWds hlam)).mp heta
  set hH := isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x
  set b := hH.isSymmetric.eigenvectorBasis (finrank_multiAgentSpace n p)
  set μ := hH.isSymmetric.eigenvalues (finrank_multiAgentSpace n p)
  have hS_eig : ∀ r : Fin (n * p),
      (eta • ∑ j ∈ Finset.range K, ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • H) ^ j) (b r) = ((1 - (1 - eta * μ r) ^ K) / μ r) • b r := fun r ↦ by
    obtain ⟨hlo, _⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    exact smul_sum_pow_apply_eigenvector H eta (μ r) (hA1.m_pos.trans_le hlo).ne' K
      (hH.isSymmetric.apply_eigenvectorBasis (finrank_multiAgentSpace n p) r)
  refine loewner_bounds_of_diag b
    (isSelfAdjoint_smul_sum_pow_one_sub_hessianOperator_penaltyObj W lam eta K hA1.contDiff x)
    (fun r ↦ (1 - (1 - eta * μ r) ^ K) / μ r) hS_eig (fun r ↦ ?_) (fun r ↦ ?_)
  · obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    have hθ := (spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi).1
    exact div_le_div₀ ((mul_nonneg hA1.m_pos.le heta0.le).trans hθ) hθ (hA1.m_pos.trans_le hlo) hhi
  · obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    have ha : 0 < penaltySmoothConst W M lam := hA1.penaltySmoothConst_pos hWds hlam
    exact div_le_div₀ (by positivity)
      (spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi).2 hA1.m_pos hlo

/-- Strict positivity of `eta • ∑ j ∈ Finset.range K, (1 - eta • ∇² F(x)) ^ j`, doubly stochastic
form. -/
theorem isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator_of_doublyStochastic {n p : ℕ}
    [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n))
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    IsStrictlyPositive (eta • ∑ j ∈ Finset.range K,
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (isSelfAdjoint_smul_sum_pow_one_sub_hessianOperator_penaltyObj W lam eta K hA1.contDiff x)
    (div_pos (mul_pos hA1.m_pos heta0) (hA1.penaltySmoothConst_pos hWds hlam))
    (smul_sum_pow_one_sub_hessianOperator_bounds_of_doublyStochastic
      hWsymm hWds hlam hK hA1 heta0 heta x).1

/-- Strict positivity of `eta • ∑ j ∈ Finset.range K, (1 - eta • ∇² F(x)) ^ j` under
`IsConsensusWeight G W`. -/
theorem isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    IsStrictlyPositive (eta • ∑ j ∈ Finset.range K,
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j) :=
  isStrictlyPositive_smul_sum_pow_one_sub_hessianOperator_of_doublyStochastic
    hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1 heta0 heta x

/-- Strict positivity of `∇² F(x) ∘L (1 - (1 - eta • ∇² F(x)) ^ K)` under
`IsConsensusWeight G W`. -/
theorem isStrictlyPositive_hessianOperator_comp_one_sub_pow {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 1 / penaltySmoothConst W M lam) (x : MultiAgentSpace n p) :
    IsStrictlyPositive (TauCeti.hessianOperator (penaltyObj f W lam) x ∘L
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K)) := by
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  set a := penaltySmoothConst W M lam
  have ha : 0 < a := hA1.penaltySmoothConst_pos hGW.mem_doublyStochastic hlam
  have hetaa : eta * a < 1 := (lt_div_iff₀ ha).mp heta
  set hH := isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x
  set b := hH.isSymmetric.eigenvectorBasis (finrank_multiAgentSpace n p)
  set μ := hH.isSymmetric.eigenvalues (finrank_multiAgentSpace n p)
  set P : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := H ∘L (1 - (1 - eta • H) ^ K)
  have hP_eig : ∀ r : Fin (n * p), P (b r) = (μ r * (1 - (1 - eta * μ r) ^ K)) • b r := fun r ↦ by
    have hbr : H (b r) = μ r • b r :=
      hH.isSymmetric.apply_eigenvectorBasis (finrank_multiAgentSpace n p) r
    rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
      pow_one_sub_smul_apply_eigenvector H eta (μ r) hbr K, map_sub, map_smul, hbr, smul_smul,
      mul_sub, mul_one, ← sub_smul]; congr 1; ring
  have hP_sa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w; change ⟪P v, w⟫_ℝ = ⟪v, P w⟫_ℝ
    rw [inner_apply_eq_sum_of_diag b P _ hP_eig v w, real_inner_comm,
      inner_apply_eq_sum_of_diag b P _ hP_eig w v]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hbounds := loewner_bounds_of_diag b hP_sa (fun r ↦ μ r * (1 - (1 - eta * μ r) ^ K)) hP_eig
    (c₁ := m ^ 2 * eta) (c₂ := a ^ 2 * eta * (K : ℝ))
    (fun r ↦ by
      obtain ⟨hlo, hhi⟩ := eigenvalues_hessianOperator_penaltyObj_mem_Icc hGW hlam hA1 x r
      calc m ^ 2 * eta = m * (m * eta) := by ring
        _ ≤ μ r * (1 - (1 - eta * μ r) ^ K) := mul_le_mul hlo
            (spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi).1
            (mul_nonneg hA1.m_pos.le heta0.le) (hA1.m_pos.le.trans hlo))
    (fun r ↦ by
      obtain ⟨hlo, hhi⟩ := eigenvalues_hessianOperator_penaltyObj_mem_Icc hGW hlam hA1 x r
      obtain ⟨hθ_lo, hθ_hi⟩ := spectral_filter_scalar_bounds hA1.m_pos hK heta0 hetaa hlo hhi
      calc μ r * (1 - (1 - eta * μ r) ^ K) ≤ a * (a * eta * (K : ℝ)) :=
            mul_le_mul hhi hθ_hi ((mul_nonneg hA1.m_pos.le heta0.le).trans hθ_lo) ha.le
        _ = a ^ 2 * eta * (K : ℝ) := by ring)
  exact ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hP_sa
    (mul_pos (sq_pos_of_pos hA1.m_pos) heta0) hbounds.1

/-- Gradient-norm step descent inequality for `dobocKStep`, doubly stochastic form. -/
theorem penaltyObj_dobocKStep_le_of_doublyStochastic
    {n p : ℕ} [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (heta0 : 0 < eta)
    (heta1 : eta < 1 / penaltySmoothConst W M lam)
    (heta2 : eta < 2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
    (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) ≤
      penaltyObj f W lam x -
        ((2 * m * eta - penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          (2 * penaltySmoothConst W M lam)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2 +
        (penaltySmoothConst W M lam ^ 3 * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          ‖gradient (penaltyObj f W lam) x‖ ^ 3 := by
  set F := penaltyObj f W lam; set g := gradient F x; set a := penaltySmoothConst W M lam
  have hm : 0 < m := hA1.m_pos; have ha : 0 < a := hA1.penaltySmoothConst_pos hWds hlam
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL_nn : 0 ≤ L := (hL 0).nonneg; have hetaa : eta * a < 1 := (lt_div_iff₀ ha).mp heta1
  have hquad_pos : 0 < 2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2 := by
    have hlt : eta * (a ^ 2 * (K : ℝ) ^ 2) < 2 * m := (lt_div_iff₀ (by positivity)).mp heta2
    nlinarith
  set H := TauCeti.hessianOperator (penaltyObj f W lam) x
  set hH := isSelfAdjoint_hessianOperator_penaltyObj W lam hA1.contDiff x
  set b := hH.isSymmetric.eigenvectorBasis (finrank_multiAgentSpace n p)
  set μ := hH.isSymmetric.eigenvalues (finrank_multiAgentSpace n p)
  set S : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p :=
    eta • ∑ j ∈ Finset.range K, (1 - eta • H) ^ j
  have hstep_diff : dobocKStep f W lam eta K x - x = -(S g) := by
    rw [dobocKStep_eq_sub_sum_pow_penaltyObj hWsymm lam eta hA1.contDiff hK x]
    change x - S g - x = -(S g); abel
  have hS_eig : ∀ r : Fin (n * p), S (b r) = ((1 - (1 - eta * μ r) ^ K) / μ r) • b r := fun r ↦ by
    obtain ⟨hlo, _⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    exact smul_sum_pow_apply_eigenvector H eta (μ r) (hm.trans_le hlo).ne' K
      (hH.isSymmetric.apply_eigenvectorBasis (finrank_multiAgentSpace n p) r)
  have hHS_eig : ∀ r : Fin (n * p), (H ∘L S) (b r) = (1 - (1 - eta * μ r) ^ K) • b r := fun r ↦ by
    obtain ⟨hlo, _⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    have hbr : H (b r) = μ r • b r :=
      hH.isSymmetric.apply_eigenvectorBasis (finrank_multiAgentSpace n p) r
    rw [ContinuousLinearMap.comp_apply, hS_eig r, map_smul, hbr, smul_smul,
      div_mul_cancel₀ _ (hm.trans_le hlo).ne']
  have hlin_bd : m * eta * ∑ r : Fin (n * p), (b.repr g r) ^ 2 / μ r ≤ ⟪g, S g⟫_ℝ := by
    rw [real_inner_comm, inner_apply_eq_sum_of_diag b S _ hS_eig g g, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    rw [show ((1 - (1 - eta * μ r) ^ K) / μ r) * b.repr g r * b.repr g r =
      (1 - (1 - eta * μ r) ^ K) * ((b.repr g r) ^ 2 / μ r) by ring]
    exact mul_le_mul_of_nonneg_right (spectral_filter_scalar_bounds hm hK heta0 hetaa hlo hhi).1
      (div_nonneg (sq_nonneg _) (hm.trans_le hlo).le)
  have hquad_bd : ⟪H (S g), S g⟫_ℝ ≤
      (a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) * ∑ r : Fin (n * p), (b.repr g r) ^ 2 / μ r := by
    change ⟪(H ∘L S) g, S g⟫_ℝ ≤ _
    rw [inner_apply_eq_sum_of_diag b (H ∘L S) _ hHS_eig g (S g), Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [repr_apply_of_diag b S _ hS_eig g r]
    obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    obtain ⟨hθ_lo, hθ_hi⟩ := spectral_filter_scalar_bounds hm hK heta0 hetaa hlo hhi
    have hθ_sq : (1 - (1 - eta * μ r) ^ K) ^ 2 ≤ a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ ((mul_nonneg hm.le heta0.le).trans hθ_lo) hθ_hi 2
      linarith [show (a * eta * (K : ℝ)) ^ 2 = a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2 by ring]
    rw [show (1 - (1 - eta * μ r) ^ K) * b.repr g r *
          (((1 - (1 - eta * μ r) ^ K) / μ r) * b.repr g r) =
        (1 - (1 - eta * μ r) ^ K) ^ 2 * ((b.repr g r) ^ 2 / μ r) by ring]
    exact mul_le_mul_of_nonneg_right hθ_sq (div_nonneg (sq_nonneg _) (hm.trans_le hlo).le)
  have hsum_inv_ge : (1 / a) * ‖g‖ ^ 2 ≤ ∑ r : Fin (n * p), (b.repr g r) ^ 2 / μ r := by
    rw [norm_sq_eq_sum_repr b g, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    calc (1 / a) * (b.repr g r) ^ 2 = (b.repr g r) ^ 2 / a := by ring
      _ ≤ (b.repr g r) ^ 2 / μ r := div_le_div_of_nonneg_left (sq_nonneg _) (hm.trans_le hlo) hhi
  have hquad_comb : -⟪g, S g⟫_ℝ + (1 / 2 : ℝ) * ⟪H (S g), S g⟫_ℝ ≤
      -((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / (2 * a)) * ‖g‖ ^ 2 := by
    have h1 : -⟪g, S g⟫_ℝ + (1 / 2 : ℝ) * ⟪H (S g), S g⟫_ℝ ≤
        -((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / 2) *
          ∑ r : Fin (n * p), (b.repr g r) ^ 2 / μ r := by linarith
    have h2 := mul_le_mul_of_nonneg_left hsum_inv_ge
      (by positivity : 0 ≤ (2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / 2)
    linarith [show ((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / 2) * ((1 / a) * ‖g‖ ^ 2) =
      ((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / (2 * a)) * ‖g‖ ^ 2 by ring]
  have hnorm_S : ‖S g‖ ≤ (a * eta * (K : ℝ) / m) * ‖g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_apply_eq_sum_of_diag b S _ hS_eig g, mul_pow, norm_sq_eq_sum_repr b g,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    obtain ⟨hlo, hhi⟩ :=
      eigenvalues_hessianOperator_penaltyObj_mem_Icc_of_doublyStochastic hWsymm hWds hlam hA1 x r
    obtain ⟨hθ_lo, hθ_hi⟩ := spectral_filter_scalar_bounds hm hK heta0 hetaa hlo hhi
    have hdiv := div_le_div₀ (by positivity) hθ_hi hm hlo
    have hsq := pow_le_pow_left₀
      (div_nonneg ((mul_nonneg hm.le heta0.le).trans hθ_lo) (hm.trans_le hlo).le) hdiv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (b.repr g r))
  have hcube : (L / 6) * ‖dobocKStep f W lam eta K x - x‖ ^ 3 ≤
      (a ^ 3 * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) * ‖g‖ ^ 3 := by
    rw [hstep_diff, norm_neg]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_S 3)
      (div_nonneg hL_nn (by norm_num))).trans_eq (by ring)
  have hcubic : F (dobocKStep f W lam eta K x) ≤ F x + ⟪g, dobocKStep f W lam eta K x - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪H (dobocKStep f W lam eta K x - x), dobocKStep f W lam eta K x - x⟫_ℝ +
      (L / 6) * ‖dobocKStep f W lam eta K x - x‖ ^ 3 :=
    penaltyObj_cubic_upper_bound_of_isSymm (lam := lam) hWsymm hA1 hL x (dobocKStep f W lam eta K x)
  rw [hstep_diff, inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    ← hstep_diff] at hcubic
  linarith

/-- Gradient-norm step descent inequality for `dobocKStep` under `IsConsensusWeight G W`. -/
theorem penaltyObj_dobocKStep_le {n p : ℕ} [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hA1 : HasBoundedLocalHessians f m M) (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    (heta0 : 0 < eta) (heta1 : eta < 1 / penaltySmoothConst W M lam)
    (heta2 : eta < 2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
    (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) ≤
      penaltyObj f W lam x -
        ((2 * m * eta - penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          (2 * penaltySmoothConst W M lam)) * ‖gradient (penaltyObj f W lam) x‖ ^ 2 +
        (penaltySmoothConst W M lam ^ 3 * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          ‖gradient (penaltyObj f W lam) x‖ ^ 3 :=
  penaltyObj_dobocKStep_le_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1 hL
    heta0 heta1 heta2 x

/-- **Lemma 5 (one-step suboptimality inequality for `dobocKStep`)**, doubly stochastic form. -/
theorem dobocKStep_sub_min_le_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2)))) (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) - penaltyObj f W lam xStar ≤
      (1 - (2 * m ^ 2 * eta - m * penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          penaltySmoothConst W M lam) * (penaltyObj f W lam x - penaltyObj f W lam xStar) +
        (penaltySmoothConst W M lam ^ 3 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
            eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          (penaltyObj f W lam x - penaltyObj f W lam xStar) ^ (3 / 2 : ℝ) := by
  set F := penaltyObj f W lam; set a := penaltySmoothConst W M lam; set Δ := F x - F xStar
  have hm : 0 < m := hA1.m_pos; have ha : 0 < a := hA1.penaltySmoothConst_pos hWds hlam
  have hL_nn : 0 ≤ L := (hL 0).nonneg
  have heta1 : eta < 1 / a := (lt_min_iff.mp (lt_min_iff.mp heta).2).1
  have heta2 : eta < 2 * m / (a ^ 2 * (K : ℝ) ^ 2) := (lt_min_iff.mp (lt_min_iff.mp heta).2).2
  have hdesc := penaltyObj_dobocKStep_le_of_doublyStochastic hWsymm hWds hlam hK hA1 hL heta0 heta1
    heta2 x
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (hxStar (Set.mem_univ x))
  have hpl := two_mul_sub_le_norm_gradient_penaltyObj_sq hWsymm hWds hlam hA1 hxStar x
  have hsm := norm_gradient_penaltyObj_sq_le_two_mul_sub hWsymm hWds hlam hA1 hxStar x
  have hquad_pos : 0 < (2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / (2 * a) := by
    have hlt : eta * (a ^ 2 * (K : ℝ) ^ 2) < 2 * m := (lt_div_iff₀ (by positivity)).mp heta2
    exact div_pos (by nlinarith) (by positivity)
  have hlin_le : -(((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / (2 * a)) * ‖gradient F x‖ ^ 2) ≤
      -((2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a) * Δ := by
    have hmul := mul_le_mul_of_nonneg_left hpl hquad_pos.le
    have heq : ((2 * m * eta - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / (2 * a)) * (2 * m * Δ) =
        ((2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a) * Δ := by field_simp [ha.ne']
    linarith
  have hnorm_cube : ‖gradient F x‖ ^ 3 ≤ (2 * a) ^ (3 / 2 : ℝ) * Δ ^ (3 / 2 : ℝ) := by
    have hrpow : ‖gradient F x‖ ^ 3 = (‖gradient F x‖ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖gradient F x‖ 2, ← Real.rpow_natCast ‖gradient F x‖ 3,
        ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hrpow, ← Real.mul_rpow (by positivity) hΔ_nn]
    exact Real.rpow_le_rpow (sq_nonneg _) (by simpa only [mul_assoc] using hsm) (by norm_num)
  have hcub_le : (a ^ 3 * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) * ‖gradient F x‖ ^ 3 ≤
      (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
        Δ ^ (3 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hnorm_cube (by positivity)).trans_eq (by ring)
  linarith

/-- **Lemma 5 (one-step suboptimality inequality for `dobocKStep`)**, `IsConsensusWeight G W`. -/
theorem dobocKStep_sub_min_le {n p : ℕ} [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hA1 : HasBoundedLocalHessians f m M) (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2)))) (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) - penaltyObj f W lam xStar ≤
      (1 - (2 * m ^ 2 * eta - m * penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          penaltySmoothConst W M lam) * (penaltyObj f W lam x - penaltyObj f W lam xStar) +
        (penaltySmoothConst W M lam ^ 3 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
            eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          (penaltyObj f W lam x - penaltyObj f W lam xStar) ^ (3 / 2 : ℝ) :=
  dobocKStep_sub_min_le_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1 hL
    hxStar heta0 heta x

/-- **Lemma 5 (trajectory suboptimality inequality for `dobocKIter`)**, doubly stochastic form. -/
theorem dobocKIter_sub_min_le_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (x₀ : MultiAgentSpace n p) (k : ℕ) :
    penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar ≤
      (1 - (2 * m ^ 2 * eta - m * penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          penaltySmoothConst W M lam) *
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) +
        (penaltySmoothConst W M lam ^ 3 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
            eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) -
            penaltyObj f W lam xStar) ^ (3 / 2 : ℝ) := by
  rw [dobocKIter_succ]
  exact dobocKStep_sub_min_le_of_doublyStochastic hWsymm hWds hlam hK hA1 hL hxStar heta0 heta _

/-- **Lemma 5 (trajectory suboptimality inequality for `dobocKIter`)**, `IsConsensusWeight G W`. -/
theorem dobocKIter_sub_min_le {n p : ℕ} [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hA1 : HasBoundedLocalHessians f m M) (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (x₀ : MultiAgentSpace n p) (k : ℕ) :
    penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar ≤
      (1 - (2 * m ^ 2 * eta - m * penaltySmoothConst W M lam ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) /
          penaltySmoothConst W M lam) *
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) +
        (penaltySmoothConst W M lam ^ 3 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
            eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) -
            penaltyObj f W lam xStar) ^ (3 / 2 : ℝ) :=
  dobocKIter_sub_min_le_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1 hL
    hxStar heta0 heta x₀ k

end SpectralFilterAndStepDescent

/-! ### Contraction Rate and Global Linear Convergence of DOBOC-`K` -/

section LinearConvergenceTheorem

/-- State-dependent linear contraction rate parameter `β(delta)` for DOBOC-`K` at suboptimality
gap `delta = F(x) - F(x_*)`. -/
def dobocKLinearRate (m a eta : ℝ) (K : ℕ) (L delta : ℝ) : ℝ :=
  (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a -
    (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) * delta ^ (1 / 2 : ℝ)

/-- Curried definitional formula for `Optimization.dobocKLinearRate`. -/
theorem dobocKLinearRate_def (m a eta : ℝ) (K : ℕ) (L : ℝ) :
    dobocKLinearRate m a eta K L = fun delta ↦
      (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a -
        (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          delta ^ (1 / 2 : ℝ) := rfl

/-- Evaluation of `Optimization.dobocKLinearRate`. -/
@[simp, grind =]
theorem dobocKLinearRate_apply (m a eta : ℝ) (K : ℕ) (L delta : ℝ) :
    dobocKLinearRate m a eta K L delta =
      (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a -
        (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          delta ^ (1 / 2 : ℝ) := rfl

/-- Antitonicity of `dobocKLinearRate` in `delta ≥ 0`. -/
theorem dobocKLinearRate_le_of_le {m a eta L d₁ d₂ : ℝ} {K : ℕ}
    (hm : 0 < m) (ha : 0 < a) (heta : 0 ≤ eta) (hL : 0 ≤ L) (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    dobocKLinearRate m a eta K L d₂ ≤ dobocKLinearRate m a eta K L d₁ := by
  rw [dobocKLinearRate_apply, dobocKLinearRate_apply]
  have hpow : d₁ ^ (1 / 2 : ℝ) ≤ d₂ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hd₁ hd (by norm_num)
  have hc : 0 ≤ a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hpow hc]

/-- Upper bound `dobocKLinearRate m a eta K L delta < 1` under `0 < m ≤ a`, `1 ≤ K`, `0 ≤ L`,
`0 ≤ delta`, and `0 < eta < m / (a ^ 2 * K ^ 2)` (without assuming `m < a`). -/
theorem dobocKLinearRate_lt_one {m a eta L delta : ℝ} {K : ℕ} (hm : 0 < m) (hma : m ≤ a)
    (hK : 1 ≤ K) (hL : 0 ≤ L) (hdelta : 0 ≤ delta) (heta0 : 0 < eta)
    (heta : eta < m / (a ^ 2 * (K : ℝ) ^ 2)) : dobocKLinearRate m a eta K L delta < 1 := by
  have ha : 0 < a := hm.trans_le hma; have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have ht_lt : a * eta * (K : ℝ) < 1 := by
    have h1 : eta * (a ^ 2 * (K : ℝ) ^ 2) < m := (lt_div_iff₀ (by positivity)).mp heta
    have h2 : a * eta * (K : ℝ) < m / (a * (K : ℝ)) := by rw [lt_div_iff₀ (by positivity)]; linarith
    exact h2.trans_le ((div_le_one (by positivity)).mpr (by nlinarith))
  have hquad_lt : 2 * a * eta * (K : ℝ) - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2 < 1 := by
    have hsq : 0 < (1 - a * eta * (K : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht_lt)
    linarith [show (1 - a * eta * (K : ℝ)) ^ 2 =
      1 - (2 * a * eta * (K : ℝ) - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) by ring]
  have hlin_le : (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a ≤
      (m / a) * (2 * a * eta * (K : ℝ) - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) := by
    have hm_aK : m ≤ a * (K : ℝ) := by nlinarith
    have h2m := mul_le_mul_of_nonneg_left hm_aK (mul_nonneg (mul_nonneg zero_le_two hm.le) heta0.le)
    calc (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a
        ≤ (2 * m * a * eta * (K : ℝ) - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a :=
          div_le_div_of_nonneg_right (by linarith) ha.le
      _ = (m / a) * (2 * a * eta * (K : ℝ) - a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) := by ring
  have hlin_lt : (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a < 1 :=
    hlin_le.trans_lt ((mul_lt_mul_of_pos_left hquad_lt (div_pos hm ha)).trans_le
      (by simpa only [mul_one] using (div_le_one ha).mpr hma))
  have htail : 0 ≤ (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
      delta ^ (1 / 2 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hdelta _)
  rw [dobocKLinearRate_apply]; linarith

/-- Strict positivity `0 < dobocKLinearRate m a eta K L delta` under `0 < m ≤ a`,
`0 < eta < m / (a ^ 2 * K ^ 2)`, and
`a ^ 4 * (2 * a) ^ (3 / 2) * K ^ 3 * L * delta ^ (1 / 2) * eta ^ 2 < 6 * m ^ 5`. -/
theorem dobocKLinearRate_pos_of_mul_sq_lt {m a eta L delta : ℝ} {K : ℕ}
    (hm : 0 < m) (hma : m ≤ a) (heta0 : 0 < eta) (heta1 : eta < m / (a ^ 2 * (K : ℝ) ^ 2))
    (heta2 : a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L * delta ^ (1 / 2 : ℝ) * eta ^ 2 <
      6 * m ^ 5) : 0 < dobocKLinearRate m a eta K L delta := by
  have ha : 0 < a := hm.trans_le hma
  have hlin_lo : m ^ 2 * eta / a <
      (2 * m ^ 2 * eta - m * a ^ 2 * eta ^ 2 * (K : ℝ) ^ 2) / a := by
    have h1 : eta * (a ^ 2 * (K : ℝ) ^ 2) < m := by
      rcases eq_or_ne K 0 with rfl | hK
      · simp [hm]
      · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
        exact (lt_div_iff₀ (by positivity)).mp heta1
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hm heta0]) ha
  have hcub_lt : (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
      delta ^ (1 / 2 : ℝ) < m ^ 2 * eta / a := by
    have hdiv := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right heta2 heta0)
      (by positivity : 0 < 6 * m ^ 3 * a)
    have hlhs : a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L * delta ^ (1 / 2 : ℝ) *
        eta ^ 2 * eta / (6 * m ^ 3 * a) =
        (a ^ 3 * (2 * a) ^ (3 / 2 : ℝ) * eta ^ 3 * (K : ℝ) ^ 3 * L / (6 * m ^ 3)) *
          delta ^ (1 / 2 : ℝ) := by field_simp [hm.ne', ha.ne']
    have hrhs : 6 * m ^ 5 * eta / (6 * m ^ 3 * a) = m ^ 2 * eta / a := by
      field_simp [hm.ne', ha.ne']
    rwa [hlhs, hrhs] at hdiv
  rw [dobocKLinearRate_apply]; linarith

/-- Factorized one-step suboptimality inequality for `dobocKStep`, doubly stochastic form. -/
theorem dobocKStep_sub_min_le_one_sub_rate_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2)))) (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) - penaltyObj f W lam xStar ≤
      (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x - penaltyObj f W lam xStar)) *
        (penaltyObj f W lam x - penaltyObj f W lam xStar) := by
  set Δ := penaltyObj f W lam x - penaltyObj f W lam xStar
  have hstep := dobocKStep_sub_min_le_of_doublyStochastic hWsymm hWds hlam hK hA1 hL hxStar heta0
    heta x
  have hpow : Δ ^ (3 / 2 : ℝ) = Δ ^ (1 / 2 : ℝ) * Δ := by
    calc Δ ^ (3 / 2 : ℝ) = Δ ^ ((1 / 2 : ℝ) + 1) := by norm_num
      _ = Δ ^ (1 / 2 : ℝ) * Δ :=
          Real.rpow_add_one' (sub_nonneg.mpr (hxStar (Set.mem_univ x))) (by norm_num)
  refine hstep.trans_eq ?_; rw [dobocKLinearRate_apply, hpow]; ring

/-- Factorized one-step suboptimality inequality for `dobocKStep`, `IsConsensusWeight G W`. -/
theorem dobocKStep_sub_min_le_one_sub_rate {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2)))) (x : MultiAgentSpace n p) :
    penaltyObj f W lam (dobocKStep f W lam eta K x) - penaltyObj f W lam xStar ≤
      (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x - penaltyObj f W lam xStar)) *
        (penaltyObj f W lam x - penaltyObj f W lam xStar) :=
  dobocKStep_sub_min_le_one_sub_rate_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam
    hK hA1 hL hxStar heta0 heta x

/-- Factorized one-step suboptimality inequality along `dobocKIter`, doubly stochastic form. -/
theorem dobocKIter_sub_min_le_one_sub_rate_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (x₀ : MultiAgentSpace n p) (k : ℕ) :
    penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar ≤
      (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar)) *
        (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) := by
  rw [dobocKIter_succ]
  exact dobocKStep_sub_min_le_one_sub_rate_of_doublyStochastic hWsymm hWds hlam hK hA1 hL hxStar
    heta0 heta _

/-- Factorized one-step suboptimality inequality along `dobocKIter`, `IsConsensusWeight G W`. -/
theorem dobocKIter_sub_min_le_one_sub_rate {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (heta0 : 0 < eta) (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (x₀ : MultiAgentSpace n p) (k : ℕ) :
    penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar ≤
      (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar)) *
        (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) :=
  dobocKIter_sub_min_le_one_sub_rate_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam
    hK hA1 hL hxStar heta0 heta x₀ k

/-- **Theorem 2 (division-free global linear convergence of DOBOC-`K`)**, doubly stochastic form:
replaces the literal step-size quotient with
`a ^ 4 * (2 * a) ^ (3 / 2) * K ^ 3 * L * (F x₀ - F xStar) ^ (1 / 2) * eta ^ 2 < 6 * m ^ 5`,
covering `L = 0` and `x₀ = xStar` seamlessly. -/
theorem dobocKIter_linear_convergence_of_mul_sq_lt_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (x₀ : MultiAgentSpace n p) (heta0 : 0 < eta)
    (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (heta_m : eta < m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
    (heta_cub : penaltySmoothConst W M lam ^ 4 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
        (K : ℝ) ^ 3 * L * (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ^ (1 / 2 : ℝ) *
        eta ^ 2 < 6 * m ^ 5) :
    0 < dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ∧
      dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) < 1 ∧
      (∀ k : ℕ, dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) < 1) ∧
      (∀ k : ℕ, penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar ≤
          (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ^ k *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ∧
      Tendsto (fun k ↦ penaltyObj f W lam (dobocKIter f W lam eta K x₀ k)) atTop
        (𝓝 (penaltyObj f W lam xStar)) ∧
      Tendsto (dobocKIter f W lam eta K x₀) atTop (𝓝 xStar) := by
  set F := penaltyObj f W lam; set a := penaltySmoothConst W M lam
  set x := dobocKIter f W lam eta K x₀; set Δ : ℕ → ℝ := fun k ↦ F (x k) - F xStar
  set ε := dobocKLinearRate m a eta K L (Δ 0)
  set β : ℕ → ℝ := fun k ↦ dobocKLinearRate m a eta K L (Δ k)
  have hm : 0 < m := hA1.m_pos; have ha : 0 < a := hA1.penaltySmoothConst_pos hWds hlam
  have hma : m ≤ a := hA1.m_le_penaltySmoothConst hWds hlam; have hL0 : 0 ≤ L := (hL 0).nonneg
  have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ sub_nonneg.mpr (hxStar (Set.mem_univ (x k)))
  have hε_pos : 0 < ε := dobocKLinearRate_pos_of_mul_sq_lt hm hma heta0 heta_m heta_cub
  have hε_lt : ε < 1 := dobocKLinearRate_lt_one hm hma hK hL0 (hΔ_nn 0) heta0 heta_m
  have hβ_lt : ∀ k : ℕ, β k < 1 := fun k ↦
    dobocKLinearRate_lt_one hm hma hK hL0 (hΔ_nn k) heta0 heta_m
  have hrec : ∀ k : ℕ, Δ (k + 1) ≤ (1 - β k) * Δ k := fun k ↦
    dobocKIter_sub_min_le_one_sub_rate_of_doublyStochastic hWsymm hWds hlam hK hA1 hL hxStar
      heta0 heta x₀ k
  have hmono_traj : ∀ k : ℕ, Δ k ≤ Δ 0 ∧ Δ (k + 1) ≤ Δ k ∧ ε ≤ β k ∧ β k ≤ β (k + 1) := by
    intro k; induction k with
    | zero =>
      have h10 : Δ 1 ≤ Δ 0 :=
        (hrec 0).trans (mul_le_of_le_one_left (hΔ_nn 0) (by linarith [hε_pos]))
      exact ⟨le_rfl, h10, le_rfl, dobocKLinearRate_le_of_le hm ha heta0.le hL0 (hΔ_nn 1) h10⟩
    | succ k ih =>
      obtain ⟨hk0, hk_step, _, _⟩ := ih
      have hk1_0 : Δ (k + 1) ≤ Δ 0 := hk_step.trans hk0
      have hε_k1 : ε ≤ β (k + 1) := dobocKLinearRate_le_of_le hm ha heta0.le hL0 (hΔ_nn _) hk1_0
      have h_step : Δ (k + 2) ≤ Δ (k + 1) := (hrec (k + 1)).trans
        (mul_le_of_le_one_left (hΔ_nn (k + 1)) (by linarith [hε_pos.trans_le hε_k1]))
      exact ⟨hk1_0, h_step, hε_k1, dobocKLinearRate_le_of_le hm ha heta0.le hL0 (hΔ_nn _) h_step⟩
  have hdecay : ∀ k : ℕ, Δ k ≤ (1 - ε) ^ k * Δ 0 := by
    intro k; induction k with
    | zero => simp [Δ, x]
    | succ k ih =>
      have hεk : ε ≤ β k := (hmono_traj k).2.2.1
      calc Δ (k + 1) ≤ (1 - β k) * Δ k := hrec k
        _ ≤ (1 - ε) * Δ k := mul_le_mul_of_nonneg_right (by linarith) (hΔ_nn k)
        _ ≤ (1 - ε) * ((1 - ε) ^ k * Δ 0) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε_lt.le)
        _ = (1 - ε) ^ (k + 1) * Δ 0 := by rw [pow_succ', mul_assoc]
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := squeeze_zero hΔ_nn hdecay <| by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε_lt.le)
        (by linarith)).mul_const (Δ 0)
  have hF_tendsto : Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F xStar)) := by
    simpa only [Δ, sub_add_cancel, zero_add] using hΔ_tendsto.add_const (F xStar)
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := by
    have hgrad_star := (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar
    have hquad_norm : ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ (2 / m) * Δ k := fun k ↦ by
      have hlow := penaltyObj_ge_quad_lower hWsymm hWds hlam hA1 xStar (x k)
      rw [hgrad_star, inner_zero_left, add_zero] at hlow
      calc ‖x k - xStar‖ ^ 2 = (2 / m) * ((m / 2) * ‖x k - xStar‖ ^ 2) := by field_simp [hm.ne']
        _ ≤ (2 / m) * Δ k := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _) hquad_norm
      (by simpa only [mul_zero] using hΔ_tendsto.const_mul (2 / m))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
  exact ⟨hε_pos, hε_lt, fun k ↦ ⟨(hmono_traj k).2.2.1, (hmono_traj k).2.2.2, hβ_lt k⟩,
    hdecay, hF_tendsto, hx_tendsto⟩

/-- **Theorem 2 (division-free global linear convergence of DOBOC-`K`)**,
`IsConsensusWeight G W`. -/
theorem dobocKIter_linear_convergence_of_mul_sq_lt {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (x₀ : MultiAgentSpace n p) (heta0 : 0 < eta)
    (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (heta_m : eta < m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
    (heta_cub : penaltySmoothConst W M lam ^ 4 * (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) *
        (K : ℝ) ^ 3 * L * (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ^ (1 / 2 : ℝ) *
        eta ^ 2 < 6 * m ^ 5) :
    0 < dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ∧
      dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) < 1 ∧
      (∀ k : ℕ, dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) < 1) ∧
      (∀ k : ℕ, penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar ≤
          (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ^ k *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ∧
      Tendsto (fun k ↦ penaltyObj f W lam (dobocKIter f W lam eta K x₀ k)) atTop
        (𝓝 (penaltyObj f W lam xStar)) ∧
      Tendsto (dobocKIter f W lam eta K x₀) atTop (𝓝 xStar) :=
  dobocKIter_linear_convergence_of_mul_sq_lt_of_doublyStochastic hGW.isSymm
    hGW.mem_doublyStochastic hlam hK hA1 hL hxStar x₀ heta0 heta heta_m heta_cub

/-- **Theorem 2 (repaired guarded-quotient global linear convergence of DOBOC-`K`)**, doubly
stochastic form: uses `(2 * a) ^ (3 / 2)` and guards division by zero with `0 < L`, `x₀ ≠ xStar`. -/
theorem dobocKIter_linear_convergence_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ}
    {K : ℕ} (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (hL_pos : 0 < L)
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    {x₀ : MultiAgentSpace n p} (hx₀ : x₀ ≠ xStar) (heta0 : 0 < eta)
    (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (heta2 : eta < min (m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
      (((6 * m ^ 5) / (penaltySmoothConst W M lam ^ 4 *
        (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
        (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ))) :
    0 < dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ∧
      dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) < 1 ∧
      (∀ k : ℕ, dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) < 1) ∧
      (∀ k : ℕ, penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar ≤
          (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ^ k *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ∧
      Tendsto (fun k ↦ penaltyObj f W lam (dobocKIter f W lam eta K x₀ k)) atTop
        (𝓝 (penaltyObj f W lam xStar)) ∧
      Tendsto (dobocKIter f W lam eta K x₀) atTop (𝓝 xStar) := by
  set F := penaltyObj f W lam; set a := penaltySmoothConst W M lam
  have hm : 0 < m := hA1.m_pos; have ha : 0 < a := hA1.penaltySmoothConst_pos hWds hlam
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hΔ₀_pos : 0 < F x₀ - F xStar := by
    have hlow := penaltyObj_ge_quad_lower hWsymm hWds hlam hA1 xStar x₀
    rw [(isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar,
      inner_zero_left, add_zero] at hlow
    have hnp : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    have hm_pos : 0 < (m / 2) * ‖x₀ - xStar‖ ^ 2 := by positivity
    linarith
  set denom := a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L * (F x₀ - F xStar) ^ (1 / 2 : ℝ)
  have hdenom_pos : 0 < denom := by
    have hr1 : 0 < (2 * a) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hr2 : 0 < (F x₀ - F xStar) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hΔ₀_pos _
    dsimp only [denom]; positivity
  have heta_cub : denom * eta ^ 2 < 6 * m ^ 5 := by
    have hsq_eq : (((6 * m ^ 5) / denom) ^ (1 / 2 : ℝ)) ^ 2 = 6 * m ^ 5 / denom := by
      rw [← Real.rpow_natCast (((6 * m ^ 5) / denom) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (div_nonneg (by positivity) hdenom_pos.le)]; norm_num
    have heta_sq : eta ^ 2 < 6 * m ^ 5 / denom :=
      (pow_lt_pow_left₀ (lt_min_iff.mp heta2).2 heta0.le (by norm_num : 2 ≠ 0)).trans_eq hsq_eq
    have hmul := mul_lt_mul_of_pos_left heta_sq hdenom_pos
    rwa [mul_div_cancel₀ _ hdenom_pos.ne'] at hmul
  exact dobocKIter_linear_convergence_of_mul_sq_lt_of_doublyStochastic hWsymm hWds hlam hK hA1 hL
    hxStar x₀ heta0 heta (lt_min_iff.mp heta2).1 heta_cub

/-- **Theorem 2 (repaired guarded-quotient global linear convergence of DOBOC-`K`)**,
`IsConsensusWeight G W`. -/
theorem dobocKIter_linear_convergence {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {K : ℕ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hK : 1 ≤ K) (hA1 : HasBoundedLocalHessians f m M)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (hL_pos : 0 < L)
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    {x₀ : MultiAgentSpace n p} (hx₀ : x₀ ≠ xStar) (heta0 : 0 < eta)
    (heta : eta < min 1 (min (1 / penaltySmoothConst W M lam)
      (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))))
    (heta2 : eta < min (m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
      (((6 * m ^ 5) / (penaltySmoothConst W M lam ^ 4 *
        (2 * penaltySmoothConst W M lam) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
        (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ))) :
    0 < dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ∧
      dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
          (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) < 1 ∧
      (∀ k : ℕ, dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) ≤
          dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ (k + 1)) - penaltyObj f W lam xStar) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar) < 1) ∧
      (∀ k : ℕ, penaltyObj f W lam (dobocKIter f W lam eta K x₀ k) - penaltyObj f W lam xStar ≤
          (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ^ k *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) ∧
      Tendsto (fun k ↦ penaltyObj f W lam (dobocKIter f W lam eta K x₀ k)) atTop
        (𝓝 (penaltyObj f W lam xStar)) ∧
      Tendsto (dobocKIter f W lam eta K x₀) atTop (𝓝 xStar) :=
  dobocKIter_linear_convergence_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam hK hA1
    hL hL_pos hxStar hx₀ heta0 heta heta2

end LinearConvergenceTheorem

/-! ### Erratum 5 Disproofs and Multi-Agent Sparse Non-Quadratic Joint Witness -/

section ErrataDisproofsAndWitnesses

private def vec1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private def oscCost (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  c * (y 0) ^ 2 + (1 / 4 : ℝ) * (1 - Real.cos (2 * y 0))
private def oscPhi (c t : ℝ) : ℝ := c * t ^ 2 + (1 / 4 : ℝ) * (1 - Real.cos (2 * t))
private def oscPhi' (c t : ℝ) : ℝ := (2 * c) * t + (1 / 2 : ℝ) * Real.sin (2 * t)
private def oscPhi'' (c t : ℝ) : ℝ := 2 * c + Real.cos (2 * t)

private lemma oscPhi_deriv (c : ℝ) : ∀ t, HasDerivAt (oscPhi c) (oscPhi' c t) t := fun t ↦ by
  have h1 := (((hasDerivAt_id' t).pow 2).const_mul c).congr_deriv (by ring : c * (2 * t ^ 1 * 1) =
    (2 * c) * t)
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)
  exact h1.add (((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul (1 / 4 : ℝ) |>.congr_deriv
    (by ring))

private lemma oscPhi'_deriv (c : ℝ) : ∀ t, HasDerivAt (oscPhi' c) (oscPhi'' c t) t := fun t ↦ by
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * c) * s) (2 * c) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * c)
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)
  exact h1.add ((hs.const_mul (1 / 2 : ℝ)).congr_deriv (by ring))

private lemma oscPhi_contDiff (c : ℝ) : ContDiff ℝ 2 (oscPhi c) :=
  (contDiff_const.mul (contDiff_id.pow 2)).add
    (contDiff_const.mul
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))

private lemma gradient_oscCost (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (oscCost c) y = vec1 (oscPhi' c (y 0)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfd : HasFDerivAt (oscCost c) (innerSL ℝ (vec1 (oscPhi' c (y 0)))) y := by
    refine ((oscPhi_deriv c (y 0)).comp_hasFDerivAt y p0.hasFDerivAt).congr_fderiv ?_
    ext v; simp [p0, vec1, PiLp.inner_apply, PiLp.proj_apply]; ring
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma hessianOperator_oscCost (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.hessianOperator (oscCost c) y =
      oscPhi'' c (y 0) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  rw [← TauCeti.fderiv_gradient, show gradient (oscCost c) = fun z ↦ oscPhi' c (z 0) • vec1 1 from
    funext fun z ↦ (gradient_oscCost c z).trans (by ext i; simp [vec1])]
  have hvec := ((oscPhi'_deriv c (y 0)).comp_hasFDerivAt y p0.hasFDerivAt).smul_const (vec1 1)
  refine hvec.fderiv.trans ?_
  ext v i
  rw [Fin.eq_zero i, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
    one_apply_eq_self, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change (oscPhi'' c (y 0) * v 0) * 1 = oscPhi'' c (y 0) * v 0; ring

private lemma oscCost_gradient_zero (c : ℝ) : gradient (oscCost c) 0 = 0 := by
  rw [gradient_oscCost]; ext i; simp [vec1, oscPhi']

private lemma hasBoundedLocalHessians_osc {n : ℕ} {c : Fin n → ℝ} {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hc : ∀ i, m + 1 ≤ 2 * c i ∧ 2 * c i ≤ M - 1) :
    HasBoundedLocalHessians (fun i ↦ oscCost (c i)) m M := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine HasBoundedLocalHessians.of_inner_bounds hm hmM
    (fun i ↦ (oscPhi_contDiff (c i)).comp p0.contDiff) fun i y v ↦ ?_
  rw [hessianOperator_oscCost, smul_apply, one_apply_eq_self, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hcos : -1 ≤ Real.cos (2 * y 0) ∧ Real.cos (2 * y 0) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hci := hc i; dsimp only [oscPhi'']
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)⟩

private lemma hasLipschitzHessian_osc {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    TauCeti.HasLipschitzHessian 2 (oscCost (c i)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcd : ContDiff ℝ 2 (oscCost (c i)) := (oscPhi_contDiff (c i)).comp p0.contDiff
  rw [hasLipschitzHessian_iff_of_contDiff hcd (by norm_num)]
  intro x y
  rw [hessianOperator_oscCost, hessianOperator_oscCost, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show ‖(1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ = 1 from
      ContinuousLinearMap.norm_id, mul_one,
    show oscPhi'' (c i) (x 0) - oscPhi'' (c i) (y 0) = Real.cos (2 * x 0) - Real.cos (2 * y 0) by
      simp [oscPhi'']]
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  calc |Real.cos (2 * x 0) - Real.cos (2 * y 0)| ≤ |2 * x 0 - 2 * y 0| :=
        Real.abs_cos_sub_cos_le _ _
    _ = 2 * |x 0 - y 0| := by rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 2 * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord (by norm_num)

private lemma rpow_eq_of_nat_pow {b c : ℝ} {p q : ℕ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : q ≠ 0)
    (h : c ^ q = b ^ p) : b ^ ((p : ℝ) / (q : ℝ)) = c := by
  have hp : b ^ (p : ℝ) = c ^ q := by rw [Real.rpow_natCast, h]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  calc b ^ ((p : ℝ) / (q : ℝ)) = (b ^ (p : ℝ)) ^ (1 / (q : ℝ)) := by
          rw [← Real.rpow_mul hb, show (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) by ring]
    _ = (c ^ q) ^ (1 / (q : ℝ)) := by rw [hp]
    _ = c := by rw [← Real.rpow_natCast c q, ← Real.rpow_mul hc, mul_one_div_cancel hq',
        Real.rpow_one]

/-- **Erratum 5a (compiling disproof of the `(2 * a) ^ (2 / 3)` misprint in Theorem 2)**:
on `⊤ : SimpleGraph (Fin 2)` with `W = [[1/2, 1/2], [1/2, 1/2]]`, `lam = 1`, non-quadratic `C²`
costs `f _ y = 15 * (y 0) ^ 2 + (1 / 4) * (1 - cos (2 * y 0))` (`m = 29, M = 31, a = 32, L = 2`),
`K = 1`, `xStar = 0`, `x₀ = (100000, 100000)`, and `eta = 1 / 1000`, all hypotheses of Theorem 2
with `(2 * a) ^ (2 / 3)` hold, yet `dobocKLinearRate m a eta K L (F x₀ - F xStar) < 0` and
`F x₀ - F xStar < (1 - ε) * (F x₀ - F xStar)`. -/
theorem exists_dobocKLinearRate_neg_of_two_thirds_exponent :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (lam m M L eta : ℝ)
      (K : ℕ) (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (xStar x₀ : MultiAgentSpace 2 1),
      IsConsensusWeight G W ∧ 0 < lam ∧ 1 ≤ K ∧ HasBoundedLocalHessians f m M ∧
        (∀ i, TauCeti.HasLipschitzHessian L (f i)) ∧ 0 < L ∧
        IsMinOn (penaltyObj f W lam) Set.univ xStar ∧ x₀ ≠ xStar ∧ 0 < eta ∧
        eta < min 1 (min (1 / penaltySmoothConst W M lam)
          (2 * m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))) ∧
        eta < min (m / (penaltySmoothConst W M lam ^ 2 * (K : ℝ) ^ 2))
          (((6 * m ^ 5) / (penaltySmoothConst W M lam ^ 4 *
            (2 * penaltySmoothConst W M lam) ^ (2 / 3 : ℝ) * (K : ℝ) ^ 3 * L *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) ∧
        dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) < 0 ∧
        penaltyObj f W lam x₀ - penaltyObj f W lam xStar <
          (1 - dobocKLinearRate m (penaltySmoothConst W M lam) eta K L
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar)) *
            (penaltyObj f W lam x₀ - penaltyObj f W lam xStar) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let c : Fin 2 → ℝ := fun _ ↦ 15
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i ↦ oscCost (c i)
  let x₀ : MultiAgentSpace 2 1 := WithLp.toLp 2 fun _ ↦ vec1 100000
  let xStar : MultiAgentSpace 2 1 := 0
  let m : ℝ := 29; let M : ℝ := 31; let L : ℝ := 2; let eta : ℝ := 1 / 1000
  have hGW : IsConsensusWeight G W := by
    rw [isConsensusWeight_iff]
    refine ⟨by ext i j; simp [W], ?_, fun _ ↦ by norm_num [W], fun i j hij ↦
      ⟨fun h0 ↦ absurd h0 (by norm_num [W]),
       fun hnot ↦ absurd ((SimpleGraph.mem_neighborSet G i j).mpr hij.symm) hnot⟩⟩
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by norm_num [W], fun i ↦ by fin_cases i <;> norm_num [W, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num [W, Fin.sum_univ_two]⟩
  have hA1 : HasBoundedLocalHessians f m M :=
    hasBoundedLocalHessians_osc (by norm_num) (by norm_num) fun _ ↦ by norm_num [c, m, M]
  have hL : ∀ i, TauCeti.HasLipschitzHessian L (f i) := fun i ↦ hasLipschitzHessian_osc c i
  have hmin : IsMinOn (penaltyObj f W 1) Set.univ xStar := by
    rw [isMinOn_penaltyObj_iff_gradient_eq_zero hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1]
    ext i j
    rw [gradient_penaltyObj_apply hGW.isSymm 1
      (fun l ↦ (hA1.contDiff l).differentiable (by norm_num) (xStar l)) i]
    have hgrad_f : gradient (f i) 0 = 0 := oscCost_gradient_zero (c i)
    simp [xStar, hgrad_f]
  have hx₀_ne : x₀ ≠ xStar := fun heq ↦ by
    have h0 : x₀ 0 0 = xStar 0 0 := congrArg (fun v : MultiAgentSpace 2 1 ↦ v 0 0) heq
    norm_num [x₀, xStar, vec1] at h0
  have hwmin : minDiagWeight W = 1 / 2 := le_antisymm (minDiagWeight_le W 0)
    (le_minDiagWeight_iff.mpr fun i ↦ by fin_cases i <;> norm_num [W])
  have ha_eq : penaltySmoothConst W M 1 = 32 := by
    rw [penaltySmoothConst_apply, hwmin]; norm_num [M]
  have h2a_23 : (2 * penaltySmoothConst W M 1) ^ (2 / 3 : ℝ) = 16 := by
    rw [ha_eq]; exact rpow_eq_of_nat_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2a_32 : (2 * penaltySmoothConst W M 1) ^ (3 / 2 : ℝ) = 512 := by
    rw [ha_eq]; exact rpow_eq_of_nat_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hFx0 : penaltyObj f W 1 x₀ - penaltyObj f W 1 xStar =
      300000000000 + (1 / 2 : ℝ) * (1 - Real.cos 200000) := by
    have hstar0 : penaltyObj f W 1 xStar = 0 := by
      have hcons : xStar = WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
        ext i j; simp [xStar]
      rw [hcons, penaltyObj_const_of_mem_doublyStochastic f hGW.mem_doublyStochastic 1 0,
        consensusObj_apply, Fin.sum_univ_two]; simp [f, oscCost]
    have hx0_val : penaltyObj f W 1 x₀ = 300000000000 + (1 / 2 : ℝ) * (1 - Real.cos 200000) := by
      rw [show x₀ = WithLp.toLp 2 fun _ : Fin 2 ↦ vec1 100000 from rfl,
        penaltyObj_const_of_mem_doublyStochastic f hGW.mem_doublyStochastic 1 (vec1 100000),
        consensusObj_apply, Fin.sum_univ_two]
      simp only [f, oscCost, c, vec1]; norm_num; ring
    rw [hstar0, hx0_val, sub_zero]
  set Δ := penaltyObj f W 1 x₀ - penaltyObj f W 1 xStar
  have hΔ_lo : (300000000000 : ℝ) ≤ Δ := by
    have := Real.cos_le_one (200000 : ℝ); rw [hFx0]; linarith
  have hΔ_hi : Δ ≤ 300000000001 := by
    have := Real.neg_one_le_cos (200000 : ℝ); rw [hFx0]; linarith
  have hΔ_sqrt_lo : (547722 : ℝ) ≤ Δ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have hΔ_sqrt_hi : Δ ^ (1 / 2 : ℝ) ≤ 547723 := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have heta1 : eta < min 1 (min (1 / penaltySmoothConst W M 1)
      (2 * m / (penaltySmoothConst W M 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2))) := by
    rw [ha_eq]; norm_num [eta, m]
  have heta2 : eta < min (m / (penaltySmoothConst W M 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2))
      (((6 * m ^ 5) / (penaltySmoothConst W M 1 ^ 4 *
        (2 * penaltySmoothConst W M 1) ^ (2 / 3 : ℝ) * ((1 : ℕ) : ℝ) ^ 3 * L *
        Δ ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) := by
    rw [lt_min_iff]; refine ⟨by rw [ha_eq]; norm_num [eta, m], ?_⟩; rw [h2a_23, ha_eq]
    have hd_pos : 0 < Δ ^ (1 / 2 : ℝ) := by linarith
    have hbd : (6 * m ^ 5) / (32 ^ 4 * 16 * ((1 : ℕ) : ℝ) ^ 3 * L * (547723 : ℝ)) ≤
        (6 * m ^ 5) / (32 ^ 4 * 16 * ((1 : ℕ) : ℝ) ^ 3 * L * Δ ^ (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num [m])
        (by positivity : 0 < (32 : ℝ) ^ 4 * 16 * ((1 : ℕ) : ℝ) ^ 3 * L * Δ ^ (1 / 2 : ℝ))
        (mul_le_mul_of_nonneg_left hΔ_sqrt_hi (by norm_num [L]))
    have heta_num : eta ^ 2 <
        (6 * m ^ 5) / (32 ^ 4 * 16 * ((1 : ℕ) : ℝ) ^ 3 * L * (547723 : ℝ)) := by
      norm_num [eta, m, L]
    rw [← Real.sqrt_eq_rpow]; exact (Real.lt_sqrt (by norm_num [eta])).mpr (heta_num.trans_le hbd)
  have hrate_neg : dobocKLinearRate m (penaltySmoothConst W M 1) eta 1 L Δ < 0 := by
    rw [dobocKLinearRate_apply, h2a_32, ha_eq]
    have hmul := mul_le_mul_of_nonneg_left hΔ_sqrt_lo
      (by positivity : 0 ≤ (32 : ℝ) ^ 3 * 512 * eta ^ 3 * ((1 : ℕ) : ℝ) ^ 3 * L / (6 * m ^ 3))
    have hnum : (2 * m ^ 2 * eta - m * 32 ^ 2 * eta ^ 2 * ((1 : ℕ) : ℝ) ^ 2) / 32 <
        (32 ^ 3 * 512 * eta ^ 3 * ((1 : ℕ) : ℝ) ^ 3 * L / (6 * m ^ 3)) * 547722 := by
      norm_num [eta, m, L]
    linarith
  exact ⟨G, W, 1, m, M, L, eta, 1, f, xStar, x₀, hGW, zero_lt_one, le_rfl, hA1, hL,
    by norm_num [L], hmin, hx₀_ne, by norm_num [eta], heta1, heta2, hrate_neg,
    lt_mul_of_one_lt_left (by linarith) (by linarith)⟩

/-- **Erratum 5b (totalized division-by-zero when `L = 0` or `F x₀ = F xStar`)**:
the unguarded literal step-size quotient in Theorem 2 evaluates to `0` when `L = 0` or
`F x₀ = F xStar`, admitting no `0 < eta`. -/
theorem dobocKStepBound_eq_zero_and_not_exists_pos_of_degenerate
    {m a L fx₀ fxStar : ℝ} {K : ℕ} (hdeg : L = 0 ∨ fx₀ = fxStar) :
    ((6 * m ^ 5) / (a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
        (fx₀ - fxStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) = 0 ∧
      ¬ ∃ eta : ℝ, 0 < eta ∧
        eta < min (m / (a ^ 2 * (K : ℝ) ^ 2))
          (((6 * m ^ 5) / (a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
            (fx₀ - fxStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) := by
  have hden : a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
      (fx₀ - fxStar) ^ (1 / 2 : ℝ) = 0 := by rcases hdeg with rfl | hfx <;> simp [*]
  have hval : ((6 * m ^ 5) / (a ^ 4 * (2 * a) ^ (3 / 2 : ℝ) * (K : ℝ) ^ 3 * L *
      (fx₀ - fxStar) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) = 0 := by
    rw [hden, div_zero, Real.zero_rpow (by norm_num)]
  refine ⟨hval, ?_⟩
  rintro ⟨eta, heta0, heta_min⟩
  have hlt := (lt_min_iff.mp heta_min).2; rw [hval] at hlt; exact not_lt_of_gt heta0 hlt

private def path3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.mk (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    ⟨by intro i j h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    ⟨by intro i h; fin_cases i <;> simp at h⟩

private def path3Weight : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 2 / 3 else if j = 1 then 1 / 3 else 0)
  else if i = 1 then (1 / 3 : ℝ)
  else (if j = 2 then 2 / 3 else if j = 1 then 1 / 3 else 0)

/-- **Non-degenerate three-agent sparse non-quadratic joint witness**:
on the connected 3-agent path graph `0 — 1 — 2` (`G ≠ ⊤`, `G ≠ ⊥`, `W 0 2 = 0`), with
`W = [[2/3, 1/3, 0], [1/3, 1/3, 1/3], [0, 1/3, 2/3]]`, `lam = 4 / 3`, heterogeneous non-quadratic
`C²` costs (`m = 4, M = 7, a = 8, L = 2 > 0`), `K = 2`, off-consensus `x₀ ≠ 0`, and
`eta = 1 / 10000`, all hypotheses of Lemma 5 and Theorem 2 hold jointly. -/
theorem linearConvergence_threeAgent_sparse_witness :
    ∃ (G : SimpleGraph (Fin 3)) (W : Matrix (Fin 3) (Fin 3) ℝ)
      (f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : MultiAgentSpace 3 1),
      G ≠ ⊤ ∧ G ≠ ⊥ ∧ W 0 2 = 0 ∧ IsConsensusWeight G W ∧
        HasBoundedLocalHessians f 4 7 ∧
        (∀ i, TauCeti.HasLipschitzHessian 2 (f i)) ∧
        IsMinOn (penaltyObj f W (4 / 3)) Set.univ (0 : MultiAgentSpace 3 1) ∧ x₀ ≠ 0 ∧
        minDiagWeight W = 1 / 3 ∧ penaltySmoothConst W 7 (4 / 3) = 8 ∧
        (1 / 10000 : ℝ) < min 1 (min (1 / penaltySmoothConst W 7 (4 / 3))
          (2 * 4 / (penaltySmoothConst W 7 (4 / 3) ^ 2 * ((2 : ℕ) : ℝ) ^ 2))) ∧
        (1 / 10000 : ℝ) < min (4 / (penaltySmoothConst W 7 (4 / 3) ^ 2 * ((2 : ℕ) : ℝ) ^ 2))
          (((6 * (4 : ℝ) ^ 5) / (penaltySmoothConst W 7 (4 / 3) ^ 4 *
            (2 * penaltySmoothConst W 7 (4 / 3)) ^ (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) ^ 3 * 2 *
            (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) ^ (1 / 2 : ℝ))) ^
              (1 / 2 : ℝ)) ∧
        (0 < dobocKLinearRate 4 (penaltySmoothConst W 7 (4 / 3)) (1 / 10000) 2 2
            (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) ∧
          dobocKLinearRate 4 (penaltySmoothConst W 7 (4 / 3)) (1 / 10000) 2 2
            (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) < 1) ∧
        (∀ k : ℕ,
          penaltyObj f W (4 / 3) (dobocKIter f W (4 / 3) (1 / 10000) 2 x₀ k) -
              penaltyObj f W (4 / 3) 0 ≤
            (1 - dobocKLinearRate 4 (penaltySmoothConst W 7 (4 / 3)) (1 / 10000) 2 2
              (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0)) ^ k *
              (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0)) ∧
        Tendsto (dobocKIter f W (4 / 3) (1 / 10000) 2 x₀) atTop (𝓝 0) := by
  classical
  let G := path3Graph; let W := path3Weight
  let c : Fin 3 → ℝ := fun i ↦ if i = 1 then 3 else 5 / 2
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i ↦ oscCost (c i)
  let x₀ : MultiAgentSpace 3 1 := WithLp.toLp 2 fun i ↦ vec1 (if i = 0 then 1 else 0)
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ by
    have hadj : G.Adj 0 2 := by rw [htop]; decide
    simp [G, path3Graph] at hadj
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj 0 1 := by simp [G, path3Graph]
    rw [hbot] at hadj; simp at hadj
  have hGW : IsConsensusWeight G W := by
    rw [isConsensusWeight_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, path3Weight], ?_,
      fun i ↦ by fin_cases i <;> norm_num [W, path3Weight], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [G, W, path3Graph, path3Weight] at hij ⊢⟩
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W, path3Weight],
      fun i ↦ by fin_cases i <;> norm_num [W, path3Weight, Fin.sum_univ_three],
      fun j ↦ by fin_cases j <;> norm_num [W, path3Weight, Fin.sum_univ_three]⟩
  have hA1 : HasBoundedLocalHessians f 4 7 :=
    hasBoundedLocalHessians_osc (by norm_num) (by norm_num) fun i ↦ by fin_cases i <;> norm_num [c]
  have hL_lip : ∀ i, TauCeti.HasLipschitzHessian 2 (f i) := fun i ↦ hasLipschitzHessian_osc c i
  have hmin : IsMinOn (penaltyObj f W (4 / 3)) Set.univ (0 : MultiAgentSpace 3 1) := by
    rw [isMinOn_penaltyObj_iff_gradient_eq_zero hGW.isSymm hGW.mem_doublyStochastic (by norm_num)
      hA1]
    ext i j
    rw [gradient_penaltyObj_apply hGW.isSymm (4 / 3)
      (fun l ↦ (hA1.contDiff l).differentiable (by norm_num) ((0 : MultiAgentSpace 3 1) l)) i]
    have hgrad_f : gradient (f i) 0 = 0 := oscCost_gradient_zero (c i)
    simp [hgrad_f]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : MultiAgentSpace 3 1 ↦ v 0 0) h0; norm_num [x₀, vec1] at h00
  have hwmin : minDiagWeight W = 1 / 3 :=
    le_antisymm ((minDiagWeight_le W 1).trans_eq (by norm_num [W, path3Weight]))
      (le_minDiagWeight_iff.mpr fun i ↦ by fin_cases i <;> norm_num [W, path3Weight])
  have ha_eq : penaltySmoothConst W 7 (4 / 3) = 8 := by
    rw [penaltySmoothConst_apply, hwmin]; norm_num
  have h2a_32 : (2 * penaltySmoothConst W 7 (4 / 3)) ^ (3 / 2 : ℝ) = 64 := by
    rw [ha_eq]; exact rpow_eq_of_nat_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heta1 : (1 / 10000 : ℝ) < min 1 (min (1 / penaltySmoothConst W 7 (4 / 3))
      (2 * 4 / (penaltySmoothConst W 7 (4 / 3) ^ 2 * ((2 : ℕ) : ℝ) ^ 2))) := by rw [ha_eq]; norm_num
  have hF0 : penaltyObj f W (4 / 3) 0 = 0 := by
    have hcons : (0 : MultiAgentSpace 3 1) =
        WithLp.toLp 2 fun _ : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by ext i j; simp
    rw [hcons, penaltyObj_const_of_mem_doublyStochastic f hGW.mem_doublyStochastic (4 / 3) 0,
      consensusObj_apply, Fin.sum_univ_three]; simp [f, oscCost]
  have hFx0_ub : penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0 ≤ 4 := by
    rw [hF0, sub_zero, penaltyObj_def, networkCost_def, Fin.sum_univ_three]
    have hx0_eval : x₀ 0 0 = 1 ∧ x₀ 1 0 = 0 ∧ x₀ 2 0 = 0 := ⟨rfl, rfl, rfl⟩
    have hpen_eq : ⟪(1 - consensusMix W) x₀, x₀⟫_ℝ = 1 / 3 := by
      rw [inner_one_sub_consensusMix_eq_half_sum hGW.isSymm hGW.mem_doublyStochastic x₀,
        Fin.sum_univ_three]
      simp only [Fin.sum_univ_three]
      have hnorm : ∀ i j : Fin 3, ‖x₀ i - x₀ j‖ ^ 2 = (x₀ i 0 - x₀ j 0) ^ 2 := fun i j ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm, hx0_eval.1, hx0_eval.2.1, hx0_eval.2.2]; norm_num [W, path3Weight]
    have hf0 : f 0 (x₀ 0) = 5 / 2 + (1 / 4 : ℝ) * (1 - Real.cos 2) := by
      simp [f, oscCost, c, hx0_eval.1]
    have hf1 : f 1 (x₀ 1) = 0 := by simp [f, oscCost, hx0_eval.2.1]
    have hf2 : f 2 (x₀ 2) = 0 := by simp [f, oscCost, hx0_eval.2.2]
    rw [hf0, hf1, hf2, hpen_eq]; linarith [Real.neg_one_le_cos 2]
  have heta2 : (1 / 10000 : ℝ) < min (4 / (penaltySmoothConst W 7 (4 / 3) ^ 2 * ((2 : ℕ) : ℝ) ^ 2))
      (((6 * (4 : ℝ) ^ 5) / (penaltySmoothConst W 7 (4 / 3) ^ 4 *
        (2 * penaltySmoothConst W 7 (4 / 3)) ^ (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) ^ 3 * 2 *
        (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) := by
    rw [lt_min_iff]; refine ⟨by rw [ha_eq]; norm_num, ?_⟩; rw [h2a_32, ha_eq]
    have hΔ_pos : 0 < penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0 := by
      have hlam_pos : (0 : ℝ) < 4 / 3 := by norm_num
      have hlow := penaltyObj_ge_quad_lower hGW.isSymm hGW.mem_doublyStochastic hlam_pos hA1 0 x₀
      rw [(isMinOn_penaltyObj_iff_gradient_eq_zero hGW.isSymm hGW.mem_doublyStochastic
        hlam_pos hA1).mp hmin, inner_zero_left, add_zero] at hlow
      have hnp : 0 < ‖x₀ - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne)
      have hm0 : 0 < ((4 : ℝ) / 2) * ‖x₀ - 0‖ ^ 2 := by positivity
      linarith
    have hsqrt_le : (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) ^ (1 / 2 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ^ ((1 : ℕ) / (2 : ℕ) : ℝ) = 2 := rpow_eq_of_nat_pow (b := (4 : ℝ))
        (c := 2) (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact (Real.rpow_le_rpow hΔ_pos.le hFx0_ub (by norm_num)).trans_eq (by simpa using h4)
    have hbd : (6 * (4 : ℝ) ^ 5) / (8 ^ 4 * 64 * ((2 : ℕ) : ℝ) ^ 3 * 2 * 2) ≤
        (6 * (4 : ℝ) ^ 5) / (8 ^ 4 * 64 * ((2 : ℕ) : ℝ) ^ 3 * 2 *
          (penaltyObj f W (4 / 3) x₀ - penaltyObj f W (4 / 3) 0) ^ (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (by norm_num)).mpr ((by norm_num : (1 / 10000 : ℝ) ^ 2 <
      (6 * (4 : ℝ) ^ 5) / (8 ^ 4 * 64 * ((2 : ℕ) : ℝ) ^ 3 * 2 * 2)).trans_le hbd)
  have hconv := dobocKIter_linear_convergence hGW (by norm_num) (by norm_num) hA1 hL_lip
    (by norm_num) hmin hx₀_ne (by norm_num) heta1 heta2
  exact ⟨G, W, f, x₀, hG_ne_top, hG_ne_bot, by norm_num [W, path3Weight], hGW, hA1, hL_lip, hmin,
    hx₀_ne, hwmin, ha_eq, heta1, heta2, ⟨hconv.1, hconv.2.1⟩, hconv.2.2.2.1, hconv.2.2.2.2.2⟩

end ErrataDisproofsAndWitnesses
end Optimization
end Papers.arxiv_2409_12392
end
