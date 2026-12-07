module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v2),
   https://arxiv.org/abs/2411.02694v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.DiscreteTime
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity

/-!
# Barrier Penalties, Smoothness Regularization, SVD Truncation, and Baseline Elimination

This module formalizes the structural regularizers, low-rank singular-value truncation, and
one-dimensional baseline-elimination root-finding procedures for discrete-time point processes with
event time uncertainty from Section 4.4, Section 6.1–6.2, and Appendix D.1 of Cheng, Gong, and Xie,
*"Point processes with event time uncertainty"* (`arXiv:2411.02694v2`).

## Main declarations

* **Lower-bound barrier penalties**: `logBarrier`, `logBarrierDeriv`, `hasDerivAt_logBarrier`,
  `quadBarrier`, `quadBarrierDeriv`, `truncatedQuadBarrier`, `truncatedQuadBarrierDeriv`,
  `hasDerivAt_quadBarrier`, `hasDerivAt_truncatedQuadBarrier`, `trajectoryBarrier`,
  `trajectoryBarrierGrad`, `hasGradientAt_trajectoryBarrier_of_ne`, and
  `hasGradientAt_trajectoryQuadBarrier`.
* **Temporal smoothness regularization**: `matrixSmoothnessPenalty`,
  `matrixSmoothnessPenalty_nonneg`, `matrixSmoothnessPenalty_eq_zero_iff`,
  `matrixSmoothnessPenalty_stationary_eq`, `matrixSmoothnessLaplacian`, `smoothnessPenaltyGrad`,
  `matrixSmoothnessPenalty_add_eq`, and `hasGradientAt_smoothnessPenalty`.
* **Middle-chunk low-rank SVD truncation**: `middleChunkRow`,
  `middleChunkSubmatrix`, `middleChunkStrictRow`, `middleChunkStrictSubmatrix`, `svdActiveRank`,
  `lt_svdActiveRank_iff`, `svdRightProjector`, `svdRightProjector_transpose`,
  `svdRightProjector_mul_self`, `submatrixSVDTruncate`, `rank_submatrixSVDTruncate_le`,
  `mul_svdRightProjector_eq_self`, `submatrixSVDTruncate_eq_self_of_rowSpan`,
  `submatrixSVDTruncate_stationary_eq_self`, and `submatrixSVDTruncate_canonicalThinSVD_stationary`.
* **Bisection search and baseline elimination**: `bisectionStep`, `bisectionInterval`,
  `bisectionApprox`, `existsUnique_root_of_strictAntiOn`, `abs_bisectionApprox_sub_root_le`,
  `timeOnlyElimMuResidual`, `strictAntiOn_timeOnlyElimMuResidual`,
  `existsUnique_timeOnlyElimMuRoot`, `networkGaussSeidelBatchConst`,
  `networkGaussSeidelBatchConst_neg`, `networkGaussSeidelResidual`,
  `strictAntiOn_networkGaussSeidelResidual`, `existsUnique_networkGaussSeidelRoot`,
  `convexBaselineUpdate`, `convexBaselineUpdate_mem_Icc`, `exists_kernelRegularization_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex` (Sections 4.4, 6.1–6.2, Appendix D.1):
* `\label{eq:def-Bm-barrier}`, `\label{eq:def-Bm-barrier-network}`: `logBarrier`, `quadBarrier`,
  `truncatedQuadBarrier`, `trajectoryBarrier`, `trajectoryBarrierGrad`,
  `hasGradientAt_trajectoryBarrier_of_ne`, `hasGradientAt_trajectoryQuadBarrier`.
* `\label{eq:def-Stheta-smoothness}`: `matrixSmoothnessPenalty`, `matrixSmoothnessLaplacian`,
  `smoothnessPenaltyGrad`, `matrixSmoothnessPenalty_eq_zero_iff`,
  `hasGradientAt_smoothnessPenalty`.
* `\label{fig:time-only-Phi-illus}`,
  `\label{apdx:algorithm:train-graph}`: `middleChunkRow`,
  `middleChunkSubmatrix`, `middleChunkStrictRow`, `middleChunkStrictSubmatrix`, `svdActiveRank`,
  `svdRightProjector`, `submatrixSVDTruncate`, `rank_submatrixSVDTruncate_le`,
  `submatrixSVDTruncate_stationary_eq_self`.
* `\label{eq:eqn-elim-mu-timeonly}`, `\label{eq:eqn-elim-mu-graph}`: `bisectionStep`,
  `bisectionInterval`, `bisectionApprox`, `existsUnique_root_of_strictAntiOn`,
  `abs_bisectionApprox_sub_root_le`, `timeOnlyElimMuResidual`,
  `strictAntiOn_timeOnlyElimMuResidual`, `existsUnique_timeOnlyElimMuRoot`,
  `networkGaussSeidelBatchConst`, `networkGaussSeidelResidual`,
  `strictAntiOn_networkGaussSeidelResidual`, `existsUnique_networkGaussSeidelRoot`,
  `convexBaselineUpdate`, `convexBaselineUpdate_mem_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open Filter
open scoped Topology Matrix

/-! ### 1. Lower-Bound Barrier Penalties -/

section BarrierPenalties

/-- Logarithmic lower-bound barrier `l_b(x) = -b * log(x / b)` penalizing intensities below `b`. -/
noncomputable def logBarrier (b x : ℝ) : ℝ := -b * Real.log (x / b)

theorem logBarrier_def (b x : ℝ) : logBarrier b x = -b * Real.log (x / b) := by rfl

/-- Derivative `l_b'(x) = -b / x` of `logBarrier b` on `(0, ∞)`. -/
noncomputable def logBarrierDeriv (b x : ℝ) : ℝ := -b / x

theorem logBarrierDeriv_def (b x : ℝ) : logBarrierDeriv b x = -b / x := by rfl

/-- `logBarrier b` vanishes at the threshold `x = b`. -/
@[simp]
theorem logBarrier_self (b : ℝ) : logBarrier b b = 0 := by
  by_cases hb : b = 0 <;> simp [logBarrier, hb]

/-- Strictly below a positive threshold `b`, `logBarrier b x` is strictly positive for `0 < x`. -/
theorem logBarrier_pos_of_lt {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (hxb : x < b) :
    0 < logBarrier b x := by
  rw [logBarrier_def]
  have hlt : Real.log (x / b) < 0 := Real.log_neg (div_pos hx hb) ((div_lt_one hb).mpr hxb)
  nlinarith

/-- For `0 < b` and `0 < x`, `logBarrierDeriv b x` is strictly negative. -/
theorem logBarrierDeriv_neg_of_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    logBarrierDeriv b x < 0 := by
  rw [logBarrierDeriv_def, neg_div]
  exact neg_lt_zero.mpr (div_pos hb hx)

/-- Exact derivative of `logBarrier b` at any `x > 0` for `b > 0`. -/
theorem hasDerivAt_logBarrier {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (logBarrier b) (logBarrierDeriv b x) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / b) (1 / b) x := by
    simpa only [one_div] using (hasDerivAt_id' x).div_const b
  have hmul := (hdiv.log (div_pos hx hb).ne').const_mul (-b)
  have hb0 : b ≠ 0 := hb.ne'
  have hx0 : x ≠ 0 := hx.ne'
  have hval : -b * ((1 / b) / (x / b)) = logBarrierDeriv b x := by
    rw [logBarrierDeriv_def]; field_simp
  rwa [hval] at hmul

/-- Quadratic lower-bound barrier `l_b(x) = (1 / (0.2 * b)) * (x - b)^2`. -/
noncomputable def quadBarrier (b x : ℝ) : ℝ := (1 / (0.2 * b)) * (x - b) ^ 2

theorem quadBarrier_def (b x : ℝ) : quadBarrier b x = (1 / (0.2 * b)) * (x - b) ^ 2 := by rfl

/-- Derivative `l_b'(x) = (2 / (0.2 * b)) * (x - b)` of `quadBarrier b`. -/
noncomputable def quadBarrierDeriv (b x : ℝ) : ℝ := (2 / (0.2 * b)) * (x - b)

theorem quadBarrierDeriv_def (b x : ℝ) :
    quadBarrierDeriv b x = (2 / (0.2 * b)) * (x - b) := by rfl

/-- One-sided truncated quadratic barrier `1_{x < b} * quadBarrier b x`. -/
noncomputable def truncatedQuadBarrier (b x : ℝ) : ℝ :=
  if x < b then quadBarrier b x else 0

theorem truncatedQuadBarrier_def (b x : ℝ) :
    truncatedQuadBarrier b x = if x < b then quadBarrier b x else 0 := by rfl

/-- Derivative `1_{x < b} * quadBarrierDeriv b x` of `truncatedQuadBarrier b`. -/
noncomputable def truncatedQuadBarrierDeriv (b x : ℝ) : ℝ :=
  if x < b then quadBarrierDeriv b x else 0

theorem truncatedQuadBarrierDeriv_def (b x : ℝ) :
    truncatedQuadBarrierDeriv b x = if x < b then quadBarrierDeriv b x else 0 := by rfl

@[simp]
theorem quadBarrier_self (b : ℝ) : quadBarrier b b = 0 := by simp [quadBarrier]

@[simp]
theorem quadBarrierDeriv_self (b : ℝ) : quadBarrierDeriv b b = 0 := by simp [quadBarrierDeriv]

/-- Strictly below `b > 0`, `quadBarrier b x` is strictly positive. -/
theorem quadBarrier_pos_of_lt {b x : ℝ} (hb : 0 < b) (hxb : x < b) :
    0 < quadBarrier b x := by
  rw [quadBarrier_def]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxb.ne))

/-- Strictly below `b > 0`, `quadBarrierDeriv b x` is strictly negative. -/
theorem quadBarrierDeriv_neg_of_lt {b x : ℝ} (hb : 0 < b) (hxb : x < b) :
    quadBarrierDeriv b x < 0 := by
  rw [quadBarrierDeriv_def]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hxb)

/-- Exact derivative of `quadBarrier b` at every `x : ℝ`. -/
theorem hasDerivAt_quadBarrier (b x : ℝ) :
    HasDerivAt (quadBarrier b) (quadBarrierDeriv b x) x := by
  have hmul := (((hasDerivAt_id' x).sub_const b).fun_pow 2).const_mul (1 / (0.2 * b))
  have hval : (1 / (0.2 * b)) * (((2 : ℕ) : ℝ) * (x - b) ^ (2 - 1) * 1) =
      quadBarrierDeriv b x := by
    rw [quadBarrierDeriv_def]; push_cast; ring
  have hfn : quadBarrier b = fun y ↦ (1 / (0.2 * b)) * (y - b) ^ 2 := funext (quadBarrier_def b)
  rw [hfn, ← hval]
  exact hmul

/-- Because both `quadBarrier b` and `quadBarrierDeriv b` vanish at `x = b`, the one-sided
truncated quadratic barrier `truncatedQuadBarrier b` is differentiable at every `x : ℝ`
(including across the threshold `x = b`). -/
theorem hasDerivAt_truncatedQuadBarrier (b x : ℝ) :
    HasDerivAt (truncatedQuadBarrier b) (truncatedQuadBarrierDeriv b x) x := by
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · have hev : truncatedQuadBarrier b =ᶠ[𝓝 x] quadBarrier b := by
      filter_upwards [Iio_mem_nhds hlt] with y (hy : y < b)
      rw [truncatedQuadBarrier_def]; split_ifs; rfl
    rw [truncatedQuadBarrierDeriv_def]; split_ifs with h
    · exact (hasDerivAt_quadBarrier b x).congr_of_eventuallyEq hev
    · exact absurd hlt h
  · rw [truncatedQuadBarrierDeriv_def]; split_ifs with hxx
    · exact absurd hxx (lt_irrefl x)
    · rw [← hasDerivWithinAt_univ, ← (@Set.Iic_union_Ici ℝ _ x)]
      refine HasDerivWithinAt.union ?_ ?_
      · have hquad : HasDerivWithinAt (quadBarrier x) 0 (Set.Iic x) x := by
          simpa only [quadBarrierDeriv_self] using (hasDerivAt_quadBarrier x x).hasDerivWithinAt
        refine hquad.congr (fun y hy ↦ ?_) (by simp [truncatedQuadBarrier])
        rw [truncatedQuadBarrier_def]; split_ifs with hyx
        · rfl
        · obtain rfl : y = x := le_antisymm hy (not_lt.mp hyx); simp
      · refine (hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr (fun y (hy : x ≤ y) ↦ ?_)
          (by simp [truncatedQuadBarrier])
        rw [truncatedQuadBarrier_def]; split_ifs with hyx
        · exact absurd (lt_of_lt_of_le hyx hy) (lt_irrefl y)
        · rfl
  · have hev : truncatedQuadBarrier b =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y (hy : b < y)
      rw [truncatedQuadBarrier_def]; split_ifs with hyb
      · exact absurd (lt_trans hy hyb) (lt_irrefl b)
      · rfl
    rw [truncatedQuadBarrierDeriv_def]; split_ifs with hxb
    · exact absurd (lt_trans hgt hxb) (lt_irrefl b)
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Per-trajectory lower-bound barrier penalty `∑ i, 1_{c_i + ⟨η_i, z⟩ < b} l_b(c_i + ⟨η_i, z⟩)`
indexed over `ι` (covering both time-only `Fin N` and network `Fin N × V` trajectories). -/
noncomputable def trajectoryBarrier {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (lb : ℝ → ℝ) (c : ι → ℝ) (η : ι → E) (z : E) : ℝ :=
  ∑ i : ι, if c i + inner ℝ (η i) z < b then lb (c i + inner ℝ (η i) z) else 0

theorem trajectoryBarrier_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (lb : ℝ → ℝ) (c : ι → ℝ) (η : ι → E) (z : E) :
    trajectoryBarrier b lb c η z =
      ∑ i : ι, if c i + inner ℝ (η i) z < b then lb (c i + inner ℝ (η i) z) else 0 := by rfl

/-- Gradient vector `∑ i, 1_{c_i + ⟨η_i, z⟩ < b} l_b'(c_i + ⟨η_i, z⟩) • η_i` of
`trajectoryBarrier`. -/
noncomputable def trajectoryBarrierGrad {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (lb' : ℝ → ℝ) (c : ι → ℝ) (η : ι → E) (z : E) : E :=
  ∑ i : ι, if c i + inner ℝ (η i) z < b then lb' (c i + inner ℝ (η i) z) • η i else 0

theorem trajectoryBarrierGrad_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (lb' : ℝ → ℝ) (c : ι → ℝ) (η : ι → E) (z : E) :
    trajectoryBarrierGrad b lb' c η z =
      ∑ i : ι, if c i + inner ℝ (η i) z < b then lb' (c i + inner ℝ (η i) z) • η i else 0 := by rfl

/-- Nonnegativity of `trajectoryBarrier` whenever `lb` is nonnegative below `b`. -/
theorem trajectoryBarrier_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : ℝ} {lb : ℝ → ℝ} (hlb : ∀ x < b, 0 ≤ lb x)
    (c : ι → ℝ) (η : ι → E) (z : E) : 0 ≤ trajectoryBarrier b lb c η z := by
  rw [trajectoryBarrier_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with h
  · exact hlb _ h
  · exact le_rfl

/-- Product-index specialization identifying `trajectoryBarrier` over `Fin N × V` with the
double sum over time steps and network nodes. -/
theorem trajectoryBarrier_prod_eq {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (b : ℝ) (lb : ℝ → ℝ) (c : Fin N × V → ℝ)
    (η : Fin N × V → E) (z : E) :
    trajectoryBarrier b lb c η z = ∑ t : Fin N, ∑ u : V,
      if c (t, u) + inner ℝ (η (t, u)) z < b then lb (c (t, u) + inner ℝ (η (t, u)) z) else 0 :=
  Fintype.sum_prod_type _

private lemma hasFDerivAt_affineInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (v z : E) :
    HasFDerivAt (fun w : E ↦ c + inner ℝ v w) (InnerProductSpace.toDual ℝ E v) z :=
  ((InnerProductSpace.toDual ℝ E v).hasFDerivAt (x := z)).const_add c

private lemma hasGradientAt_comp_affineInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → ℝ} {d : ℝ} (c : ℝ) (v z : E)
    (hφ : HasDerivAt φ d (c + inner ℝ v z)) :
    HasGradientAt (fun w : E ↦ φ (c + inner ℝ v w)) (d • v) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hφ.comp_hasFDerivAt z (hasFDerivAt_affineInner c v z)

private lemma hasGradientAt_finset_sum {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset α) {f : α → E → ℝ} {g : α → E}
    {z : E} (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) z) :
    HasGradientAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, g i) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

/-- Gradient formula for `trajectoryBarrier` at any parameter `z` where no affine intensity sits
exactly on the boundary `b` and `lb` has derivative `lb'` at each active index. -/
theorem hasGradientAt_trajectoryBarrier_of_ne {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {b : ℝ} {lb lb' : ℝ → ℝ} {c : ι → ℝ} {η : ι → E} {z : E} (hne : ∀ i, c i + inner ℝ (η i) z ≠ b)
    (hlb : ∀ i, c i + inner ℝ (η i) z < b →
      HasDerivAt lb (lb' (c i + inner ℝ (η i) z)) (c i + inner ℝ (η i) z)) :
    HasGradientAt (trajectoryBarrier b lb c η) (trajectoryBarrierGrad b lb' c η z) z := by
  rw [trajectoryBarrierGrad_def]
  refine (hasGradientAt_finset_sum Finset.univ fun i _ ↦ ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ trajectoryBarrier_def ..)
  have hcont := (hasFDerivAt_affineInner (c i) (η i) z).continuousAt
  split_ifs with hi
  · refine (hasGradientAt_comp_affineInner (c i) (η i) z (hlb i hi)).congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (Iio_mem_nhds hi)] with w
      (hw : c i + inner ℝ (η i) w < b)
    split_ifs; rfl
  · have hgt : b < c i + inner ℝ (η i) z := lt_of_le_of_ne (not_lt.mp hi) (hne i).symm
    refine (hasGradientAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)] with w
      (hw : b < c i + inner ℝ (η i) w)
    split_ifs with hwb
    · exact absurd (lt_trans hw hwb) (lt_irrefl b)
    · rfl

/-- Unconditional gradient formula for the quadratic barrier `trajectoryBarrier b (quadBarrier b)`
at every `z : E` (including boundary points where `c i + inner ℝ (η i) z = b`). -/
theorem hasGradientAt_trajectoryQuadBarrier {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (c : ι → ℝ) (η : ι → E) (z : E) :
    HasGradientAt (trajectoryBarrier b (quadBarrier b) c η)
      (trajectoryBarrierGrad b (quadBarrierDeriv b) c η z) z := by
  have hfun : trajectoryBarrier b (quadBarrier b) c η =
      fun w ↦ ∑ i : ι, truncatedQuadBarrier b (c i + inner ℝ (η i) w) := by
    ext w; simp only [trajectoryBarrier_def, truncatedQuadBarrier_def]
  have hgrad : trajectoryBarrierGrad b (quadBarrierDeriv b) c η z =
      ∑ i : ι, truncatedQuadBarrierDeriv b (c i + inner ℝ (η i) z) • η i := by
    rw [trajectoryBarrierGrad_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [truncatedQuadBarrierDeriv_def]; split_ifs <;> simp
  rw [hfun, hgrad]
  exact hasGradientAt_finset_sum Finset.univ fun i _ ↦ hasGradientAt_comp_affineInner (c i) (η i) z
    (hasDerivAt_truncatedQuadBarrier b (c i + inner ℝ (η i) z))

end BarrierPenalties

/-! ### 2. Temporal Smoothness Penalty and Exact Gradient -/

section SmoothnessRegularization

/-- Discrete first-difference temporal and lag smoothness penalty on an `m × n` rearranged
kernel matrix `Ψ`. -/
noncomputable def matrixSmoothnessPenalty {m n : ℕ} (h : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / (2 * h ^ 2)) *
    ((∑ i : Fin (m - 1), ∑ l : Fin n, (Ψ ⟨i.1, by omega⟩ l - Ψ ⟨i.1 + 1, by omega⟩ l) ^ 2) +
     (∑ i : Fin m, ∑ l : Fin (n - 1), (Ψ i ⟨l.1, by omega⟩ - Ψ i ⟨l.1 + 1, by omega⟩) ^ 2))

theorem matrixSmoothnessPenalty_def {m n : ℕ} (h : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ) :
    matrixSmoothnessPenalty h Ψ = (1 / (2 * h ^ 2)) *
      ((∑ i : Fin (m - 1), ∑ l : Fin n, (Ψ ⟨i.1, by omega⟩ l - Ψ ⟨i.1 + 1, by omega⟩ l) ^ 2) +
       (∑ i : Fin m, ∑ l : Fin (n - 1),
         (Ψ i ⟨l.1, by omega⟩ - Ψ i ⟨l.1 + 1, by omega⟩) ^ 2)) := by rfl

/-- The temporal smoothness penalty is nonnegative for every `h` and `Ψ`. -/
theorem matrixSmoothnessPenalty_nonneg {m n : ℕ} (h : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixSmoothnessPenalty h Ψ := by
  rw [matrixSmoothnessPenalty_def]
  exact mul_nonneg (by positivity) (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma const_of_adj_eq {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ}
    (hadj : ∀ i : Fin (k - 1), v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩) (j : Fin k) :
    v j = v ⟨0, hk⟩ := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero => rfl
  | succ q ih => exact (hadj ⟨q, by omega⟩).symm.trans (ih (by omega))

/-- For `h ≠ 0`, `0 < m`, and `0 < n`, `matrixSmoothnessPenalty h Ψ` vanishes if and only if `Ψ`
is constant across all rows and lags. -/
theorem matrixSmoothnessPenalty_eq_zero_iff {m n : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hm : 0 < m) (hn : 0 < n) (Ψ : Matrix (Fin m) (Fin n) ℝ) :
    matrixSmoothnessPenalty h Ψ = 0 ↔ ∃ c : ℝ, ∀ i l, Ψ i l = c := by
  constructor
  · intro hzero; rw [matrixSmoothnessPenalty_def] at hzero
    set S₁ := ∑ i : Fin (m - 1), ∑ l : Fin n, (Ψ ⟨i.1, by omega⟩ l - Ψ ⟨i.1 + 1, by omega⟩ l) ^ 2
    set S₂ := ∑ i : Fin m, ∑ l : Fin (n - 1), (Ψ i ⟨l.1, by omega⟩ - Ψ i ⟨l.1 + 1, by omega⟩) ^ 2
    have hsum : S₁ + S₂ = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
    have h1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrow0 : S₁ = 0 := by linarith
    have hcol0 : S₂ = 0 := by linarith
    have hrow_eq : ∀ (i : Fin (m - 1)) (l : Fin n),
        Ψ ⟨i.1, by omega⟩ l = Ψ ⟨i.1 + 1, by omega⟩ l := fun i l ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hrow0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hi l (Finset.mem_univ l)))
    have hcol_eq : ∀ (i : Fin m) (l : Fin (n - 1)),
        Ψ i ⟨l.1, by omega⟩ = Ψ i ⟨l.1 + 1, by omega⟩ := fun i l ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hcol0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hi l (Finset.mem_univ l)))
    exact ⟨Ψ ⟨0, hm⟩ ⟨0, hn⟩, fun i l ↦
      (const_of_adj_eq hm (v := fun r ↦ Ψ r l) (fun r ↦ hrow_eq r l) i).trans
        (const_of_adj_eq hn (v := fun c ↦ Ψ ⟨0, hm⟩ c) (fun c ↦ hcol_eq ⟨0, hm⟩ c) l)⟩
  · rintro ⟨c, hc⟩; simp [matrixSmoothnessPenalty_def, hc]

/-- On a stationary rank-one kernel matrix `Ψ = 1 ψᵀ`, the row-difference term in
`matrixSmoothnessPenalty` vanishes identically, leaving only lag differences scaled by `m`. -/
theorem matrixSmoothnessPenalty_stationary_eq {m n : ℕ} (h : ℝ) (ψ : Fin n → ℝ) :
    matrixSmoothnessPenalty h (Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ) =
      ((m : ℝ) / (2 * h ^ 2)) *
        ∑ l : Fin (n - 1), (ψ ⟨l.1, by omega⟩ - ψ ⟨l.1 + 1, by omega⟩) ^ 2 := by
  rw [matrixSmoothnessPenalty_def]
  simp only [Matrix.vecMulVec_apply, one_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Discrete Neumann Laplacian matrix `∂S / ∂Ψ` representing the matrix-space gradient of
`matrixSmoothnessPenalty h` at `Ψ`. -/
noncomputable def matrixSmoothnessLaplacian {m n : ℕ} (h : ℝ)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i l ↦ (1 / h ^ 2) *
    ((if hi1 : i.1 + 1 < m then Ψ i l - Ψ ⟨i.1 + 1, hi1⟩ l else 0) +
     (if hi0 : 0 < i.1 then Ψ i l - Ψ ⟨i.1 - 1, by omega⟩ l else 0) +
     (if hl1 : l.1 + 1 < n then Ψ i l - Ψ i ⟨l.1 + 1, hl1⟩ else 0) +
     (if hl0 : 0 < l.1 then Ψ i l - Ψ i ⟨l.1 - 1, by omega⟩ else 0))

@[simp]
theorem matrixSmoothnessLaplacian_apply {m n : ℕ} (h : ℝ)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (l : Fin n) :
    matrixSmoothnessLaplacian h Ψ i l = (1 / h ^ 2) *
      ((if hi1 : i.1 + 1 < m then Ψ i l - Ψ ⟨i.1 + 1, hi1⟩ l else 0) +
       (if hi0 : 0 < i.1 then Ψ i l - Ψ ⟨i.1 - 1, by omega⟩ l else 0) +
       (if hl1 : l.1 + 1 < n then Ψ i l - Ψ i ⟨l.1 + 1, hl1⟩ else 0) +
       (if hl0 : 0 < l.1 then Ψ i l - Ψ i ⟨l.1 - 1, by omega⟩ else 0)) := by rfl

/-- Explicit Euclidean gradient of the pulled-back smoothness penalty
`z ↦ matrixSmoothnessPenalty h (L z)` along any linear parameterization
`L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def smoothnessPenaltyGrad {κ : Type*} {m n : ℕ} (h : ℝ)
    (L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ := by
  classical
  exact WithLp.toLp 2 fun k ↦ ∑ i : Fin m, ∑ l : Fin n,
    matrixSmoothnessLaplacian h (L z) i l *
      L (WithLp.toLp 2 fun k' ↦ if k' = k then (1 : ℝ) else 0) i l

theorem smoothnessPenaltyGrad_ofLp {κ : Type*} {m n : ℕ} (h : ℝ)
    (L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ κ) (k : κ) :
    (smoothnessPenaltyGrad h L z).ofLp k = ∑ i : Fin m, ∑ l : Fin n,
      matrixSmoothnessLaplacian h (L z) i l *
        L (WithLp.toLp 2 fun k' ↦ by classical exact if k' = k then (1 : ℝ) else 0) i l := by
  classical simp [smoothnessPenaltyGrad]

private lemma sum_diff_mul_diff_eq {k : ℕ} (a d : Fin k → ℝ) :
    ∑ i : Fin (k - 1),
      (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) *
        (d ⟨i.1, by omega⟩ - d ⟨i.1 + 1, by omega⟩) =
    ∑ i : Fin k,
      ((if hi1 : i.1 + 1 < k then (a i - a ⟨i.1 + 1, hi1⟩) * d i else 0) +
       (if hi0 : 0 < i.1 then (a i - a ⟨i.1 - 1, by omega⟩) * d i else 0)) := by
  rw [Finset.sum_add_distrib]
  have hleft :
      ∑ i : Fin (k - 1), (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) * d ⟨i.1, by omega⟩ =
      ∑ j : Fin k, if hj : j.1 + 1 < k then (a j - a ⟨j.1 + 1, hj⟩) * d j else 0 := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < k)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j hj ↦ ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ by
          have hi : i.1 + 1 < k := by omega
          simp only [hi, ↓reduceDIte])
    · intro j _ hj; simp [show ¬ j.1 + 1 < k by simpa using hj]
  have hright :
      ∑ i : Fin (k - 1), -(a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) * d ⟨i.1 + 1, by omega⟩ =
      ∑ j : Fin k, if hj : 0 < j.1 then (a j - a ⟨j.1 - 1, by omega⟩) * d j else 0 := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin k ↦ 0 < j.1)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i _ ↦ ⟨i.1 + 1, by omega⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext
          (by have := congrArg (Fin.val : Fin k → ℕ) h; dsimp at this; omega))
        (fun j hj ↦ ⟨⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun i _ ↦ by simp only [Nat.succ_pos i.1, ↓reduceDIte, Nat.add_sub_cancel]; ring)
    · intro j _ hj; simp [show ¬ 0 < j.1 by simpa using hj]
  rw [← hleft, ← hright, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_laplacian_mul_eq {m n : ℕ} (h : ℝ) (Ψ Δ : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ∑ l : Fin n, matrixSmoothnessLaplacian h Ψ i l * Δ i l =
      (1 / h ^ 2) *
        ((∑ i : Fin (m - 1), ∑ l : Fin n,
            (Ψ ⟨i.1, by omega⟩ l - Ψ ⟨i.1 + 1, by omega⟩ l) *
              (Δ ⟨i.1, by omega⟩ l - Δ ⟨i.1 + 1, by omega⟩ l)) +
         (∑ i : Fin m, ∑ l : Fin (n - 1),
            (Ψ i ⟨l.1, by omega⟩ - Ψ i ⟨l.1 + 1, by omega⟩) *
              (Δ i ⟨l.1, by omega⟩ - Δ i ⟨l.1 + 1, by omega⟩))) := by
  have hrow :
      ∑ i : Fin (m - 1), ∑ l : Fin n,
        (Ψ ⟨i.1, by omega⟩ l - Ψ ⟨i.1 + 1, by omega⟩ l) *
          (Δ ⟨i.1, by omega⟩ l - Δ ⟨i.1 + 1, by omega⟩ l) =
      ∑ i : Fin m, ∑ l : Fin n,
        ((if hi1 : i.1 + 1 < m then (Ψ i l - Ψ ⟨i.1 + 1, hi1⟩ l) * Δ i l else 0) +
         (if hi0 : 0 < i.1 then (Ψ i l - Ψ ⟨i.1 - 1, by omega⟩ l) * Δ i l else 0)) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun l _ ↦
      sum_diff_mul_diff_eq (fun i ↦ Ψ i l) (fun i ↦ Δ i l)).trans Finset.sum_comm
  have hcol :
      ∑ i : Fin m, ∑ l : Fin (n - 1),
        (Ψ i ⟨l.1, by omega⟩ - Ψ i ⟨l.1 + 1, by omega⟩) *
          (Δ i ⟨l.1, by omega⟩ - Δ i ⟨l.1 + 1, by omega⟩) =
      ∑ i : Fin m, ∑ l : Fin n,
        ((if hl1 : l.1 + 1 < n then (Ψ i l - Ψ i ⟨l.1 + 1, hl1⟩) * Δ i l else 0) +
         (if hl0 : 0 < l.1 then (Ψ i l - Ψ i ⟨l.1 - 1, by omega⟩) * Δ i l else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ sum_diff_mul_diff_eq (Ψ i) (Δ i)
  rw [hrow, hcol, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [matrixSmoothnessLaplacian_apply]; split_ifs <;> ring

private lemma inner_smoothnessPenaltyGrad_eq {κ : Type*} [Fintype κ] {m n : ℕ} (h : ℝ)
    (L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) (z v : EuclideanSpace ℝ κ) :
    inner ℝ (smoothnessPenaltyGrad h L z) v =
      ∑ i : Fin m, ∑ l : Fin n, matrixSmoothnessLaplacian h (L z) i l * L v i l := by
  classical
  let e : κ → EuclideanSpace ℝ κ := fun k ↦ WithLp.toLp 2 fun k' ↦ if k' = k then (1 : ℝ) else 0
  have hv : v = ∑ k : κ, v.ofLp k • e k := by ext k'; simp [e]
  have hLv : ∀ i l, L v i l = ∑ k : κ, v.ofLp k * L (e k) i l := fun i l ↦ by
    conv_lhs => rw [hv]; rw [map_sum]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, smoothnessPenaltyGrad_ofLp]
  calc
    ∑ k : κ, v.ofLp k * ∑ i : Fin m, ∑ l : Fin n,
        matrixSmoothnessLaplacian h (L z) i l * L (e k) i l
        = ∑ k : κ, ∑ i : Fin m, ∑ l : Fin n,
            matrixSmoothnessLaplacian h (L z) i l * (v.ofLp k * L (e k) i l) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin m, ∑ l : Fin n, ∑ k : κ,
          matrixSmoothnessLaplacian h (L z) i l * (v.ofLp k * L (e k) i l) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ = ∑ i : Fin m, ∑ l : Fin n, matrixSmoothnessLaplacian h (L z) i l * L v i l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [← Finset.mul_sum, ← hLv i l]

private lemma sum_sq_add_sub_eq {α β : Type*} (s : Finset α) (t : Finset β)
    (a₁ a₂ b₁ b₂ : α → β → ℝ) :
    ∑ i ∈ s, ∑ l ∈ t, ((a₁ i l + b₁ i l) - (a₂ i l + b₂ i l)) ^ 2 =
      (∑ i ∈ s, ∑ l ∈ t, (a₁ i l - a₂ i l) ^ 2) +
      2 * (∑ i ∈ s, ∑ l ∈ t, (a₁ i l - a₂ i l) * (b₁ i l - b₂ i l)) +
      (∑ i ∈ s, ∑ l ∈ t, (b₁ i l - b₂ i l) ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact quadratic Taylor expansion of `z ↦ matrixSmoothnessPenalty h (L z)` around `z`. -/
theorem matrixSmoothnessPenalty_add_eq {κ : Type*} [Fintype κ] {m n : ℕ} (h : ℝ)
    (L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) (z v : EuclideanSpace ℝ κ) :
    matrixSmoothnessPenalty h (L (z + v)) =
      matrixSmoothnessPenalty h (L z) + inner ℝ (smoothnessPenaltyGrad h L z) v +
        matrixSmoothnessPenalty h (L v) := by
  rw [inner_smoothnessPenaltyGrad_eq, sum_laplacian_mul_eq, matrixSmoothnessPenalty_def,
    matrixSmoothnessPenalty_def, matrixSmoothnessPenalty_def, map_add]
  have h1 : (∑ i : Fin (m - 1), ∑ l : Fin n,
      ((L z + L v) ⟨i.1, by omega⟩ l - (L z + L v) ⟨i.1 + 1, by omega⟩ l) ^ 2) = _ :=
    sum_sq_add_sub_eq (Finset.univ : Finset (Fin (m - 1))) Finset.univ
      (fun i l ↦ L z ⟨i.1, by omega⟩ l) (fun i l ↦ L z ⟨i.1 + 1, by omega⟩ l)
      (fun i l ↦ L v ⟨i.1, by omega⟩ l) (fun i l ↦ L v ⟨i.1 + 1, by omega⟩ l)
  have h2 : (∑ i : Fin m, ∑ l : Fin (n - 1),
      ((L z + L v) i ⟨l.1, by omega⟩ - (L z + L v) i ⟨l.1 + 1, by omega⟩) ^ 2) = _ :=
    sum_sq_add_sub_eq (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin (n - 1)))
      (fun i l ↦ L z i ⟨l.1, by omega⟩) (fun i l ↦ L z i ⟨l.1 + 1, by omega⟩)
      (fun i l ↦ L v i ⟨l.1, by omega⟩) (fun i l ↦ L v i ⟨l.1 + 1, by omega⟩)
  rw [h1, h2]; ring

private lemma hasFDerivAt_sq_zero_of_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : E →ₗ[ℝ] ℝ) :
    HasFDerivAt (fun v : E ↦ (φ v) ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
  let φc : E →L[ℝ] ℝ := φ.toContinuousLinearMap
  have hpow := (φc.hasFDerivAt (x := 0)).pow 2
  have hzero : ((2 : ℕ) • φc 0 ^ (2 - 1)) • φc = (0 : E →L[ℝ] ℝ) := by ext v; simp [map_zero]
  rwa [hzero] at hpow

/-- Exact gradient of the pulled-back temporal smoothness penalty
`z ↦ matrixSmoothnessPenalty h (L z)` on `EuclideanSpace ℝ κ`. -/
theorem hasGradientAt_smoothnessPenalty {κ : Type*} [Fintype κ] {m n : ℕ} (h : ℝ)
    (L : EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) (z : EuclideanSpace ℝ κ) :
    HasGradientAt (fun w ↦ matrixSmoothnessPenalty h (L w)) (smoothnessPenaltyGrad h L z) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : (fun v ↦ matrixSmoothnessPenalty h (L (z + v)) -
      matrixSmoothnessPenalty h (L z) - inner ℝ (smoothnessPenaltyGrad h L z) v) =
      fun v ↦ matrixSmoothnessPenalty h (L v) := by
    ext v; linarith [matrixSmoothnessPenalty_add_eq h L z v]
  rw [hrem]
  have hrow : HasFDerivAt
      (fun v : EuclideanSpace ℝ κ ↦ ∑ i : Fin (m - 1), ∑ l : Fin n,
        (L v ⟨i.1, by omega⟩ l - L v ⟨i.1 + 1, by omega⟩ l) ^ 2)
      (0 : EuclideanSpace ℝ κ →L[ℝ] ℝ) 0 := by
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m - 1)))) fun i _ ↦
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun l _ ↦
        hasFDerivAt_sq_zero_of_linear
          ((LinearMap.proj l ∘ₗ LinearMap.proj (⟨i.1, by omega⟩ : Fin m) ∘ₗ L) -
           (LinearMap.proj l ∘ₗ LinearMap.proj (⟨i.1 + 1, by omega⟩ : Fin m) ∘ₗ L))
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcol : HasFDerivAt
      (fun v : EuclideanSpace ℝ κ ↦ ∑ i : Fin m, ∑ l : Fin (n - 1),
        (L v i ⟨l.1, by omega⟩ - L v i ⟨l.1 + 1, by omega⟩) ^ 2)
      (0 : EuclideanSpace ℝ κ →L[ℝ] ℝ) 0 := by
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n - 1)))) fun l _ ↦
        hasFDerivAt_sq_zero_of_linear
          ((LinearMap.proj (⟨l.1, by omega⟩ : Fin n) ∘ₗ LinearMap.proj i ∘ₗ L) -
           (LinearMap.proj (⟨l.1 + 1, by omega⟩ : Fin n) ∘ₗ LinearMap.proj i ∘ₗ L))
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hQ : HasFDerivAt (fun v ↦ matrixSmoothnessPenalty h (L v))
      (0 : EuclideanSpace ℝ κ →L[ℝ] ℝ) 0 := by
    have hadd := (hrow.add hcol).const_mul (1 / (2 * h ^ 2))
    simp only [add_zero, smul_zero] at hadd
    exact hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (matrixSmoothnessPenalty_def ..).symm)
  have hQ0 : matrixSmoothnessPenalty h (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
    simp [matrixSmoothnessPenalty_def]
  simpa [map_zero, hQ0] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hQ

end SmoothnessRegularization

/-! ### 3. Submatrix / Middle-Chunk Low-Rank SVD Truncation -/

section SubmatrixSVDTruncation

/-- Middle-chunk row index map selecting the `N - N' + 1` rows of `Ψ` (of size `(N + N') × N'`)
whose entries lie completely inside the causal estimable parallelogram when `0 < N' ≤ N`. -/
def middleChunkRow {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (i : Fin (N - N' + 1)) : Fin (N + N') :=
  ⟨(N' - 1) + i.1, by omega⟩

@[simp]
theorem middleChunkRow_val {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (i : Fin (N - N' + 1)) :
    (middleChunkRow hN' hNN' i).1 = (N' - 1) + i.1 := by rfl

/-- Middle-chunk `(N - N' + 1) × N'` submatrix `Ψ'` extracted from `Ψ` via `middleChunkRow`. -/
def middleChunkSubmatrix {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) : Matrix (Fin (N - N' + 1)) (Fin N') ℝ :=
  Ψ.submatrix (middleChunkRow hN' hNN') id

@[simp]
theorem middleChunkSubmatrix_apply {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) (i : Fin (N - N' + 1)) (l : Fin N') :
    middleChunkSubmatrix hN' hNN' Ψ i l = Ψ (middleChunkRow hN' hNN' i) l := by rfl

/-- Strict `(N - N')`-row middle-chunk index map `i ↦ N' + i` corresponding to the 1-based slice
`(N' + 1) : N` in the time-only training procedure. -/
def middleChunkStrictRow {N N' : ℕ} (i : Fin (N - N')) : Fin (N + N') :=
  ⟨N' + i.1, by omega⟩

@[simp]
theorem middleChunkStrictRow_val {N N' : ℕ} (i : Fin (N - N')) :
    (middleChunkStrictRow (N := N) (N' := N') i).1 = N' + i.1 := by rfl

/-- Strict `(N - N') × N'` middle-chunk submatrix extracted via `middleChunkStrictRow`. -/
def middleChunkStrictSubmatrix {N N' : ℕ}
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) : Matrix (Fin (N - N')) (Fin N') ℝ :=
  Ψ.submatrix middleChunkStrictRow id

@[simp]
theorem middleChunkStrictSubmatrix_apply {N N' : ℕ}
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) (i : Fin (N - N')) (l : Fin N') :
    middleChunkStrictSubmatrix Ψ i l = Ψ (middleChunkStrictRow i) l := by rfl

private theorem rank_submatrix_rows_le {m m' n : ℕ} (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (rows : Fin m' → Fin m) :
    (Ψ.submatrix rows id).rank ≤ Ψ.rank :=
  Matrix.rank_submatrix_le Ψ rows id

/-- Rank bound for `middleChunkSubmatrix`. -/
theorem rank_middleChunkSubmatrix_le {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) :
    (middleChunkSubmatrix hN' hNN' Ψ).rank ≤ Ψ.rank :=
  rank_submatrix_rows_le Ψ (middleChunkRow hN' hNN')

/-- Rank bound for `middleChunkStrictSubmatrix`. -/
theorem rank_middleChunkStrictSubmatrix_le {N N' : ℕ}
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) :
    (middleChunkStrictSubmatrix Ψ).rank ≤ Ψ.rank :=
  rank_submatrix_rows_le Ψ middleChunkStrictRow

/-- Count `r` of singular values in `D` strictly exceeding the SVD threshold `τ`. -/
noncomputable def svdActiveRank {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) : ℕ :=
  (Finset.univ.filter (fun k : Fin (min m' n) ↦ τ < D.s k)).card

theorem svdActiveRank_def {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    svdActiveRank D τ =
      (Finset.univ.filter (fun k : Fin (min m' n) ↦ τ < D.s k)).card := by rfl

/-- When `D` is an ordered thin SVD (`Antitone D.s`), the indices with `τ < D.s k` are precisely
the leading `svdActiveRank D τ` singular indices `(k : ℕ) < svdActiveRank D τ`. -/
theorem lt_svdActiveRank_iff {m' n : ℕ} {D : Matrix.CompactSVD m' n (min m' n)}
    {Ψ' : Matrix (Fin m') (Fin n) ℝ} (hD : D.IsOrderedThinSVD Ψ') (τ : ℝ)
    (k : Fin (min m' n)) :
    (k : ℕ) < svdActiveRank D τ ↔ τ < D.s k := by
  rw [svdActiveRank_def]
  let S := Finset.univ.filter (fun j : Fin (min m' n) ↦ τ < D.s j)
  constructor
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin (min m' n) ↦ (j : ℕ) < k) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hnot (lt_of_lt_of_le hj.2 (hD.2 (Fin.le_def.mpr (not_lt.mp hge))))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right (le_of_lt k.2)] at hcard
    exact not_lt_of_ge hcard hlt
  · intro hk
    have hsub : Finset.univ.filter (fun j : Fin (min m' n) ↦ (j : ℕ) < (k : ℕ) + 1) ⊆ S :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hk (hD.2 (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)))⟩
    have hcard := Finset.card_le_card hsub
    rwa [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt k.2)] at hcard

/-- Right-singular subspace projector `V_r V_rᵀ = ∑_{k : τ < s_k} v_k v_kᵀ` constructed from a
thin SVD `D` and singular-value threshold `τ`. -/
noncomputable def svdRightProjector {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (min m' n) ↦ τ < D.s k),
    Matrix.vecMulVec (fun j ↦ D.V j k) (fun j ↦ D.V j k)

theorem svdRightProjector_def {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    svdRightProjector D τ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (min m' n) ↦ τ < D.s k),
        Matrix.vecMulVec (fun j ↦ D.V j k) (fun j ↦ D.V j k) := by rfl

/-- Full-matrix SVD projection `Ψ V_r V_rᵀ` obtained by projecting every row of `Ψ` onto the
active right-singular subspace of `D`. -/
noncomputable def submatrixSVDTruncate {m m' n : ℕ} (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Ψ * svdRightProjector D τ

theorem submatrixSVDTruncate_def {m m' n : ℕ} (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    submatrixSVDTruncate Ψ D τ = Ψ * svdRightProjector D τ := by rfl

/-- Symmetry of `svdRightProjector D τ`. -/
@[simp]
theorem svdRightProjector_transpose {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    (svdRightProjector D τ)ᵀ = svdRightProjector D τ := by
  ext i j
  simp only [svdRightProjector_def, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul_vecMulVec {m n p : ℕ} (u : Fin m → ℝ) (v w : Fin n → ℝ)
    (x : Fin p → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w x = dotProduct v w • Matrix.vecMulVec u x := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Idempotence (`P * P = P`) of `svdRightProjector D τ` for any ordered thin SVD `D` of `Ψ'`. -/
theorem svdRightProjector_mul_self {m' n : ℕ} {D : Matrix.CompactSVD m' n (min m' n)}
    {Ψ' : Matrix (Fin m') (Fin n) ℝ} (hD : D.IsOrderedThinSVD Ψ') (τ : ℝ) :
    svdRightProjector D τ * svdRightProjector D τ = svdRightProjector D τ := by
  rw [svdRightProjector_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  have hterm : ∀ k' ∈ Finset.univ.filter (fun j : Fin (min m' n) ↦ τ < D.s j),
      Matrix.vecMulVec (fun j ↦ D.V j k) (fun j ↦ D.V j k) *
        Matrix.vecMulVec (fun j ↦ D.V j k') (fun j ↦ D.V j k') =
      if k = k' then Matrix.vecMulVec (fun j ↦ D.V j k) (fun j ↦ D.V j k) else 0 := fun k' _ ↦ by
    rw [vecMulVec_mul_vecMulVec, hD.1.dotProduct_col_V k k']
    split_ifs with hkk'
    · subst hkk'; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ k]; simp [hk]

private lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  omega

private lemma rank_finset_sum_le {α : Type*} {m n : ℕ} (s : Finset α)
    (M : α → Matrix (Fin m) (Fin n) ℝ) : (∑ k ∈ s, M k).rank ≤ ∑ k ∈ s, (M k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (rank_add_le (M a) (∑ k ∈ s, M k)) (Nat.add_le_add_left ih _)

/-- Rank of `svdRightProjector D τ` is at most `svdActiveRank D τ`. -/
theorem rank_svdRightProjector_le {m' n : ℕ}
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    (svdRightProjector D τ).rank ≤ svdActiveRank D τ := by
  rw [svdRightProjector_def, svdActiveRank_def]
  exact (rank_finset_sum_le _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans (by simp))

/-- Low-rank guarantee: `submatrixSVDTruncate Ψ D τ` has rank at most `svdActiveRank D τ`. -/
theorem rank_submatrixSVDTruncate_le {m m' n : ℕ} (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix.CompactSVD m' n (min m' n)) (τ : ℝ) :
    (submatrixSVDTruncate Ψ D τ).rank ≤ svdActiveRank D τ :=
  le_trans (Matrix.rank_mul_le_right Ψ (svdRightProjector D τ)) (rank_svdRightProjector_le D τ)

private lemma matrix_sum_mul {α : Type*} {m n p : ℕ} (s : Finset α)
    (A : α → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (∑ k ∈ s, A k) * B = ∑ k ∈ s, A k * B := by
  ext i j; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma matrix_mul_sum {α : Type*} {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Finset α) (B : α → Matrix (Fin n) (Fin p) ℝ) :
    A * (∑ k ∈ s, B k) = ∑ k ∈ s, A * B k := by
  ext i j; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Whenever `τ` lies strictly below all positive singular values of `D` (in particular whenever
`τ ≤ 0`), right-multiplying `Ψ'` by `svdRightProjector D τ` recovers `Ψ'` identically. -/
theorem mul_svdRightProjector_eq_self {m' n : ℕ} {D : Matrix.CompactSVD m' n (min m' n)}
    {Ψ' : Matrix (Fin m') (Fin n) ℝ} (hD : D.IsOrderedThinSVD Ψ') {τ : ℝ}
    (hτ : ∀ k, 0 < D.s k → τ < D.s k) : Ψ' * svdRightProjector D τ = Ψ' := by
  have hΨ' := hD.1.eq_sum_smul_vecMulVec
  calc
    Ψ' * svdRightProjector D τ
        = (∑ k : Fin (min m' n),
            D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) *
          svdRightProjector D τ := by rw [← hΨ']
    _ = ∑ k : Fin (min m' n),
          (D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) *
            svdRightProjector D τ := matrix_sum_mul _ _ _
    _ = ∑ k : Fin (min m' n),
          D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [svdRightProjector_def, matrix_mul_sum]
        have hinner : ∀ k' ∈ Finset.univ.filter (fun j : Fin (min m' n) ↦ τ < D.s j),
            (D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) *
              Matrix.vecMulVec (fun j ↦ D.V j k') (fun j ↦ D.V j k') =
            if k = k' then D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) else 0 :=
          fun k' _ ↦ by
            rw [Matrix.smul_mul, vecMulVec_mul_vecMulVec, hD.1.dotProduct_col_V k k']
            split_ifs with hkk'
            · subst hkk'; simp
            · simp
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq _ k]
        by_cases hk : k ∈ Finset.univ.filter (fun j : Fin (min m' n) ↦ τ < D.s j)
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hnot : ¬ τ < D.s k := fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          simp [le_antisymm (not_lt.mp fun hpos ↦ hnot (hτ k hpos)) (hD.1.2.2.1 k)]
    _ = Ψ' := hΨ'.symm

/-- If every row of `Ψ` lies in the row span of `Ψ'` (`Ψ = M * Ψ'`) and `τ` lies strictly below
all positive singular values of `D`, then `submatrixSVDTruncate Ψ D τ = Ψ`. -/
theorem submatrixSVDTruncate_eq_self_of_rowSpan {m m' n : ℕ}
    {Ψ : Matrix (Fin m) (Fin n) ℝ} {Ψ' : Matrix (Fin m') (Fin n) ℝ}
    {D : Matrix.CompactSVD m' n (min m' n)} (hD : D.IsOrderedThinSVD Ψ')
    (hspan : ∃ M : Matrix (Fin m) (Fin m') ℝ, Ψ = M * Ψ')
    {τ : ℝ} (hτ : ∀ k, 0 < D.s k → τ < D.s k) : submatrixSVDTruncate Ψ D τ = Ψ := by
  obtain ⟨M, rfl⟩ := hspan
  rw [submatrixSVDTruncate_def, Matrix.mul_assoc, mul_svdRightProjector_eq_self hD hτ]

private lemma stationary_singularValue_eq_of_pos {m' n : ℕ} (ψ : Fin n → ℝ)
    {D : Matrix.CompactSVD m' n (min m' n)}
    (hD : D.IsOrderedThinSVD (Matrix.vecMulVec (fun _ : Fin m' ↦ (1 : ℝ)) ψ))
    {k : Fin (min m' n)} (hk : 0 < D.s k) :
    k.1 = 0 ∧ D.s k = Real.sqrt m' * ‖WithLp.toLp 2 ψ‖ := by
  set Ψ' := Matrix.vecMulVec (fun _ : Fin m' ↦ (1 : ℝ)) ψ
  have hlt_rank : (k : ℕ) < Ψ'.rank := (hD.singularValues_pos_iff_lt_rank k).mp hk
  have hrank_le : Ψ'.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hk0 : k.1 = 0 := by omega
  refine ⟨hk0, ?_⟩
  have hsingle : ∑ j : Fin (min m' n), D.s j ^ 2 = D.s k ^ 2 := by
    refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
    have hj_ne0 : j.1 ≠ 0 := fun hj0 ↦ hj (Fin.ext (hj0.trans hk0.symm))
    have hnot_pos : ¬ 0 < D.s j := by rw [hD.singularValues_pos_iff_lt_rank j]; omega
    simp [le_antisymm (not_lt.mp hnot_pos) (hD.1.2.2.1 j)]
  have hrhs : (∑ i : Fin m', ∑ l : Fin n, Ψ' i l ^ 2) =
      (Real.sqrt m' * ‖WithLp.toLp 2 ψ‖) ^ 2 := by
    simp only [Ψ', Matrix.vecMulVec_apply, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m'), EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsq : D.s k ^ 2 = (Real.sqrt m' * ‖WithLp.toLp 2 ψ‖) ^ 2 := by
    rw [← hsingle, hD.1.sum_sq_eq_sum_sq_entries, hrhs]
  exact (sq_eq_sq₀ (hD.1.2.2.1 k) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Exact recovery for stationary rank-one matrices `Ψ = 1 ψᵀ`: for any nonempty row submatrix
`Ψ' = Ψ.submatrix rows id` (`0 < m'`), any ordered thin SVD `D` of `Ψ'` (such as
`Matrix.canonicalThinSVD Ψ'`), and any threshold `τ` with `τ ≤ 0` or
`τ < Real.sqrt m' * ‖WithLp.toLp 2 ψ‖`, `submatrixSVDTruncate Ψ D τ` recovers `Ψ` exactly. -/
theorem submatrixSVDTruncate_stationary_eq_self {m m' n : ℕ} (hm' : 0 < m')
    (ψ : Fin n → ℝ) (rows : Fin m' → Fin m) {D : Matrix.CompactSVD m' n (min m' n)}
    (hD : D.IsOrderedThinSVD
      ((Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ).submatrix rows id))
    {τ : ℝ} (hτ : τ ≤ 0 ∨ τ < Real.sqrt m' * ‖WithLp.toLp 2 ψ‖) :
    submatrixSVDTruncate (Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ) D τ =
      Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ := by
  let Ψ := Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ
  let Ψ' := Matrix.vecMulVec (fun _ : Fin m' ↦ (1 : ℝ)) ψ
  have hsub_eq : Ψ.submatrix rows id = Ψ' := by ext i l; simp [Ψ, Ψ', Matrix.vecMulVec_apply]
  rw [hsub_eq] at hD
  have hspan : ∃ M : Matrix (Fin m) (Fin m') ℝ, Ψ = M * Ψ' :=
    ⟨Matrix.of (fun _ j ↦ if j = (⟨0, hm'⟩ : Fin m') then (1 : ℝ) else 0),
      by ext i l; simp [Ψ, Ψ', Matrix.mul_apply, Matrix.vecMulVec_apply]⟩
  refine submatrixSVDTruncate_eq_self_of_rowSpan hD hspan fun k hk ↦ ?_
  rcases hτ with hle0 | hlt
  · exact lt_of_le_of_lt hle0 hk
  · rwa [(stationary_singularValue_eq_of_pos ψ hD hk).2]

/-- Specialization of `submatrixSVDTruncate_stationary_eq_self` to `Matrix.canonicalThinSVD`,
together with `svdActiveRank = 1` when `0 ≤ τ < Real.sqrt m' * ‖WithLp.toLp 2 ψ‖`. -/
theorem submatrixSVDTruncate_canonicalThinSVD_stationary {m m' n : ℕ}
    (hm' : 0 < m') (ψ : Fin n → ℝ) (rows : Fin m' → Fin m) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < Real.sqrt m' * ‖WithLp.toLp 2 ψ‖) :
    let Ψ := Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) ψ
    let Ψ' := Ψ.submatrix rows id
    submatrixSVDTruncate Ψ (Matrix.canonicalThinSVD Ψ') τ = Ψ ∧
      svdActiveRank (Matrix.canonicalThinSVD Ψ') τ = 1 := by
  intro Ψ Ψ'
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD Ψ'
  refine ⟨submatrixSVDTruncate_stationary_eq_self hm' ψ rows hD (Or.inr hτ), ?_⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hτ; linarith
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin n, ψ l₀ ≠ 0 := Function.ne_iff.mp hψ_ne
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact Fin.elim0 l₀
  have hmin : 0 < min m' n := Nat.lt_min.mpr ⟨hm', hn⟩
  set M' := Matrix.vecMulVec (fun _ : Fin m' ↦ (1 : ℝ)) ψ
  have hsub_eq : Ψ' = M' := by ext i l; simp [Ψ', Ψ, M', Matrix.vecMulVec_apply]
  have hD' : (Matrix.canonicalThinSVD Ψ').IsOrderedThinSVD M' := hsub_eq ▸ hD
  have hrank_pos : 0 < M'.rank := by
    rw [Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨M'.mulVecLin (Pi.single l₀ 1), LinearMap.mem_range_self _ _⟩, fun h0 ↦ ?_⟩
    have hentry := congrFun (congrArg Subtype.val h0) ⟨0, hm'⟩
    simp [M', Matrix.mulVec_single, Matrix.vecMulVec_apply, hl₀] at hentry
  let k₀ : Fin (min m' n) := ⟨0, hmin⟩
  have hs0_pos : 0 < (Matrix.canonicalThinSVD Ψ').s k₀ :=
    (hD'.singularValues_pos_iff_lt_rank k₀).mpr hrank_pos
  have hs0_val := (stationary_singularValue_eq_of_pos ψ hD' hs0_pos).2
  have hfilt : Finset.univ.filter (fun k : Fin (min m' n) ↦ τ < (Matrix.canonicalThinSVD Ψ').s k) =
      {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk_gt ↦ Fin.ext
        (stationary_singularValue_eq_of_pos ψ hD' (lt_of_le_of_lt hτ0 hk_gt)).1,
      fun hk_eq ↦ by subst hk_eq; rwa [hs0_val]⟩
  rw [svdActiveRank_def, hfilt, Finset.card_singleton]

end SubmatrixSVDTruncation

/-! ### 4. Bisection Search and Baseline Intensity Elimination -/

section BaselineElimination

/-- Single step of bisection search for a decreasing function `f` on `[a, b]` (`0 ≤ f a`,
`f b ≤ 0`). -/
noncomputable def bisectionStep (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2; if 0 ≤ f m then (m, ab.2) else (ab.1, m)

theorem bisectionStep_def (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectionStep f ab =
      (let m := (ab.1 + ab.2) / 2; if 0 ≤ f m then (m, ab.2) else (ab.1, m)) := by rfl

/-- `K`-step iterated bisection bracket starting from `[L, R]`. -/
noncomputable def bisectionInterval (f : ℝ → ℝ) (L R : ℝ) : ℕ → ℝ × ℝ
  | 0 => (L, R)
  | K + 1 => bisectionStep f (bisectionInterval f L R K)

@[simp]
theorem bisectionInterval_zero (f : ℝ → ℝ) (L R : ℝ) :
    bisectionInterval f L R 0 = (L, R) := by rfl

@[simp]
theorem bisectionInterval_succ (f : ℝ → ℝ) (L R : ℝ) (K : ℕ) :
    bisectionInterval f L R (K + 1) = bisectionStep f (bisectionInterval f L R K) := by rfl

/-- Midpoint approximation after `K` bisection iterations on `[L, R]`. -/
noncomputable def bisectionApprox (f : ℝ → ℝ) (L R : ℝ) (K : ℕ) : ℝ :=
  ((bisectionInterval f L R K).1 + (bisectionInterval f L R K).2) / 2

theorem bisectionApprox_def (f : ℝ → ℝ) (L R : ℝ) (K : ℕ) :
    bisectionApprox f L R K =
      ((bisectionInterval f L R K).1 + (bisectionInterval f L R K).2) / 2 := by rfl

/-- Any continuous strictly decreasing function `f` on `[L, R]` (`L ≤ R`) with `0 ≤ f L` and
`f R ≤ 0` admits a unique root in `[L, R]`. -/
theorem existsUnique_root_of_strictAntiOn {f : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R)
    (hcont : ContinuousOn f (Set.Icc L R)) (hanti : StrictAntiOn f (Set.Icc L R))
    (hfL : 0 ≤ f L) (hfR : f R ≤ 0) : ∃! x, x ∈ Set.Icc L R ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hLR hcont ⟨hfR, hfL⟩
  exact ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ ↦ hanti.injOn hy hx (hfy.trans hfx.symm)⟩

private lemma bisectionInterval_invariant {f : ℝ → ℝ} {L R x : ℝ}
    (hanti : StrictAntiOn f (Set.Icc L R)) (hx : x ∈ Set.Icc L R) (hfx : f x = 0) (K : ℕ) :
    L ≤ (bisectionInterval f L R K).1 ∧ (bisectionInterval f L R K).1 ≤ x ∧
      x ≤ (bisectionInterval f L R K).2 ∧ (bisectionInterval f L R K).2 ≤ R ∧
      (bisectionInterval f L R K).2 - (bisectionInterval f L R K).1 = (R - L) / 2 ^ K := by
  induction K with
  | zero => simp [hx.1, hx.2]
  | succ K ih =>
    rcases ih with ⟨hLa, hax, hxb, hbR, hlen⟩
    rw [bisectionInterval_succ, bisectionStep_def]
    set a := (bisectionInterval f L R K).1
    set b := (bisectionInterval f L R K).2
    have hmIcc : (a + b) / 2 ∈ Set.Icc L R := ⟨by linarith, by linarith⟩
    by_cases hfm : 0 ≤ f ((a + b) / 2)
    · simp only [hfm, ↓reduceIte]
      have hmx : (a + b) / 2 ≤ x := by by_contra hlt; linarith [hanti hx hmIcc (not_le.mp hlt)]
      refine ⟨by linarith, hmx, hxb, hbR, ?_⟩
      rw [show b - (a + b) / 2 = (b - a) / 2 by ring, hlen, div_div, ← pow_succ]
    · simp only [hfm, ↓reduceIte]
      have hxm : x ≤ (a + b) / 2 := by by_contra hlt; linarith [hanti hmIcc hx (not_le.mp hlt)]
      refine ⟨hLa, hax, hxm, by linarith, ?_⟩
      rw [show (a + b) / 2 - a = (b - a) / 2 by ring, hlen, div_div, ← pow_succ]

/-- Geometric error bound `|bisectionApprox f L R K - x| ≤ (R - L) / 2 ^ (K + 1)` after `K`
bisection steps for the root `x ∈ [L, R]` of a strictly decreasing function `f`. -/
theorem abs_bisectionApprox_sub_root_le {f : ℝ → ℝ} {L R x : ℝ}
    (hanti : StrictAntiOn f (Set.Icc L R)) (hx : x ∈ Set.Icc L R) (hfx : f x = 0) (K : ℕ) :
    |bisectionApprox f L R K - x| ≤ (R - L) / 2 ^ (K + 1) := by
  obtain ⟨_, hax, hxb, _, hlen⟩ := bisectionInterval_invariant hanti hx hfx K
  rw [bisectionApprox_def, pow_succ, ← div_div, ← hlen, abs_le]; constructor <;> linarith

/-- Weakened form `|bisectionApprox f L R K - x| ≤ (R - L) / 2 ^ K` of the bisection error bound. -/
theorem abs_bisectionApprox_sub_root_le_div_two_pow {f : ℝ → ℝ} {L R x : ℝ}
    (hanti : StrictAntiOn f (Set.Icc L R)) (hx : x ∈ Set.Icc L R) (hfx : f x = 0) (K : ℕ) :
    |bisectionApprox f L R K - x| ≤ (R - L) / 2 ^ K := by
  have hLR : 0 ≤ R - L := sub_nonneg.mpr (hx.1.trans hx.2)
  refine (abs_bisectionApprox_sub_root_le hanti hx hfx K).trans ?_
  rw [pow_succ, ← div_div]; exact div_le_self (div_nonneg hLR (by positivity)) (by norm_num)

/-- Batch first-order residual `∑_m ∑_t h * (y_{m,t} / (1 - exp(-h * (μ + a_{m,t}))) - 1)` for
eliminating the scalar baseline intensity `μ` in the time-only model. -/
noncomputable def timeOnlyElimMuResidual {α : Type*} [Fintype α] {N : ℕ} (h : ℝ)
    (y a : α → Fin N → ℝ) (μ : ℝ) : ℝ :=
  ∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (μ + a m t))) - 1)

theorem timeOnlyElimMuResidual_def {α : Type*} [Fintype α] {N : ℕ} (h : ℝ)
    (y a : α → Fin N → ℝ) (μ : ℝ) :
    timeOnlyElimMuResidual h y a μ =
      ∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (μ + a m t))) - 1) := by rfl

/-- Strict antitonicity of `timeOnlyElimMuResidual h y a` on the feasible domain
`{μ | ∀ m t, -a m t < μ}` whenever `0 < h`, `y ≥ 0`, and at least one `(m, t)` has `y m t > 0`. -/
theorem strictAntiOn_timeOnlyElimMuResidual {α : Type*} [Fintype α] {N : ℕ} {h : ℝ}
    (hh : 0 < h) {y a : α → Fin N → ℝ} (hy : ∀ m t, 0 ≤ y m t) (hpos : ∃ m t, 0 < y m t) :
    StrictAntiOn (timeOnlyElimMuResidual h y a) {μ : ℝ | ∀ m t, -a m t < μ} := by
  classical
  intro μ₁ hμ₁ μ₂ hμ₂ hlt; obtain ⟨m₀, t₀, hy₀⟩ := hpos
  simp only [timeOnlyElimMuResidual_def, ← Fintype.sum_prod_type']
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(m₀, t₀), Finset.mem_univ _, ?_⟩
  · have hm1 : 0 < μ₁ + a p.1 p.2 := by linarith [hμ₁ p.1 p.2]
    have hexp : Real.exp (-h * (μ₂ + a p.1 p.2)) < Real.exp (-h * (μ₁ + a p.1 p.2)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hd1 : 0 < 1 - Real.exp (-h * (μ₁ + a p.1 p.2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_left (hy p.1 p.2) hd1 (by linarith)) 1) hh.le
  · have hm1 : 0 < μ₁ + a m₀ t₀ := by linarith [hμ₁ m₀ t₀]
    have hexp : Real.exp (-h * (μ₂ + a m₀ t₀)) < Real.exp (-h * (μ₁ + a m₀ t₀)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hd1 : 0 < 1 - Real.exp (-h * (μ₁ + a m₀ t₀)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (div_lt_div_of_pos_left hy₀ hd1 (by linarith)) 1) hh

/-- Explicit lower bracket `-a m₀ t₀ + y m₀ t₀ / (|α| * N * h)` for `timeOnlyElimMuResidual`. -/
noncomputable def timeOnlyElimMuLower (α : Type*) [Fintype α] {N : ℕ} (h : ℝ)
    (y a : α → Fin N → ℝ) (m₀ : α) (t₀ : Fin N) : ℝ :=
  -a m₀ t₀ + y m₀ t₀ / (((Fintype.card α * N : ℕ) : ℝ) * h)

/-- Explicit upper bracket for `timeOnlyElimMuResidual`. -/
noncomputable def timeOnlyElimMuUpper {α : Type*} [Fintype α] {N : ℕ} (h : ℝ)
    (y a : α → Fin N → ℝ) (m₀ : α) (t₀ : Fin N) : ℝ :=
  let Kcard : ℝ := ((Fintype.card α * N : ℕ) : ℝ)
  let Sy : ℝ := ∑ m : α, ∑ t : Fin N, y m t
  max (timeOnlyElimMuLower α h y a m₀ t₀) (-a m₀ t₀ - Real.log ((Kcard - Sy) / Kcard) / h)

/-- Explicit bisection bracket `[L, R]` inside `{μ | ∀ m t, -a m t < μ}` on which
`0 ≤ timeOnlyElimMuResidual h y a L` and `timeOnlyElimMuResidual h y a R ≤ 0`. -/
theorem timeOnlyElimMuBracket_spec {α : Type*} [Fintype α] {N : ℕ} {h : ℝ} (hh : 0 < h)
    {y a : α → Fin N → ℝ} (hy : ∀ m t, y m t ∈ Set.Icc (0 : ℝ) 1)
    (hlt1 : ∃ m₁ t₁, y m₁ t₁ < 1) (m₀ : α) (t₀ : Fin N)
    (hy₀ : 0 < y m₀ t₀) (hamin : ∀ m t, a m₀ t₀ ≤ a m t) :
    let L := timeOnlyElimMuLower α h y a m₀ t₀
    let R := timeOnlyElimMuUpper h y a m₀ t₀
    (∀ m t, -a m t < L) ∧ L ≤ R ∧
      0 ≤ timeOnlyElimMuResidual h y a L ∧ timeOnlyElimMuResidual h y a R ≤ 0 := by
  classical
  intro L R
  have hK_pos_nat : 0 < Fintype.card α * N := Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨m₀⟩) t₀.pos
  set Kcard : ℝ := ((Fintype.card α * N : ℕ) : ℝ)
  have hK_pos : 0 < Kcard := Nat.cast_pos.mpr hK_pos_nat
  have hL_gt : -a m₀ t₀ < L := by
    dsimp [L, timeOnlyElimMuLower]; linarith [div_pos hy₀ (mul_pos hK_pos hh)]
  have hdom : ∀ m t, -a m t < L := fun m t ↦ by linarith [hamin m t]
  refine ⟨hdom, le_max_left _ _, ?_, ?_⟩
  · have hLa0 : L + a m₀ t₀ = y m₀ t₀ / (Kcard * h) := by
      dsimp [L, timeOnlyElimMuLower, Kcard]; ring
    have hLa0_pos : 0 < L + a m₀ t₀ := by linarith
    have hexp_le : 1 - Real.exp (-h * (L + a m₀ t₀)) ≤ h * (L + a m₀ t₀) := by
      linarith [Real.add_one_le_exp (-h * (L + a m₀ t₀))]
    have hd0_pos : 0 < 1 - Real.exp (-h * (L + a m₀ t₀)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hterm0 : Kcard * h ≤ h * (y m₀ t₀ / (1 - Real.exp (-h * (L + a m₀ t₀)))) := by
      have hdiv := div_le_div_of_nonneg_left hy₀.le hd0_pos hexp_le
      have hh0 : h ≠ 0 := hh.ne'
      have hy0_ne : y m₀ t₀ ≠ 0 := hy₀.ne'
      have heq : h * (y m₀ t₀ / (h * (L + a m₀ t₀))) = Kcard * h := by rw [hLa0]; field_simp
      linarith [mul_le_mul_of_nonneg_left hdiv hh.le]
    have hsum_pos : h * (y m₀ t₀ / (1 - Real.exp (-h * (L + a m₀ t₀)))) ≤
        ∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (L + a m t)))) := by
      simp only [← Fintype.sum_prod_type']
      refine Finset.single_le_sum (f := fun p : α × Fin N ↦
        h * (y p.1 p.2 / (1 - Real.exp (-h * (L + a p.1 p.2))))) (fun p _ ↦ ?_)
        (Finset.mem_univ (m₀, t₀))
      have hp_pos : 0 < L + a p.1 p.2 := by linarith [hdom p.1 p.2]
      have hdp : 0 < 1 - Real.exp (-h * (L + a p.1 p.2)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      exact mul_nonneg hh.le (div_nonneg (hy p.1 p.2).1 hdp.le)
    rw [timeOnlyElimMuResidual_def]
    have hsplit : (∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (L + a m t))) - 1)) =
        (∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (L + a m t))))) - Kcard * h := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Kcard, Nat.cast_mul]; ring
    linarith
  · set Sy : ℝ := ∑ m : α, ∑ t : Fin N, y m t
    obtain ⟨m₁, t₁, hm₁⟩ := hlt1
    have hSy_lt : Sy < Kcard := by
      have h1 : (∑ m : α, ∑ t : Fin N, y m t) < ∑ _m : α, ∑ _t : Fin N, (1 : ℝ) := by
        simp only [← Fintype.sum_prod_type']
        exact Finset.sum_lt_sum (fun p _ ↦ (hy p.1 p.2).2) ⟨(m₁, t₁), Finset.mem_univ _, hm₁⟩
      simpa [Sy, Kcard, Nat.cast_mul] using h1
    have hSy_pos : 0 < Sy := by
      simp only [Sy, ← Fintype.sum_prod_type']
      exact lt_of_lt_of_le hy₀ (Finset.single_le_sum (f := fun p : α × Fin N ↦ y p.1 p.2)
        (fun p _ ↦ (hy p.1 p.2).1) (Finset.mem_univ (m₀, t₀)))
    set θ : ℝ := (Kcard - Sy) / Kcard
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hSy_lt) hK_pos
    have hR_ge : -a m₀ t₀ - Real.log θ / h ≤ R := by
      simpa only [R, timeOnlyElimMuUpper, Kcard, Sy, θ] using
        le_max_right (timeOnlyElimMuLower α h y a m₀ t₀)
          (-a m₀ t₀ - Real.log ((Kcard - Sy) / Kcard) / h)
    have hterm_le : ∀ (m : α) (t : Fin N),
        y m t / (1 - Real.exp (-h * (R + a m t))) ≤ y m t / (Sy / Kcard) := fun m t ↦ by
      have hRa : -Real.log θ / h ≤ R + a m t :=
        calc -Real.log θ / h = (-a m₀ t₀ - Real.log θ / h) + a m₀ t₀ := by ring
          _ ≤ R + a m t := add_le_add hR_ge (hamin m t)
      have hh0 : h ≠ 0 := hh.ne'
      have hmul : -h * (R + a m t) ≤ Real.log θ := by
        have := mul_le_mul_of_nonneg_left hRa hh.le
        have hcancel : h * (-Real.log θ / h) = -Real.log θ := by field_simp
        linarith
      have hexp : Real.exp (-h * (R + a m t)) ≤ θ := by
        rw [← Real.exp_log hθ_pos]; exact Real.exp_le_exp.mpr hmul
      have hK0 : Kcard ≠ 0 := hK_pos.ne'
      have hsum1 : θ + Sy / Kcard = 1 := by dsimp [θ]; field_simp; ring
      exact div_le_div_of_nonneg_left (hy m t).1 (div_pos hSy_pos hK_pos) (by linarith)
    rw [timeOnlyElimMuResidual_def]
    have hsum_le : (∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (R + a m t))) - 1)) ≤
        ∑ m : α, ∑ t : Fin N, h * (y m t / (Sy / Kcard) - 1) :=
      Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hterm_le m t) 1) hh.le
    have hrhs_zero : (∑ m : α, ∑ t : Fin N, h * (y m t / (Sy / Kcard) - 1)) = 0 := by
      have hpull : (∑ m : α, ∑ t : Fin N, y m t / (Sy / Kcard)) = Sy / (Sy / Kcard) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Sy]
      have hSy0 : Sy ≠ 0 := hSy_pos.ne'
      have hK0 : Kcard ≠ 0 := hK_pos.ne'
      have hsimp : Sy / (Sy / Kcard) = Kcard := by field_simp
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, hpull, hsimp,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [Kcard]; push_cast; ring
    linarith

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence and uniqueness of the scalar baseline solution `μ*` to
`timeOnlyElimMuResidual h y a μ* = 0` on `{μ | ∀ m t, -a m t < μ}` when `0 < h`, `y ∈ [0, 1]`,
at least one non-event occurs, and an active event `(m₀, t₀)` achieves the minimum offset
`a m₀ t₀`. -/
theorem existsUnique_timeOnlyElimMuRoot {α : Type*} [Fintype α] {N : ℕ} {h : ℝ}
    (hh : 0 < h) {y a : α → Fin N → ℝ} (hy : ∀ m t, y m t ∈ Set.Icc (0 : ℝ) 1)
    (hlt1 : ∃ m₁ t₁, y m₁ t₁ < 1) {m₀ : α} {t₀ : Fin N}
    (hy₀ : 0 < y m₀ t₀) (hamin : ∀ m t, a m₀ t₀ ≤ a m t) :
    ∃! μ : ℝ, (∀ m t, -a m t < μ) ∧ timeOnlyElimMuResidual h y a μ = 0 := by
  let L := timeOnlyElimMuLower α h y a m₀ t₀
  let R := timeOnlyElimMuUpper h y a m₀ t₀
  obtain ⟨hdomL, hLR, hfL, hfR⟩ := timeOnlyElimMuBracket_spec hh hy hlt1 m₀ t₀ hy₀ hamin
  have hanti_all : StrictAntiOn (timeOnlyElimMuResidual h y a) {μ : ℝ | ∀ m t, -a m t < μ} :=
    strictAntiOn_timeOnlyElimMuResidual hh (fun m t ↦ (hy m t).1) ⟨m₀, t₀, hy₀⟩
  have hsub : Set.Icc L R ⊆ {μ : ℝ | ∀ m t, -a m t < μ} :=
    fun μ hμ m t ↦ lt_of_lt_of_le (hdomL m t) hμ.1
  have hcont : ContinuousOn (timeOnlyElimMuResidual h y a) (Set.Icc L R) := by
    have hfun : timeOnlyElimMuResidual h y a = fun z ↦
        ∑ m : α, ∑ t : Fin N, h * (y m t / (1 - Real.exp (-h * (z + a m t))) - 1) :=
      funext fun z ↦ timeOnlyElimMuResidual_def h y a z
    rw [hfun]
    refine continuousOn_finset_sum_real Finset.univ fun m _ ↦
      continuousOn_finset_sum_real Finset.univ fun t _ ↦
        continuousOn_const.mul ((continuousOn_const.div ?_ fun μ hμ ↦ ?_).sub continuousOn_const)
    · exact continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)))
    · have hpos_sum : 0 < μ + a m t := by linarith [hsub hμ m t]
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  obtain ⟨μ, ⟨hμIcc, hfμ⟩, _⟩ :=
    existsUnique_root_of_strictAntiOn hLR hcont (hanti_all.mono hsub) hfL hfR
  exact ⟨μ, ⟨hsub hμIcc, hfμ⟩,
    fun μ' ⟨hμ'dom, hfμ'⟩ ↦ hanti_all.injOn hμ'dom (hsub hμIcc) (hfμ'.trans hfμ.symm)⟩

/-- Batch constant term
`∑_m ∑_t (h * (ȳ_{m,t} / (1 - exp(-h * Λ̄_{m,t})) - 1) - ȳ_{m,t} / Λ̄_{m,t})`
in the decoupled Gauss–Seidel baseline elimination equation on a network. -/
noncomputable def networkGaussSeidelBatchConst {α : Type*} [Fintype α] {N : ℕ}
    (h : ℝ) (yBar ΛBar : α → Fin N → ℝ) : ℝ :=
  ∑ m : α, ∑ t : Fin N,
    (h * (yBar m t / (1 - Real.exp (-h * ΛBar m t)) - 1) - yBar m t / ΛBar m t)

theorem networkGaussSeidelBatchConst_def {α : Type*} [Fintype α] {N : ℕ}
    (h : ℝ) (yBar ΛBar : α → Fin N → ℝ) :
    networkGaussSeidelBatchConst h yBar ΛBar =
      ∑ m : α, ∑ t : Fin N,
        (h * (yBar m t / (1 - Real.exp (-h * ΛBar m t)) - 1) - yBar m t / ΛBar m t) := by rfl

/-- On any nonempty batch (`Nonempty α`, `0 < N`) with `0 < h`, `0 < ΛBar m t`, and
`yBar m t ≤ 1`, the Gauss–Seidel batch constant `networkGaussSeidelBatchConst h yBar ΛBar` is
strictly negative. -/
theorem networkGaussSeidelBatchConst_neg {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (hN : 0 < N) {h : ℝ} (hh : 0 < h) {yBar ΛBar : α → Fin N → ℝ}
    (hy : ∀ m t, yBar m t ≤ 1) (hΛ : ∀ m t, 0 < ΛBar m t) :
    networkGaussSeidelBatchConst h yBar ΛBar < 0 := by
  classical
  rw [networkGaussSeidelBatchConst_def, ← Fintype.sum_prod_type']
  refine Finset.sum_neg (fun p _ ↦ ?_) ⟨(Classical.arbitrary α, ⟨0, hN⟩), Finset.mem_univ _⟩
  rw [neg_mul]; set x := h * ΛBar p.1 p.2
  have hx : 0 < x := mul_pos hh (hΛ p.1 p.2)
  have h1exp : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_ge : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have hdiff_nonneg : 0 ≤ h / (1 - Real.exp (-x)) - 1 / ΛBar p.1 p.2 := by
    have hmul := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h1exp hexp_ge) hh.le
    have hh0 : h ≠ 0 := hh.ne'
    have hΛ0 : ΛBar p.1 p.2 ≠ 0 := (hΛ p.1 p.2).ne'
    have hrew : h * (1 / x) = 1 / ΛBar p.1 p.2 := by dsimp [x]; field_simp
    have hrew2 : h * (1 / (1 - Real.exp (-x))) = h / (1 - Real.exp (-x)) := by ring
    linarith
  have hle1 := mul_le_mul_of_nonneg_right (hy p.1 p.2) hdiff_nonneg
  have hstrict : h / (1 - Real.exp (-x)) - 1 / ΛBar p.1 p.2 - h < 0 := by
    have hlt_exp : 1 + x < Real.exp x := by simpa only [add_comm] using Real.add_one_lt_exp hx.ne'
    have hmul_exp : (1 + x) * Real.exp (-x) < 1 := by
      have := mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos (-x))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hnum : h * ΛBar p.1 p.2 * Real.exp (-x) - (1 - Real.exp (-x)) < 0 := by
      dsimp [x] at hmul_exp; linarith
    have hfrac := div_neg_of_neg_of_pos hnum (mul_pos h1exp (hΛ p.1 p.2))
    have hd1 : 1 - Real.exp (-x) ≠ 0 := h1exp.ne'
    have hd2 : ΛBar p.1 p.2 ≠ 0 := (hΛ p.1 p.2).ne'
    have heq : h / (1 - Real.exp (-x)) - 1 / ΛBar p.1 p.2 - h =
        (h * ΛBar p.1 p.2 * Real.exp (-x) - (1 - Real.exp (-x))) /
          ((1 - Real.exp (-x)) * ΛBar p.1 p.2) := by field_simp; ring
    rwa [heq]
  have hlin : h * (yBar p.1 p.2 / (1 - Real.exp (-x)) - 1) - yBar p.1 p.2 / ΛBar p.1 p.2 =
      yBar p.1 p.2 * (h / (1 - Real.exp (-x)) - 1 / ΛBar p.1 p.2) - h := by ring
  linarith

/-- Decoupled per-node Gauss–Seidel residual `C_batch + ∑_m ∑_t y_u(m, t) / (μ_u + a_u(m, t))`
for updating baseline intensity `μ_u` at node `u`. -/
noncomputable def networkGaussSeidelResidual {α : Type*} [Fintype α] {N : ℕ}
    (C_batch : ℝ) (y_u a_u : α → Fin N → ℝ) (μ_u : ℝ) : ℝ :=
  C_batch + ∑ m : α, ∑ t : Fin N, y_u m t / (μ_u + a_u m t)

theorem networkGaussSeidelResidual_def {α : Type*} [Fintype α] {N : ℕ}
    (C_batch : ℝ) (y_u a_u : α → Fin N → ℝ) (μ_u : ℝ) :
    networkGaussSeidelResidual C_batch y_u a_u μ_u =
      C_batch + ∑ m : α, ∑ t : Fin N, y_u m t / (μ_u + a_u m t) := by rfl

/-- Strict antitonicity of `networkGaussSeidelResidual C_batch y_u a_u` on
`{μ_u | ∀ m t, -a_u m t < μ_u}` whenever `y_u ≥ 0` and at least one `(m, t)` has `y_u m t > 0`. -/
theorem strictAntiOn_networkGaussSeidelResidual {α : Type*} [Fintype α] {N : ℕ}
    (C_batch : ℝ) {y_u a_u : α → Fin N → ℝ} (hy : ∀ m t, 0 ≤ y_u m t)
    (hpos : ∃ m t, 0 < y_u m t) :
    StrictAntiOn (networkGaussSeidelResidual C_batch y_u a_u)
      {μ_u : ℝ | ∀ m t, -a_u m t < μ_u} := by
  classical
  intro μ₁ hμ₁ μ₂ hμ₂ hlt; obtain ⟨m₀, t₀, hy₀⟩ := hpos
  simp only [networkGaussSeidelResidual_def]
  have hsum : (∑ m : α, ∑ t : Fin N, y_u m t / (μ₂ + a_u m t)) <
      ∑ m : α, ∑ t : Fin N, y_u m t / (μ₁ + a_u m t) := by
    simp only [← Fintype.sum_prod_type']
    refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(m₀, t₀), Finset.mem_univ _, ?_⟩
    · exact div_le_div_of_nonneg_left (hy p.1 p.2) (by linarith [hμ₁ p.1 p.2]) (by linarith)
    · exact div_lt_div_of_pos_left hy₀ (by linarith [hμ₁ m₀ t₀]) (by linarith)
  linarith

/-- Existence and uniqueness of the decoupled node baseline root `μ_u*` solving
`networkGaussSeidelResidual C_batch y_u a_u μ_u* = 0` on `{μ_u | ∀ m t, -a_u m t < μ_u}` whenever
`C_batch < 0`, `y_u ≥ 0`, and an active node event `(m₀, t₀)` achieves the minimum offset
`a_u m₀ t₀`. -/
theorem existsUnique_networkGaussSeidelRoot {α : Type*} [Fintype α] {N : ℕ}
    {C_batch : ℝ} (hC : C_batch < 0) {y_u a_u : α → Fin N → ℝ}
    (hy : ∀ m t, 0 ≤ y_u m t) {m₀ : α} {t₀ : Fin N}
    (hy₀ : 0 < y_u m₀ t₀) (hamin : ∀ m t, a_u m₀ t₀ ≤ a_u m t) :
    ∃! μ_u : ℝ, (∀ m t, -a_u m t < μ_u) ∧
      networkGaussSeidelResidual C_batch y_u a_u μ_u = 0 := by
  classical
  have hnegC : 0 < -C_batch := neg_pos.mpr hC
  let Su : ℝ := ∑ m : α, ∑ t : Fin N, y_u m t
  have hle_Su : y_u m₀ t₀ ≤ Su := by
    simp only [Su, ← Fintype.sum_prod_type']
    exact Finset.single_le_sum (f := fun p : α × Fin N ↦ y_u p.1 p.2)
      (fun p _ ↦ hy p.1 p.2) (Finset.mem_univ (m₀, t₀))
  have hSu_pos : 0 < Su := lt_of_lt_of_le hy₀ hle_Su
  let L : ℝ := -a_u m₀ t₀ + y_u m₀ t₀ / (-C_batch)
  let R : ℝ := -a_u m₀ t₀ + Su / (-C_batch)
  have hLR : L ≤ R := by dsimp [L, R]; linarith [div_le_div_of_nonneg_right hle_Su hnegC.le]
  have hdomL : ∀ m t, -a_u m t < L := fun m t ↦ by
    dsimp [L]; linarith [div_pos hy₀ hnegC, hamin m t]
  have hsub : Set.Icc L R ⊆ {μ_u : ℝ | ∀ m t, -a_u m t < μ_u} :=
    fun μ hμ m t ↦ lt_of_lt_of_le (hdomL m t) hμ.1
  have hfL : 0 ≤ networkGaussSeidelResidual C_batch y_u a_u L := by
    rw [networkGaussSeidelResidual_def]
    have hsingle : y_u m₀ t₀ / (L + a_u m₀ t₀) ≤
        ∑ m : α, ∑ t : Fin N, y_u m t / (L + a_u m t) := by
      simp only [← Fintype.sum_prod_type']
      exact Finset.single_le_sum (f := fun p : α × Fin N ↦ y_u p.1 p.2 / (L + a_u p.1 p.2))
        (fun p _ ↦ div_nonneg (hy p.1 p.2) (by linarith [hdomL p.1 p.2]))
        (Finset.mem_univ (m₀, t₀))
    have hLa0 : L + a_u m₀ t₀ = y_u m₀ t₀ / (-C_batch) := by dsimp [L]; ring
    have hy0_ne : y_u m₀ t₀ ≠ 0 := hy₀.ne'
    have hC_ne : -C_batch ≠ 0 := hnegC.ne'
    have hval : y_u m₀ t₀ / (L + a_u m₀ t₀) = -C_batch := by rw [hLa0]; field_simp
    linarith
  have hfR : networkGaussSeidelResidual C_batch y_u a_u R ≤ 0 := by
    rw [networkGaussSeidelResidual_def]
    have hsum_le : (∑ m : α, ∑ t : Fin N, y_u m t / (R + a_u m t)) ≤
        ∑ m : α, ∑ t : Fin N, y_u m t / (Su / (-C_batch)) :=
      Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦
        div_le_div_of_nonneg_left (hy m t) (div_pos hSu_pos hnegC)
          (by dsimp [R]; linarith [hamin m t])
    have hpull : (∑ m : α, ∑ t : Fin N, y_u m t / (Su / (-C_batch))) = Su / (Su / (-C_batch)) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Su]
    have hSu_ne : Su ≠ 0 := hSu_pos.ne'
    have hC_ne : -C_batch ≠ 0 := hnegC.ne'
    have hrhs : Su / (Su / (-C_batch)) = -C_batch := by field_simp
    linarith
  have hanti_all := strictAntiOn_networkGaussSeidelResidual C_batch (a_u := a_u) hy ⟨m₀, t₀, hy₀⟩
  have hcont : ContinuousOn (networkGaussSeidelResidual C_batch y_u a_u) (Set.Icc L R) := by
    have hfun : networkGaussSeidelResidual C_batch y_u a_u = fun z ↦
        C_batch + ∑ m : α, ∑ t : Fin N, y_u m t / (z + a_u m t) :=
      funext fun z ↦ networkGaussSeidelResidual_def C_batch y_u a_u z
    rw [hfun]
    refine continuousOn_const.add (continuousOn_finset_sum_real Finset.univ fun m _ ↦
      continuousOn_finset_sum_real Finset.univ fun t _ ↦
        continuousOn_const.div (continuousOn_id.add continuousOn_const) fun μ hμ ↦ ?_)
    exact (by linarith [hsub hμ m t] : 0 < μ + a_u m t).ne'
  obtain ⟨μ_u, ⟨hμIcc, hfμ⟩, _⟩ :=
    existsUnique_root_of_strictAntiOn hLR hcont (hanti_all.mono hsub) hfL hfR
  exact ⟨μ_u, ⟨hsub hμIcc, hfμ⟩,
    fun μ' ⟨hμ'dom, hfμ'⟩ ↦ hanti_all.injOn hμ'dom (hsub hμIcc) (hfμ'.trans hfμ.symm)⟩

/-- Convex moving-average baseline update `μ_{new} = (1 - ω) * μ + ω * μTilde` (e.g. `ω = 0.1`
giving `0.9 * μ + 0.1 * μTilde`). -/
def convexBaselineUpdate (ω μ μTilde : ℝ) : ℝ := (1 - ω) * μ + ω * μTilde

theorem convexBaselineUpdate_def (ω μ μTilde : ℝ) :
    convexBaselineUpdate ω μ μTilde = (1 - ω) * μ + ω * μTilde := by rfl

/-- Invariance of any closed baseline interval `[b, B]` under `convexBaselineUpdate` for
`ω ∈ [0, 1]`. -/
theorem convexBaselineUpdate_mem_Icc {ω b B μ μTilde : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ ∈ Set.Icc b B) (hμTilde : μTilde ∈ Set.Icc b B) :
    convexBaselineUpdate ω μ μTilde ∈ Set.Icc b B := by
  rw [convexBaselineUpdate_def]
  exact ⟨by nlinarith [hω.1, hω.2, hμ.1, hμTilde.1], by nlinarith [hω.1, hω.2, hμ.2, hμTilde.2]⟩

end BaselineElimination

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness instantiating the logarithmic and quadratic barriers, temporal
smoothness penalty, middle-chunk low-rank SVD truncation on a `4 × 2` stationary rank-one matrix
(`N = 2`, `N' = 2`), and bisection baseline root-finding on a concrete `N = 2` trajectory batch. -/
theorem exists_kernelRegularization_witness :
    ∃ (Ψ : Matrix (Fin 4) (Fin 2) ℝ) (y a : Unit → Fin 2 → ℝ),
      0 < logBarrier (1 / 2) (1 / 4) ∧
      0 < quadBarrier (1 / 2) (1 / 4) ∧
      HasDerivAt (truncatedQuadBarrier (1 / 2)) 0 (1 / 2) ∧
      0 < matrixSmoothnessPenalty 1 Ψ ∧
      submatrixSVDTruncate Ψ
        (Matrix.canonicalThinSVD
          (middleChunkSubmatrix (by decide : 0 < 2) (by decide : 2 ≤ 2) Ψ)) (1 / 2) = Ψ ∧
      svdActiveRank
        (Matrix.canonicalThinSVD
          (middleChunkSubmatrix (by decide : 0 < 2) (by decide : 2 ≤ 2) Ψ)) (1 / 2) = 1 ∧
      (∃! μ : ℝ, (∀ m t, -a m t < μ) ∧ timeOnlyElimMuResidual 1 y a μ = 0) ∧
      (∃! μ_u : ℝ, (∀ m t, -a m t < μ_u) ∧ networkGaussSeidelResidual (-1) y a μ_u = 0) := by
  let ψ : Fin 2 → ℝ := ![1, 1 / 2]
  let Ψ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.vecMulVec (fun _ : Fin 4 ↦ (1 : ℝ)) ψ
  let y : Unit → Fin 2 → ℝ := fun _ t ↦ if t.1 = 0 then 1 else 0
  let a : Unit → Fin 2 → ℝ := fun _ t ↦ if t.1 = 0 then 0 else 1 / 2
  have hnorm : (1 / 2 : ℝ) < Real.sqrt ((2 - 2 + 1 : ℕ) : ℝ) * ‖WithLp.toLp 2 ψ‖ := by
    have hsq : ‖WithLp.toLp 2 ψ‖ ^ 2 = 5 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [ψ]
    have hlt_norm : (1 / 2 : ℝ) < ‖WithLp.toLp 2 ψ‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hsq]; norm_num)
    simpa using hlt_norm
  obtain ⟨hsvd_eq, hsvd_rank⟩ := submatrixSVDTruncate_canonicalThinSVD_stationary
    (by decide : 0 < 2 - 2 + 1) ψ (middleChunkRow (by decide) (by decide)) (by norm_num) hnorm
  refine ⟨Ψ, y, a, logBarrier_pos_of_lt (by norm_num) (by norm_num) (by norm_num),
    quadBarrier_pos_of_lt (by norm_num) (by norm_num),
    by simpa [truncatedQuadBarrierDeriv] using hasDerivAt_truncatedQuadBarrier (1 / 2) (1 / 2),
    ?_, hsvd_eq, hsvd_rank, ?_, ?_⟩
  · rw [matrixSmoothnessPenalty_stationary_eq, Fin.sum_univ_one]
    norm_num [ψ]
  · refine existsUnique_timeOnlyElimMuRoot (by norm_num) ?_ ⟨(), 1, by norm_num [y]⟩
      (m₀ := ()) (t₀ := 0) (by norm_num [y]) ?_
    · intro _ t; fin_cases t <;> norm_num [y]
    · intro _ t; fin_cases t <;> norm_num [a]
  · refine existsUnique_networkGaussSeidelRoot (by norm_num) ?_
      (m₀ := ()) (t₀ := 0) (by norm_num [y]) ?_
    · intro _ t; fin_cases t <;> norm_num [y]
    · intro _ t; fin_cases t <;> norm_num [a]

end Witness

end Papers.arxiv_2411_02694
