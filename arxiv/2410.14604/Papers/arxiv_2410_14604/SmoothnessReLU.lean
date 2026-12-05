/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Hsin Wang, Justin Baker, Cory Hauck,
   Bao Wang, "Learning to Control the Smoothness of Graph Convolutional Network Features",
   arXiv:2410.14604 (v1), https://arxiv.org/abs/2410.14604v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14604.ActivationGeometry

import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized Smoothness Control for ReLU Activations

Formalizes the exact normalized smoothness characterization of ReLU applied to shifted node
signals `\mathbf{z}(\alpha) = \mathbf{z} - \alpha \mathbf{e}` on connected finite simple graphs
with non-eigenspace component `\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}`:

1. **Normalized coordinates and minimum smoothness**: defines `weightedSignal`
   (`\mathbf{x} = \tilde{\mathbf{D}}^{-1/2} \mathbf{z}`), `maxWeightedSignal`, and
   `reluMinSmoothness` (`\sqrt{(\sum_{x_v = \max x} d_v) / \sum_w d_w}`), together with strict
   positivity and the strict upper bound `< 1` when
   `\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}`.
2. **Threshold and plateau behavior**: characterizes the vanishing locus
   `actVec Real.relu (shiftedVec G z α) = 0 ↔ c * maxWeightedSignal G z ≤ α`, constant value `1`
   above the threshold, and attainment of `reluMinSmoothness G z` between the second-largest
   coordinate of `weightedSignal G z` and `maxWeightedSignal G z`.
3. **Monotonicity, continuity, and range**: proves antitone monotonicity on
   `(-∞, c * maxWeightedSignal G z)` via breakpoint induction and Cauchy–Schwarz, continuity on
   the same half-infinite interval, and the exact range `[reluMinSmoothness G z, 1]`
   (`prop:smoothness-control-relu`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.14604v1`):
- Section 4: .
- Appendix C: proof of Proposition `\ref{prop:smoothness-control-relu}`.
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Normalized Coordinates and Minimum ReLU Smoothness -/

section NormalizedCoordinates

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Normalized signal coordinates `\mathbf{x} = \tilde{\mathbf{D}}^{-1/2} \mathbf{z}` with
entries `z_v / \sqrt{d_v}`. -/
noncomputable def weightedSignal (z : EuclideanSpace ℝ V) (v : V) : ℝ :=
  z v / Real.sqrt (G.augDeg v)

/-- Definitional expansion of `weightedSignal`. -/
theorem weightedSignal_def (z : EuclideanSpace ℝ V) :
    weightedSignal G z = fun v ↦ z v / Real.sqrt (G.augDeg v) := by rfl

/-- Entrywise evaluation of `weightedSignal`. -/
@[simp, grind =]
theorem weightedSignal_apply (z : EuclideanSpace ℝ V) (v : V) :
    weightedSignal G z v = z v / Real.sqrt (G.augDeg v) := by rfl

/-- Maximum normalized coordinate `\max_{v \in V} x_v` of `weightedSignal G z`. -/
noncomputable def maxWeightedSignal [Nonempty V] (z : EuclideanSpace ℝ V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (weightedSignal G z)

/-- Definitional expansion of `maxWeightedSignal`. -/
theorem maxWeightedSignal_def [Nonempty V] (z : EuclideanSpace ℝ V) :
    maxWeightedSignal G z = Finset.univ.sup' Finset.univ_nonempty (weightedSignal G z) := by rfl

/-- Every coordinate `weightedSignal G z v` is at most `maxWeightedSignal G z`. -/
theorem weightedSignal_le_maxWeightedSignal [Nonempty V] (z : EuclideanSpace ℝ V) (v : V) :
    weightedSignal G z v ≤ maxWeightedSignal G z :=
  Finset.le_sup' (weightedSignal G z) (Finset.mem_univ v)

/-- Some vertex achieves `maxWeightedSignal G z`. -/
theorem exists_weightedSignal_eq_maxWeightedSignal [Nonempty V] (z : EuclideanSpace ℝ V) :
    ∃ v : V, weightedSignal G z v = maxWeightedSignal G z := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (weightedSignal G z)
  exact ⟨v, hv.symm⟩

/-- Minimum achievable normalized smoothness `\sqrt{(\sum_{x_v = \max x} d_v) / \sum_w d_w}`
for ReLU applied to `shiftedVec G z α`. -/
noncomputable def reluMinSmoothness [Nonempty V] (z : EuclideanSpace ℝ V) : ℝ :=
  let _ := Classical.decEq ℝ
  Real.sqrt
    ((∑ v ∈ Finset.univ.filter (fun v ↦ weightedSignal G z v = maxWeightedSignal G z),
        (G.augDeg v : ℝ)) /
      (∑ v : V, (G.augDeg v : ℝ)))

/-- Definitional expansion of `reluMinSmoothness`. -/
theorem reluMinSmoothness_def [Nonempty V] (z : EuclideanSpace ℝ V) :
    reluMinSmoothness G z =
      let _ := Classical.decEq ℝ
      Real.sqrt
        ((∑ v ∈ Finset.univ.filter (fun v ↦ weightedSignal G z v = maxWeightedSignal G z),
            (G.augDeg v : ℝ)) /
          (∑ v : V, (G.augDeg v : ℝ))) := by rfl

end NormalizedCoordinates

/-! ### 2. Positivity, Non-Constancy, and Algebraic Reductions -/

section Helpers

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma augDeg_cast_pos (v : V) : (0 : ℝ) < (G.augDeg v : ℝ) :=
  Nat.cast_pos.mpr (G.augDeg_pos v)

private lemma sqrt_augDeg_pos (v : V) : 0 < Real.sqrt (G.augDeg v) :=
  Real.sqrt_pos.mpr (augDeg_cast_pos G v)

private lemma sqrt_sum_augDeg_pos [Nonempty V] : 0 < Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) :=
  Real.sqrt_pos.mpr G.sum_augDeg_pos

private lemma shiftedVec_apply_eq (z : EuclideanSpace ℝ V) (α : ℝ) (v : V) :
    shiftedVec G z α v =
      Real.sqrt (G.augDeg v) *
        (weightedSignal G z v - α / Real.sqrt (∑ w : V, (G.augDeg w : ℝ))) := by
  rw [shiftedVec_apply, SimpleGraph.augConstEigenvector_apply, weightedSignal_apply, mul_sub,
    mul_div_cancel₀ _ (sqrt_augDeg_pos G v).ne', mul_div_left_comm]

private lemma actVec_relu_shiftedVec_apply (z : EuclideanSpace ℝ V) (α : ℝ) (v : V) :
    actVec Real.relu (shiftedVec G z α) v =
      Real.sqrt (G.augDeg v) *
        Real.relu (weightedSignal G z v - α / Real.sqrt (∑ w : V, (G.augDeg w : ℝ))) := by
  rw [actVec_apply, shiftedVec_apply_eq, Real.relu_smul_of_nonneg (Real.sqrt_nonneg _)]

private noncomputable def reluNum (z : EuclideanSpace ℝ V) (u : ℝ) : ℝ :=
  ∑ v : V, (G.augDeg v : ℝ) * Real.relu (weightedSignal G z v - u)

private noncomputable def reluDenSq (z : EuclideanSpace ℝ V) (u : ℝ) : ℝ :=
  ∑ v : V, (G.augDeg v : ℝ) * (Real.relu (weightedSignal G z v - u)) ^ 2

private lemma reluNum_nonneg (z : EuclideanSpace ℝ V) (u : ℝ) : 0 ≤ reluNum G z u :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (augDeg_cast_pos G v).le (Real.relu_nonneg _)

private lemma reluDenSq_pos [Nonempty V] (z : EuclideanSpace ℝ V) {u : ℝ}
    (hu : u < maxWeightedSignal G z) : 0 < reluDenSq G z u := by
  obtain ⟨v₀, hv₀⟩ := exists_weightedSignal_eq_maxWeightedSignal G z
  refine Finset.sum_pos' (fun v _ ↦ mul_nonneg (augDeg_cast_pos G v).le (sq_nonneg _))
    ⟨v₀, Finset.mem_univ v₀, ?_⟩
  have hpos : 0 < weightedSignal G z v₀ - u := by linarith
  rw [Real.relu_of_nonneg hpos.le]
  exact mul_pos (augDeg_cast_pos G v₀) (sq_pos_of_pos hpos)

private lemma inner_augConstEigenvector_actVec_relu_shiftedVec
    (z : EuclideanSpace ℝ V) (α : ℝ) :
    ⟪G.augConstEigenvector, actVec Real.relu (shiftedVec G z α)⟫_ℝ =
      reluNum G z (α / Real.sqrt (∑ w : V, (G.augDeg w : ℝ))) /
        Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, reluNum, Finset.sum_div]
  simp only [star_trivial, dotProduct, SimpleGraph.augConstEigenvector_apply,
    actVec_relu_shiftedVec_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_div_assoc', mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma norm_sq_actVec_relu_shiftedVec (z : EuclideanSpace ℝ V) (α : ℝ) :
    ‖actVec Real.relu (shiftedVec G z α)‖ ^ 2 =
      reluDenSq G z (α / Real.sqrt (∑ w : V, (G.augDeg w : ℝ))) := by
  rw [EuclideanSpace.norm_sq_eq, reluDenSq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, actVec_relu_shiftedVec_apply, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

end Helpers

section StructuralProperties

variable {V : Type*} [Fintype V]

/-- If `projVecMPerp G z ≠ 0` on a connected graph, not all entries of `weightedSignal G z` can
equal `maxWeightedSignal G z`. -/
theorem exists_weightedSignal_lt_max [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) :
    ∃ v : V, weightedSignal G z v < maxWeightedSignal G z := by
  by_contra h
  push Not at h
  let c := Real.sqrt (∑ w : V, (G.augDeg w : ℝ))
  have hz_smul : z = (maxWeightedSignal G z * c) • G.augConstEigenvector := by
    ext v
    have hv := le_antisymm (weightedSignal_le_maxWeightedSignal G z v) (h v)
    rw [weightedSignal_apply, div_eq_iff (sqrt_augDeg_pos G v).ne'] at hv
    simp only [PiLp.smul_apply, smul_eq_mul, SimpleGraph.augConstEigenvector_apply]
    rw [hv]
    field_simp [(sqrt_sum_augDeg_pos G).ne']
    rfl
  have hz_mem : z ∈ G.augNormAdjEigenspace := by
    rw [hconn.augNormAdjEigenspace_eq_span, hz_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  apply hz
  rw [projVecMPerp_def, projVecM_def, Submodule.starProjection_eq_self_iff.mpr hz_mem, sub_self]

/-- `reluMinSmoothness G z` is strictly positive for any nonempty graph. -/
theorem reluMinSmoothness_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) : 0 < reluMinSmoothness G z := by
  classical
  rw [reluMinSmoothness_def]
  obtain ⟨v₀, hv₀⟩ := exists_weightedSignal_eq_maxWeightedSignal G z
  exact Real.sqrt_pos.mpr (div_pos (Finset.sum_pos (fun v _ ↦ augDeg_cast_pos G v)
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩) G.sum_augDeg_pos)

/-- `reluMinSmoothness G z ≤ 1` for every nonempty graph. -/
theorem reluMinSmoothness_le_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) : reluMinSmoothness G z ≤ 1 := by
  classical
  rw [reluMinSmoothness_def, Real.sqrt_le_one, div_le_one G.sum_augDeg_pos]
  exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ (augDeg_cast_pos G v).le

/-- When `G` is connected and `projVecMPerp G z ≠ 0`, `reluMinSmoothness G z < 1`. -/
theorem reluMinSmoothness_lt_one [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) : reluMinSmoothness G z < 1 := by
  classical
  rw [reluMinSmoothness_def, Real.sqrt_lt' one_pos, one_pow, div_lt_one G.sum_augDeg_pos]
  obtain ⟨v₁, hv₁⟩ := exists_weightedSignal_lt_max hconn hz
  let s := Finset.univ.filter (fun v ↦ weightedSignal G z v = maxWeightedSignal G z)
  have hsplit := Finset.sum_sdiff (f := fun v : V ↦ (G.augDeg v : ℝ)) (Finset.subset_univ s)
  have hcompl_pos : 0 < ∑ v ∈ Finset.univ \ s, (G.augDeg v : ℝ) :=
    Finset.sum_pos (fun v _ ↦ augDeg_cast_pos G v) ⟨v₁, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v₁, fun hm ↦ hv₁.ne (Finset.mem_filter.mp hm).2⟩⟩
  linarith

/-- Characterization of when the ReLU output of `shiftedVec G z α` vanishes identically. -/
theorem actVec_relu_shiftedVec_eq_zero_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) (α : ℝ) :
    actVec Real.relu (shiftedVec G z α) = 0 ↔
      Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z ≤ α := by
  let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
  have hc : 0 < c := sqrt_sum_augDeg_pos G
  rw [maxWeightedSignal_def, mul_comm, ← le_div_iff₀ hc, Finset.sup'_le_iff]
  constructor
  · intro h v _
    have hv : actVec Real.relu (shiftedVec G z α) v = 0 := by rw [h]; rfl
    rw [actVec_relu_shiftedVec_apply, mul_eq_zero] at hv
    rcases hv with h0 | h0
    · exact absurd h0 (sqrt_augDeg_pos G v).ne'
    · rw [Real.relu_def, max_eq_left_iff] at h0; linarith
  · intro h
    ext v
    change actVec Real.relu (shiftedVec G z α) v = 0
    rw [actVec_relu_shiftedVec_apply,
      Real.relu_of_nonpos (sub_nonpos.mpr (h v (Finset.mem_univ v))), mul_zero]

/-- Above the threshold `c * maxWeightedSignal G z`, the normalized smoothness of the ReLU output
is constantly `1`. -/
theorem normalizedSmoothness_actVec_relu_eq_one_of_le [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : EuclideanSpace ℝ V) {α : ℝ}
    (hα : Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z ≤ α) :
    normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) = 1 := by
  rw [(actVec_relu_shiftedVec_eq_zero_iff G z α).mpr hα, normalizedSmoothness_zero]

end StructuralProperties

/-! ### 3. Quotient Formula, Minimum Attainment, Monotonicity, and Continuity -/

section SmoothnessAnalysis

variable {V : Type*} [Fintype V]

private lemma normalizedSmoothness_actVec_relu_eq_ratio [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (z : EuclideanSpace ℝ V)
    {α : ℝ} (hα : α < Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z) :
    let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
    normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) =
      reluNum G z (α / c) / (c * Real.sqrt (reluDenSq G z (α / c))) := by
  intro c
  have hne : actVec Real.relu (shiftedVec G z α) ≠ 0 := by
    rw [ne_eq, actVec_relu_shiftedVec_eq_zero_iff]; exact not_le.mpr hα
  rw [normalizedSmoothness_of_ne_zero G hne, norm_projVecM_eq_of_connected hconn,
    inner_augConstEigenvector_actVec_relu_shiftedVec,
    abs_of_nonneg (div_nonneg (reluNum_nonneg G z _) (sqrt_sum_augDeg_pos G).le),
    ← norm_sq_actVec_relu_shiftedVec, Real.sqrt_sq (norm_nonneg _), div_div]

private lemma exists_secondMax_lt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) (hlt : ∃ v : V, weightedSignal G z v < maxWeightedSignal G z) :
    ∃ max2 < maxWeightedSignal G z,
      ∀ v : V, weightedSignal G z v < maxWeightedSignal G z → weightedSignal G z v ≤ max2 := by
  classical
  let s := Finset.univ.filter (fun v : V ↦ weightedSignal G z v < maxWeightedSignal G z)
  obtain ⟨v, hv⟩ := hlt
  have hs_ne : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  refine ⟨s.sup' hs_ne (weightedSignal G z),
    (Finset.sup'_lt_iff hs_ne).mpr fun w hw ↦ (Finset.mem_filter.mp hw).2, fun w hw ↦ ?_⟩
  exact Finset.le_sup' (weightedSignal G z) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)

private lemma normalizedSmoothness_actVec_relu_eq_min_of_le [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (z : EuclideanSpace ℝ V)
    {α : ℝ}
    (hlo : ∀ v : V, weightedSignal G z v < maxWeightedSignal G z →
      Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) * weightedSignal G z v ≤ α)
    (hhi : α < Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) * maxWeightedSignal G z) :
    normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) = reluMinSmoothness G z := by
  classical
  let c := Real.sqrt (∑ w : V, (G.augDeg w : ℝ))
  have hc_pos : 0 < c := sqrt_sum_augDeg_pos G
  let u := α / c
  have hu_lt : u < maxWeightedSignal G z := (div_lt_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hhi)
  let s := Finset.univ.filter (fun v : V ↦ weightedSignal G z v = maxWeightedSignal G z)
  let K := ∑ v ∈ s, (G.augDeg v : ℝ)
  have hK_pos : 0 < K := by
    obtain ⟨v₀, hv₀⟩ := exists_weightedSignal_eq_maxWeightedSignal G z
    exact Finset.sum_pos (fun v _ ↦ augDeg_cast_pos G v)
      ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hterm : ∀ v : V, Real.relu (weightedSignal G z v - u) =
      if v ∈ s then maxWeightedSignal G z - u else 0 := by
    intro v
    split_ifs with hv
    · rw [(Finset.mem_filter.mp hv).2, Real.relu_of_nonneg (sub_nonneg.mpr hu_lt.le)]
    · have hvlt := lt_of_le_of_ne (weightedSignal_le_maxWeightedSignal G z v)
        (by simpa [s] using hv)
      exact Real.relu_of_nonpos (sub_nonpos.mpr
        ((le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hlo v hvlt)))
  have hnum : reluNum G z u = (maxWeightedSignal G z - u) * K := by
    rw [reluNum]; simp_rw [hterm, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul, mul_comm]
    rfl
  have hden : reluDenSq G z u = (maxWeightedSignal G z - u) ^ 2 * K := by
    rw [reluDenSq]; simp_rw [hterm]
    calc ∑ v : V, (G.augDeg v : ℝ) * (if v ∈ s then maxWeightedSignal G z - u else 0) ^ 2
        = ∑ v : V, if v ∈ s then (G.augDeg v : ℝ) * (maxWeightedSignal G z - u) ^ 2 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      _ = (maxWeightedSignal G z - u) ^ 2 * K := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm]
  rw [normalizedSmoothness_actVec_relu_eq_ratio hconn z hhi, hnum, hden,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hu_lt.le),
    reluMinSmoothness_def, Real.sqrt_div hK_pos.le]
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hdu : maxWeightedSignal G z - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  rw [div_eq_div_iff (mul_ne_zero hc_pos.ne' (mul_ne_zero hdu hsqrtK_pos.ne')) hc_pos.ne']
  calc ((maxWeightedSignal G z - u) * K) * c
      = (maxWeightedSignal G z - u) * (Real.sqrt K * Real.sqrt K) * c := by
          rw [Real.mul_self_sqrt hK_pos.le]
    _ = Real.sqrt K * (c * ((maxWeightedSignal G z - u) * Real.sqrt K)) := by ring

/-- Between the second-largest entry of `weightedSignal G z` and `maxWeightedSignal G z`,
the normalized smoothness equals `reluMinSmoothness G z`. -/
theorem normalizedSmoothness_actVec_relu_eq_min [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) :
    ∃ max2 < maxWeightedSignal G z,
      ∀ α, Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * max2 ≤ α →
        α < Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z →
        normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) = reluMinSmoothness G z := by
  obtain ⟨max2, hmax2_lt, hle⟩ := exists_secondMax_lt G z (exists_weightedSignal_lt_max hconn hz)
  refine ⟨max2, hmax2_lt, fun α hlo hhi ↦
    normalizedSmoothness_actVec_relu_eq_min_of_le hconn z (fun v hv ↦ ?_) hhi⟩
  exact (mul_le_mul_of_nonneg_left (hle v hv) (Real.sqrt_nonneg _)).trans hlo

private noncomputable def reluBreaks (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) (u₁ u₂ : ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun t ↦ u₁ < t ∧ t < u₂) (Classical.decPred _)
    (@Finset.image V ℝ (Classical.decEq ℝ) (weightedSignal G z) Finset.univ)

private lemma mem_reluBreaks_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) (u₁ u₂ t : ℝ) :
    t ∈ reluBreaks G z u₁ u₂ ↔ (∃ v : V, weightedSignal G z v = t) ∧ u₁ < t ∧ t < u₂ := by
  rw [reluBreaks]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]

private lemma reluRatio_antitone_of_no_breaks [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : EuclideanSpace ℝ V) {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    (hmax : u₂ < maxWeightedSignal G z)
    (hno : ∀ v : V, u₁ < weightedSignal G z v → u₂ ≤ weightedSignal G z v) :
    reluNum G z u₂ / (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₂)) ≤
      reluNum G z u₁ / (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₁)) := by
  classical
  let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
  let S := Finset.univ.filter (fun v : V ↦ u₂ ≤ weightedSignal G z v)
  let A := ∑ v ∈ S, (G.augDeg v : ℝ)
  let B := ∑ v ∈ S, (G.augDeg v : ℝ) * (weightedSignal G z v - u₂)
  let C := ∑ v ∈ S, (G.augDeg v : ℝ) * (weightedSignal G z v - u₂) ^ 2
  let η := u₂ - u₁
  have hη_pos : 0 < η := sub_pos.mpr hu
  have h_nmem1 : ∀ v : V, v ∉ S → weightedSignal G z v ≤ u₁ := fun v hv ↦ by
    by_contra hgt
    exact absurd (hno v (lt_of_not_ge hgt)) (by simpa [S] using hv)
  have hrel : ∀ u : ℝ, u ≤ u₂ → (∀ v, v ∉ S → weightedSignal G z v ≤ u) →
      reluNum G z u = B + A * (u₂ - u) ∧
      reluDenSq G z u = C + 2 * (u₂ - u) * B + A * (u₂ - u) ^ 2 := by
    intro u hu_le h_out
    have hnum_sub : reluNum G z u =
        ∑ v ∈ S, (G.augDeg v : ℝ) * ((weightedSignal G z v - u₂) + (u₂ - u)) := by
      rw [reluNum, ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
        rw [Real.relu_of_nonpos (sub_nonpos.mpr (h_out v hv)), mul_zero]]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Real.relu_of_nonneg (by linarith [(Finset.mem_filter.mp hv).2])]; ring
    have hden_sub : reluDenSq G z u =
        ∑ v ∈ S, ((G.augDeg v : ℝ) * (weightedSignal G z v - u₂) ^ 2 +
          (2 * (u₂ - u) * ((G.augDeg v : ℝ) * (weightedSignal G z v - u₂)) +
            (u₂ - u) ^ 2 * (G.augDeg v : ℝ))) := by
      rw [reluDenSq, ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
        rw [Real.relu_of_nonpos (sub_nonpos.mpr (h_out v hv)), zero_pow two_ne_zero, mul_zero]]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Real.relu_of_nonneg (by linarith [(Finset.mem_filter.mp hv).2])]; ring
    exact ⟨by simp only [hnum_sub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl,
      by simp only [hden_sub, Finset.sum_add_distrib, ← Finset.mul_sum]; ring⟩
  obtain ⟨hnum2, hden2⟩ := hrel u₂ le_rfl fun v hv ↦ (h_nmem1 v hv).trans hu.le
  obtain ⟨hnum1, hden1⟩ := hrel u₁ hu.le h_nmem1
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun v _ ↦ (augDeg_cast_pos G v).le
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun v hv ↦
    mul_nonneg (augDeg_cast_pos G v).le (sub_nonneg.mpr (Finset.mem_filter.mp hv).2)
  have hCS : B ^ 2 ≤ A * C := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun v ↦ Real.sqrt (G.augDeg v))
      (fun v ↦ Real.sqrt (G.augDeg v) * (weightedSignal G z v - u₂))
    have hs : ∀ v : V, Real.sqrt (G.augDeg v) ^ 2 = (G.augDeg v : ℝ) :=
      fun v ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    simpa only [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_pow, hs] using hcs
  have hdiff_nn : 0 ≤ reluNum G z u₁ ^ 2 * reluDenSq G z u₂ -
      reluNum G z u₂ ^ 2 * reluDenSq G z u₁ := by
    rw [hnum1, hden2, hnum2, hden1]
    have hid :
        (B + A * (u₂ - u₁)) ^ 2 * (C + 2 * (u₂ - u₂) * B + A * (u₂ - u₂) ^ 2) -
          (B + A * (u₂ - u₂)) ^ 2 * (C + 2 * (u₂ - u₁) * B + A * (u₂ - u₁) ^ 2) =
          η * (2 * B + A * η) * (A * C - B ^ 2) := by
      dsimp [η]; ring
    rw [hid]
    exact mul_nonneg (mul_nonneg hη_pos.le (by nlinarith)) (sub_nonneg.mpr hCS)
  have hden1_pos : 0 < reluDenSq G z u₁ := reluDenSq_pos G z (hu.trans hmax)
  have hden2_pos : 0 < reluDenSq G z u₂ := reluDenSq_pos G z hmax
  have hsq : (reluNum G z u₂ * Real.sqrt (reluDenSq G z u₁)) ^ 2 ≤
      (reluNum G z u₁ * Real.sqrt (reluDenSq G z u₂)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hden1_pos.le, Real.sq_sqrt hden2_pos.le]; linarith
  have hmul := (sq_le_sq₀ (mul_nonneg (reluNum_nonneg G z u₂) (Real.sqrt_nonneg _))
    (mul_nonneg (reluNum_nonneg G z u₁) (Real.sqrt_nonneg _))).mp hsq
  have hc_nn : 0 ≤ Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) := Real.sqrt_nonneg _
  have hd1 := mul_pos (sqrt_sum_augDeg_pos G) (Real.sqrt_pos.mpr hden1_pos)
  have hd2 := mul_pos (sqrt_sum_augDeg_pos G) (Real.sqrt_pos.mpr hden2_pos)
  rw [div_le_div_iff₀ hd2 hd1]
  calc reluNum G z u₂ * (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₁))
      = Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * (reluNum G z u₂ * Real.sqrt (reluDenSq G z u₁)) :=
        by ring
    _ ≤ Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * (reluNum G z u₁ * Real.sqrt (reluDenSq G z u₂)) :=
        mul_le_mul_of_nonneg_left hmul hc_nn
    _ = reluNum G z u₁ * (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₂)) :=
        by ring

private lemma reluRatio_antitone_aux [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ V) :
    ∀ n : ℕ, ∀ {u₁ u₂ : ℝ},
      (reluBreaks G z u₁ u₂).card ≤ n → u₁ < u₂ → u₂ < maxWeightedSignal G z →
      reluNum G z u₂ / (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₂)) ≤
        reluNum G z u₁ /
          (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * Real.sqrt (reluDenSq G z u₁)) := by
  intro n
  induction n with
  | zero =>
    intro u₁ u₂ hcard hu hmax
    refine reluRatio_antitone_of_no_breaks G z hu hmax fun v hv1 ↦ by
      by_contra hv2
      have hpos := Finset.card_pos.mpr ⟨_, (mem_reluBreaks_iff G z u₁ u₂ _).mpr
        ⟨⟨v, rfl⟩, hv1, lt_of_not_ge hv2⟩⟩
      omega
  | succ n ih =>
    intro u₁ u₂ hcard hu hmax
    by_cases hbreak : ∃ v : V, u₁ < weightedSignal G z v ∧ weightedSignal G z v < u₂
    · obtain ⟨v, hv1, hv2⟩ := hbreak
      set um := weightedSignal G z v
      have hum_mem : um ∈ reluBreaks G z u₁ u₂ :=
        (mem_reluBreaks_iff G z u₁ u₂ um).mpr ⟨⟨v, rfl⟩, hv1, hv2⟩
      have hlt1 : (reluBreaks G z u₁ um).card < (reluBreaks G z u₁ u₂).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun t ht ↦ let ⟨hi, h1, h2⟩ := (mem_reluBreaks_iff G z u₁ um t).mp ht
            (mem_reluBreaks_iff G z u₁ u₂ t).mpr ⟨hi, h1, h2.trans hv2⟩,
           fun heq ↦ (lt_irrefl um) ((mem_reluBreaks_iff G z u₁ um um).mp (heq ▸ hum_mem)).2.2⟩)
      have hlt2 : (reluBreaks G z um u₂).card < (reluBreaks G z u₁ u₂).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun t ht ↦ let ⟨hi, h1, h2⟩ := (mem_reluBreaks_iff G z um u₂ t).mp ht
            (mem_reluBreaks_iff G z u₁ u₂ t).mpr ⟨hi, hv1.trans h1, h2⟩,
           fun heq ↦ (lt_irrefl um) ((mem_reluBreaks_iff G z um u₂ um).mp (heq ▸ hum_mem)).2.1⟩)
      exact (ih (Nat.lt_succ_iff.mp (hlt2.trans_le hcard)) hv2 hmax).trans
        (ih (Nat.lt_succ_iff.mp (hlt1.trans_le hcard)) hv1 (hv2.trans hmax))
    · push Not at hbreak
      exact reluRatio_antitone_of_no_breaks G z hu hmax hbreak

/-- On `(-∞, c * maxWeightedSignal G z)`, the normalized smoothness of `actVec Real.relu
(shiftedVec G z α)` is antitone (nonincreasing as `α` increases). -/
theorem antitoneOn_normalizedSmoothness_actVec_relu [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (z : EuclideanSpace ℝ V) :
    AntitoneOn (fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)))
      (Set.Iio (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z)) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · dsimp only
    let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
    have hc_pos : 0 < c := sqrt_sum_augDeg_pos G
    rw [normalizedSmoothness_actVec_relu_eq_ratio hconn z hα₁,
      normalizedSmoothness_actVec_relu_eq_ratio hconn z hα₂]
    exact reluRatio_antitone_aux G z _ le_rfl (div_lt_div_of_pos_right hlt hc_pos)
      ((div_lt_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hα₂))

/-- Global lower bound: for every `α : ℝ`, `reluMinSmoothness G z` is at most
`normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))`. -/
theorem reluMinSmoothness_le_normalizedSmoothness_actVec_relu [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (z : EuclideanSpace ℝ V)
    (α : ℝ) :
    reluMinSmoothness G z ≤ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) := by
  let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
  by_cases hα : c * maxWeightedSignal G z ≤ α
  · rw [normalizedSmoothness_actVec_relu_eq_one_of_le G z hα]; exact reluMinSmoothness_le_one G z
  · have hα_lt : α < c * maxWeightedSignal G z := not_le.mp hα
    by_cases hlt : ∃ v : V, weightedSignal G z v < maxWeightedSignal G z
    · obtain ⟨max2, hmax2_lt, hle⟩ := exists_secondMax_lt G z hlt
      have hlo : ∀ v : V, weightedSignal G z v < maxWeightedSignal G z →
          c * weightedSignal G z v ≤ c * max2 :=
        fun v hv ↦ mul_le_mul_of_nonneg_left (hle v hv) (Real.sqrt_nonneg _)
      have hcm2_lt : c * max2 < c * maxWeightedSignal G z :=
        mul_lt_mul_of_pos_left hmax2_lt (sqrt_sum_augDeg_pos G)
      by_cases hcmp : c * max2 ≤ α
      · rw [normalizedSmoothness_actVec_relu_eq_min_of_le hconn z
          (fun v hv ↦ (hlo v hv).trans hcmp) hα_lt]
      · rw [← normalizedSmoothness_actVec_relu_eq_min_of_le hconn z hlo hcm2_lt]
        exact antitoneOn_normalizedSmoothness_actVec_relu hconn z hα_lt hcm2_lt (not_le.mp hcmp).le
    · push Not at hlt
      rw [normalizedSmoothness_actVec_relu_eq_min_of_le hconn z
        (fun v hv ↦ absurd hv (not_lt.mpr (hlt v))) hα_lt]

private lemma lipschitzWith_actVec_relu :
    LipschitzWith 1 (actVec Real.relu : EuclideanSpace ℝ V → EuclideanSpace ℝ V) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hv := Real.lipschitzWith_relu.norm_sub_le (x v) (y v)
  rw [NNReal.coe_one, one_mul] at hv
  simpa only [PiLp.sub_apply, actVec_apply] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv

/-- On `(-∞, c * maxWeightedSignal G z)`, the normalized smoothness of `actVec Real.relu
(shiftedVec G z α)` is continuous. -/
theorem continuousOn_normalizedSmoothness_actVec_relu [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : EuclideanSpace ℝ V) :
    ContinuousOn (fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)))
      (Set.Iio (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z)) := by
  let g : ℝ → EuclideanSpace ℝ V := fun α ↦ actVec Real.relu (shiftedVec G z α)
  have hg_cont : Continuous g := by
    refine lipschitzWith_actVec_relu.continuous.comp ?_
    rw [show shiftedVec G z = fun α : ℝ ↦ z - α • G.augConstEigenvector from
      funext fun α ↦ shiftedVec_def G z α]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hnum_cont : Continuous fun α ↦ ‖projVecM G (g α)‖ := by
    rw [show projVecM G = ⇑G.augNormAdjEigenspace.starProjection from
      funext fun w ↦ projVecM_def G w]
    exact continuous_norm.comp (G.augNormAdjEigenspace.starProjection.continuous.comp hg_cont)
  refine (hnum_cont.continuousOn.div (continuous_norm.comp hg_cont).continuousOn fun α hα ↦
    norm_ne_zero_iff.mpr (by rw [ne_eq, actVec_relu_shiftedVec_eq_zero_iff]; exact not_le.mpr hα))
    |>.congr fun α hα ↦ normalizedSmoothness_of_ne_zero G
      (by rw [ne_eq, actVec_relu_shiftedVec_eq_zero_iff]; exact not_le.mpr hα)

end SmoothnessAnalysis

/-! ### 4. Main Smoothness Control Theorem for ReLU (`prop:smoothness-control-relu`) -/

section MainProposition

variable {V : Type*} [Fintype V]

private lemma exists_lt_of_lt_one [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) {y : ℝ} (hy : y < 1) :
    ∃ α < Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z,
      y < normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) := by
  let c := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
  have hc_pos : 0 < c := sqrt_sum_augDeg_pos G
  by_cases hy0 : y ≤ 0
  · exact ⟨c * maxWeightedSignal G z - 1, by linarith, hy0.trans_lt ((reluMinSmoothness_pos G z)
      |>.trans_le (reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z _))⟩
  · have hy_pos : 0 < y := not_le.mp hy0
    let mmin := Finset.univ.inf' Finset.univ_nonempty (weightedSignal G z)
    have hmmin_le : mmin ≤ maxWeightedSignal G z := by
      obtain ⟨v, hv⟩ := exists_weightedSignal_eq_maxWeightedSignal G z
      exact (Finset.inf'_le (weightedSignal G z) (Finset.mem_univ v)).trans_eq hv
    have hden_pos : 0 < 1 - y ^ 2 := by nlinarith
    let K := max 1 (y ^ 2 * ‖projVecMPerp G z‖ ^ 2 / (1 - y ^ 2) + 1)
    let α := min (c * mmin - 1) (⟪G.augConstEigenvector, z⟫_ℝ - K)
    have hα_lt : α < c * maxWeightedSignal G z :=
      lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left hmmin_le hc_pos.le)
    have hpos_entries : ∀ v : V, 0 < shiftedVec G z α v := fun v ↦ by
      rw [shiftedVec_apply_eq]
      have hv_ge : mmin ≤ weightedSignal G z v := Finset.inf'_le _ (Finset.mem_univ v)
      have hmin_le : α ≤ c * mmin - 1 := min_le_left _ _
      have hα_mmin : α / c < mmin :=
        (div_lt_iff₀ hc_pos).mpr (by rw [mul_comm]; linarith)
      have hc_eq : Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) = c := rfl
      rw [hc_eq]
      exact mul_pos (sqrt_augDeg_pos G v) (by linarith)
    have hact_eq : actVec Real.relu (shiftedVec G z α) = shiftedVec G z α := by
      ext v; rw [actVec_apply, Real.relu_of_nonneg (hpos_entries v).le]
    have hgap_sq : y ^ 2 * ‖projVecMPerp G z‖ ^ 2 / (1 - y ^ 2) <
        (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 := by
      have h1 : 1 ≤ K := le_max_left _ _
      have h2 : K ≤ ⟪G.augConstEigenvector, z⟫_ℝ - α := by
        linarith [min_le_right (c * mmin - 1) (⟪G.augConstEigenvector, z⟫_ℝ - K)]
      have h3 : y ^ 2 * ‖projVecMPerp G z‖ ^ 2 / (1 - y ^ 2) < K := by
        linarith [le_max_right (1 : ℝ) (y ^ 2 * ‖projVecMPerp G z‖ ^ 2 / (1 - y ^ 2) + 1)]
      nlinarith
    have he_mem : G.augConstEigenvector ∈ G.augNormAdjEigenspace := by
      rw [hconn.augNormAdjEigenspace_eq_span]; exact Submodule.subset_span rfl
    have he_proj : projVecM G G.augConstEigenvector = G.augConstEigenvector := by
      rw [projVecM_def]; exact Submodule.starProjection_eq_self_iff.mpr he_mem
    have hperp : projVecMPerp G (shiftedVec G z α) = projVecMPerp G z := by
      rw [shiftedVec_def, projVecMPerp_sub, projVecMPerp_smul]
      have he_perp : projVecMPerp G G.augConstEigenvector = 0 := by
        rw [projVecMPerp_def, he_proj, sub_self]
      rw [he_perp, smul_zero, sub_zero]
    have hnorm_proj_sq : ‖projVecM G (shiftedVec G z α)‖ ^ 2 =
        (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 := by
      rw [shiftedVec_def, projVecM_sub, projVecM_smul, projVecM_eq_of_connected hconn z,
        he_proj, ← sub_smul, norm_smul, Real.norm_eq_abs, G.norm_augConstEigenvector, mul_one,
        sq_abs]
    have hshift_ne : shiftedVec G z α ≠ 0 := fun h0 ↦
      lt_irrefl 0 (by simpa [h0] using hpos_entries (Classical.arbitrary V))
    have htot_pos : 0 < (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 + ‖projVecMPerp G z‖ ^ 2 := by
      have : 0 < ‖projVecMPerp G z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith [sq_nonneg (⟪G.augConstEigenvector, z⟫_ℝ - α)]
    have hy_sq_lt : y ^ 2 < normalizedSmoothness G (shiftedVec G z α) ^ 2 := by
      rw [normalizedSmoothness_of_ne_zero G hshift_ne, div_pow,
        norm_sq_eq_projVecM_add_projVecMPerp G (shiftedVec G z α), hnorm_proj_sq, hperp,
        lt_div_iff₀ htot_pos]
      linarith [(div_lt_iff₀ hden_pos).mp hgap_sq]
    refine ⟨α, hα_lt, ?_⟩
    rw [hact_eq]
    nlinarith [normalizedSmoothness_nonneg G (shiftedVec G z α)]

/-- Smoothness control proposition for ReLU (`prop:smoothness-control-relu`):
on a connected graph with `projVecMPerp G z ≠ 0`, the map
`α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))` attains minimum
`reluMinSmoothness G z` and maximum `1`, equals `1` on `[c * maxWeightedSignal G z, ∞)`,
is antitone on `(-∞, c * maxWeightedSignal G z)`, and has exact range
`Set.Icc (reluMinSmoothness G z) 1`. -/
theorem prop_smoothness_control_relu [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) :
    IsLeast
        (Set.range fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)))
        (reluMinSmoothness G z) ∧
      IsGreatest
        (Set.range fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))) 1 ∧
      (∀ α, Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z ≤ α →
        normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) = 1) ∧
      AntitoneOn (fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)))
        (Set.Iio (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z)) ∧
      Set.range (fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))) =
        Set.Icc (reluMinSmoothness G z) 1 := by
  let f : ℝ → ℝ := fun α ↦ normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))
  let c : ℝ := Real.sqrt (∑ v : V, (G.augDeg v : ℝ))
  let thresh : ℝ := c * maxWeightedSignal G z
  obtain ⟨max2, hmax2_lt, hmin_on⟩ := normalizedSmoothness_actVec_relu_eq_min hconn hz
  let α₀ : ℝ := c * max2
  have hα₀_lt : α₀ < thresh := mul_lt_mul_of_pos_left hmax2_lt (sqrt_sum_augDeg_pos G)
  have hfα₀ : f α₀ = reluMinSmoothness G z := hmin_on α₀ le_rfl hα₀_lt
  refine ⟨⟨⟨α₀, hfα₀⟩, by rintro _ ⟨α, rfl⟩; exact
    reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z α⟩,
    ⟨⟨thresh, normalizedSmoothness_actVec_relu_eq_one_of_le G z le_rfl⟩,
      by rintro _ ⟨α, rfl⟩; exact normalizedSmoothness_le_one G _⟩,
    fun α hα ↦ normalizedSmoothness_actVec_relu_eq_one_of_le G z hα,
    antitoneOn_normalizedSmoothness_actVec_relu hconn z,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨α, rfl⟩
    exact ⟨reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z α,
      normalizedSmoothness_le_one G _⟩
  · intro y ⟨hy_lo, hy_hi⟩
    rcases eq_or_lt_of_le hy_lo with rfl | hy_gt
    · exact ⟨α₀, hfα₀⟩
    · rcases eq_or_lt_of_le hy_hi with rfl | hy_lt
      · exact ⟨thresh, normalizedSmoothness_actVec_relu_eq_one_of_le G z le_rfl⟩
      · obtain ⟨α₁, hα₁_lt, hy_lt_f⟩ := exists_lt_of_lt_one hconn hz hy_lt
        have hα₁_le : α₁ ≤ α₀ := by
          by_contra hgt
          have hanti := antitoneOn_normalizedSmoothness_actVec_relu hconn z hα₀_lt hα₁_lt
            (lt_of_not_ge hgt).le
          linarith [hanti.trans_eq hfα₀]
        have hcont : ContinuousOn f (Set.Icc α₁ α₀) :=
          (continuousOn_normalizedSmoothness_actVec_relu G z).mono
            fun α (hα : α ∈ Set.Icc α₁ α₀) ↦ lt_of_le_of_lt hα.2 hα₀_lt
        obtain ⟨α, _, hαeq⟩ := intermediate_value_Icc' hα₁_le hcont
          (by rw [hfα₀]; exact ⟨hy_gt.le, hy_lt_f.le⟩)
        exact ⟨α, hαeq⟩

end MainProposition

end Papers.arxiv_2410_14604
