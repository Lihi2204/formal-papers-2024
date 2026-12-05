module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# DGSEM Algebraic, SBP, and Weighted `L¹` Infrastructure

Discrete cell-average properties, Gauss–Lobatto summation-by-parts (SBP) volume/surface
identities, skew-symmetric split-form flux operators, abstract Crandall–Tartar spatial
contraction lemmas, and exponentially weighted `L¹` cell weights on curvilinear 2D DGSEM meshes
(`arXiv:2406.14317`).

## Main declarations

- **Cell-average properties**: `sum_dgsemCellMeasure_weights_eq_one`,
  `dgsemCellMeasure_weight_pos`, `dgsemCellMeasure_weight_nonneg`, `dgsemCellMeasure_ge`,
  `gllRefWeights_mul_jac_le_dgsemCellMeasure`, `dgsemCellAverage_const`, `dgsemCellAverage_mono`,
  `dgsemCellAverage_mem_Icc`, `dgsemCellAverage_add`, `dgsemCellAverage_sub`,
  `dgsemCellAverage_smul`.
- **Edge-node, SBP, residual & graph-viscosity identities**: `sum_edgeSide_ite_eq_four_corners`,
  `sum_ij_edgeSide_ite_eq`, `gllStiffness_two_mul`, `sum_skew_eq_zero`,
  `sum_dgsemGraphViscosity_eq_zero`, `sum_dgsemResidual_eq`, `sum_entropyVar_mul_dgsemResidual_eq`,
  `sum_graphViscosity_skew_diff_eq_zero`, `sum_mul_dgsemGraphViscosity_nonneg`,
  `sum_weighted_sign_mul_skew_ge`, `sum_sign_mul_skew_nonneg`.
- **Skew-symmetric residual decomposition & face-Jacobian bound**: `dgsemSkewFluxX`,
  `dgsemSkewFluxY`, `dgsemSkewFluxX_skew`, `dgsemSkewFluxY_skew`,
  `dgsemResidual_add_graphViscosity_eq_skew`, `gllRefWeights_le_two`, `dgsemEdge_faceJac_sum_le`.
- **Exponentially weighted `L¹` cell weights**: `cellExpWeight`, `integrable_exp_neg_mul_norm`,
  `dgsemCellMeasure_mul_cellExpWeight`, `cellExpWeight_pos`, `cellExpWeight_le_one`,
  `summable_dgsemCellMeasure_mul_cellExpWeight`, `abs_cellExpWeight_sub_opp_le`,
  `tsum_opp_face_swap`, `tsum_opp_face_swap_of_abs`.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `eq:cell-average` (L440), `eq:SBP` (L382), `eq:link_vol_surf_metric` (L412),
  - `eq:regular_mesh_cond` (L431), `eq:DGSEM_cell_averaged_2d` (L569),
  - `th:ES_BE_DGSEM_noGV` (L577–588), `th:exist_uniq_sol_BE_GV` (L647–745),
  - `th:ES_sol_BE_GV` (L786–794).

## Formalization Notes

See `Papers/arxiv-2406.14317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_14317

open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

section CellAverage

variable {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)

/-- The discrete cell-average weights `ω_i ω_j J_κ^{ij} / |κ|` are strictly positive. -/
theorem dgsemCellMeasure_weight_pos (κ : K) (i j : Fin (p + 1)) :
    0 < gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / dgsemCellMeasure mesh κ) := by
  have hwi := gllRefWeights_pos mesh.hp i
  have hwj := gllRefWeights_pos mesh.hp j
  have hj : 0 < mesh.jac κ i j := by
    have hlow := mesh.jac_lower κ i j
    have hpos : 0 < mesh.β / 4 * mesh.h ^ 2 := by positivity [mesh.β_pos, mesh.h_pos]
    linarith
  exact mul_pos (mul_pos hwi hwj) (div_pos hj (dgsemCellMeasure_pos mesh κ))

/-- The discrete cell-average weights `ω_i ω_j J_κ^{ij} / |κ|` are nonnegative. -/
theorem dgsemCellMeasure_weight_nonneg (κ : K) (i j : Fin (p + 1)) :
    0 ≤ gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / dgsemCellMeasure mesh κ) :=
  (dgsemCellMeasure_weight_pos mesh κ i j).le

/-- The discrete cell-average weights `ω_i ω_j J_κ^{ij} / |κ|` sum to `1` over `(i, j)`. -/
theorem sum_dgsemCellMeasure_weights_eq_one (κ : K) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / dgsemCellMeasure mesh κ) =
      1 := by
  have hden : dgsemCellMeasure mesh κ ≠ 0 := (dgsemCellMeasure_pos mesh κ).ne'
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [← dgsemCellMeasure_def, div_self hden]

/-- Lower bound `β h² ≤ |κ|` on the discrete cell measure from mesh regularity. -/
theorem dgsemCellMeasure_ge (κ : K) : mesh.β * mesh.h ^ 2 ≤ dgsemCellMeasure mesh κ := by
  have hsum : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * (mesh.β / 4 * mesh.h ^ 2) = mesh.β * mesh.h ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_gllRefWeights mesh.hp]
    ring
  rw [← hsum, dgsemCellMeasure_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (mesh.jac_lower κ i j)
    (mul_nonneg (gllRefWeights_pos mesh.hp i).le (gllRefWeights_pos mesh.hp j).le)

/-- Single nodal sub-volume bound `ω_i ω_j J_κ^{ij} ≤ |κ|`. -/
theorem gllRefWeights_mul_jac_le_dgsemCellMeasure (κ : K) (i j : Fin (p + 1)) :
    gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j ≤ dgsemCellMeasure mesh κ := by
  rw [dgsemCellMeasure_def]
  have hterm : ∀ i' j' : Fin (p + 1),
      0 ≤ gllRefWeights p i' * gllRefWeights p j' * mesh.jac κ i' j' := fun i' j' ↦
    mul_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i').le (gllRefWeights_pos mesh.hp j').le)
      (le_trans (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i' j'))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i' ↦ ∑ j' : Fin (p + 1), gllRefWeights p i' * gllRefWeights p j' * mesh.jac κ i' j')
    (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm i' j') (Finset.mem_univ i))
  exact Finset.single_le_sum
    (f := fun j' ↦ gllRefWeights p i * gllRefWeights p j' * mesh.jac κ i j')
    (fun j' _ ↦ hterm i j') (Finset.mem_univ j)

/-- The discrete cell average of a constant grid function equals that constant. -/
theorem dgsemCellAverage_const (κ : K) (c : ℝ) :
    dgsemCellAverage mesh κ (fun _ _ _ ↦ c) = c := by
  rw [dgsemCellAverage_def]
  simp_rw [← Finset.sum_mul, sum_dgsemCellMeasure_weights_eq_one mesh κ, one_mul]

/-- Monotonicity of the discrete cell average in the nodal values of element `κ`. -/
theorem dgsemCellAverage_mono (κ : K) {U V : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUV : ∀ i j : Fin (p + 1), U κ i j ≤ V κ i j) :
    dgsemCellAverage mesh κ U ≤ dgsemCellAverage mesh κ V := by
  rw [dgsemCellAverage_def, dgsemCellAverage_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hUV i j) (dgsemCellMeasure_weight_nonneg mesh κ i j)

/-- If all nodal values in element `κ` lie in `[m, M]`, so does `dgsemCellAverage mesh κ U`. -/
theorem dgsemCellAverage_mem_Icc (κ : K) {m M : ℝ} {U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hU : ∀ i j : Fin (p + 1), U κ i j ∈ Set.Icc m M) :
    dgsemCellAverage mesh κ U ∈ Set.Icc m M := by
  refine ⟨?_, ?_⟩
  · calc m = dgsemCellAverage mesh κ (fun _ _ _ ↦ m) := (dgsemCellAverage_const mesh κ m).symm
      _ ≤ dgsemCellAverage mesh κ U := dgsemCellAverage_mono mesh κ fun i j ↦ (hU i j).1
  · calc dgsemCellAverage mesh κ U ≤ dgsemCellAverage mesh κ (fun _ _ _ ↦ M) :=
          dgsemCellAverage_mono mesh κ fun i j ↦ (hU i j).2
      _ = M := dgsemCellAverage_const mesh κ M

/-- Additivity of `dgsemCellAverage` in the grid function. -/
theorem dgsemCellAverage_add (κ : K) (U V : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    dgsemCellAverage mesh κ (U + V) = dgsemCellAverage mesh κ U + dgsemCellAverage mesh κ V := by
  simp [dgsemCellAverage_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `dgsemCellAverage` in the grid function. -/
theorem dgsemCellAverage_sub (κ : K) (U V : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    dgsemCellAverage mesh κ (U - V) = dgsemCellAverage mesh κ U - dgsemCellAverage mesh κ V := by
  simp [dgsemCellAverage_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `dgsemCellAverage` in the grid function. -/
theorem dgsemCellAverage_smul (κ : K) (c : ℝ) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    dgsemCellAverage mesh κ (c • U) = c * dgsemCellAverage mesh κ U := by
  simp only [dgsemCellAverage_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end CellAverage

section EdgeAndSBP

private lemma sum_edgeSide_eq (g : EdgeSide → ℝ) :
    ∑ e : EdgeSide, g e = g .left + g .right + g .bottom + g .top := by
  have huniv : (Finset.univ : Finset EdgeSide) = {.left, .right, .bottom, .top} := by
    ext e; cases e <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Evaluate the edge-node indicator sum over all four boundary sides at node `(i, j)`. -/
theorem sum_edgeSide_ite_eq_four_corners (p : ℕ) (F : EdgeSide → Fin (p + 1) → ℝ)
    (i j : Fin (p + 1)) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), (if (i, j) = edgeNode p e k then F e k else 0) =
      (if i = 0 then F .left j else 0) + (if i = Fin.last p then F .right j else 0) +
        (if j = 0 then F .bottom i else 0) + (if j = Fin.last p then F .top i else 0) := by
  rw [sum_edgeSide_eq]
  have hL : ∑ k : Fin (p + 1), (if (i, j) = edgeNode p .left k then F .left k else 0) =
      if i = 0 then F .left j else 0 := by
    by_cases hi : i = 0
    · subst hi; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, hi]
  have hR : ∑ k : Fin (p + 1), (if (i, j) = edgeNode p .right k then F .right k else 0) =
      if i = Fin.last p then F .right j else 0 := by
    by_cases hi : i = Fin.last p
    · subst hi; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, hi]
  have hB : ∑ k : Fin (p + 1), (if (i, j) = edgeNode p .bottom k then F .bottom k else 0) =
      if j = 0 then F .bottom i else 0 := by
    by_cases hj : j = 0
    · subst hj; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, hj]
  have hT : ∑ k : Fin (p + 1), (if (i, j) = edgeNode p .top k then F .top k else 0) =
      if j = Fin.last p then F .top i else 0 := by
    by_cases hj : j = Fin.last p
    · subst hj; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, hj]
  rw [hL, hR, hB, hT]

/-- Summing a boundary-supported edge quantity over all element nodes `(i, j)` recovers the edge sum
over `(e, k)`. -/
theorem sum_ij_edgeSide_ite_eq (p : ℕ) (F : EdgeSide → Fin (p + 1) → ℝ) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), (if (i, j) = edgeNode p e k then F e k else 0) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), F e k := by
  simp_rw [sum_edgeSide_ite_eq_four_corners, Finset.sum_add_distrib]
  have hL : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (if i = 0 then F .left j else 0) =
      ∑ k : Fin (p + 1), F .left k := by simp
  have hR : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (if i = Fin.last p then F .right j else 0) = ∑ k : Fin (p + 1), F .right k := by simp
  have hB : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (if j = 0 then F .bottom i else 0) =
      ∑ k : Fin (p + 1), F .bottom k := by rw [Finset.sum_comm]; simp
  have hT : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (if j = Fin.last p then F .top i else 0) = ∑ k : Fin (p + 1), F .top k := by
    rw [Finset.sum_comm]; simp
  rw [hL, hR, hB, hT, sum_edgeSide_eq]

/-- Twice the GLL stiffness matrix equals its skew-symmetric part plus the SBP boundary matrix. -/
theorem gllStiffness_two_mul {p : ℕ} (hp : 1 ≤ p) (i k : Fin (p + 1)) :
    2 * stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k =
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) +
        sbpBoundaryOp (p + 1) i k := by
  have hsbp := congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ ↦ M i k)
    (gll_sbp_identity hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply] at hsbp
  linarith

/-- Any skew-symmetric square array sums to zero over all index pairs. -/
theorem sum_skew_eq_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i k, A i k = -A k i) :
    ∑ i : Fin n, ∑ k : Fin n, A i k = 0 := by
  have hswap : ∑ i : Fin n, ∑ k : Fin n, A i k = -∑ i : Fin n, ∑ k : Fin n, A i k := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hA k i
  linarith

private lemma sbpBoundaryOp_row_mul {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1))
    (G : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), sbpBoundaryOp (p + 1) i k * G k =
      (if i = Fin.last p then G (Fin.last p) else 0) - (if i = 0 then G 0 else 0) := by
  have h2 : 2 ≤ p + 1 := by omega
  have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
  · by_cases hi0 : i = 0
    · subst hi0
      have h00 : sbpBoundaryOp (p + 1) (0 : Fin (p + 1)) 0 = -1 := by
        simpa using sbpBoundaryOp_apply_zero_zero h2
      simp [h00, h0_ne]
    · by_cases hil : i = Fin.last p
      · subst hil
        have hpp : sbpBoundaryOp (p + 1) (Fin.last p) (Fin.last p) = 1 := by
          convert sbpBoundaryOp_apply_last_last h2 using 2 <;> ext <;> simp
        simp [hpp, hi0]
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        have hil' : i.1 < p + 1 - 1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h ↦
            hil (Fin.ext (by rw [Fin.val_last]; omega))
        rw [sbpBoundaryOp_apply_interior h2 hi0' hil']
        simp [hi0, hil]
  · intro k _ hki
    rw [sbpBoundaryOp_apply_of_ne h2 hki.symm, zero_mul]

private lemma sum_sbpBoundary_diag_mul {p : ℕ} (hp : 1 ≤ p) (G : Fin (p + 1) → Fin (p + 1) → ℝ) :
    ∑ i : Fin (p + 1), ∑ k : Fin (p + 1), sbpBoundaryOp (p + 1) i k * G i k =
      G (Fin.last p) (Fin.last p) - G 0 0 := by
  simp_rw [sbpBoundaryOp_row_mul hp, Finset.sum_sub_distrib]
  simp

section MeshResidual

variable {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)

/-- Discrete conservation of the graph viscosity operator: `∑_{i, j} V_κ^{ij}(U) = 0`. -/
theorem sum_dgsemGraphViscosity_eq_zero (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), dgsemGraphViscosity mesh d U κ i j = 0 := by
  simp only [dgsemGraphViscosity_def, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hX : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
      d κ * gllRefWeights p i * gllRefWeights p j *
        (gllRefWeights p k / 2 * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ sum_skew_eq_zero _ fun i k ↦ ?_
    rw [mesh.nXi_symm κ i k j]; ring
  have hY : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
      d κ * gllRefWeights p i * gllRefWeights p j *
        (gllRefWeights p k / 2 * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ sum_skew_eq_zero _ fun j k ↦ ?_
    rw [mesh.nEta_symm κ i j k]; ring
  rw [hX, hY, add_zero]

/-- Skew-symmetry cancellation of the generalized graph-viscosity difference sum appearing in
elementwise entropy dissipation estimates. -/
theorem sum_graphViscosity_skew_diff_eq_zero (d : K → ℝ)
    (η : Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        d κ * gllRefWeights p i * gllRefWeights p j * ∑ k : Fin (p + 1),
          gllRefWeights p k *
            (‖mesh.nXi κ i k j‖ * (η k j - η i j) + ‖mesh.nEta κ i j k‖ * (η i k - η i j)) =
      0 := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hX : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
      d κ * gllRefWeights p i * gllRefWeights p j *
        (gllRefWeights p k * (‖mesh.nXi κ i k j‖ * (η k j - η i j))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ sum_skew_eq_zero _ fun i k ↦ ?_
    rw [mesh.nXi_symm κ i k j]; ring
  have hY : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
      d κ * gllRefWeights p i * gllRefWeights p j *
        (gllRefWeights p k * (‖mesh.nEta κ i j k‖ * (η i k - η i j))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ sum_skew_eq_zero _ fun j k ↦ ?_
    rw [mesh.nEta_symm κ i j k]; ring
  rw [hX, hY, add_zero]

private lemma sum_monotone_symm_diff_nonneg {n : ℕ} {S : Set ℝ} {v : ℝ → ℝ}
    (hv : MonotoneOn v S) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ S)
    (c : Fin n → Fin n → ℝ) (hc_nn : ∀ i k, 0 ≤ c i k) (hc_symm : ∀ i k, c i k = c k i) :
    0 ≤ ∑ i : Fin n, ∑ k : Fin n, c i k * v (u i) * (u i - u k) := by
  have h2 : 2 * (∑ i : Fin n, ∑ k : Fin n, c i k * v (u i) * (u i - u k)) =
      ∑ i : Fin n, ∑ k : Fin n, c i k * (v (u i) - v (u k)) * (u i - u k) := by
    have hswap : ∑ i : Fin n, ∑ k : Fin n, c i k * v (u i) * (u i - u k) =
        ∑ i : Fin n, ∑ k : Fin n, c i k * v (u k) * (u k - u i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc_symm k i]
    calc 2 * (∑ i, ∑ k, c i k * v (u i) * (u i - u k))
        = (∑ i, ∑ k, c i k * v (u i) * (u i - u k)) +
          (∑ i, ∑ k, c i k * v (u k) * (u k - u i)) := by rw [← hswap]; ring
      _ = _ := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnn : 0 ≤ ∑ i : Fin n, ∑ k : Fin n, c i k * (v (u i) - v (u k)) * (u i - u k) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    rw [mul_assoc (c i k)]
    refine mul_nonneg (hc_nn i k) ?_
    rcases le_total (u i) (u k) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hv (hu i) (hu k) h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hv (hu k) (hu i) h)) (sub_nonneg.mpr h)
  linarith

/-- Nonnegativity of `∑_{i, j} v(U_κ^{ij}) V_κ^{ij}(U)` when `d_κ ≥ 0` and `v` is monotone on
nodal values, expressing entropy dissipation by local graph viscosity. -/
theorem sum_mul_dgsemGraphViscosity_nonneg (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) (hd : 0 ≤ d κ)
    {v : ℝ → ℝ} {S : Set ℝ} (hv : MonotoneOn v S)
    (hU : ∀ i j : Fin (p + 1), U κ i j ∈ S) :
    0 ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      v (U κ i j) * dgsemGraphViscosity mesh d U κ i j := by
  have hsplit : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      v (U κ i j) * dgsemGraphViscosity mesh d U κ i j =
      (∑ j : Fin (p + 1), ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        (d κ * gllRefWeights p j * (gllRefWeights p i * gllRefWeights p k / 2) *
          ‖mesh.nXi κ i k j‖) * v (U κ i j) * (U κ i j - U κ k j)) +
      (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
        (d κ * gllRefWeights p i * (gllRefWeights p j * gllRefWeights p k / 2) *
          ‖mesh.nEta κ i j k‖) * v (U κ i j) * (U κ i j - U κ i k)) := by
    simp only [dgsemGraphViscosity_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · exact sum_monotone_symm_diff_nonneg hv (fun i ↦ U κ i j) (fun i ↦ hU i j) _
      (fun i k ↦ mul_nonneg (mul_nonneg (mul_nonneg hd (gllRefWeights_pos mesh.hp j).le)
        (div_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i).le (gllRefWeights_pos mesh.hp k).le)
          two_pos.le)) (norm_nonneg _))
      (fun i k ↦ by rw [mesh.nXi_symm κ i k j]; ring)
  · exact sum_monotone_symm_diff_nonneg hv (fun j ↦ U κ i j) (fun j ↦ hU i j) _
      (fun j k ↦ mul_nonneg (mul_nonneg (mul_nonneg hd (gllRefWeights_pos mesh.hp i).le)
        (div_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp j).le (gllRefWeights_pos mesh.hp k).le)
          two_pos.le)) (norm_nonneg _))
      (fun j k ↦ by rw [mesh.nEta_symm κ i j k]; ring)

private lemma sum_stiffness_flux_1d {p : ℕ} (hp : 1 ≤ p)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Fin (p + 1) → ℝ)
    (n : Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2))
    (w j0 jLast : ℝ) (n0 nLast : EuclideanSpace ℝ (Fin 2))
    (hSymm : ∀ i k, hEc (u i) (u k) (n i k) = hEc (u k) (u i) (n k i))
    (hCons : ∀ i, hEc (u i) (u i) (n i i) = ⟪f (u i), n i i⟫_ℝ)
    (hLink0 : n 0 0 = -(j0 • n0))
    (hLinkLast : n (Fin.last p) (Fin.last p) = jLast • nLast) :
    ∑ i : Fin (p + 1), 2 * (w * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * hEc (u i) (u k) (n i k)) =
      w * (jLast * ⟪f (u (Fin.last p)), nLast⟫_ℝ + j0 * ⟪f (u 0), n0⟫_ℝ) := by
  have hpull : ∑ i : Fin (p + 1), 2 * (w * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * hEc (u i) (u k) (n i k)) =
      w * ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        (2 * stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k) *
          hEc (u i) (u k) (n i k) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull]
  congr 1
  simp_rw [gllStiffness_two_mul hp, add_mul, Finset.sum_add_distrib]
  have hskew : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) * hEc (u i) (u k) (n i k) = 0 :=
    sum_skew_eq_zero _ fun i k ↦ by rw [hSymm i k]; ring
  rw [hskew, zero_add, sum_sbpBoundary_diag_mul hp fun i k ↦ hEc (u i) (u k) (n i k),
    hCons, hCons, hLinkLast, hLink0, inner_smul_right, inner_neg_right, inner_smul_right]
  ring

private lemma sum_v_stiffness_flux_1d {p : ℕ} (hp : 1 ≤ p)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Fin (p + 1) → ℝ)
    (n : Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2))
    (v : ℝ → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
    (w j0 jLast : ℝ) (n0 nLast : EuclideanSpace ℝ (Fin 2))
    (hN_symm : ∀ i k, n i k = n k i)
    (hSymm : ∀ i k, hEc (u i) (u k) (n i k) = hEc (u k) (u i) (n k i))
    (hCons : ∀ i, hEc (u i) (u i) (n i i) = ⟪f (u i), n i i⟫_ℝ)
    (hEc_eq : ∀ i k, (v (u k) - v (u i)) * hEc (u i) (u k) (n i k) = ⟪ψ (u k) - ψ (u i), n i k⟫_ℝ)
    (hLink0 : n 0 0 = -(j0 • n0))
    (hLinkLast : n (Fin.last p) (Fin.last p) = jLast • nLast) :
    ∑ i : Fin (p + 1), v (u i) * (2 * (w * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * hEc (u i) (u k) (n i k))) =
      2 * (∑ i : Fin (p + 1), gllRefWeights p i * w *
          ⟪ψ (u i), ∑ k : Fin (p + 1), gllDiffMatrix p i k • n i k⟫_ℝ) +
        w * (jLast * (v (u (Fin.last p)) * ⟪f (u (Fin.last p)), nLast⟫_ℝ -
            ⟪ψ (u (Fin.last p)), nLast⟫_ℝ) +
          j0 * (v (u 0) * ⟪f (u 0), n0⟫_ℝ - ⟪ψ (u 0), n0⟫_ℝ)) := by
  have hpull : ∑ i : Fin (p + 1), v (u i) * (2 * (w * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * hEc (u i) (u k) (n i k))) =
      w * ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        (2 * stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k) *
          (v (u i) * hEc (u i) (u k) (n i k)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsbp_row : ∀ a b : Fin (p + 1),
      stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) a b =
        -stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) b a +
          sbpBoundaryOp (p + 1) a b := fun a b ↦ by
    have hsbp := congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ ↦ M a b)
      (gll_sbp_identity hp)
    simp only [Matrix.add_apply, Matrix.transpose_apply] at hsbp
    linarith
  have hcore : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
      (2 * stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k) *
        (v (u i) * hEc (u i) (u k) (n i k)) =
      2 * (∑ i : Fin (p + 1), gllRefWeights p i *
          ⟪ψ (u i), ∑ k : Fin (p + 1), gllDiffMatrix p i k • n i k⟫_ℝ) +
        (jLast * (v (u (Fin.last p)) * ⟪f (u (Fin.last p)), nLast⟫_ℝ -
            ⟪ψ (u (Fin.last p)), nLast⟫_ℝ) +
          j0 * (v (u 0) * ⟪f (u 0), n0⟫_ℝ - ⟪ψ (u 0), n0⟫_ℝ)) := by
    simp_rw [gllStiffness_two_mul hp, add_mul, Finset.sum_add_distrib]
    have hB : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        sbpBoundaryOp (p + 1) i k * (v (u i) * hEc (u i) (u k) (n i k)) =
        jLast * (v (u (Fin.last p)) * ⟪f (u (Fin.last p)), nLast⟫_ℝ) +
          j0 * (v (u 0) * ⟪f (u 0), n0⟫_ℝ) := by
      rw [sum_sbpBoundary_diag_mul hp fun i k ↦ v (u i) * hEc (u i) (u k) (n i k),
        hCons, hCons, hLinkLast, hLink0, inner_smul_right, inner_neg_right, inner_smul_right]
      ring
    have hskew : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
          (v (u i) * hEc (u i) (u k) (n i k)) =
        ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
            ⟪ψ (u i) - ψ (u k), n i k⟫_ℝ := by
      have hsplit : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
          (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
            stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
            (v (u i) * hEc (u i) (u k) (n i k)) =
          (∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
            stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
              (v (u i) * hEc (u i) (u k) (n i k))) -
          (∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
            stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
              (v (u k) * hEc (u i) (u k) (n i k))) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hSymm i k]
      rw [hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hec : (v (u i) - v (u k)) * hEc (u i) (u k) (n i k) =
            ⟪ψ (u i) - ψ (u k), n i k⟫_ℝ := by
          have h0 := hEc_eq i k
          rw [show ψ (u i) - ψ (u k) = -(ψ (u k) - ψ (u i)) by abel, inner_neg_left]
          linarith
        calc stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
                (v (u i) * hEc (u i) (u k) (n i k)) -
              stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
                (v (u k) * hEc (u i) (u k) (n i k))
            = stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
                ((v (u i) - v (u k)) * hEc (u i) (u k) (n i k)) := by ring
          _ = _ := by rw [hec]
    have hP1 : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * ⟪ψ (u i), n i k⟫_ℝ =
        ∑ i : Fin (p + 1), gllRefWeights p i *
          ⟪ψ (u i), ∑ k : Fin (p + 1), gllDiffMatrix p i k • n i k⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stiffnessMatrix_apply, inner_smul_right]; ring
    have hP2 : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * ⟪ψ (u k), n i k⟫_ℝ =
        -(∑ i : Fin (p + 1), gllRefWeights p i *
          ⟪ψ (u i), ∑ k : Fin (p + 1), gllDiffMatrix p i k • n i k⟫_ℝ) +
          (jLast * ⟪ψ (u (Fin.last p)), nLast⟫_ℝ + j0 * ⟪ψ (u 0), n0⟫_ℝ) := by
      have hsbp_sub : ∀ i k : Fin (p + 1),
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * ⟪ψ (u k), n i k⟫_ℝ =
          -stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i * ⟪ψ (u k), n i k⟫_ℝ +
            sbpBoundaryOp (p + 1) i k * ⟪ψ (u k), n i k⟫_ℝ := fun i k ↦ by
        rw [hsbp_row i k]; ring
      simp_rw [hsbp_sub, Finset.sum_add_distrib]
      have hP2a : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
          -stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i * ⟪ψ (u k), n i k⟫_ℝ =
          -(∑ k : Fin (p + 1), gllRefWeights p k *
            ⟪ψ (u k), ∑ i : Fin (p + 1), gllDiffMatrix p k i • n k i⟫_ℝ) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [stiffnessMatrix_apply, inner_smul_right, hN_symm i k]; ring
      have hP2b : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
          sbpBoundaryOp (p + 1) i k * ⟪ψ (u k), n i k⟫_ℝ =
          jLast * ⟪ψ (u (Fin.last p)), nLast⟫_ℝ + j0 * ⟪ψ (u 0), n0⟫_ℝ := by
        rw [sum_sbpBoundary_diag_mul hp fun i k ↦ ⟪ψ (u k), n i k⟫_ℝ,
          hLinkLast, hLink0, inner_smul_right, inner_neg_right, inner_smul_right]
        ring
      rw [hP2a, hP2b]
    have hpsi : ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
          ⟪ψ (u i) - ψ (u k), n i k⟫_ℝ =
        2 * (∑ i : Fin (p + 1), gllRefWeights p i *
          ⟪ψ (u i), ∑ k : Fin (p + 1), gllDiffMatrix p i k • n i k⟫_ℝ) -
        (jLast * ⟪ψ (u (Fin.last p)), nLast⟫_ℝ + j0 * ⟪ψ (u 0), n0⟫_ℝ) := by
      simp_rw [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
      rw [hP1, hP2]
      ring
    rw [hskew, hpsi, hB]; ring
  rw [hpull, hcore, mul_add]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_edge_flux_four_sides {p : ℕ} (G : EdgeSide → Fin (p + 1) → ℝ) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), G e k =
      (∑ j : Fin (p + 1), (G .right j + G .left j)) +
        (∑ i : Fin (p + 1), (G .top i + G .bottom i)) := by
  rw [sum_edgeSide_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Discrete element conservation: summing the DGSEM residual `R_κ^{ij}(U)` over all `(i, j)`
reduces purely to the interface numerical flux sum along the four edges of `κ`. -/
theorem sum_dgsemResidual_eq
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K)
    (hEc_symmX : ∀ i k j : Fin (p + 1),
      hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) = hEc (U κ k j) (U κ i j) (mesh.nXi κ k i j))
    (hEc_symmY : ∀ i j k : Fin (p + 1),
      hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) = hEc (U κ i k) (U κ i j) (mesh.nEta κ i k j))
    (hEc_cons : ∀ i j : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ i j) (U κ i j) n = ⟪f (U κ i j), n⟫_ℝ) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), dgsemResidual mesh f hEc hIf U κ i j =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
          (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  simp_rw [dgsemResidual_def, Finset.sum_add_distrib, mul_add]
  have hX : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      2 * (gllRefWeights p j * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
          hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j)) =
      ∑ j : Fin (p + 1), gllRefWeights p j *
        (mesh.faceJac κ .right j * ⟪f (U κ (Fin.last p) j), mesh.faceNormal κ .right j⟫_ℝ +
          mesh.faceJac κ .left j * ⟪f (U κ 0 j), mesh.faceNormal κ .left j⟫_ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ sum_stiffness_flux_1d mesh.hp f hEc (fun i ↦ U κ i j)
      (fun i k ↦ mesh.nXi κ i k j) (gllRefWeights p j) (mesh.faceJac κ .left j)
      (mesh.faceJac κ .right j) (mesh.faceNormal κ .left j) (mesh.faceNormal κ .right j)
      (fun i k ↦ hEc_symmX i k j) (fun i ↦ hEc_cons i j _)
      (mesh.link_left κ j) (mesh.link_right κ j)
  have hY : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      2 * (gllRefWeights p i * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
          hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) =
      ∑ i : Fin (p + 1), gllRefWeights p i *
        (mesh.faceJac κ .top i * ⟪f (U κ i (Fin.last p)), mesh.faceNormal κ .top i⟫_ℝ +
          mesh.faceJac κ .bottom i * ⟪f (U κ i 0), mesh.faceNormal κ .bottom i⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ sum_stiffness_flux_1d mesh.hp f hEc (fun j ↦ U κ i j)
      (fun j k ↦ mesh.nEta κ i j k) (gllRefWeights p i) (mesh.faceJac κ .bottom i)
      (mesh.faceJac κ .top i) (mesh.faceNormal κ .bottom i) (mesh.faceNormal κ .top i)
      (fun j k ↦ hEc_symmY i j k) (fun j ↦ hEc_cons i j _)
      (mesh.link_bottom κ i) (mesh.link_top κ i)
  have hSurf : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      (if (i, j) = edgeNode p e k then
        gllRefWeights p k * mesh.faceJac κ e k *
          (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
      else 0) =
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
          (outerTrace mesh U κ e k) (mesh.faceNormal κ e k)) -
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ) := by
    have hrw : ∀ i j : Fin (p + 1), ∀ e : EdgeSide, ∀ k : Fin (p + 1),
        (if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k *
            (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
              ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
        else 0) =
        if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k *
            (hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
              ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ)
        else 0 := fun i j e k ↦ by
          split_ifs with h
          · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
          · rfl
    simp_rw [hrw, sum_ij_edgeSide_ite_eq, mul_sub, Finset.sum_sub_distrib]
  have hEdgeF := sum_edge_flux_four_sides (fun e k ↦
    gllRefWeights p k * mesh.faceJac κ e k *
      ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ)
  simp only [edgeNode_left, edgeNode_right, edgeNode_bottom, edgeNode_top] at hEdgeF
  simp only [Finset.sum_add_distrib]
  rw [hX, hY, hSurf, hEdgeF]
  simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

/-- Elementwise discrete entropy balance for `dgsemResidual` against an arbitrary entropy variable
`v` and flux potential `ψ` satisfying the discrete Tadmor EC relation on nodal values of `U`. -/
theorem sum_entropyVar_mul_dgsemResidual_eq
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K)
    (v : ℝ → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc_symmX : ∀ i k j : Fin (p + 1),
      hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) = hEc (U κ k j) (U κ i j) (mesh.nXi κ k i j))
    (hEc_symmY : ∀ i j k : Fin (p + 1),
      hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) = hEc (U κ i k) (U κ i j) (mesh.nEta κ i k j))
    (hEc_cons : ∀ i j : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ i j) (U κ i j) n = ⟪f (U κ i j), n⟫_ℝ)
    (hEc_ecX : ∀ i k j : Fin (p + 1),
      (v (U κ k j) - v (U κ i j)) * hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) =
        ⟪ψ (U κ k j) - ψ (U κ i j), mesh.nXi κ i k j⟫_ℝ)
    (hEc_ecY : ∀ i j k : Fin (p + 1),
      (v (U κ i k) - v (U κ i j)) * hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) =
        ⟪ψ (U κ i k) - ψ (U κ i j), mesh.nEta κ i j k⟫_ℝ) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        v (U κ i j) * dgsemResidual mesh f hEc hIf U κ i j =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
          hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
          ⟪ψ (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ) := by
  simp_rw [dgsemResidual_def, mul_add, Finset.sum_add_distrib]
  have hX : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      v (U κ i j) * (2 * (gllRefWeights p j * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
          hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j))) =
      2 * (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j *
          ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p i k • mesh.nXi κ i k j⟫_ℝ) +
      ∑ j : Fin (p + 1), gllRefWeights p j *
        (mesh.faceJac κ .right j *
          (v (U κ (Fin.last p) j) * ⟪f (U κ (Fin.last p) j), mesh.faceNormal κ .right j⟫_ℝ -
            ⟪ψ (U κ (Fin.last p) j), mesh.faceNormal κ .right j⟫_ℝ) +
        mesh.faceJac κ .left j *
          (v (U κ 0 j) * ⟪f (U κ 0 j), mesh.faceNormal κ .left j⟫_ℝ -
            ⟪ψ (U κ 0 j), mesh.faceNormal κ .left j⟫_ℝ)) := by
    rw [Finset.sum_comm]
    simp_rw [fun j ↦ sum_v_stiffness_flux_1d mesh.hp f hEc (fun i ↦ U κ i j)
      (fun i k ↦ mesh.nXi κ i k j) v ψ (gllRefWeights p j) (mesh.faceJac κ .left j)
      (mesh.faceJac κ .right j) (mesh.faceNormal κ .left j) (mesh.faceNormal κ .right j)
      (fun i k ↦ mesh.nXi_symm κ i k j) (fun i k ↦ hEc_symmX i k j) (fun i ↦ hEc_cons i j _)
      (fun i k ↦ hEc_ecX i k j) (mesh.link_left κ j) (mesh.link_right κ j),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
  have hY : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      v (U κ i j) * (2 * (gllRefWeights p i * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
          hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k))) =
      2 * (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j *
          ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p j k • mesh.nEta κ i j k⟫_ℝ) +
      ∑ i : Fin (p + 1), gllRefWeights p i *
        (mesh.faceJac κ .top i *
          (v (U κ i (Fin.last p)) * ⟪f (U κ i (Fin.last p)), mesh.faceNormal κ .top i⟫_ℝ -
            ⟪ψ (U κ i (Fin.last p)), mesh.faceNormal κ .top i⟫_ℝ) +
        mesh.faceJac κ .bottom i *
          (v (U κ i 0) * ⟪f (U κ i 0), mesh.faceNormal κ .bottom i⟫_ℝ -
            ⟪ψ (U κ i 0), mesh.faceNormal κ .bottom i⟫_ℝ)) := by
    simp_rw [fun i ↦ sum_v_stiffness_flux_1d mesh.hp f hEc (fun j ↦ U κ i j)
      (fun j k ↦ mesh.nEta κ i j k) v ψ (gllRefWeights p i) (mesh.faceJac κ .bottom i)
      (mesh.faceJac κ .top i) (mesh.faceNormal κ .bottom i) (mesh.faceNormal κ .top i)
      (fun j k ↦ mesh.nEta_symm κ i j k) (fun j k ↦ hEc_symmY i j k) (fun j ↦ hEc_cons i j _)
      (fun j k ↦ hEc_ecY i j k) (mesh.link_bottom κ i) (mesh.link_top κ i),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hMetric : 2 * (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j *
          ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p i k • mesh.nXi κ i k j⟫_ℝ) +
      2 * (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j *
          ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p j k • mesh.nEta κ i j k⟫_ℝ) = 0 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have h0 : ∑ i : Fin (p + 1),
        ((∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j *
            ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p i k • mesh.nXi κ i k j⟫_ℝ) +
          (∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j *
            ⟪ψ (U κ i j), ∑ k : Fin (p + 1), gllDiffMatrix p j k • mesh.nEta κ i j k⟫_ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← mul_add, ← inner_add_right, mesh.metric_id κ i j, inner_zero_right, mul_zero]
    rw [h0, mul_zero]
  have hSurf : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      v (U κ i j) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        (if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k *
            (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
              ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
        else 0) =
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
          hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh U κ e k) (mesh.faceNormal κ e k))) -
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
          ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ)) := by
    have hrw : ∀ i j : Fin (p + 1),
        v (U κ i j) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          (if (i, j) = edgeNode p e k then
            gllRefWeights p k * mesh.faceJac κ e k *
              (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
                ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
          else 0) =
        ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          if (i, j) = edgeNode p e k then
            gllRefWeights p k * mesh.faceJac κ e k *
              (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
                hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
                  (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
                v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
                  ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ)
          else 0 := fun i j ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; ring
        · rw [mul_zero]
    simp_rw [hrw, sum_ij_edgeSide_ite_eq, mul_sub, Finset.sum_sub_distrib]
  have hRHS_split :
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
          hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
          ⟪ψ (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ) =
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
          hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh U κ e k) (mesh.faceNormal κ e k))) -
      (∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        ⟪ψ (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hEdgeF := sum_edge_flux_four_sides (fun e k ↦
    gllRefWeights p k * mesh.faceJac κ e k *
      (v (U κ (edgeNode p e k).1 (edgeNode p e k).2) *
        ⟪f (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ))
  have hEdgePsi := sum_edge_flux_four_sides (fun e k ↦
    gllRefWeights p k * mesh.faceJac κ e k *
      ⟪ψ (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ)
  simp only [edgeNode_left, edgeNode_right, edgeNode_bottom, edgeNode_top] at hEdgeF hEdgePsi
  rw [hX, hY, hSurf, hRHS_split, hEdgeF, hEdgePsi]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc] at hMetric ⊢
  linarith

end MeshResidual

section CrandallTartar

private lemma sign_mul_mono_sub {g : ℝ → ℝ} {S : Set ℝ} (hg : MonotoneOn g S)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) {σ : ℝ}
    (hpos : y < x → σ = 1) (hneg : x < y → σ = -1) :
    σ * (g x - g y) = |g x - g y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [hneg hxy, neg_one_mul, neg_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hg hx hy hxy.le))]
  · simp
  · rw [hpos hyx, one_mul, abs_of_nonneg (sub_nonneg.mpr (hg hy hx hyx.le))]

private lemma neg_abs_le_mul_of_abs_le_one {σ z : ℝ} (hσ : |σ| ≤ 1) : -|z| ≤ σ * z := by
  have h1 : -(σ * z) ≤ |-(σ * z)| := le_abs_self _
  rw [abs_neg, abs_mul] at h1
  have h2 : |σ| * |z| ≤ |z| := by
    calc |σ| * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right hσ (abs_nonneg z)
      _ = |z| := one_mul _
  linarith

/-- Weighted Crandall–Tartar spatial contraction inequality for symmetric nonnegative kernels and
monotone-left skew-symmetric operators. -/
theorem sum_weighted_sign_mul_skew_ge {ι : Type*} [Fintype ι] {S : Set ℝ}
    (c : ι → ι → ℝ) (hc_nonneg : ∀ i k, 0 ≤ c i k) (hc_symm : ∀ i k, c i k = c k i)
    (F : ι → ι → ℝ → ℝ → ℝ)
    (hF_skew : ∀ i k a b, F i k a b = -F k i b a)
    (hF_mono : ∀ i k, ∀ b ∈ S, MonotoneOn (fun a ↦ F i k a b) S)
    (u w : ι → ℝ) (hu : ∀ i, u i ∈ S) (hw : ∀ i, w i ∈ S)
    (φ : ι → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    (s : ι → ℝ) (hs_abs : ∀ i, |s i| ≤ 1)
    (hs_pos : ∀ i, w i < u i → s i = 1) (hs_neg : ∀ i, u i < w i → s i = -1) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ k : ι,
        c i k * (φ i - φ k) *
          (|F i k (u i) (u k) - F i k (w i) (u k)| +
            |F i k (u i) (w k) - F i k (w i) (w k)|) ≤
      ∑ i : ι, ∑ k : ι, c i k * φ i * s i * (F i k (u i) (u k) - F i k (w i) (w k)) := by
  have hpt : ∀ i k : ι,
      (|F i k (u i) (u k) - F i k (w i) (u k)| + |F i k (u i) (w k) - F i k (w i) (w k)|) -
        (|F k i (u k) (u i) - F k i (w k) (u i)| + |F k i (u k) (w i) - F k i (w k) (w i)|) ≤
        2 * (s i * (F i k (u i) (u k) - F i k (w i) (w k))) := fun i k ↦ by
    have h1 := sign_mul_mono_sub (hF_mono i k (u k) (hu k)) (hu i) (hw i) (hs_pos i) (hs_neg i)
    have h2 := sign_mul_mono_sub (hF_mono i k (w k) (hw k)) (hu i) (hw i) (hs_pos i) (hs_neg i)
    have h3 : -|F i k (w i) (u k) - F i k (w i) (w k)| ≤
        s i * (F i k (w i) (u k) - F i k (w i) (w k)) := neg_abs_le_mul_of_abs_le_one (hs_abs i)
    have h4 : -|F i k (u i) (u k) - F i k (u i) (w k)| ≤
        s i * (F i k (u i) (u k) - F i k (u i) (w k)) := neg_abs_le_mul_of_abs_le_one (hs_abs i)
    have hsk1 : |F i k (w i) (u k) - F i k (w i) (w k)| =
        |F k i (u k) (w i) - F k i (w k) (w i)| := by
      rw [hF_skew i k (w i) (u k), hF_skew i k (w i) (w k),
        show -F k i (u k) (w i) - -F k i (w k) (w i) =
          -(F k i (u k) (w i) - F k i (w k) (w i)) by ring, abs_neg]
    have hsk2 : |F i k (u i) (u k) - F i k (u i) (w k)| =
        |F k i (u k) (u i) - F k i (w k) (u i)| := by
      rw [hF_skew i k (u i) (u k), hF_skew i k (u i) (w k),
        show -F k i (u k) (u i) - -F k i (w k) (u i) =
          -(F k i (u k) (u i) - F k i (w k) (u i)) by ring, abs_neg]
    linarith
  have hsum : ∑ i : ι, ∑ k : ι, c i k * φ i *
      ((|F i k (u i) (u k) - F i k (w i) (u k)| + |F i k (u i) (w k) - F i k (w i) (w k)|) -
        (|F k i (u k) (u i) - F k i (w k) (u i)| + |F k i (u k) (w i) - F k i (w k) (w i)|)) ≤
      2 * ∑ i : ι, ∑ k : ι, c i k * φ i * s i * (F i k (u i) (u k) - F i k (w i) (w k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hpt i k) (mul_nonneg (hc_nonneg i k) (hφ i))
    linarith
  have hswap : ∑ i : ι, ∑ k : ι, c i k * φ i *
        (|F k i (u k) (u i) - F k i (w k) (u i)| + |F k i (u k) (w i) - F k i (w k) (w i)|) =
      ∑ i : ι, ∑ k : ι, c i k * φ k *
        (|F i k (u i) (u k) - F i k (w i) (u k)| + |F i k (u i) (w k) - F i k (w i) (w k)|) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc_symm k i]
  have hlhs : ∑ i : ι, ∑ k : ι, c i k * φ i *
      ((|F i k (u i) (u k) - F i k (w i) (u k)| + |F i k (u i) (w k) - F i k (w i) (w k)|) -
        (|F k i (u k) (u i) - F k i (w k) (u i)| + |F k i (u k) (w i) - F k i (w k) (w i)|)) =
      ∑ i : ι, ∑ k : ι, c i k * (φ i - φ k) *
        (|F i k (u i) (u k) - F i k (w i) (u k)| + |F i k (u i) (w k) - F i k (w i) (w k)|) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs] at hsum
  linarith

/-- Crandall–Tartar spatial contraction lemma: for any symmetric nonnegative kernel `c_{ik} ≥ 0`
and any skew-symmetric two-point flux `F_{ik}(a, b) = -F_{ki}(b, a)` monotone in `a` on `S`,
`∑_{i, k} c_{ik} s_i (F_{ik}(u_i, u_k) - F_{ik}(w_i, w_k)) ≥ 0`. -/
theorem sum_sign_mul_skew_nonneg {ι : Type*} [Fintype ι] {S : Set ℝ}
    (c : ι → ι → ℝ) (hc_nonneg : ∀ i k, 0 ≤ c i k) (hc_symm : ∀ i k, c i k = c k i)
    (F : ι → ι → ℝ → ℝ → ℝ)
    (hF_skew : ∀ i k a b, F i k a b = -F k i b a)
    (hF_mono : ∀ i k, ∀ b ∈ S, MonotoneOn (fun a ↦ F i k a b) S)
    (u w : ι → ℝ) (hu : ∀ i, u i ∈ S) (hw : ∀ i, w i ∈ S)
    (s : ι → ℝ) (hs_abs : ∀ i, |s i| ≤ 1)
    (hs_pos : ∀ i, w i < u i → s i = 1) (hs_neg : ∀ i, u i < w i → s i = -1) :
    0 ≤ ∑ i : ι, ∑ k : ι, c i k * s i * (F i k (u i) (u k) - F i k (w i) (w k)) := by
  have h := sum_weighted_sign_mul_skew_ge c hc_nonneg hc_symm F hF_skew hF_mono u w hu hw
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) s hs_abs hs_pos hs_neg
  simpa using h

end CrandallTartar

end EdgeAndSBP

section SkewDecomposition

variable {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)

/-- Skew-symmetric `ξ`-direction two-point volume flux with local graph viscosity. -/
noncomputable def dgsemSkewFluxX
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i k j : Fin (p + 1)) (a b : ℝ) : ℝ :=
  (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
    stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
      hEc a b (mesh.nXi κ i k j) +
    (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k * ‖mesh.nXi κ i k j‖ * (a - b)

theorem dgsemSkewFluxX_def
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i k j : Fin (p + 1)) :
    dgsemSkewFluxX mesh hEc d κ i k j = fun a b ↦
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
          hEc a b (mesh.nXi κ i k j) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k *
          ‖mesh.nXi κ i k j‖ * (a - b) := by rfl

@[simp, grind =]
theorem dgsemSkewFluxX_apply
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i k j : Fin (p + 1)) (a b : ℝ) :
    dgsemSkewFluxX mesh hEc d κ i k j a b =
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
          hEc a b (mesh.nXi κ i k j) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k *
          ‖mesh.nXi κ i k j‖ * (a - b) := by rfl

/-- Skew-symmetric `η`-direction two-point volume flux with local graph viscosity. -/
noncomputable def dgsemSkewFluxY
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i j k : Fin (p + 1)) (a b : ℝ) : ℝ :=
  (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k -
    stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k j) *
      hEc a b (mesh.nEta κ i j k) +
    (1 / 2 : ℝ) * d κ * gllRefWeights p j * gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (a - b)

theorem dgsemSkewFluxY_def
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i j k : Fin (p + 1)) :
    dgsemSkewFluxY mesh hEc d κ i j k = fun a b ↦
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k j) *
          hEc a b (mesh.nEta κ i j k) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p j * gllRefWeights p k *
          ‖mesh.nEta κ i j k‖ * (a - b) := by rfl

@[simp, grind =]
theorem dgsemSkewFluxY_apply
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (κ : K) (i j k : Fin (p + 1)) (a b : ℝ) :
    dgsemSkewFluxY mesh hEc d κ i j k a b =
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k j) *
          hEc a b (mesh.nEta κ i j k) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p j * gllRefWeights p k *
          ‖mesh.nEta κ i j k‖ * (a - b) := by rfl

/-- Skew-symmetry of `dgsemSkewFluxX` under `i ↔ k` and `a ↔ b`. -/
theorem dgsemSkewFluxX_skew
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (d : K → ℝ) (κ : K) (i k j : Fin (p + 1))
    (a b : ℝ) (hSymm : hEc a b (mesh.nXi κ i k j) = hEc b a (mesh.nXi κ i k j)) :
    dgsemSkewFluxX mesh hEc d κ k i j b a = -dgsemSkewFluxX mesh hEc d κ i k j a b := by
  simp only [dgsemSkewFluxX_apply]
  rw [mesh.nXi_symm κ k i j, ← hSymm]
  ring

/-- Skew-symmetry of `dgsemSkewFluxY` under `j ↔ k` and `a ↔ b`. -/
theorem dgsemSkewFluxY_skew
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (d : K → ℝ) (κ : K) (i j k : Fin (p + 1))
    (a b : ℝ) (hSymm : hEc a b (mesh.nEta κ i j k) = hEc b a (mesh.nEta κ i j k)) :
    dgsemSkewFluxY mesh hEc d κ i k j b a = -dgsemSkewFluxY mesh hEc d κ i j k a b := by
  simp only [dgsemSkewFluxY_apply]
  rw [mesh.nEta_symm κ i k j, ← hSymm]
  ring

private lemma row_sbp_flux_split {p : ℕ} (hp : 1 ≤ p)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Fin (p + 1) → ℝ) (n : Fin (p + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (p + 1)) (j0 jLast : ℝ) (n0 nLast : EuclideanSpace ℝ (Fin 2))
    (hCons : hEc (u i) (u i) (n i) = ⟪f (u i), n i⟫_ℝ)
    (hLink0 : i = 0 → n 0 = -(j0 • n0))
    (hLinkLast : i = Fin.last p → n (Fin.last p) = jLast • nLast) :
    2 * ∑ k : Fin (p + 1),
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k * hEc (u i) (u k) (n k) =
      (∑ k : Fin (p + 1),
        (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) * hEc (u i) (u k) (n k)) +
      ((if i = 0 then j0 * ⟪f (u i), n0⟫_ℝ else 0) +
        (if i = Fin.last p then jLast * ⟪f (u i), nLast⟫_ℝ else 0)) := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, gllStiffness_two_mul hp, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [sbpBoundaryOp_row_mul hp i fun k ↦ hEc (u i) (u k) (n k)]
  by_cases hi0 : i = 0
  · have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    subst hi0
    simp only [h0_ne, ↓reduceIte, zero_sub, add_zero]
    rw [hCons, hLink0 rfl, inner_neg_right, inner_smul_right, neg_neg]
  · by_cases hil : i = Fin.last p
    · subst hil
      simp only [hi0, ↓reduceIte, sub_zero, zero_add]
      rw [hCons, hLinkLast rfl, inner_smul_right]
    · simp only [hi0, hil, ↓reduceIte, sub_zero, add_zero]

/-- Skew-symmetric rewrite of `dgsemResidual + dgsemGraphViscosity` absorbing the SBP boundary
diagonal against the interior `-⟪f, n_e^k⟫_ℝ` boundary flux terms. -/
theorem dgsemResidual_add_graphViscosity_eq_skew
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (d : K → ℝ) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) (i j : Fin (p + 1))
    (hEc_cons : ∀ a b : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ a b) (U κ a b) n = ⟪f (U κ a b), n⟫_ℝ) :
    dgsemResidual mesh f hEc hIf U κ i j + dgsemGraphViscosity mesh d U κ i j =
      gllRefWeights p j * ∑ k : Fin (p + 1),
          dgsemSkewFluxX mesh hEc d κ i k j (U κ i j) (U κ k j) +
        gllRefWeights p i * ∑ k : Fin (p + 1),
          dgsemSkewFluxY mesh hEc d κ i j k (U κ i j) (U κ i k) +
        ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          if (i, j) = edgeNode p e k then
            gllRefWeights p k * mesh.faceJac κ e k *
              hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k)
          else 0 := by
  have hX := congrArg (gllRefWeights p j * ·)
    (row_sbp_flux_split mesh.hp f hEc (fun a ↦ U κ a j) (fun k ↦ mesh.nXi κ i k j)
      i (mesh.faceJac κ .left j) (mesh.faceJac κ .right j)
      (mesh.faceNormal κ .left j) (mesh.faceNormal κ .right j)
      (hEc_cons i j _) (fun hi0 ↦ by subst hi0; exact mesh.link_left κ j)
      (fun hil ↦ by subst hil; exact mesh.link_right κ j))
  have hY := congrArg (gllRefWeights p i * ·)
    (row_sbp_flux_split mesh.hp f hEc (fun b ↦ U κ i b) (fun k ↦ mesh.nEta κ i j k)
      j (mesh.faceJac κ .bottom i) (mesh.faceJac κ .top i)
      (mesh.faceNormal κ .bottom i) (mesh.faceNormal κ .top i)
      (hEc_cons i j _) (fun hj0 ↦ by subst hj0; exact mesh.link_bottom κ i)
      (fun hjl ↦ by subst hjl; exact mesh.link_top κ i))
  have hEdgeF :
      gllRefWeights p j * ((if i = 0 then mesh.faceJac κ .left j *
          ⟪f (U κ i j), mesh.faceNormal κ .left j⟫_ℝ else 0) +
        (if i = Fin.last p then mesh.faceJac κ .right j *
          ⟪f (U κ i j), mesh.faceNormal κ .right j⟫_ℝ else 0)) +
      gllRefWeights p i * ((if j = 0 then mesh.faceJac κ .bottom i *
          ⟪f (U κ i j), mesh.faceNormal κ .bottom i⟫_ℝ else 0) +
        (if j = Fin.last p then mesh.faceJac κ .top i *
          ⟪f (U κ i j), mesh.faceNormal κ .top i⟫_ℝ else 0)) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k * ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ
        else 0 := by
    rw [sum_edgeSide_ite_eq_four_corners p
      (fun e k ↦ gllRefWeights p k * mesh.faceJac κ e k * ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)]
    simp only [mul_add, mul_ite, mul_zero, mul_assoc, add_assoc]
  have hVisc : dgsemGraphViscosity mesh d U κ i j =
      gllRefWeights p j * ∑ k : Fin (p + 1), (1 / 2 : ℝ) * d κ * gllRefWeights p i *
        gllRefWeights p k * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) +
      gllRefWeights p i * ∑ k : Fin (p + 1), (1 / 2 : ℝ) * d κ * gllRefWeights p j *
        gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k) := by
    rw [dgsemGraphViscosity_def]
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hSkewX : gllRefWeights p j * ∑ k : Fin (p + 1),
      dgsemSkewFluxX mesh hEc d κ i k j (U κ i j) (U κ k j) =
      (gllRefWeights p j * ∑ k : Fin (p + 1),
        (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
          hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j)) +
      (gllRefWeights p j * ∑ k : Fin (p + 1), (1 / 2 : ℝ) * d κ * gllRefWeights p i *
        gllRefWeights p k * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j)) := by
    simp_rw [dgsemSkewFluxX_apply, Finset.sum_add_distrib, mul_add]
  have hSkewY : gllRefWeights p i * ∑ k : Fin (p + 1),
      dgsemSkewFluxY mesh hEc d κ i j k (U κ i j) (U κ i k) =
      (gllRefWeights p i * ∑ k : Fin (p + 1),
        (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k -
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k j) *
          hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) +
      (gllRefWeights p i * ∑ k : Fin (p + 1), (1 / 2 : ℝ) * d κ * gllRefWeights p j *
        gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) := by
    simp_rw [dgsemSkewFluxY_apply, Finset.sum_add_distrib, mul_add]
  have hSurf : (∑ e : EdgeSide, ∑ k : Fin (p + 1),
        if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k *
            (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
              ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
        else 0) +
      (∑ e : EdgeSide, ∑ k : Fin (p + 1),
        if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k * ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ
        else 0) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        if (i, j) = edgeNode p e k then
          gllRefWeights p k * mesh.faceJac κ e k *
            hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k)
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
  rw [dgsemResidual_def, hVisc, hSkewX, hSkewY, mul_add (2 : ℝ),
    mul_left_comm 2 (gllRefWeights p j), mul_left_comm 2 (gllRefWeights p i)]
  linarith [hX, hY, hEdgeF, hSurf]

/-- Each 1D reference GLL quadrature weight is at most `2`. -/
theorem gllRefWeights_le_two {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) : gllRefWeights p i ≤ 2 := by
  calc gllRefWeights p i ≤ ∑ k : Fin (p + 1), gllRefWeights p k :=
        Finset.single_le_sum (fun k _ ↦ (gllRefWeights_pos hp k).le) (Finset.mem_univ i)
    _ = 2 := sum_gllRefWeights hp

/-- Bound `∑_{e, k} 1_{(i, j) = edgeNode e k} ω_k J_e^k ≤ h / β` at any boundary node. -/
theorem dgsemEdge_faceJac_sum_le (κ : K) (i j : Fin (p + 1)) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        (if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k else 0) ≤
      mesh.h / mesh.β := by
  rw [sum_edgeSide_ite_eq_four_corners]
  have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; have := mesh.hp; omega
  have h_term : ∀ e : EdgeSide, ∀ k : Fin (p + 1),
      gllRefWeights p k * mesh.faceJac κ e k ≤ mesh.h / (4 * mesh.β) := fun e k ↦ by
    calc gllRefWeights p k * mesh.faceJac κ e k ≤ 2 * (mesh.h / (8 * mesh.β)) :=
          mul_le_mul (gllRefWeights_le_two mesh.hp k) (mesh.faceJac_upper κ e k)
            (mesh.faceJac_pos κ e k).le (by norm_num)
      _ = mesh.h / (4 * mesh.β) := by ring
  have hX : (if i = 0 then gllRefWeights p j * mesh.faceJac κ .left j else 0) +
      (if i = Fin.last p then gllRefWeights p j * mesh.faceJac κ .right j else 0) ≤
      mesh.h / (4 * mesh.β) := by
    by_cases hi0 : i = 0
    · subst hi0; simp only [h0_ne, ↓reduceIte, add_zero]; exact h_term .left j
    · by_cases hil : i = Fin.last p
      · subst hil; simp only [hi0, ↓reduceIte, zero_add]; exact h_term .right j
      · simp only [hi0, hil, ↓reduceIte, add_zero]; positivity [mesh.h_pos, mesh.β_pos]
  have hY : (if j = 0 then gllRefWeights p i * mesh.faceJac κ .bottom i else 0) +
      (if j = Fin.last p then gllRefWeights p i * mesh.faceJac κ .top i else 0) ≤
      mesh.h / (4 * mesh.β) := by
    by_cases hj0 : j = 0
    · subst hj0; simp only [h0_ne, ↓reduceIte, add_zero]; exact h_term .bottom i
    · by_cases hjl : j = Fin.last p
      · subst hjl; simp only [hj0, ↓reduceIte, zero_add]; exact h_term .top i
      · simp only [hj0, hjl, ↓reduceIte, add_zero]; positivity [mesh.h_pos, mesh.β_pos]
  have hhalf : mesh.h / (4 * mesh.β) + mesh.h / (4 * mesh.β) ≤ mesh.h / mesh.β := by
    have hq : mesh.h / (4 * mesh.β) + mesh.h / (4 * mesh.β) = (1 / 2 : ℝ) * (mesh.h / mesh.β) := by
      ring
    have hpos : 0 ≤ mesh.h / mesh.β := div_nonneg mesh.h_pos.le mesh.β_pos.le
    linarith
  linarith

end SkewDecomposition

section ExponentialWeights

variable {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)

/-- Exponentially damped cell weight `(1 / |κ|) ∫_κ exp(-γ ‖x‖) dx` for uniqueness on
possibly infinite meshes. -/
noncomputable def cellExpWeight (γ : ℝ) (κ : K) : ℝ :=
  (∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖)) / dgsemCellMeasure mesh κ

theorem cellExpWeight_def (γ : ℝ) (κ : K) :
    cellExpWeight mesh γ κ =
      (∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖)) / dgsemCellMeasure mesh κ := by rfl

/-- Integrability of `x ↦ Real.exp (-γ * ‖x‖)` on `ℝ²` for `γ > 0`. -/
theorem integrable_exp_neg_mul_norm {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) := by
  simpa [neg_mul] using
    TauCeti.integrable_exp_neg_mul_norm (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 2))) hγ

/-- Multiplying `cellExpWeight mesh γ κ` by `dgsemCellMeasure mesh κ` recovers the set integral
over `mesh.cell κ`. -/
theorem dgsemCellMeasure_mul_cellExpWeight (γ : ℝ) (κ : K) :
    dgsemCellMeasure mesh κ * cellExpWeight mesh γ κ =
      ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) := by
  rw [cellExpWeight_def, mul_div_cancel₀ _ (dgsemCellMeasure_pos mesh κ).ne']

private lemma volume_real_cell_eq (κ : K) :
    MeasureTheory.volume.real (mesh.cell κ) = dgsemCellMeasure mesh κ := by
  rw [MeasureTheory.measureReal_def, mesh.cell_volume_eq κ, ← dgsemCellMeasure_def]
  exact ENNReal.toReal_ofReal (dgsemCellMeasure_pos mesh κ).le

private lemma volume_cell_ne_zero (κ : K) : MeasureTheory.volume (mesh.cell κ) ≠ 0 := by
  rw [mesh.cell_volume_eq κ, ← dgsemCellMeasure_def]
  exact (ENNReal.ofReal_pos.mpr (dgsemCellMeasure_pos mesh κ)).ne'

private lemma volume_cell_ne_top (κ : K) : MeasureTheory.volume (mesh.cell κ) ≠ ⊤ := by
  rw [mesh.cell_volume_eq κ]; exact ENNReal.ofReal_ne_top

/-- Strict positivity `0 < cellExpWeight mesh γ κ` for `γ > 0`. -/
theorem cellExpWeight_pos {γ : ℝ} (hγ : 0 < γ) (κ : K) : 0 < cellExpWeight mesh γ κ := by
  have hint : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) (mesh.cell κ) :=
    (integrable_exp_neg_mul_norm hγ).integrableOn
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (mesh.cell κ)]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) :=
    Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le
  have hsup : Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) =
      Set.univ := by ext x; simp [(Real.exp_pos _).ne']
  have hpos_int : 0 < ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint, hsup, Set.univ_inter]
    exact pos_iff_ne_zero.mpr (volume_cell_ne_zero mesh κ)
  rw [cellExpWeight_def]
  exact div_pos hpos_int (dgsemCellMeasure_pos mesh κ)

/-- Upper bound `cellExpWeight mesh γ κ ≤ 1` for `γ > 0`. -/
theorem cellExpWeight_le_one {γ : ℝ} (hγ : 0 < γ) (κ : K) : cellExpWeight mesh γ κ ≤ 1 := by
  have hint_f : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) (mesh.cell κ) :=
    (integrable_exp_neg_mul_norm hγ).integrableOn
  have hint_1 : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
      (mesh.cell κ) := MeasureTheory.integrableOn_const (hs := volume_cell_ne_top mesh κ)
  have hmono : ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) ≤ ∫ _ in mesh.cell κ, (1 : ℝ) :=
    MeasureTheory.setIntegral_mono_on hint_f hint_1 (mesh.cell_measurable κ) fun x _ ↦
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (norm_nonneg x))
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, volume_real_cell_eq mesh κ] at hmono
  rw [cellExpWeight_def]
  exact (div_le_one (dgsemCellMeasure_pos mesh κ)).mpr hmono

/-- Global summability of `κ ↦ |κ| * cellExpWeight mesh γ κ` across arbitrary (possibly infinite)
meshes for `γ > 0`. -/
theorem summable_dgsemCellMeasure_mul_cellExpWeight {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun κ : K ↦ dgsemCellMeasure mesh κ * cellExpWeight mesh γ κ) := by
  simp_rw [dgsemCellMeasure_mul_cellExpWeight]
  have hint := integrable_exp_neg_mul_norm hγ
  refine summable_of_sum_le (c := ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-γ * ‖x‖))
    (fun κ ↦ MeasureTheory.setIntegral_nonneg (mesh.cell_measurable κ) fun x _ ↦
      (Real.exp_pos _).le) fun s ↦ ?_
  have hbi : ∑ κ ∈ s, ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) =
      ∫ x in ⋃ κ ∈ s, mesh.cell κ, Real.exp (-γ * ‖x‖) :=
    (MeasureTheory.integral_biUnion_finset s (fun κ _ ↦ mesh.cell_measurable κ)
      (fun κ₁ _ κ₂ _ hne ↦ mesh.cell_disjoint hne) (fun κ _ ↦ hint.integrableOn)).symm
  rw [hbi]
  exact MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le)

private lemma cellExpWeight_bounds_of_subset_ball {γ : ℝ} (hγ : 0 < γ) (κ : K)
    {b : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hsub : mesh.cell κ ⊆ Metric.ball b r) :
    Real.exp (-γ * (‖b‖ + r)) ≤ cellExpWeight mesh γ κ ∧
      cellExpWeight mesh γ κ ≤ Real.exp (-γ * (‖b‖ - r)) := by
  have hint_f : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-γ * ‖x‖)) (mesh.cell κ) :=
    (integrable_exp_neg_mul_norm hγ).integrableOn
  have hint_c (c : ℝ) : MeasureTheory.IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) (mesh.cell κ) :=
    MeasureTheory.integrableOn_const (hs := volume_cell_ne_top mesh κ)
  constructor
  · have hmono : ∫ _ in mesh.cell κ, Real.exp (-γ * (‖b‖ + r)) ≤
        ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) := by
      refine MeasureTheory.setIntegral_mono_on (hint_c _) hint_f (mesh.cell_measurable κ)
        fun x hx ↦ ?_
      have hdist : ‖x - b‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub hx
      have hnorm : ‖x‖ ≤ ‖b‖ + r := by
        calc ‖x‖ = ‖b + (x - b)‖ := by rw [add_sub_cancel]
          _ ≤ ‖b‖ + ‖x - b‖ := norm_add_le _ _
          _ ≤ ‖b‖ + r := by linarith
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_cell_eq mesh κ] at hmono
    rw [cellExpWeight_def, le_div_iff₀ (dgsemCellMeasure_pos mesh κ)]
    linarith
  · have hmono : ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) ≤
        ∫ _ in mesh.cell κ, Real.exp (-γ * (‖b‖ - r)) := by
      refine MeasureTheory.setIntegral_mono_on hint_f (hint_c _) (mesh.cell_measurable κ)
        fun x hx ↦ ?_
      have hdist : ‖x - b‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub hx
      have hnorm : ‖b‖ - r ≤ ‖x‖ := by
        have htri : ‖b‖ ≤ ‖x‖ + ‖x - b‖ := by
          calc ‖b‖ = ‖x - (x - b)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖x‖ + ‖x - b‖ := norm_sub_le _ _
        linarith
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_cell_eq mesh κ] at hmono
    rw [cellExpWeight_def, div_le_iff₀ (dgsemCellMeasure_pos mesh κ)]
    linarith

/-- Neighbor comparison bound on the exponential cell weight across any face `(κ, e, k)`:
`|φ_κ - φ_{κ'}| ≤ (exp(3 γ h) - exp(-γ h)) φ_κ`. -/
theorem abs_cellExpWeight_sub_opp_le {γ : ℝ} (hγ : 0 < γ)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) :
    |cellExpWeight mesh γ κ - cellExpWeight mesh γ (mesh.opp (κ, e, k)).1| ≤
      (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)) * cellExpWeight mesh γ κ := by
  set κ' := (mesh.opp (κ, e, k)).1
  set b := mesh.barycenter κ
  set h := mesh.h
  have h_sub1 : mesh.cell κ ⊆ Metric.ball b h := mesh.cell_subset_ball κ
  have h_sub2 : mesh.cell κ ⊆ Metric.ball b (2 * h) :=
    h_sub1.trans (Metric.ball_subset_ball (by linarith [mesh.h_pos]))
  have hlow_κ1 := (cellExpWeight_bounds_of_subset_ball mesh hγ κ h_sub1).1
  have h2_κ := cellExpWeight_bounds_of_subset_ball mesh hγ κ h_sub2
  have h2_κ' := cellExpWeight_bounds_of_subset_ball mesh hγ κ' (mesh.opp_cell_subset_ball κ e k)
  have hdiff : |cellExpWeight mesh γ κ - cellExpWeight mesh γ κ'| ≤
      Real.exp (-γ * (‖b‖ - 2 * h)) - Real.exp (-γ * (‖b‖ + 2 * h)) :=
    abs_sub_le_iff.mpr ⟨by linarith [h2_κ.2, h2_κ'.1], by linarith [h2_κ.1, h2_κ'.2]⟩
  have hfac : Real.exp (-γ * (‖b‖ - 2 * h)) - Real.exp (-γ * (‖b‖ + 2 * h)) =
      (Real.exp (3 * γ * h) - Real.exp (-γ * h)) * Real.exp (-γ * (‖b‖ + h)) := by
    rw [show -γ * (‖b‖ - 2 * h) = 3 * γ * h + -γ * (‖b‖ + h) by ring,
      show -γ * (‖b‖ + 2 * h) = -γ * h + -γ * (‖b‖ + h) by ring, Real.exp_add, Real.exp_add]
    ring
  have hcoeff_nn : 0 ≤ Real.exp (3 * γ * h) - Real.exp (-γ * h) := by
    have hle : -γ * h ≤ 3 * γ * h := by nlinarith [mesh.h_pos]
    linarith [Real.exp_le_exp.mpr hle]
  calc |cellExpWeight mesh γ κ - cellExpWeight mesh γ κ'|
      ≤ (Real.exp (3 * γ * h) - Real.exp (-γ * h)) * Real.exp (-γ * (‖b‖ + h)) := by linarith
    _ ≤ (Real.exp (3 * γ * h) - Real.exp (-γ * h)) * cellExpWeight mesh γ κ :=
        mul_le_mul_of_nonneg_left hlow_κ1 hcoeff_nn

private lemma tsum_prod_edge_eq {f : K × EdgeSide × Fin (p + 1) → ℝ} (hf : Summable f) :
    ∑' t : K × EdgeSide × Fin (p + 1), f t =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), f (κ, e, k) := by
  rw [hf.tsum_prod' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun κ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]

/-- Global interface-pairing summation identity for any signed edge function with summable
cellwise absolute sum. -/
theorem tsum_opp_face_swap_of_abs (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg_sum : Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|)) :
    ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 := by
  let gFlat : K × EdgeSide × Fin (p + 1) → ℝ := fun t ↦ g t.1 t.2.1 t.2.2
  have hgAbs_sum : Summable (fun t : K × EdgeSide × Fin (p + 1) ↦ |gFlat t|) := by
    refine summable_of_sum_le (c := ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|)
      (fun t ↦ abs_nonneg _) fun s ↦ by
      classical
      let sK : Finset K := s.image Prod.fst
      have hsub : s ⊆ sK ×ˢ (Finset.univ ×ˢ Finset.univ) := fun t ht ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst ht,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      calc ∑ t ∈ s, |gFlat t| ≤ ∑ t ∈ sK ×ˢ (Finset.univ ×ˢ Finset.univ), |gFlat t| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ abs_nonneg _
        _ = ∑ κ ∈ sK, ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k| := by
            simp only [gFlat, Finset.sum_product]
        _ ≤ ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k| :=
            hg_sum.sum_le_tsum sK fun κ _ ↦
              Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hgFlat_sum : Summable gFlat := hgAbs_sum.of_abs
  let σ : Equiv.Perm (K × EdgeSide × Fin (p + 1)) :=
    Function.Involutive.toPerm mesh.opp mesh.opp_involutive
  have hσ_sum : Summable (gFlat ∘ σ) := (Equiv.summable_iff σ).mpr hgFlat_sum
  have hL := tsum_prod_edge_eq hgFlat_sum
  have hR := tsum_prod_edge_eq hσ_sum
  calc ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k
      = ∑' t, gFlat t := hL.symm
    _ = ∑' t, (gFlat ∘ σ) t := (Equiv.tsum_eq σ gFlat).symm
    _ = ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 := hR

/-- Global interface-pairing summation identity for any nonnegative summable edge function. -/
theorem tsum_opp_face_swap (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg_nonneg : ∀ κ e k, 0 ≤ g κ e k)
    (hg_sum : Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k)) :
    ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 :=
  tsum_opp_face_swap_of_abs mesh g
    (by simpa only [abs_of_nonneg (hg_nonneg _ _ _)] using hg_sum)

end ExponentialWeights

end Papers.arxiv_2406_14317
