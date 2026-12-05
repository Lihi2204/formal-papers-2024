module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v1), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2410_15338.CubicalTorus

import Mathlib.Tactic.FinCases

/-!
# Weighted Torus Complexes (SLTT and WTT), GTDS Criteria, and Fourier–Bloch Spectra

This module formalizes the weighted `2`-torus tessellations, GTDS existence criteria,
`6`-regular skeleton geometry, and complete Hodge Laplacian Fourier/Bloch spectra from Section
7.3, Appendix E, and Figure 9 of Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v1`), under standard Lean axioms.

## Main declarations

- **SLTT**: `SLTTVertex`, `SLTTEdge`, `SLTTSquare`, `slttUnweightedB1`, `slttUnweightedB2`,
  `slttEdgeWeight`, `slttB1`, `slttB2`, `slttUnweightedB1_mul_slttUnweightedB2`,
  `slttB1_mul_slttB2`, `sltt_diracOp_mulVec_one`, `sltt_unweighted_diracOp_mulVec_one`,
  `sltt_hodgeLaplacian₂_eq_hodgeLaplacian₀_inv`, `slttEig₀`, `slttEig₂`, and spectra
  `sltt_eigenvalue_hodgeLaplacian₀_iff`, `sltt_eigenvalue_hodgeLaplacian₂_iff`,
  `sltt_eigenvalue_hodgeLaplacian₁Down_iff`, `sltt_eigenvalue_hodgeLaplacian₁Up_iff`.
- **WTT**: `WTTVertex`, `WTTEdge`, `WTTTriangle`, `wttSkeletonGraph`,
  `wttSkeletonGraph_degree_eq_six`, `wttSkeletonGraph_no_degree_four`, `wttUnweightedB1`,
  `wttUnweightedB2`, `wttEdgeWeight`, `wttB1`, `wttB2`, `wttB1_mul_wttB2`,
  `wtt_diracOp_mulVec_one_eq_zero_iff` (`1 / √w₁ + 1 / √w₂ = 1 / √w₃`),
  `wtt_diracOp_mulVec_one_four_four_one`, `wtt_equal_weight_diracOp_mulVec_ne_zero`, `wttEig₀`,
  `wtt_eigenvalue_hodgeLaplacian₀_iff`, `wtt_eigenvalue_hodgeLaplacian₁Down_iff`,
  `wttBlochCoupling`, `wttDispersionF`, `wttDispersionF_eq_norm`, `wttBlochMode`,
  `wtt_hodgeLaplacian₂_mulVec_blochMode`, `wtt_eigenvalue_hodgeLaplacian₂_iff`, and
  `wtt_eigenvalue_hodgeLaplacian₁Up_iff`.

## Source correspondence

- `Global_Dirac_resubmission_final.tex` (`arXiv:2410.15338v1`):
  Sec. 7.3 (`\label{sec:w2sc}`, L694–733, Figs. 5–8), App. E (L972–1030, Fig. 9
  `\label{fig:2Dtorus}`): SLTT GTDS & self-duality, WTT
  `6`-regularity (L982, corrected via `wttSkeletonGraph_no_degree_four`), WTT GTDS condition
  (`w₁ = w₂ = 4, w₃ = 1`), and `L₀`/`L₂` spectra.
-/

public section
noncomputable section
open Matrix

namespace Papers.arxiv_2410_15338

private def torusShiftEquiv (L : ℕ) (d : ZMod L × ZMod L) :
    (ZMod L × ZMod L) ≃ (ZMod L × ZMod L) :=
  ⟨fun p ↦ p + d, fun p ↦ p - d, fun p ↦ by simp, fun p ↦ by simp⟩
private theorem sum_mul_sqrt_self {α : Type*} [Fintype α] {w : ℝ} (hw : 0 ≤ w) (f g : α → ℝ) :
    (∑ p, (f p * Real.sqrt w) * (g p * Real.sqrt w)) = w * ∑ p, f p * g p := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (f p * Real.sqrt w) * (g p * Real.sqrt w) =
    (Real.sqrt w * Real.sqrt w) * (f p * g p) by ring, Real.mul_self_sqrt hw]
private theorem map_add_complex {V : Type*} (A B : Matrix V V ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  ext; simp
private theorem map_smul_mulVec_complex {V : Type*} [Fintype V] (c : ℝ) (M : Matrix V V ℝ)
    (g : V → ℂ) :
    (c • M).map (algebraMap ℝ ℂ) *ᵥ g = (c : ℂ) • (M.map (algebraMap ℝ ℂ) *ᵥ g) := by
  ext u; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-! ### 1. Weighted Square Lattice Tessellation of the `2`-Torus (SLTT) -/

/-- Vertices `ZMod L × ZMod L` of the periodic square lattice tessellation of the `2`-torus. -/
abbrev SLTTVertex (L : ℕ) : Type := ZMod L × ZMod L
/-- Oriented edges of the SLTT: `Sum.inl p` horizontal `(x, y) → (x + 1, y)`, `Sum.inr p`
vertical `(x, y) → (x, y + 1)`. -/
abbrev SLTTEdge (L : ℕ) : Type := (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)
/-- Oriented `2`-cells (unit squares) `ZMod L × ZMod L` of the SLTT. -/
abbrev SLTTSquare (L : ℕ) : Type := ZMod L × ZMod L

/-- Unweighted node-edge boundary matrix `B₁^{(U)}` of the SLTT. -/
def slttUnweightedB1 (L : ℕ) : Matrix (SLTTVertex L) (SLTTEdge L) ℝ :=
  Matrix.of fun v e ↦ match e with
    | Sum.inl p => (if v = (p.1 + 1, p.2) then 1 else 0) - (if v = p then 1 else 0)
    | Sum.inr p => (if v = (p.1, p.2 + 1) then 1 else 0) - (if v = p then 1 else 0)
theorem slttUnweightedB1_def (L : ℕ) :
    slttUnweightedB1 L = Matrix.of fun v e ↦ match e with
      | Sum.inl p => (if v = (p.1 + 1, p.2) then 1 else 0) - (if v = p then 1 else 0)
      | Sum.inr p => (if v = (p.1, p.2 + 1) then 1 else 0) - (if v = p then 1 else 0) := by rfl
@[simp, grind =] theorem slttUnweightedB1_apply_inl (L : ℕ) (v p : ZMod L × ZMod L) :
    slttUnweightedB1 L v (Sum.inl p) =
      (if v = (p.1 + 1, p.2) then 1 else 0) - (if v = p then 1 else 0) := by rfl
@[simp, grind =] theorem slttUnweightedB1_apply_inr (L : ℕ) (v p : ZMod L × ZMod L) :
    slttUnweightedB1 L v (Sum.inr p) =
      (if v = (p.1, p.2 + 1) then 1 else 0) - (if v = p then 1 else 0) := by rfl

/-- Unweighted edge-square boundary matrix `B₂^{(U)}` of the SLTT. -/
def slttUnweightedB2 (L : ℕ) : Matrix (SLTTEdge L) (SLTTSquare L) ℝ :=
  Matrix.of fun e s ↦ match e with
    | Sum.inl p => (if p = s then 1 else 0) - (if p = (s.1, s.2 + 1) then 1 else 0)
    | Sum.inr p => (if p = (s.1 + 1, s.2) then 1 else 0) - (if p = s then 1 else 0)
theorem slttUnweightedB2_def (L : ℕ) :
    slttUnweightedB2 L = Matrix.of fun e s ↦ match e with
      | Sum.inl p => (if p = s then 1 else 0) - (if p = (s.1, s.2 + 1) then 1 else 0)
      | Sum.inr p => (if p = (s.1 + 1, s.2) then 1 else 0) - (if p = s then 1 else 0) := by rfl
@[simp, grind =] theorem slttUnweightedB2_apply_inl (L : ℕ) (p s : ZMod L × ZMod L) :
    slttUnweightedB2 L (Sum.inl p) s =
      (if p = s then 1 else 0) - (if p = (s.1, s.2 + 1) then 1 else 0) := by rfl
@[simp, grind =] theorem slttUnweightedB2_apply_inr (L : ℕ) (p s : ZMod L × ZMod L) :
    slttUnweightedB2 L (Sum.inr p) s =
      (if p = (s.1 + 1, s.2) then 1 else 0) - (if p = s then 1 else 0) := by rfl

/-- Edge affinity weights on the SLTT: `w₁` on horizontal edges and `w₂` on vertical edges. -/
def slttEdgeWeight (L : ℕ) (w₁ w₂ : ℝ) : SLTTEdge L → ℝ := Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂)
theorem slttEdgeWeight_def (L : ℕ) (w₁ w₂ : ℝ) :
    slttEdgeWeight L w₁ w₂ = Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂) := by rfl
@[simp, grind =] theorem slttEdgeWeight_inl (L : ℕ) (w₁ w₂ : ℝ) (p : ZMod L × ZMod L) :
    slttEdgeWeight L w₁ w₂ (Sum.inl p) = w₁ := by rfl
@[simp, grind =] theorem slttEdgeWeight_inr (L : ℕ) (w₁ w₂ : ℝ) (p : ZMod L × ZMod L) :
    slttEdgeWeight L w₁ w₂ (Sum.inr p) = w₂ := by rfl

/-- Metric-weighted node-edge boundary matrix `B₁` on the SLTT with unit vertex weights. -/
def slttB1 (L : ℕ) [NeZero L] (w₁ w₂ : ℝ) : Matrix (SLTTVertex L) (SLTTEdge L) ℝ :=
  weightedBoundaryMatrix (fun _ ↦ 1) (slttEdgeWeight L w₁ w₂) (slttUnweightedB1 L)
theorem slttB1_def (L : ℕ) [NeZero L] (w₁ w₂ : ℝ) : slttB1 L w₁ w₂ =
    weightedBoundaryMatrix (fun _ ↦ 1) (slttEdgeWeight L w₁ w₂) (slttUnweightedB1 L) := by rfl

/-- Metric-weighted edge-square boundary matrix `B₂` on the SLTT with unit square weights. -/
def slttB2 (L : ℕ) [NeZero L] (w₁ w₂ : ℝ) : Matrix (SLTTEdge L) (SLTTSquare L) ℝ :=
  weightedBoundaryMatrix (slttEdgeWeight L w₁ w₂) (fun _ ↦ 1) (slttUnweightedB2 L)
theorem slttB2_def (L : ℕ) [NeZero L] (w₁ w₂ : ℝ) : slttB2 L w₁ w₂ =
    weightedBoundaryMatrix (slttEdgeWeight L w₁ w₂) (fun _ ↦ 1) (slttUnweightedB2 L) := by rfl

private theorem slttUnweightedB1_inl_eq (L : ℕ) (v p : ZMod L × ZMod L) :
    slttUnweightedB1 L v (Sum.inl p) = torusEdgeBoundary L (1, 0) v p := by
  rw [slttUnweightedB1_apply_inl, show (p.1 + 1, p.2) = p + (1, 0) by ext <;> simp,
    torusEdgeBoundary_apply]
private theorem slttUnweightedB1_inr_eq (L : ℕ) (v p : ZMod L × ZMod L) :
    slttUnweightedB1 L v (Sum.inr p) = torusEdgeBoundary L (0, 1) v p := by
  rw [slttUnweightedB1_apply_inr, show (p.1, p.2 + 1) = p + (0, 1) by ext <;> simp,
    torusEdgeBoundary_apply]
private theorem slttUnweightedB2_inl_eq (L : ℕ) (p s : ZMod L × ZMod L) :
    slttUnweightedB2 L (Sum.inl p) s = -torusEdgeBoundary L (0, 1) p s := by
  rw [slttUnweightedB2_apply_inl, show (s.1, s.2 + 1) = s + (0, 1) by ext <;> simp,
    torusEdgeBoundary_apply]; ring
private theorem slttUnweightedB2_inr_eq (L : ℕ) (p s : ZMod L × ZMod L) :
    slttUnweightedB2 L (Sum.inr p) s = torusEdgeBoundary L (1, 0) p s := by
  rw [slttUnweightedB2_apply_inr, show (s.1 + 1, s.2) = s + (1, 0) by ext <;> simp,
    torusEdgeBoundary_apply]

/-- Unweighted SLTT boundary composition vanishes:
`slttUnweightedB1 L * slttUnweightedB2 L = 0`. -/
theorem slttUnweightedB1_mul_slttUnweightedB2 (L : ℕ) [NeZero L] :
    slttUnweightedB1 L * slttUnweightedB2 L = 0 := by
  ext v s; rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  simp only [slttUnweightedB1_inl_eq, slttUnweightedB1_inr_eq,
    slttUnweightedB2_inl_eq, slttUnweightedB2_inr_eq, mul_neg, Finset.sum_neg_distrib]
  change -(torusEdgeBoundary L (1, 0) * torusEdgeBoundary L (0, 1)) v s +
      (torusEdgeBoundary L (0, 1) * torusEdgeBoundary L (1, 0)) v s = 0
  rw [torusEdgeBoundary_comm L (1, 0) (0, 1), neg_add_cancel]

private lemma slttEdgeWeight_pos (L : ℕ) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ∀ e : SLTTEdge L, 0 < slttEdgeWeight L w₁ w₂ e := by
  rintro (p | p) <;> [exact hw₁; exact hw₂]

/-- Metric-weighted SLTT boundary composition vanishes for positive edge weights `w₁, w₂ > 0`.
-/
theorem slttB1_mul_slttB2 (L : ℕ) [NeZero L] {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    slttB1 L w₁ w₂ * slttB2 L w₁ w₂ = 0 := by
  rw [slttB1_def, slttB2_def]
  exact weightedBoundary_comp_eq_zero (fun _ ↦ zero_lt_one) (slttEdgeWeight_pos L hw₁ hw₂)
    (fun _ ↦ zero_lt_one) (slttUnweightedB1_mul_slttUnweightedB2 L)

theorem slttB1_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    slttB1 L w₁ w₂ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext v
  simp only [Matrix.mulVec, dotProduct, slttB1_def,
    weightedBoundaryMatrix_apply (fun _ ↦ zero_lt_one) (slttEdgeWeight_pos L hw₁ hw₂),
    div_one, mul_one, Pi.zero_apply, Fintype.sum_sum_type, slttEdgeWeight_inl,
    slttEdgeWeight_inr, slttUnweightedB1_inl_eq, slttUnweightedB1_inr_eq, ← Finset.mul_sum,
    sum_torusEdgeBoundary_right, mul_zero, add_zero]

theorem slttB1_transpose_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (slttB1 L w₁ w₂)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext (p | p) <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, slttB1_def,
      weightedBoundaryMatrix_apply (fun _ ↦ zero_lt_one) (slttEdgeWeight_pos L hw₁ hw₂),
      div_one, mul_one, Pi.zero_apply, slttEdgeWeight_inl, slttEdgeWeight_inr,
      slttUnweightedB1_inl_eq, slttUnweightedB1_inr_eq, ← Finset.mul_sum,
      sum_torusEdgeBoundary_left, mul_zero]

theorem slttB2_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    slttB2 L w₁ w₂ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext (p | p) <;>
    simp only [Matrix.mulVec, dotProduct, slttB2_def,
      weightedBoundaryMatrix_apply (slttEdgeWeight_pos L hw₁ hw₂) (fun _ ↦ zero_lt_one),
      mul_one, Pi.zero_apply, slttEdgeWeight_inl, slttEdgeWeight_inr,
      slttUnweightedB2_inl_eq, slttUnweightedB2_inr_eq, mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum, sum_torusEdgeBoundary_right, mul_zero, neg_zero]

theorem slttB2_transpose_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (slttB2 L w₁ w₂)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, slttB2_def,
    weightedBoundaryMatrix_apply (slttEdgeWeight_pos L hw₁ hw₂) (fun _ ↦ zero_lt_one),
    mul_one, Pi.zero_apply, Fintype.sum_sum_type, slttEdgeWeight_inl, slttEdgeWeight_inr,
    slttUnweightedB2_inl_eq, slttUnweightedB2_inr_eq, mul_neg, Finset.sum_neg_distrib,
    ← Finset.mul_sum, sum_torusEdgeBoundary_left, mul_zero, neg_zero, add_zero]

/-- Topological existence of GTDS on the weighted SLTT for all `w₁, w₂ > 0`. -/
theorem sltt_diracOp_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    diracOp (slttB1 L w₁ w₂) (slttB2 L w₁ w₂) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ∧
      diracLaplacian (slttB1 L w₁ w₂) (slttB2 L w₁ w₂) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
  have hd : diracOp (slttB1 L w₁ w₂) (slttB2 L w₁ w₂) *ᵥ
      spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [diracOp_eq_spinorFromBlocks, spinorFromBlocks_mulVec, slttB1_mulVec_one L hw₁ hw₂,
      slttB1_transpose_mulVec_one L hw₁ hw₂, slttB2_mulVec_one L hw₁ hw₂,
      slttB2_transpose_mulVec_one L hw₁ hw₂]
    simp
  exact ⟨hd, (diracOp_mulVec_eq_zero_iff_laplacian (slttB1_mul_slttB2 L hw₁ hw₂) _).mp hd⟩

/-- Unweighted SLTT (`w₁ = w₂ = 1`) satisfies the GTDS kernel condition. -/
theorem sltt_unweighted_diracOp_mulVec_one (L : ℕ) [NeZero L] :
    diracOp (slttB1 L 1 1) (slttB2 L 1 1) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 :=
  (sltt_diracOp_mulVec_one L zero_lt_one zero_lt_one).1

private theorem sltt_hodgeLaplacian₀_eq_edge_blocks (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    hodgeLaplacian₀ (slttB1 L w₁ w₂) =
      w₁ • (torusEdgeBoundary L (1, 0) * (torusEdgeBoundary L (1, 0))ᵀ) +
        w₂ • (torusEdgeBoundary L (0, 1) * (torusEdgeBoundary L (0, 1))ᵀ) := by
  ext u v; rw [hodgeLaplacian₀_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Matrix.transpose_apply, slttB1_def, weightedBoundaryMatrix_apply_raw, Real.sqrt_one,
    inv_one, one_mul, slttEdgeWeight_inl, slttEdgeWeight_inr, slttUnweightedB1_inl_eq,
    slttUnweightedB1_inr_eq, sum_mul_sqrt_self hw₁.le, sum_mul_sqrt_self hw₂.le]

/-- Exact lattice self-duality
`hodgeLaplacian₂ (slttB2 L w₁ w₂) = hodgeLaplacian₀ (slttB1 L w₂⁻¹ w₁⁻¹)` for `w₁, w₂ > 0`. -/
theorem sltt_hodgeLaplacian₂_eq_hodgeLaplacian₀_inv (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    hodgeLaplacian₂ (slttB2 L w₁ w₂) = hodgeLaplacian₀ (slttB1 L w₂⁻¹ w₁⁻¹) := by
  rw [sltt_hodgeLaplacian₀_eq_edge_blocks L (inv_pos.mpr hw₂) (inv_pos.mpr hw₁),
    torusEdgeBoundary_comm_transpose L (1, 0) (1, 0),
    torusEdgeBoundary_comm_transpose L (0, 1) (0, 1)]
  ext u v; rw [hodgeLaplacian₂_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.transpose_apply, slttB2_def, weightedBoundaryMatrix_apply_raw,
      Real.sqrt_one, mul_one, slttEdgeWeight_inr, slttUnweightedB2_inr_eq]
    rw [show ((Real.sqrt w₂)⁻¹ * torusEdgeBoundary L (1, 0) p u) *
          ((Real.sqrt w₂)⁻¹ * torusEdgeBoundary L (1, 0) p v) = (Real.sqrt w₂ * Real.sqrt w₂)⁻¹ *
        (torusEdgeBoundary L (1, 0) p u * torusEdgeBoundary L (1, 0) p v) by rw [mul_inv]; ring,
      Real.mul_self_sqrt hw₂.le]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.transpose_apply, slttB2_def, weightedBoundaryMatrix_apply_raw,
      Real.sqrt_one, mul_one, slttEdgeWeight_inl, slttUnweightedB2_inl_eq]
    rw [show ((Real.sqrt w₁)⁻¹ * -torusEdgeBoundary L (0, 1) p u) *
          ((Real.sqrt w₁)⁻¹ * -torusEdgeBoundary L (0, 1) p v) = (Real.sqrt w₁ * Real.sqrt w₁)⁻¹ *
        (torusEdgeBoundary L (0, 1) p u * torusEdgeBoundary L (0, 1) p v) by rw [mul_inv]; ring,
      Real.mul_self_sqrt hw₁.le]

theorem sltt_unweighted_hodgeLaplacian₂_eq_hodgeLaplacian₀ (L : ℕ) [NeZero L] :
    hodgeLaplacian₂ (slttB2 L 1 1) = hodgeLaplacian₀ (slttB1 L 1 1) := by
  simpa using sltt_hodgeLaplacian₂_eq_hodgeLaplacian₀_inv L zero_lt_one zero_lt_one

/-- Fourier dispersion relation `Λ₀(nx, ny) = 4 w₁ sin²(kx / 2) + 4 w₂ sin²(ky / 2)` on SLTT.
-/
def slttEig₀ (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) : ℝ :=
  4 * w₁ * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
    4 * w₂ * Real.sin (torusWaveNumber L p.2 / 2) ^ 2
theorem slttEig₀_def (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) :
    slttEig₀ L w₁ w₂ p = 4 * w₁ * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
      4 * w₂ * Real.sin (torusWaveNumber L p.2 / 2) ^ 2 := by rfl
@[simp, grind =] theorem slttEig₀_apply (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) :
    slttEig₀ L w₁ w₂ p = 4 * w₁ * Real.sin (Real.pi * (p.1 : ℝ) / (L : ℝ)) ^ 2 +
      4 * w₂ * Real.sin (Real.pi * (p.2 : ℝ) / (L : ℝ)) ^ 2 := by
  rw [slttEig₀_def, torusWaveNumber_div_two, torusWaveNumber_div_two]

/-- Fourier dispersion relation `Λ₂(nx, ny) = 4 (1 / w₂) sin²(kx / 2) + 4 (1 / w₁) sin²(ky / 2)`
on SLTT. -/
def slttEig₂ (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) : ℝ :=
  4 * (1 / w₂) * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
    4 * (1 / w₁) * Real.sin (torusWaveNumber L p.2 / 2) ^ 2
theorem slttEig₂_def (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) :
    slttEig₂ L w₁ w₂ p = 4 * (1 / w₂) * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
      4 * (1 / w₁) * Real.sin (torusWaveNumber L p.2 / 2) ^ 2 := by rfl
@[simp, grind =] theorem slttEig₂_apply (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) :
    slttEig₂ L w₁ w₂ p = 4 * (1 / w₂) * Real.sin (Real.pi * (p.1 : ℝ) / (L : ℝ)) ^ 2 +
      4 * (1 / w₁) * Real.sin (Real.pi * (p.2 : ℝ) / (L : ℝ)) ^ 2 := by
  rw [slttEig₂_def, torusWaveNumber_div_two, torusWaveNumber_div_two]

private theorem slttEig₂_eq_slttEig₀_inv (L : ℕ) (w₁ w₂ : ℝ) (p : Fin L × Fin L) :
    slttEig₂ L w₁ w₂ p = slttEig₀ L w₂⁻¹ w₁⁻¹ p := by simp [one_div]

theorem sltt_hodgeLaplacian₀_mulVec_torusFourierMode (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (p : Fin L × Fin L) :
    (hodgeLaplacian₀ (slttB1 L w₁ w₂)).map (algebraMap ℝ ℂ) *ᵥ torusFourierMode L p =
      (slttEig₀ L w₁ w₂ p : ℂ) • torusFourierMode L p := by
  rw [sltt_hodgeLaplacian₀_eq_edge_blocks L hw₁ hw₂, map_add_complex, Matrix.add_mulVec,
    map_smul_mulVec_complex, map_smul_mulVec_complex,
    torusEdgeLaplacian_mulVec_torusFourierMode L (1, 0) (torusWaveNumber L p.1) p
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_x_add L p u)
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_x_sub L p u),
    torusEdgeLaplacian_mulVec_torusFourierMode L (0, 1) (torusWaveNumber L p.2) p
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_y_add L p u)
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_y_sub L p u),
    slttEig₀_def]
  ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem sltt_hodgeLaplacian₂_mulVec_torusFourierMode (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (p : Fin L × Fin L) :
    (hodgeLaplacian₂ (slttB2 L w₁ w₂)).map (algebraMap ℝ ℂ) *ᵥ torusFourierMode L p =
      (slttEig₂ L w₁ w₂ p : ℂ) • torusFourierMode L p := by
  rw [sltt_hodgeLaplacian₂_eq_hodgeLaplacian₀_inv L hw₁ hw₂, slttEig₂_eq_slttEig₀_inv]
  exact sltt_hodgeLaplacian₀_mulVec_torusFourierMode L
    (inv_pos.mpr hw₂) (inv_pos.mpr hw₁) p

/-- Complete real eigenvalue spectrum of `L₀` on the weighted SLTT. -/
theorem sltt_eigenvalue_hodgeLaplacian₀_iff (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (μ : ℝ) :
    (∃ v : SLTTVertex L → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ (slttB1 L w₁ w₂) *ᵥ v = μ • v) ↔
      ∃ p : Fin L × Fin L, μ = slttEig₀ L w₁ w₂ p :=
  eigenvalue_iff_of_orthonormal_eigenbasis (isSymm_hodgeLaplacian₀ (slttB1 L w₁ w₂))
    (by simp [ZMod.card]) (torusFourierMode L) (slttEig₀ L w₁ w₂)
    (torusFourierMode_orthonormal L) (sltt_hodgeLaplacian₀_mulVec_torusFourierMode L hw₁ hw₂) μ

/-- Complete real eigenvalue spectrum of `L₂` on the weighted SLTT. -/
theorem sltt_eigenvalue_hodgeLaplacian₂_iff (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (μ : ℝ) :
    (∃ v : SLTTSquare L → ℝ, v ≠ 0 ∧ hodgeLaplacian₂ (slttB2 L w₁ w₂) *ᵥ v = μ • v) ↔
      ∃ p : Fin L × Fin L, μ = slttEig₂ L w₁ w₂ p :=
  eigenvalue_iff_of_orthonormal_eigenbasis (isSymm_hodgeLaplacian₂ (slttB2 L w₁ w₂))
    (by simp [ZMod.card]) (torusFourierMode L) (slttEig₂ L w₁ w₂)
    (torusFourierMode_orthonormal L) (sltt_hodgeLaplacian₂_mulVec_torusFourierMode L hw₁ hw₂) μ

theorem sltt_eigenvalue_hodgeLaplacian₁Down_iff (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ u : SLTTEdge L → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Down (slttB1 L w₁ w₂) *ᵥ u = μ • u) ↔
      ∃ p : Fin L × Fin L, μ = slttEig₀ L w₁ w₂ p :=
  (eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down (slttB1 L w₁ w₂) hμ).symm.trans
    (sltt_eigenvalue_hodgeLaplacian₀_iff L hw₁ hw₂ μ)

theorem sltt_eigenvalue_hodgeLaplacian₁Up_iff (L : ℕ) [NeZero L]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ u : SLTTEdge L → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Up (slttB2 L w₁ w₂) *ᵥ u = μ • u) ↔
      ∃ p : Fin L × Fin L, μ = slttEig₂ L w₁ w₂ p :=
  (eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up (slttB2 L w₁ w₂) hμ).symm.trans
    (sltt_eigenvalue_hodgeLaplacian₂_iff L hw₁ hw₂ μ)

/-! ### 2. Weighted Triangulated `2`-Torus (WTT): `6`-regularity, GTDS, and Bloch spectrum -/

/-- Vertices `ZMod L × ZMod L` of the periodic triangulated `2`-torus (WTT). -/
abbrev WTTVertex (L : ℕ) : Type := ZMod L × ZMod L
/-- Oriented edges `Fin 3 × (ZMod L × ZMod L)` of the WTT (`0`: horizontal, `1`: vertical,
`2`: diagonal `(x, y) → (x + 1, y + 1)`). -/
abbrev WTTEdge (L : ℕ) : Type := Fin 3 × (ZMod L × ZMod L)
/-- Oriented triangles `Fin 2 × (ZMod L × ZMod L)` of the WTT (`0`: lower-right,
`1`: upper-left). -/
abbrev WTTTriangle (L : ℕ) : Type := Fin 2 × (ZMod L × ZMod L)

private def wttOffset (L : ℕ) : Fin 6 → ZMod L × ZMod L
  | 0 => (1, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (0, -1) | 4 => (1, 1) | 5 => (-1, -1)

/-- `1`-skeleton `SimpleGraph` of the triangulated `2`-torus on `ZMod L × ZMod L`. -/
def wttSkeletonGraph (L : ℕ) : SimpleGraph (WTTVertex L) where
  Adj p q := p ≠ q ∧ (q - p = (1, 0) ∨ q - p = (-1, 0) ∨ q - p = (0, 1) ∨
      q - p = (0, -1) ∨ q - p = (1, 1) ∨ q - p = (-1, -1))
  symm := ⟨fun p q h ↦ ⟨h.1.symm, by
    have hneg : p - q = -(q - p) := (neg_sub q p).symm
    rcases h.2 with h0 | h0 | h0 | h0 | h0 | h0 <;>
      (rw [h0] at hneg; simp [hneg, Prod.ext_iff])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem wttSkeletonGraph_adj_iff (L : ℕ) (p q : WTTVertex L) :
    (wttSkeletonGraph L).Adj p q ↔ p ≠ q ∧
      (q - p = (1, 0) ∨ q - p = (-1, 0) ∨ q - p = (0, 1) ∨
        q - p = (0, -1) ∨ q - p = (1, 1) ∨ q - p = (-1, -1)) := by rfl

/-- Decidable adjacency instance for `wttSkeletonGraph`. -/
instance instDecidableRelWTTSkeletonGraphAdj (L : ℕ) : DecidableRel (wttSkeletonGraph L).Adj :=
  fun p q ↦ by rw [wttSkeletonGraph_adj_iff]; infer_instance

/-- Every vertex of the periodic triangulated `2`-torus of side `L ≥ 3` has degree `6`. -/
theorem wttSkeletonGraph_degree_eq_six {L : ℕ} [NeZero L] (hL : 3 ≤ L) (p : WTTVertex L) :
    (wttSkeletonGraph L).degree p = 6 := by
  have h10 : (1 : ZMod L) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; exact one_ne_zero hv
  have hm10 : (-1 : ZMod L) ≠ 0 := neg_ne_zero.mpr h10
  have h1m1 : (1 : ZMod L) ≠ -1 := fun h ↦ by
    have hv := congrArg ZMod.val (by linear_combination h : ((2 : ℕ) : ZMod L) = 0)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hinj : Function.Injective (fun k : Fin 6 ↦ p + wttOffset L k) := fun i j hij ↦ by
    have h := add_left_cancel hij
    fin_cases i <;> fin_cases j <;>
      simp [wttOffset, Prod.ext_iff, h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm] at h ⊢
  have hset : (wttSkeletonGraph L).neighborFinset p =
      Finset.univ.map ⟨fun k : Fin 6 ↦ p + wttOffset L k, hinj⟩ := by
    ext q; simp only [SimpleGraph.mem_neighborFinset, wttSkeletonGraph_adj_iff, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rintro ⟨_, h0 | h0 | h0 | h0 | h0 | h0⟩
      exacts [⟨0, by rw [wttOffset, ← h0]; abel⟩, ⟨1, by rw [wttOffset, ← h0]; abel⟩,
        ⟨2, by rw [wttOffset, ← h0]; abel⟩, ⟨3, by rw [wttOffset, ← h0]; abel⟩,
        ⟨4, by rw [wttOffset, ← h0]; abel⟩, ⟨5, by rw [wttOffset, ← h0]; abel⟩]
    · subst hk
      refine ⟨fun heq ↦ ?_, by rw [add_sub_cancel_left]; fin_cases k <;> simp [wttOffset]⟩
      have h0 : wttOffset L k = (0, 0) :=
        (add_left_cancel (a := p) (b := 0) (c := wttOffset L k) (by simpa using heq)).symm
      fin_cases k <;> simp [wttOffset, Prod.ext_iff, h10, hm10] at h0
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]; simp

theorem wttSkeletonGraph_isRegularOfDegree_six {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (wttSkeletonGraph L).IsRegularOfDegree 6 := wttSkeletonGraph_degree_eq_six hL

theorem wttSkeletonGraph_no_degree_four {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ¬ ∃ v : WTTVertex L, (wttSkeletonGraph L).degree v = 4 := by
  rintro ⟨v, hv⟩; have := wttSkeletonGraph_degree_eq_six hL v; omega

/-- Unweighted node-edge boundary matrix `B₁^{(U)}` of the WTT. -/
def wttUnweightedB1 (L : ℕ) : Matrix (WTTVertex L) (WTTEdge L) ℝ :=
  Matrix.of fun v e ↦ match e.1 with
    | 0 => (if v = (e.2.1 + 1, e.2.2) then 1 else 0) - (if v = e.2 then 1 else 0)
    | 1 => (if v = (e.2.1, e.2.2 + 1) then 1 else 0) - (if v = e.2 then 1 else 0)
    | 2 => (if v = (e.2.1 + 1, e.2.2 + 1) then 1 else 0) - (if v = e.2 then 1 else 0)
theorem wttUnweightedB1_def (L : ℕ) : wttUnweightedB1 L = Matrix.of fun v e ↦ match e.1 with
    | 0 => (if v = (e.2.1 + 1, e.2.2) then 1 else 0) - (if v = e.2 then 1 else 0)
    | 1 => (if v = (e.2.1, e.2.2 + 1) then 1 else 0) - (if v = e.2 then 1 else 0)
    | 2 => (if v = (e.2.1 + 1, e.2.2 + 1) then 1 else 0) - (if v = e.2 then 1 else 0) := by rfl
@[simp, grind =] theorem wttUnweightedB1_apply_zero (L : ℕ) (v p : ZMod L × ZMod L) :
    wttUnweightedB1 L v (0, p) =
      (if v = (p.1 + 1, p.2) then 1 else 0) - (if v = p then 1 else 0) := by rfl
@[simp, grind =] theorem wttUnweightedB1_apply_one (L : ℕ) (v p : ZMod L × ZMod L) :
    wttUnweightedB1 L v (1, p) =
      (if v = (p.1, p.2 + 1) then 1 else 0) - (if v = p then 1 else 0) := by rfl
@[simp, grind =] theorem wttUnweightedB1_apply_two (L : ℕ) (v p : ZMod L × ZMod L) :
    wttUnweightedB1 L v (2, p) =
      (if v = (p.1 + 1, p.2 + 1) then 1 else 0) - (if v = p then 1 else 0) := by rfl

/-- Unweighted edge-triangle boundary matrix `B₂^{(U)}` of the WTT. -/
def wttUnweightedB2 (L : ℕ) : Matrix (WTTEdge L) (WTTTriangle L) ℝ :=
  Matrix.of fun e t ↦ match t.1 with
    | 0 => (if e = (0, t.2) then 1 else 0) +
        (if e = (1, (t.2.1 + 1, t.2.2)) then 1 else 0) - (if e = (2, t.2) then 1 else 0)
    | 1 => (if e = (2, t.2) then 1 else 0) -
        (if e = (0, (t.2.1, t.2.2 + 1)) then 1 else 0) - (if e = (1, t.2) then 1 else 0)
theorem wttUnweightedB2_def (L : ℕ) : wttUnweightedB2 L = Matrix.of fun e t ↦ match t.1 with
    | 0 => (if e = (0, t.2) then 1 else 0) +
        (if e = (1, (t.2.1 + 1, t.2.2)) then 1 else 0) - (if e = (2, t.2) then 1 else 0)
    | 1 => (if e = (2, t.2) then 1 else 0) -
        (if e = (0, (t.2.1, t.2.2 + 1)) then 1 else 0) - (if e = (1, t.2) then 1 else 0) := by rfl
@[simp, grind =] theorem wttUnweightedB2_apply_zero (L : ℕ) (e : WTTEdge L)
    (s : ZMod L × ZMod L) : wttUnweightedB2 L e (0, s) = (if e = (0, s) then 1 else 0) +
      (if e = (1, (s.1 + 1, s.2)) then 1 else 0) - (if e = (2, s) then 1 else 0) := by rfl
@[simp, grind =] theorem wttUnweightedB2_apply_one (L : ℕ) (e : WTTEdge L)
    (s : ZMod L × ZMod L) : wttUnweightedB2 L e (1, s) = (if e = (2, s) then 1 else 0) -
      (if e = (0, (s.1, s.2 + 1)) then 1 else 0) - (if e = (1, s) then 1 else 0) := by rfl

/-- Edge affinity weights `(w₁, w₂, w₃)` on horizontal, vertical, and diagonal WTT edges. -/
def wttEdgeWeight (L : ℕ) (w₁ w₂ w₃ : ℝ) : WTTEdge L → ℝ :=
  fun e ↦ match e.1 with | 0 => w₁ | 1 => w₂ | 2 => w₃
theorem wttEdgeWeight_def (L : ℕ) (w₁ w₂ w₃ : ℝ) :
    wttEdgeWeight L w₁ w₂ w₃ = fun e ↦ match e.1 with | 0 => w₁ | 1 => w₂ | 2 => w₃ := by rfl
@[simp, grind =] theorem wttEdgeWeight_zero (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : ZMod L × ZMod L) :
    wttEdgeWeight L w₁ w₂ w₃ (0, p) = w₁ := by rfl
@[simp, grind =] theorem wttEdgeWeight_one (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : ZMod L × ZMod L) :
    wttEdgeWeight L w₁ w₂ w₃ (1, p) = w₂ := by rfl
@[simp, grind =] theorem wttEdgeWeight_two (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : ZMod L × ZMod L) :
    wttEdgeWeight L w₁ w₂ w₃ (2, p) = w₃ := by rfl

/-- Metric-weighted node-edge boundary matrix `B₁` on the WTT with unit vertex weights. -/
def wttB1 (L : ℕ) [NeZero L] (w₁ w₂ w₃ : ℝ) : Matrix (WTTVertex L) (WTTEdge L) ℝ :=
  weightedBoundaryMatrix (fun _ ↦ 1) (wttEdgeWeight L w₁ w₂ w₃) (wttUnweightedB1 L)
theorem wttB1_def (L : ℕ) [NeZero L] (w₁ w₂ w₃ : ℝ) : wttB1 L w₁ w₂ w₃ =
    weightedBoundaryMatrix (fun _ ↦ 1) (wttEdgeWeight L w₁ w₂ w₃) (wttUnweightedB1 L) := by rfl

/-- Metric-weighted edge-triangle boundary matrix `B₂` on the WTT with unit triangle weights.
-/
def wttB2 (L : ℕ) [NeZero L] (w₁ w₂ w₃ : ℝ) : Matrix (WTTEdge L) (WTTTriangle L) ℝ :=
  weightedBoundaryMatrix (wttEdgeWeight L w₁ w₂ w₃) (fun _ ↦ 1) (wttUnweightedB2 L)
theorem wttB2_def (L : ℕ) [NeZero L] (w₁ w₂ w₃ : ℝ) : wttB2 L w₁ w₂ w₃ =
    weightedBoundaryMatrix (wttEdgeWeight L w₁ w₂ w₃) (fun _ ↦ 1) (wttUnweightedB2 L) := by rfl

private theorem wttUnweightedB1_eq_edge (L : ℕ) (v : WTTVertex L)
    (k : Fin 3) (p : ZMod L × ZMod L) :
    wttUnweightedB1 L v (k, p) = match k with
      | 0 => torusEdgeBoundary L (1, 0) v p
      | 1 => torusEdgeBoundary L (0, 1) v p
      | 2 => torusEdgeBoundary L (1, 1) v p := by
  fin_cases k <;> simp [torusEdgeBoundary_apply, Prod.ext_iff]

theorem wttUnweightedB1_mul_wttUnweightedB2 (L : ℕ) [NeZero L] :
    wttUnweightedB1 L * wttUnweightedB2 L = 0 := by
  ext v ⟨j, s⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [Matrix.zero_apply]
  fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceEq]

private lemma wttEdgeWeight_pos (L : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    ∀ e : WTTEdge L, 0 < wttEdgeWeight L w₁ w₂ w₃ e := by
  rintro ⟨k, p⟩; fin_cases k <;> [exact hw₁; exact hw₂; exact hw₃]

theorem wttB1_mul_wttB2 (L : ℕ) [NeZero L] {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    wttB1 L w₁ w₂ w₃ * wttB2 L w₁ w₂ w₃ = 0 := by
  rw [wttB1_def, wttB2_def]
  exact weightedBoundary_comp_eq_zero (fun _ ↦ zero_lt_one) (wttEdgeWeight_pos L hw₁ hw₂ hw₃)
    (fun _ ↦ zero_lt_one) (wttUnweightedB1_mul_wttUnweightedB2 L)

theorem wttB1_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    wttB1 L w₁ w₂ w₃ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext v
  simp only [Matrix.mulVec, dotProduct, wttB1_def,
    weightedBoundaryMatrix_apply (fun _ ↦ zero_lt_one) (wttEdgeWeight_pos L hw₁ hw₂ hw₃),
    div_one, mul_one, Pi.zero_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, wttEdgeWeight_zero, wttEdgeWeight_one, wttEdgeWeight_two,
    wttUnweightedB1_eq_edge, ← Finset.mul_sum, sum_torusEdgeBoundary_right, mul_zero, add_zero]

theorem wttB1_transpose_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    (wttB1 L w₁ w₂ w₃)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext ⟨k, p⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, wttB1_def,
    weightedBoundaryMatrix_apply (fun _ ↦ zero_lt_one) (wttEdgeWeight_pos L hw₁ hw₂ hw₃),
    div_one, mul_one, Pi.zero_apply, ← Finset.mul_sum]
  fin_cases k <;> simp [wttUnweightedB1_eq_edge, torusEdgeBoundary_apply]

private theorem wttB2_map_mulVec_zero {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (w₁ w₂ w₃ : ℝ) (φ : ℝ →+* R) (g : WTTTriangle L → R) (q : ZMod L × ZMod L) :
    ((wttB2 L w₁ w₂ w₃).map φ *ᵥ g) (0, q) =
      φ (Real.sqrt w₁)⁻¹ * (g (0, q) - g (1, (q.1, q.2 - 1))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, wttB2_def,
    weightedBoundaryMatrix_apply_raw, Real.sqrt_one, mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, wttEdgeWeight_zero, wttUnweightedB2_apply_zero,
    wttUnweightedB2_apply_one, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte, true_and,
    add_zero, sub_zero, zero_sub, map_neg, apply_ite φ, map_zero, mul_ite, ite_mul, mul_one,
    mul_zero, mul_neg, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  rw [← Equiv.sum_comp (torusShiftEquiv L (0, -1))
    (fun s ↦ if q = (s.1, s.2 + 1) then φ (Real.sqrt w₁)⁻¹ * g (1, s) else 0)]
  have hs : ∀ x : ZMod L × ZMod L, x + (0, -1) = (x.1, x.2 - 1) :=
    fun x ↦ Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm
  simp only [torusShiftEquiv, Equiv.coe_fn_mk, hs, sub_add_cancel, Prod.mk.eta,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private theorem wttB2_map_mulVec_one {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (w₁ w₂ w₃ : ℝ) (φ : ℝ →+* R) (g : WTTTriangle L → R) (q : ZMod L × ZMod L) :
    ((wttB2 L w₁ w₂ w₃).map φ *ᵥ g) (1, q) =
      φ (Real.sqrt w₂)⁻¹ * (g (0, (q.1 - 1, q.2)) - g (1, q)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, wttB2_def,
    weightedBoundaryMatrix_apply_raw, Real.sqrt_one, mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, wttEdgeWeight_one, wttUnweightedB2_apply_zero,
    wttUnweightedB2_apply_one, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte, true_and,
    zero_add, sub_zero, zero_sub, map_neg, apply_ite φ, map_zero, mul_ite, ite_mul, mul_one,
    mul_zero, mul_neg, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  rw [← Equiv.sum_comp (torusShiftEquiv L (-1, 0))
    (fun s ↦ if q = (s.1 + 1, s.2) then φ (Real.sqrt w₂)⁻¹ * g (0, s) else 0)]
  have hs : ∀ x : ZMod L × ZMod L, x + (-1, 0) = (x.1 - 1, x.2) :=
    fun x ↦ Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
  simp only [torusShiftEquiv, Equiv.coe_fn_mk, hs, sub_add_cancel, Prod.mk.eta,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private theorem wttB2_map_mulVec_two {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (w₁ w₂ w₃ : ℝ) (φ : ℝ →+* R) (g : WTTTriangle L → R) (q : ZMod L × ZMod L) :
    ((wttB2 L w₁ w₂ w₃).map φ *ᵥ g) (2, q) = φ (Real.sqrt w₃)⁻¹ * (-g (0, q) + g (1, q)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, wttB2_def,
    weightedBoundaryMatrix_apply_raw, Real.sqrt_one, mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, wttEdgeWeight_two, wttUnweightedB2_apply_zero,
    wttUnweightedB2_apply_one, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte, true_and,
    zero_add, zero_sub, sub_zero, map_neg, apply_ite φ, map_zero, mul_ite, ite_mul, mul_one,
    mul_zero, mul_neg, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]; ring

private theorem wttB2_transpose_map_mulVec_zero {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (w₁ w₂ w₃ : ℝ) (φ : ℝ →+* R) (u : WTTEdge L → R) (s : ZMod L × ZMod L) :
    ((wttB2 L w₁ w₂ w₃)ᵀ.map φ *ᵥ u) (0, s) =
      φ (Real.sqrt w₁)⁻¹ * u (0, s) + φ (Real.sqrt w₂)⁻¹ * u (1, (s.1 + 1, s.2)) -
        φ (Real.sqrt w₃)⁻¹ * u (2, s) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, wttB2_def,
    weightedBoundaryMatrix_apply_raw, Real.sqrt_one, mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, wttEdgeWeight_zero, wttEdgeWeight_one, wttEdgeWeight_two,
    wttUnweightedB2_apply_zero, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte, true_and,
    add_zero, zero_add, sub_zero, zero_sub, map_neg, apply_ite φ, map_zero, mul_ite, ite_mul,
    mul_one, mul_zero, mul_neg, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ]; ring

private theorem wttB2_transpose_map_mulVec_one {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (w₁ w₂ w₃ : ℝ) (φ : ℝ →+* R) (u : WTTEdge L → R) (s : ZMod L × ZMod L) :
    ((wttB2 L w₁ w₂ w₃)ᵀ.map φ *ᵥ u) (1, s) =
      φ (Real.sqrt w₃)⁻¹ * u (2, s) - φ (Real.sqrt w₁)⁻¹ * u (0, (s.1, s.2 + 1)) -
        φ (Real.sqrt w₂)⁻¹ * u (1, s) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, wttB2_def,
    weightedBoundaryMatrix_apply_raw, Real.sqrt_one, mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, wttEdgeWeight_zero, wttEdgeWeight_one, wttEdgeWeight_two,
    wttUnweightedB2_apply_one, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte, true_and,
    zero_sub, sub_zero, map_neg, apply_ite φ, map_zero, mul_ite, ite_mul, mul_one, mul_zero,
    mul_neg, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  ring

private lemma wttUnweightedB2_mulVec_one (L : ℕ) [NeZero L] (k : Fin 3) (p : ZMod L × ZMod L) :
    ∑ t : WTTTriangle L, wttUnweightedB2 L (k, p) t = 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases k
  · simp only [Fin.isValue, wttUnweightedB2_apply_zero, wttUnweightedB2_apply_one,
      Prod.mk.injEq, Fin.zero_eta, Fin.reduceEq, false_and, ↓reduceIte, true_and,
      add_zero, sub_zero, zero_sub, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    rw [← Equiv.sum_comp (torusShiftEquiv L (0, -1))
      (fun s ↦ if p = (s.1, s.2 + 1) then (1 : ℝ) else 0)]
    have hs : ∀ x : ZMod L × ZMod L, x + (0, -1) = (x.1, x.2 - 1) :=
      fun x ↦ Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm
    simp [torusShiftEquiv, hs]
  · simp only [Fin.isValue, wttUnweightedB2_apply_zero, wttUnweightedB2_apply_one,
      Prod.mk.injEq, Fin.mk_one, Fin.reduceEq, false_and, ↓reduceIte, true_and,
      zero_add, sub_zero, zero_sub, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    rw [← Equiv.sum_comp (torusShiftEquiv L (-1, 0))
      (fun s ↦ if p = (s.1 + 1, s.2) then (1 : ℝ) else 0)]
    have hs : ∀ x : ZMod L × ZMod L, x + (-1, 0) = (x.1 - 1, x.2) :=
      fun x ↦ Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    simp [torusShiftEquiv, hs]
  · simp [Fin.reduceEq]

theorem wttB2_mulVec_one (L : ℕ) [NeZero L] {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    wttB2 L w₁ w₂ w₃ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext ⟨k, p⟩
  simp only [Matrix.mulVec, dotProduct, wttB2_def,
    weightedBoundaryMatrix_apply (wttEdgeWeight_pos L hw₁ hw₂ hw₃) (fun _ ↦ zero_lt_one),
    mul_one, Pi.zero_apply, ← Finset.mul_sum, wttUnweightedB2_mulVec_one, mul_zero]

/-- Exact algebraic GTDS weight condition `1 / √w₁ + 1 / √w₂ = 1 / √w₃` on the WTT
for strictly positive weights `w₁, w₂, w₃ > 0`. -/
theorem wtt_diracOp_mulVec_one_eq_zero_iff (L : ℕ) [NeZero L] {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    diracOp (wttB1 L w₁ w₂ w₃) (wttB2 L w₁ w₂ w₃) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ↔
      1 / Real.sqrt w₁ + 1 / Real.sqrt w₂ = 1 / Real.sqrt w₃ := by
  have hid : (wttB2 L w₁ w₂ w₃)ᵀ.map (RingHom.id ℝ) = (wttB2 L w₁ w₂ w₃)ᵀ := Matrix.map_id _
  rw [diracOp_eq_spinorFromBlocks, spinorFromBlocks_mulVec,
    wttB1_mulVec_one L hw₁ hw₂ hw₃, wttB1_transpose_mulVec_one L hw₁ hw₂ hw₃,
    wttB2_mulVec_one L hw₁ hw₂ hw₃]
  refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
  · have h0 := congrFun h (Sum.inr (Sum.inr (0, (0, 0))))
    simp only [spinorVec_inr_inr, zero_mulVec, zero_add, add_zero, Pi.zero_apply] at h0
    rw [← hid, wttB2_transpose_map_mulVec_zero] at h0
    simp only [RingHom.id_apply, mul_one, one_div] at h0 ⊢; linarith
  · have h2 : (wttB2 L w₁ w₂ w₃)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      ext ⟨j, s⟩; rw [← hid, Pi.zero_apply]; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, wttB2_transpose_map_mulVec_zero,
          RingHom.id_apply, mul_one]; simp only [one_div] at hw; linarith
      · simp only [Fin.mk_one, Fin.isValue, wttB2_transpose_map_mulVec_one,
          RingHom.id_apply, mul_one]; simp only [one_div] at hw; linarith
    rw [h2]; simp

theorem wtt_diracOp_mulVec_one_four_four_one (L : ℕ) [NeZero L] :
    diracOp (wttB1 L 4 4 1) (wttB2 L 4 4 1) *ᵥ
      spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [wtt_diracOp_mulVec_one_eq_zero_iff L (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity), Real.sqrt_one]; norm_num

/-- Impossibility of GTDS on any equal-weight WTT across all edge sign spinors
`u₁ ∈ {-1, 1}^E`. -/
theorem wtt_equal_weight_diracOp_mulVec_ne_zero (L : ℕ) [NeZero L] {w : ℝ} (hw : 0 < w)
    {u₁ : WTTEdge L → ℝ} (hu₁ : ∀ e, u₁ e = 1 ∨ u₁ e = -1) (u₂ : WTTTriangle L → ℝ) :
    diracOp (wttB1 L w w w) (wttB2 L w w w) *ᵥ spinorVec (fun _ ↦ (1 : ℝ)) u₁ u₂ ≠ 0 := by
  intro h0
  have hid : (wttB2 L w w w)ᵀ.map (RingHom.id ℝ) = (wttB2 L w w w)ᵀ := Matrix.map_id _
  have htri := congrFun h0 (Sum.inr (Sum.inr (0, (0, 0))))
  rw [diracOp_eq_spinorFromBlocks, spinorFromBlocks_mulVec] at htri
  simp only [spinorVec_inr_inr, zero_mulVec, zero_add, add_zero, Pi.zero_apply] at htri
  rw [← hid, wttB2_transpose_map_mulVec_zero, RingHom.id_apply] at htri
  dsimp only at htri; rw [zero_add] at htri
  have hsum : u₁ (0, (0, 0)) + u₁ (1, (1, 0)) - u₁ (2, (0, 0)) = 0 :=
    mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr hw).ne') (by linear_combination htri)
  rcases hu₁ (0, (0, 0)) with h00 | h00 <;> rcases hu₁ (1, (1, 0)) with h10 | h10 <;>
    rcases hu₁ (2, (0, 0)) with h20 | h20 <;> linarith

/-- Fourier dispersion relation `Λ₀` for `L₀` on the weighted WTT. -/
def wttEig₀ (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) : ℝ :=
  4 * w₁ * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
    4 * w₂ * Real.sin (torusWaveNumber L p.2 / 2) ^ 2 +
    4 * w₃ * Real.sin ((torusWaveNumber L p.1 + torusWaveNumber L p.2) / 2) ^ 2
theorem wttEig₀_def (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) :
    wttEig₀ L w₁ w₂ w₃ p = 4 * w₁ * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
      4 * w₂ * Real.sin (torusWaveNumber L p.2 / 2) ^ 2 +
      4 * w₃ * Real.sin ((torusWaveNumber L p.1 + torusWaveNumber L p.2) / 2) ^ 2 := by rfl
@[simp, grind =] theorem wttEig₀_apply (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) :
    wttEig₀ L w₁ w₂ w₃ p = 4 * w₁ * Real.sin (torusWaveNumber L p.1 / 2) ^ 2 +
      4 * w₂ * Real.sin (torusWaveNumber L p.2 / 2) ^ 2 +
      4 * w₃ * Real.sin ((torusWaveNumber L p.1 + torusWaveNumber L p.2) / 2) ^ 2 := by rfl

private theorem wtt_hodgeLaplacian₀_eq_edge_blocks (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    hodgeLaplacian₀ (wttB1 L w₁ w₂ w₃) =
      w₁ • (torusEdgeBoundary L (1, 0) * (torusEdgeBoundary L (1, 0))ᵀ) +
        w₂ • (torusEdgeBoundary L (0, 1) * (torusEdgeBoundary L (0, 1))ᵀ) +
        w₃ • (torusEdgeBoundary L (1, 1) * (torusEdgeBoundary L (1, 1))ᵀ) := by
  ext u v
  rw [hodgeLaplacian₀_def, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Matrix.transpose_apply, wttB1_def, weightedBoundaryMatrix_apply_raw, Real.sqrt_one,
    inv_one, one_mul, Fin.isValue, wttEdgeWeight_zero, wttEdgeWeight_one, wttEdgeWeight_two,
    wttUnweightedB1_eq_edge, sum_mul_sqrt_self hw₁.le, sum_mul_sqrt_self hw₂.le,
    sum_mul_sqrt_self hw₃.le]

theorem wtt_hodgeLaplacian₀_mulVec_torusFourierMode (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (p : Fin L × Fin L) :
    (hodgeLaplacian₀ (wttB1 L w₁ w₂ w₃)).map (algebraMap ℝ ℂ) *ᵥ torusFourierMode L p =
      (wttEig₀ L w₁ w₂ w₃ p : ℂ) • torusFourierMode L p := by
  rw [wtt_hodgeLaplacian₀_eq_edge_blocks L hw₁ hw₂ hw₃, map_add_complex, map_add_complex,
    Matrix.add_mulVec, Matrix.add_mulVec, map_smul_mulVec_complex, map_smul_mulVec_complex,
    map_smul_mulVec_complex,
    torusEdgeLaplacian_mulVec_torusFourierMode L (1, 0) (torusWaveNumber L p.1) p
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_x_add L p u)
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_x_sub L p u),
    torusEdgeLaplacian_mulVec_torusFourierMode L (0, 1) (torusWaveNumber L p.2) p
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_y_add L p u)
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_y_sub L p u),
    torusEdgeLaplacian_mulVec_torusFourierMode L (1, 1)
      (torusWaveNumber L p.1 + torusWaveNumber L p.2) p
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_diag_add L p u)
      (fun u ↦ by simpa [Prod.ext_iff] using torusFourierMode_shift_diag_sub L p u),
    wttEig₀_def]
  ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Complete real eigenvalue spectrum of `L₀` on the weighted WTT. -/
theorem wtt_eigenvalue_hodgeLaplacian₀_iff (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (μ : ℝ) :
    (∃ v : WTTVertex L → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ (wttB1 L w₁ w₂ w₃) *ᵥ v = μ • v) ↔
      ∃ p : Fin L × Fin L, μ = wttEig₀ L w₁ w₂ w₃ p :=
  eigenvalue_iff_of_orthonormal_eigenbasis (isSymm_hodgeLaplacian₀ (wttB1 L w₁ w₂ w₃))
    (by simp [ZMod.card]) (torusFourierMode L) (wttEig₀ L w₁ w₂ w₃)
    (torusFourierMode_orthonormal L)
    (wtt_hodgeLaplacian₀_mulVec_torusFourierMode L hw₁ hw₂ hw₃) μ

theorem wtt_eigenvalue_hodgeLaplacian₁Down_iff (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ u : WTTEdge L → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Down (wttB1 L w₁ w₂ w₃) *ᵥ u = μ • u) ↔
      ∃ p : Fin L × Fin L, μ = wttEig₀ L w₁ w₂ w₃ p :=
  (eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down (wttB1 L w₁ w₂ w₃) hμ).symm.trans
    (wtt_eigenvalue_hodgeLaplacian₀_iff L hw₁ hw₂ hw₃ μ)

/-- Off-diagonal `2 × 2` Hermitian Bloch coupling `H₀₁(k)` of `L₂` on the weighted WTT. -/
def wttBlochCoupling (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) : ℂ :=
  -(((1 / w₁ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ))) +
    ((1 / w₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)) +
    ((1 / w₃ : ℝ) : ℂ))
theorem wttBlochCoupling_def (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) :
    wttBlochCoupling L w₁ w₂ w₃ p =
      -(((1 / w₁ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ))) +
        ((1 / w₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)) +
        ((1 / w₃ : ℝ) : ℂ)) := by rfl

/-- Bloch dispersion amplitude `|f(k)|` for `L₂` on the weighted WTT. -/
def wttDispersionF (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) : ℝ :=
  Real.sqrt ((1 / w₁ ^ 2 + 1 / w₂ ^ 2 + 1 / w₃ ^ 2) +
    (2 / (w₁ * w₂ * w₃)) * (w₁ * Real.cos (torusWaveNumber L p.1) +
      w₂ * Real.cos (torusWaveNumber L p.2) +
      w₃ * Real.cos (torusWaveNumber L p.1 + torusWaveNumber L p.2)))
theorem wttDispersionF_def (L : ℕ) (w₁ w₂ w₃ : ℝ) (p : Fin L × Fin L) :
    wttDispersionF L w₁ w₂ w₃ p =
      Real.sqrt ((1 / w₁ ^ 2 + 1 / w₂ ^ 2 + 1 / w₃ ^ 2) +
        (2 / (w₁ * w₂ * w₃)) * (w₁ * Real.cos (torusWaveNumber L p.1) +
          w₂ * Real.cos (torusWaveNumber L p.2) +
          w₃ * Real.cos (torusWaveNumber L p.1 + torusWaveNumber L p.2))) := by rfl

theorem wttBlochCoupling_normSq (L : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (p : Fin L × Fin L) :
    Complex.normSq (wttBlochCoupling L w₁ w₂ w₃ p) =
      (1 / w₁ ^ 2 + 1 / w₂ ^ 2 + 1 / w₃ ^ 2) +
        (2 / (w₁ * w₂ * w₃)) * (w₁ * Real.cos (torusWaveNumber L p.1) +
          w₂ * Real.cos (torusWaveNumber L p.2) +
          w₃ * Real.cos (torusWaveNumber L p.1 + torusWaveNumber L p.2)) := by
  set kx := torusWaveNumber L p.1; set ky := torusWaveNumber L p.2
  have hexp1 : Complex.exp (Complex.I * (kx : ℂ)) =
      (Real.cos kx : ℂ) + (Real.sin kx : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-(Complex.I * (ky : ℂ))) =
      (Real.cos ky : ℂ) - (Real.sin ky : ℂ) * Complex.I := by
    rw [show -(Complex.I * (ky : ℂ)) = ((-ky : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [show wttBlochCoupling L w₁ w₂ w₃ p =
      ((-(1 / w₁ * Real.cos ky + 1 / w₂ * Real.cos kx + 1 / w₃) : ℝ) : ℂ) +
        ((1 / w₁ * Real.sin ky - 1 / w₂ * Real.sin kx : ℝ) : ℂ) * Complex.I by
    rw [wttBlochCoupling_def, hexp1, hexp2]
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring, Complex.normSq_add_mul_I, Real.cos_add]
  field_simp [hw₁, hw₂, hw₃]
  linear_combination (w₂ ^ 2 * w₃ ^ 2) * Real.sin_sq_add_cos_sq ky +
    (w₁ ^ 2 * w₃ ^ 2) * Real.sin_sq_add_cos_sq kx

theorem wttDispersionF_eq_norm (L : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (p : Fin L × Fin L) :
    wttDispersionF L w₁ w₂ w₃ p = ‖wttBlochCoupling L w₁ w₂ w₃ p‖ := by
  rw [wttDispersionF_def, ← wttBlochCoupling_normSq L hw₁ hw₂ hw₃ p, Complex.norm_def]

/-- Two-component Bloch mode `(c₀, c₁) ⊗ torusFourierMode L p` on `WTTTriangle L`. -/
def wttBlochMode (L : ℕ) (p : Fin L × Fin L) (c₀ c₁ : ℂ) (t : WTTTriangle L) : ℂ :=
  (match t.1 with | 0 => c₀ | 1 => c₁) * torusFourierMode L p t.2
theorem wttBlochMode_def (L : ℕ) (p : Fin L × Fin L) (c₀ c₁ : ℂ) : wttBlochMode L p c₀ c₁ =
    fun t ↦ (match t.1 with | 0 => c₀ | 1 => c₁) * torusFourierMode L p t.2 := by rfl
@[simp, grind =] theorem wttBlochMode_zero (L : ℕ) (p : Fin L × Fin L) (c₀ c₁ : ℂ)
    (s : ZMod L × ZMod L) : wttBlochMode L p c₀ c₁ (0, s) = c₀ * torusFourierMode L p s := by rfl
@[simp, grind =] theorem wttBlochMode_one (L : ℕ) (p : Fin L × Fin L) (c₀ c₁ : ℂ)
    (s : ZMod L × ZMod L) : wttBlochMode L p c₀ c₁ (1, s) = c₁ * torusFourierMode L p s := by rfl

/-- Exact `2 × 2` Hermitian Bloch matrix action of `hodgeLaplacian₂` on `wttBlochMode`. -/
theorem wtt_hodgeLaplacian₂_mulVec_blochMode (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (p : Fin L × Fin L) (c₀ c₁ : ℂ) :
    (hodgeLaplacian₂ (wttB2 L w₁ w₂ w₃)).map (algebraMap ℝ ℂ) *ᵥ wttBlochMode L p c₀ c₁ =
      wttBlochMode L p
        (((1 / w₁ + 1 / w₂ + 1 / w₃ : ℝ) : ℂ) * c₀ + wttBlochCoupling L w₁ w₂ w₃ p * c₁)
        (star (wttBlochCoupling L w₁ w₂ w₃ p) * c₀ +
          ((1 / w₁ + 1 / w₂ + 1 / w₃ : ℝ) : ℂ) * c₁) := by
  rw [hodgeLaplacian₂_def, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  set u := (wttB2 L w₁ w₂ w₃).map (algebraMap ℝ ℂ) *ᵥ wttBlochMode L p c₀ c₁
  have hu0 : ∀ q, u (0, q) = ((Real.sqrt w₁ : ℂ)⁻¹) *
      (c₀ - c₁ * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ)))) *
        torusFourierMode L p q := fun q ↦ by
    dsimp only [u]; rw [wttB2_map_mulVec_zero, wttBlochMode_zero, wttBlochMode_one,
      torusFourierMode_shift_y_sub, Complex.coe_algebraMap, Complex.ofReal_inv]; ring
  have hu1 : ∀ q, u (1, q) = ((Real.sqrt w₂ : ℂ)⁻¹) *
      (c₀ * Complex.exp (-(Complex.I * (torusWaveNumber L p.1 : ℂ))) - c₁) *
        torusFourierMode L p q := fun q ↦ by
    dsimp only [u]; rw [wttB2_map_mulVec_one, wttBlochMode_zero, wttBlochMode_one,
      torusFourierMode_shift_x_sub, Complex.coe_algebraMap, Complex.ofReal_inv]; ring
  have hu2 : ∀ q, u (2, q) = ((Real.sqrt w₃ : ℂ)⁻¹) * (-c₀ + c₁) * torusFourierMode L p q :=
    fun q ↦ by
      dsimp only [u]; rw [wttB2_map_mulVec_two, wttBlochMode_zero, wttBlochMode_one,
        Complex.coe_algebraMap, Complex.ofReal_inv]; ring
  have hsq : ∀ {w : ℝ}, 0 ≤ w → ((Real.sqrt w : ℂ)⁻¹) * ((Real.sqrt w : ℂ)⁻¹) = (w : ℂ)⁻¹ :=
    fun hw ↦ by rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  have hexp : ∀ θ : ℝ, Complex.exp (-(Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (θ : ℂ)) = 1 :=
    fun θ ↦ by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext ⟨j, s⟩; fin_cases j
  · rw [Fin.zero_eta, wttB2_transpose_map_mulVec_zero, wttBlochMode_zero, hu0, hu1, hu2,
      torusFourierMode_shift_x_add, wttBlochCoupling_def, Complex.coe_algebraMap]
    push_cast
    linear_combination (c₀ - c₁ * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ)))) *
        torusFourierMode L p s * hsq hw₁.le +
      ((c₀ * Complex.exp (-(Complex.I * (torusWaveNumber L p.1 : ℂ))) - c₁) *
        Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)) * torusFourierMode L p s) *
        hsq hw₂.le -
      (-c₀ + c₁) * torusFourierMode L p s * hsq hw₃.le +
      ((w₂ : ℂ)⁻¹ * c₀ * torusFourierMode L p s) * hexp (torusWaveNumber L p.1)
  · have hstar : star (wttBlochCoupling L w₁ w₂ w₃ p) =
        -((w₁ : ℂ)⁻¹ * Complex.exp (Complex.I * (torusWaveNumber L p.2 : ℂ)) +
          (w₂ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (torusWaveNumber L p.1 : ℂ))) +
          (w₃ : ℂ)⁻¹) := by
      simp [wttBlochCoupling_def, ← Complex.exp_conj]
    rw [Fin.mk_one, wttB2_transpose_map_mulVec_one, wttBlochMode_one,
      hu0, hu1, hu2, torusFourierMode_shift_y_add, hstar, Complex.coe_algebraMap]
    push_cast
    linear_combination -((c₀ - c₁ * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ)))) *
        Complex.exp (Complex.I * (torusWaveNumber L p.2 : ℂ)) * torusFourierMode L p s) *
        hsq hw₁.le -
      (c₀ * Complex.exp (-(Complex.I * (torusWaveNumber L p.1 : ℂ))) - c₁) *
        torusFourierMode L p s * hsq hw₂.le +
      (-c₀ + c₁) * torusFourierMode L p s * hsq hw₃.le +
      ((w₁ : ℂ)⁻¹ * c₁ * torusFourierMode L p s) * hexp (torusWaveNumber L p.2)

private def complexUnitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
private theorem complexUnitPhase_star_mul_self (z : ℂ) :
    star (complexUnitPhase z) * complexUnitPhase z = 1 := by
  by_cases hz : z = 0
  · simp [complexUnitPhase, hz]
  · have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : star z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']
    simp only [complexUnitPhase, ite_eq_right_iff.mpr fun h ↦ absurd h hz, star_div₀,
      Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hmul, sq]; field_simp [hn0]
private theorem complexUnitPhase_norm_mul (z : ℂ) : (‖z‖ : ℂ) * complexUnitPhase z = z := by
  by_cases hz : z = 0
  · simp [complexUnitPhase, hz]
  · simp only [complexUnitPhase, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
private theorem complexUnitPhase_star_z_mul (z : ℂ) :
    star z * complexUnitPhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [complexUnitPhase, hz]
  · have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [complexUnitPhase, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    rw [← mul_div_assoc, show star z * z = (‖z‖ : ℂ) ^ 2 by
      rw [Complex.star_def, mul_comm, Complex.mul_conj'], sq]
    exact mul_div_cancel_right₀ _ hn0

private def wttBlochEigenmode (L : ℕ) (w₁ w₂ w₃ : ℝ) (bp : Bool × (Fin L × Fin L)) :
    WTTTriangle L → ℂ :=
  let s2 := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  wttBlochMode L bp.2 (s2 * complexUnitPhase (wttBlochCoupling L w₁ w₂ w₃ bp.2))
    (if bp.1 then s2 else -s2)
private def wttEig₂Branch (L : ℕ) (w₁ w₂ w₃ : ℝ) (bp : Bool × (Fin L × Fin L)) : ℝ :=
  if bp.1 then 1 / w₁ + 1 / w₂ + 1 / w₃ + wttDispersionF L w₁ w₂ w₃ bp.2
  else 1 / w₁ + 1 / w₂ + 1 / w₃ - wttDispersionF L w₁ w₂ w₃ bp.2

private theorem wttBlochEigenmode_orthonormal (L : ℕ) [NeZero L] (w₁ w₂ w₃ : ℝ)
    (i j : Bool × (Fin L × Fin L)) :
    dotProduct (star (wttBlochEigenmode L w₁ w₂ w₃ i)) (wttBlochEigenmode L w₁ w₂ w₃ j) =
      if i = j then 1 else 0 := by
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hss2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  have hdot : ∀ (p q : Fin L × Fin L) (a₀ a₁ b₀ b₁ : ℂ),
      dotProduct (star (wttBlochMode L p a₀ a₁)) (wttBlochMode L q b₀ b₁) =
        (star a₀ * b₀ + star a₁ * b₁) *
          dotProduct (star (torusFourierMode L p)) (torusFourierMode L q) :=
    fun p q a₀ a₁ b₀ b₁ ↦ by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, add_mul]
      simp only [Fin.isValue, Pi.star_apply, wttBlochMode_zero, wttBlochMode_one, star_mul,
        dotProduct, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro s _; ring)
  rcases i with ⟨bi, pi⟩; rcases j with ⟨bj, pj⟩; dsimp only [wttBlochEigenmode]
  rw [hdot, torusFourierMode_orthonormal]; by_cases hp : pi = pj
  · subst hp; have hu := complexUnitPhase_star_mul_self (wttBlochCoupling L w₁ w₂ w₃ pi)
    cases bi <;> cases bj <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, and_true,
        star_mul, hss2, mul_one, star_neg]
    · linear_combination (s2 * s2) * hu + 2 * hs2
    · linear_combination (s2 * s2) * hu
    · linear_combination (s2 * s2) * hu
    · linear_combination (s2 * s2) * hu + 2 * hs2
  · simp [hp, show (bi, pi) ≠ (bj, pj) from fun h ↦ hp (congrArg Prod.snd h)]

private theorem wtt_hodgeLaplacian₂_mulVec_blochEigenmode (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (bp : Bool × (Fin L × Fin L)) :
    (hodgeLaplacian₂ (wttB2 L w₁ w₂ w₃)).map (algebraMap ℝ ℂ) *ᵥ
        wttBlochEigenmode L w₁ w₂ w₃ bp =
      (wttEig₂Branch L w₁ w₂ w₃ bp : ℂ) • wttBlochEigenmode L w₁ w₂ w₃ bp := by
  rcases bp with ⟨b, p⟩; dsimp only [wttBlochEigenmode, wttEig₂Branch]
  rw [wtt_hodgeLaplacian₂_mulVec_blochMode L hw₁ hw₂ hw₃,
    wttDispersionF_eq_norm L hw₁.ne' hw₂.ne' hw₃.ne' p]
  set z := wttBlochCoupling L w₁ w₂ w₃ p
  have hz1 := complexUnitPhase_norm_mul z; have hz2 := complexUnitPhase_star_z_mul z
  ext ⟨j, s⟩; fin_cases j <;> cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Bool.false_eq_true,
      wttBlochMode_zero, wttBlochMode_one, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub]
  · linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * torusFourierMode L p s) * hz1
  · linear_combination -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * torusFourierMode L p s) * hz1
  · linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * torusFourierMode L p s) * hz2
  · linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * torusFourierMode L p s) * hz2

/-- Complete real Bloch/Fourier eigenvalue spectrum of `L₂` on the weighted WTT. -/
theorem wtt_eigenvalue_hodgeLaplacian₂_iff (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (μ : ℝ) :
    (∃ v : WTTTriangle L → ℝ, v ≠ 0 ∧ hodgeLaplacian₂ (wttB2 L w₁ w₂ w₃) *ᵥ v = μ • v) ↔
      ∃ p : Fin L × Fin L,
        μ = 1 / w₁ + 1 / w₂ + 1 / w₃ + wttDispersionF L w₁ w₂ w₃ p ∨
          μ = 1 / w₁ + 1 / w₂ + 1 / w₃ - wttDispersionF L w₁ w₂ w₃ p := by
  rw [eigenvalue_iff_of_orthonormal_eigenbasis (isSymm_hodgeLaplacian₂ (wttB2 L w₁ w₂ w₃))
    (by simp [ZMod.card]) (wttBlochEigenmode L w₁ w₂ w₃) (wttEig₂Branch L w₁ w₂ w₃)
    (wttBlochEigenmode_orthonormal L w₁ w₂ w₃)
    (wtt_hodgeLaplacian₂_mulVec_blochEigenmode L hw₁ hw₂ hw₃) μ]
  exact ⟨fun ⟨⟨b, p⟩, h⟩ ↦ by cases b <;> [exact ⟨p, Or.inr h⟩; exact ⟨p, Or.inl h⟩],
    fun ⟨p, h⟩ ↦ h.elim (fun h1 ↦ ⟨(true, p), h1⟩) (fun h2 ↦ ⟨(false, p), h2⟩)⟩

theorem wtt_eigenvalue_hodgeLaplacian₁Up_iff (L : ℕ) [NeZero L]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ u : WTTEdge L → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Up (wttB2 L w₁ w₂ w₃) *ᵥ u = μ • u) ↔
      ∃ p : Fin L × Fin L,
        μ = 1 / w₁ + 1 / w₂ + 1 / w₃ + wttDispersionF L w₁ w₂ w₃ p ∨
          μ = 1 / w₁ + 1 / w₂ + 1 / w₃ - wttDispersionF L w₁ w₂ w₃ p :=
  (eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up (wttB2 L w₁ w₂ w₃) hμ).symm.trans
    (wtt_eigenvalue_hodgeLaplacian₂_iff L hw₁ hw₂ hw₃ μ)

end Papers.arxiv_2410_15338
