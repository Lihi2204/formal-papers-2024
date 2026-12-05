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
public import Papers.arxiv_2406_14317.SpaceTimeUniq

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP

/-!
# Sparse Low-Order DGSEM Mesh and Scheme Definitions

Definitions for the sparse low-order discrete differentiation operators `sparseStiffness`
(`Q̂^p`) and `sparseDiffMatrix` (`D̂^p = (M^p)⁻¹ Q̂^p`) introduced in Remark `rk:sparse_low_order`
(`article_implicit_DGSEM_scalar_NL_eqn.tex`, L1006–1009).

## Main declarations

- `sparseMaxOffDiagDiffRatio`, `sparseMaxOffDiagDiffRatio_nonneg`,
  `div_sparseDiffMatrix_le_sparseMaxOffDiagDiffRatio`
- `SparseDGSEMMesh`, `SparseDGSEMMesh.ofConstantMetric`, `sparseCellMeasure`,
  `sparseCellAverage`, `sparseOuterTrace`, `sparseDgsemResidual`, `sparseDgsemGraphViscosity`
- `IsSparseBackwardEulerDGSEMSolution`, `sparseSpaceTimeTimeOp`,
  `IsSparseSpaceTimeDGSEMSolution`
-/

public section

namespace Papers.arxiv_2406_14317

open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-- Maximum off-diagonal ratio `max_{k ≠ l} |D̂^p_{kl}| / ω_l` for the sparse low-order
differentiation matrix `sparseDiffMatrix p`. -/
noncomputable def sparseMaxOffDiagDiffRatio (p : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
    if kl.1 ≠ kl.2 then ‖sparseDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 : ℝ≥0) : ℝ)

theorem sparseMaxOffDiagDiffRatio_def (p : ℕ) :
    sparseMaxOffDiagDiffRatio p =
      (((Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
        if kl.1 ≠ kl.2 then ‖sparseDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 : ℝ≥0) :
        ℝ) := by rfl

theorem sparseMaxOffDiagDiffRatio_nonneg (p : ℕ) : 0 ≤ sparseMaxOffDiagDiffRatio p :=
  NNReal.coe_nonneg _

theorem div_sparseDiffMatrix_le {p : ℕ} (hp : 1 ≤ p) {k l : Fin (p + 1)} (hkl : k ≠ l) :
    |sparseDiffMatrix p k l| / gllRefWeights p l ≤ sparseMaxOffDiagDiffRatio p := by
  have hw : 0 < gllRefWeights p l := gllRefWeights_pos hp l
  have hle : ‖sparseDiffMatrix p k l / gllRefWeights p l‖₊ ≤
      (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
        if kl.1 ≠ kl.2 then ‖sparseDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 := by
    have hmem : (k, l) ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))) := Finset.mem_univ _
    simpa [hkl] using Finset.le_sup (f := fun kl : Fin (p + 1) × Fin (p + 1) ↦
      if kl.1 ≠ kl.2 then ‖sparseDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0) hmem
  rw [← abs_of_pos hw, ← abs_div, ← Real.norm_eq_abs, ← coe_nnNorm, sparseMaxOffDiagDiffRatio_def]
  exact NNReal.coe_le_coe.mpr hle

theorem sparseMaxOffDiagDiffRatio_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < sparseMaxOffDiagDiffRatio p := by
  have hne : (0 : Fin (p + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hD : sparseDiffMatrix p 0 ⟨1, by omega⟩ ≠ 0 := by
    rw [sparseDiffMatrix_apply, sparseStiffness_apply]
    simp only [Fin.val_zero, zero_add, min_eq_left hp, Nat.zero_sub, ↓reduceIte, Fin.ext_iff,
      Nat.one_ne_zero, sub_zero]
    exact mul_ne_zero (inv_ne_zero (gllRefWeights_pos hp 0).ne') (by norm_num)
  exact (div_pos (abs_pos.mpr hD) (gllRefWeights_pos hp ⟨1, by omega⟩)).trans_le
    (div_sparseDiffMatrix_le hp hne)

/-- Regular 2D curvilinear mesh for the sparse low-order DGSEM operator `sparseDiffMatrix p`
(`rk:sparse_low_order`, L1006–1009), where the discrete metric identity `metric_id` holds with
respect to `sparseDiffMatrix p` (using modified metric terms on curved elements). -/
structure SparseDGSEMMesh (K : Type*) (p : ℕ) where
  /-- Polynomial degree `p ≥ 1`. -/
  hp : 1 ≤ p
  /-- Mesh size `h > 0`. -/
  h : ℝ
  h_pos : 0 < h
  /-- Mesh regularity constant `β > 0`. -/
  β : ℝ
  β_pos : 0 < β
  /-- Volume quadrature Jacobian `J_κ^{ij}` at node `(i, j)`. -/
  jac : K → Fin (p + 1) → Fin (p + 1) → ℝ
  /-- Averaged ξ-metric vector `n_κ^{(ik)j}`. -/
  nXi : K → Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Averaged η-metric vector `n_κ^{i(jk)}`. -/
  nEta : K → Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Face quadrature Jacobian `J_e^k`. -/
  faceJac : K → EdgeSide → Fin (p + 1) → ℝ
  /-- Unit outward normal vector `n_e^k` on boundary face `e` at node `k`. -/
  faceNormal : K → EdgeSide → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  faceNormal_norm : ∀ κ e k, ‖faceNormal κ e k‖ = 1
  /-- Watertight interface neighbor pairing `(κ', e', k') = opp (κ, e, k)`. -/
  opp : K × EdgeSide × Fin (p + 1) → K × EdgeSide × Fin (p + 1)
  opp_involutive : Function.Involutive opp
  opp_faceJac : ∀ κ e k, faceJac (opp (κ, e, k)).1 (opp (κ, e, k)).2.1 (opp (κ, e, k)).2.2 =
    faceJac κ e k
  opp_faceNormal : ∀ κ e k,
    faceNormal (opp (κ, e, k)).1 (opp (κ, e, k)).2.1 (opp (κ, e, k)).2.2 = -faceNormal κ e k
  opp_weight : ∀ κ e k, gllRefWeights p (opp (κ, e, k)).2.2 = gllRefWeights p k
  nXi_symm : ∀ κ i k j, nXi κ i k j = nXi κ k i j
  nEta_symm : ∀ κ i j k, nEta κ i j k = nEta κ i k j
  metric_id : ∀ κ i j,
    (∑ k : Fin (p + 1), sparseDiffMatrix p i k • nXi κ i k j) +
      (∑ k : Fin (p + 1), sparseDiffMatrix p j k • nEta κ i j k) = 0
  link_right : ∀ κ j,
    nXi κ (Fin.last p) (Fin.last p) j = faceJac κ .right j • faceNormal κ .right j
  link_left : ∀ κ j,
    nXi κ 0 0 j = -(faceJac κ .left j • faceNormal κ .left j)
  link_top : ∀ κ i,
    nEta κ i (Fin.last p) (Fin.last p) = faceJac κ .top i • faceNormal κ .top i
  link_bottom : ∀ κ i,
    nEta κ i 0 0 = -(faceJac κ .bottom i • faceNormal κ .bottom i)
  jac_lower : ∀ κ i j, β / 4 * h ^ 2 ≤ jac κ i j
  faceJac_pos : ∀ κ e k, 0 < faceJac κ e k
  faceJac_upper : ∀ κ e k, faceJac κ e k ≤ h / (8 * β)
  nXi_pos : ∀ κ i k j, 0 < ‖nXi κ i k j‖
  nXi_upper : ∀ κ i k j, ‖nXi κ i k j‖ ≤ h / (8 * β)
  nEta_pos : ∀ κ i j k, 0 < ‖nEta κ i j k‖
  nEta_upper : ∀ κ i j k, ‖nEta κ i j k‖ ≤ h / (8 * β)
  /-- Disjoint physical cells in `ℝ²` used for exponential weighted `L¹` uniqueness. -/
  cell : K → Set (EuclideanSpace ℝ (Fin 2))
  /-- Element barycenter `x_κ ∈ ℝ²` used to center mesh regularity balls. -/
  barycenter : K → EuclideanSpace ℝ (Fin 2)
  cell_measurable : ∀ κ, MeasurableSet (cell κ)
  cell_disjoint : Pairwise (fun κ₁ κ₂ ↦ Disjoint (cell κ₁) (cell κ₂))
  cell_subset_ball : ∀ κ, cell κ ⊆ Metric.ball (barycenter κ) h
  opp_cell_subset_ball : ∀ κ e k, cell (opp (κ, e, k)).1 ⊆ Metric.ball (barycenter κ) (2 * h)
  cell_volume_eq : ∀ κ, MeasureTheory.volume (cell κ) =
    ENNReal.ofReal (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * jac κ i j)

/-- Any `DGSEMMesh` satisfying the sparse discrete metric identity (in particular any affine /
constant-metric mesh) lifts directly to `SparseDGSEMMesh`. -/
def SparseDGSEMMesh.ofDGSEMMesh {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (hMetric : ∀ κ i j,
      (∑ k : Fin (p + 1), sparseDiffMatrix p i k • mesh.nXi κ i k j) +
        (∑ k : Fin (p + 1), sparseDiffMatrix p j k • mesh.nEta κ i j k) = 0) :
    SparseDGSEMMesh K p where
  hp := mesh.hp
  h := mesh.h
  h_pos := mesh.h_pos
  β := mesh.β
  β_pos := mesh.β_pos
  jac := mesh.jac
  nXi := mesh.nXi
  nEta := mesh.nEta
  faceJac := mesh.faceJac
  faceNormal := mesh.faceNormal
  faceNormal_norm := mesh.faceNormal_norm
  opp := mesh.opp
  opp_involutive := mesh.opp_involutive
  opp_faceJac := mesh.opp_faceJac
  opp_faceNormal := mesh.opp_faceNormal
  opp_weight := mesh.opp_weight
  nXi_symm := mesh.nXi_symm
  nEta_symm := mesh.nEta_symm
  metric_id := hMetric
  link_right := mesh.link_right
  link_left := mesh.link_left
  link_top := mesh.link_top
  link_bottom := mesh.link_bottom
  jac_lower := mesh.jac_lower
  faceJac_pos := mesh.faceJac_pos
  faceJac_upper := mesh.faceJac_upper
  nXi_pos := mesh.nXi_pos
  nXi_upper := mesh.nXi_upper
  nEta_pos := mesh.nEta_pos
  nEta_upper := mesh.nEta_upper
  cell := mesh.cell
  barycenter := mesh.barycenter
  cell_measurable := mesh.cell_measurable
  cell_disjoint := mesh.cell_disjoint
  cell_subset_ball := mesh.cell_subset_ball
  opp_cell_subset_ball := mesh.opp_cell_subset_ball
  cell_volume_eq := mesh.cell_volume_eq

section SparseSchemes

variable {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)

/-- Discrete cell measure `|κ| = ∑_{i, j} ω_i ω_j J_κ^{ij}` on a `SparseDGSEMMesh`. -/
noncomputable def sparseCellMeasure (κ : K) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j

theorem sparseCellMeasure_def (κ : K) :
    sparseCellMeasure mesh κ =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j := by rfl

theorem sparseCellMeasure_pos (κ : K) : 0 < sparseCellMeasure mesh κ := by
  rw [sparseCellMeasure_def]
  refine Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  have hwi := gllRefWeights_pos mesh.hp i
  have hwj := gllRefWeights_pos mesh.hp j
  have hj : 0 < mesh.jac κ i j :=
    lt_of_lt_of_le (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i j)
  exact mul_pos (mul_pos hwi hwj) hj

/-- Discrete cell average `⟨u⟩_κ` on a `SparseDGSEMMesh`. -/
noncomputable def sparseCellAverage (κ : K) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / sparseCellMeasure mesh κ) * U κ i j

theorem sparseCellAverage_def (κ : K) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    sparseCellAverage mesh κ U =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / sparseCellMeasure mesh κ) *
          U κ i j := by rfl

/-- Outer trace `u_h^+(x_e^k)` on a `SparseDGSEMMesh`. -/
def sparseOuterTrace (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  let (κ', e', k') := mesh.opp (κ, e, k)
  let (i', j') := edgeNode p e' k'
  U κ' i' j'

theorem sparseOuterTrace_def (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) :
    sparseOuterTrace mesh U κ e k =
      let (κ', e', k') := mesh.opp (κ, e, k)
      let (i', j') := edgeNode p e' k'
      U κ' i' j' := by rfl

/-- Sparse low-order semi-discrete spatial residual `R̂_κ^{ij}(u_h)` using
`Q̂^p = sparseStiffness p`. -/
noncomputable def sparseDgsemResidual
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) : ℝ :=
  2 * (gllRefWeights p j *
        ∑ k : Fin (p + 1), sparseStiffness p i k *
          hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) +
      gllRefWeights p i *
        ∑ k : Fin (p + 1), sparseStiffness p j k *
          hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) +
    ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      if (i, j) = edgeNode p e k then
        gllRefWeights p k * mesh.faceJac κ e k *
          (hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
      else 0

theorem sparseDgsemResidual_def
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) :
    sparseDgsemResidual mesh f hEc hIf U κ i j =
      2 * (gllRefWeights p j *
            ∑ k : Fin (p + 1), sparseStiffness p i k *
              hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) +
          gllRefWeights p i *
            ∑ k : Fin (p + 1), sparseStiffness p j k *
              hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) +
        ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          if (i, j) = edgeNode p e k then
            gllRefWeights p k * mesh.faceJac κ e k *
              (hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
                ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
          else 0 := by rfl

/-- Local spatial graph viscosity operator `V_κ^{ij}(u_h)` on a `SparseDGSEMMesh`. -/
noncomputable def sparseDgsemGraphViscosity (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) : ℝ :=
  d κ * gllRefWeights p i * gllRefWeights p j *
    ∑ k : Fin (p + 1),
      ((gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) +
        (gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k))

theorem sparseDgsemGraphViscosity_def (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) :
    sparseDgsemGraphViscosity mesh d U κ i j =
      d κ * gllRefWeights p i * gllRefWeights p j *
        ∑ k : Fin (p + 1),
          ((gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) +
            (gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) := by rfl

/-- Sparse low-order backward Euler implicit DGSEM scheme (`rk:sparse_low_order`, L1006–1009). -/
def IsSparseBackwardEulerDGSEMSolution
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt : ℝ) (d : K → ℝ)
    (UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ) : Prop :=
  ∀ κ : K, ∀ i j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * ((UNext κ i j - UPrev κ i j) / dt) +
      sparseDgsemResidual mesh f hEc hIf UNext κ i j +
      sparseDgsemGraphViscosity mesh d UNext κ i j = 0

@[simp, grind =]
theorem isSparseBackwardEulerDGSEMSolution_iff
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt : ℝ) (d : K → ℝ)
    (UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    IsSparseBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext ↔
      ∀ κ : K, ∀ i j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            ((UNext κ i j - UPrev κ i j) / dt) +
          sparseDgsemResidual mesh f hEc hIf UNext κ i j +
          sparseDgsemGraphViscosity mesh d UNext κ i j = 0 := by rfl

/-- Sparse low-order temporal operator `T̂_κ^r` using `Q̂^q = sparseStiffness q`. -/
noncomputable def sparseSpaceTimeTimeOp (q : ℕ) (uEc : ℝ → ℝ → ℝ) (dn : ℝ) (uPrev : ℝ)
    (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) : ℝ :=
  (∑ m : Fin (q + 1), 2 * sparseStiffness q r m * uEc (u r) (u m)) +
    (if r = 0 then u 0 - uPrev else 0) +
    dn * gllRefWeights q r * ∑ m : Fin (q + 1), gllRefWeights q m * (u r - u m)

theorem sparseSpaceTimeTimeOp_def (q : ℕ) (uEc : ℝ → ℝ → ℝ) (dn : ℝ) (uPrev : ℝ)
    (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    sparseSpaceTimeTimeOp q uEc dn uPrev u r =
      (∑ m : Fin (q + 1), 2 * sparseStiffness q r m * uEc (u r) (u m)) +
        (if r = 0 then u 0 - uPrev else 0) +
        dn * gllRefWeights q r * ∑ m : Fin (q + 1), gllRefWeights q m * (u r - u m) := by rfl

/-- Sparse low-order space-time implicit DGSEM scheme (`rk:sparse_low_order`, L1006–1009). -/
def IsSparseSpaceTimeDGSEMSolution (q : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ)
    (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) : Prop :=
  ∀ κ : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
    gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        sparseSpaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r +
      (gllRefWeights q r * dt / 2) *
        (sparseDgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
          sparseDgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) = 0

@[simp, grind =]
theorem isSparseSpaceTimeDGSEMSolution_iff (q : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ)
    (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) :
    IsSparseSpaceTimeDGSEMSolution mesh q f hEc hIf uEc dt dn d UPrev U ↔
      ∀ κ : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            sparseSpaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r +
          (gllRefWeights q r * dt / 2) *
            (sparseDgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
              sparseDgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) = 0 := by rfl

end SparseSchemes

end Papers.arxiv_2406_14317
