module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2406_19510.MetricSpaces
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Random Sampling Spectral Convergence on Self-Similar Fractals

Block-constant partition matrix spectral bounds and random sampling spectral convergence for
cell-averaging operators and random graph Laplacians on self-similar sets from Section 6.2 of
Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), under standard Lean axioms.

- **Block-constant partition matrices**: `cellCount`, `blockConstMatrix`, `blockLapMatrix`,
  `eigenvalues₀_sub_smul_one`, `blockConstMatrix_eigenvalues₀_bounds`,
  `blockLapMatrix_eigenvalues₀_bounds`.
- **Cell-averaging operators and random matrices (Section 6.2)**: `cellAveragingKernel`,
  `cellBasisLp`, `cellAveragingOp`, `cellAveragingLaplacianOp`, `cellAveragingOp_spectrum`,
  `cellAveragingOp_ae_eq_integral`, `cellGramMatrix`, `cellGramMatrixZeroDiag`,
  `cellUnnormGraphLapMatrix`, `cellNormGraphLapMatrix`,
  `tendsto_eigenvalues₀_cellGramMatrix_ae`, `tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae`,
  and normalization erratum witness `integral_literal_cellKernel_one_ne_one`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_19510

/-! ### 1. Block-Constant Partition Matrices and Exact Spectral Bounds -/

section BlockPartitionMatrices

open Matrix
open scoped InnerProductSpace

private abbrev clsFib {n M : ℕ} (cls : Fin n → Fin M) (a : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ cls j = a

/-- Number of sample indices assigned to partition class `a : Fin M`. -/
def cellCount {n M : ℕ} (cls : Fin n → Fin M) (a : Fin M) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ cls j = a).card
@[simp, grind =]
lemma cellCount_apply {n M : ℕ} (cls : Fin n → Fin M) (a : Fin M) :
    cellCount cls a = (Finset.univ.filter fun j : Fin n ↦ cls j = a).card := rfl

/-- Symmetric block-constant matrix with entry `α (cls i)` when `cls i = cls j`, else `0`. -/
def blockConstMatrix {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if cls i = cls j then α (cls i) else 0
@[simp, grind =]
lemma blockConstMatrix_apply {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) (i j : Fin n) :
    blockConstMatrix cls α i j = if cls i = cls j then α (cls i) else 0 := rfl
lemma isHermitian_blockConstMatrix {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) :
    (blockConstMatrix cls α).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, blockConstMatrix_apply]
  by_cases h : cls j = cls i <;> simp [h, Ne.symm]

/-- Block-diagonal graph Laplacian annihilating class-constant vectors. -/
def blockLapMatrix {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  blockConstMatrix cls α - Matrix.diagonal fun i ↦ α (cls i) * (cellCount cls (cls i) : ℝ)
@[simp, grind =]
lemma blockLapMatrix_apply {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) (i j : Fin n) :
    blockLapMatrix cls α i j = (if cls i = cls j then α (cls i) else 0) -
      if i = j then α (cls i) * (cellCount cls (cls i) : ℝ) else 0 := by
  simp [blockLapMatrix, Matrix.diagonal_apply]
lemma isHermitian_blockLapMatrix {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) :
    (blockLapMatrix cls α).IsHermitian :=
  (isHermitian_blockConstMatrix cls α).sub (Matrix.isHermitian_diagonal _)

private lemma toEuclideanLin_apply_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  change ((Matrix.toLpLin 2 2 A) v) i = _; rw [Matrix.toLpLin_apply]; rfl

/-- Shifting a real symmetric matrix by `-s • 1` shifts every sorted eigenvalue by `-s`. -/
theorem eigenvalues₀_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : ℝ) (k : Fin (Fintype.card (Fin n))) :
    (hA.sub (Matrix.isHermitian_one.smul
      (isSelfAdjoint_iff.mpr (star_trivial s)))).eigenvalues₀ k = hA.eigenvalues₀ k - s := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (hA.sub (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial s))))
  let w := hT.eigenvectorBasis finrank_euclideanSpace
  refine congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hS finrank_euclideanSpace w
    (fun _ _ hij ↦ sub_le_sub_right (hA.eigenvalues₀_antitone hij) s) fun i ↦ ?_) k
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) (w i) = w i := by
    ext j; rw [toEuclideanLin_apply_coord]; simp [Matrix.one_apply]
  have hw : Matrix.toEuclideanLin A (w i) = hA.eigenvalues₀ i • w i := by
    simpa only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, hw,
    RCLike.ofReal_real_eq_id, id_eq, sub_smul]

private lemma real_inner_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin A v, v⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, toEuclideanLin_apply_coord]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma real_inner_blockConstMatrix {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin (blockConstMatrix cls α) v, v⟫_ℝ =
      ∑ a : Fin M, α a * (∑ j ∈ clsFib cls a, v j) ^ 2 := by
  rw [real_inner_toEuclideanLin, ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [blockConstMatrix_apply, (Finset.mem_filter.mp hi).2]
  by_cases hcj : cls j = a; · simp [hcj]; ring
  · simp [hcj, Ne.symm hcj]

private def classVec {n M : ℕ} (cls : Fin n → Fin M) (a : Fin M) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ if cls i = a then 1 else 0)
private lemma classVec_apply {n M : ℕ} (cls : Fin n → Fin M) (a : Fin M) (i : Fin n) :
    classVec cls a i = if cls i = a then 1 else 0 := rfl

private lemma blockConstMatrix_rank_le {n M : ℕ} (cls : Fin n → Fin M) (α : Fin M → ℝ) :
    (blockConstMatrix cls α).rank ≤ M := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hle : LinearMap.range (Matrix.toEuclideanLin (blockConstMatrix cls α)) ≤
      Submodule.span ℝ (Set.range (classVec cls)) := by
    rintro _ ⟨v, rfl⟩
    rw [show Matrix.toEuclideanLin (blockConstMatrix cls α) v = ∑ a : Fin M,
        (α a * ∑ j ∈ clsFib cls a, v j) • classVec cls a by
      ext i; rw [toEuclideanLin_apply_coord]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        classVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [blockConstMatrix_apply]; by_cases hij : cls i = cls j <;> simp [hij, Ne.symm]]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans
    (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))

private lemma classSpan_finrank {n M : ℕ} {cls : Fin n → Fin M}
    (hpos : ∀ a : Fin M, 0 < cellCount cls a) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (classVec cls))) = M := by
  have hli : LinearIndependent ℝ (classVec cls) :=
    Fintype.linearIndependent_iff.mpr fun c hc a ↦ by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hpos a)
      simpa [classVec_apply, (Finset.mem_filter.mp hj).2] using
        congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) hc
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma euclidean_norm_sq_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma eigenvalues₀_le_of_inner_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {U : ℝ}
    (hU : ∀ v : EuclideanSpace ℝ (Fin n), ⟪Matrix.toEuclideanLin A v, v⟫_ℝ ≤ U * ‖v‖ ^ 2)
    (k : Fin (Fintype.card (Fin n))) : hA.eigenvalues₀ k ≤ U := by
  obtain ⟨V, hV_dim, hV_le⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    ).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  obtain ⟨⟨v, hv⟩, hv_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (by simpa using hv_ne)
  have hu_norm : ‖(‖v‖⁻¹) • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  exact (hV_le _ (V.smul_mem _ hv) hu_norm).trans (by simpa [hu_norm] using hU ((‖v‖⁻¹) • v))

private lemma inner_blockConst_le_diag {n M : ℕ} (cls : Fin n → Fin M) {α : Fin M → ℝ}
    (hα : ∀ a : Fin M, 0 ≤ α a) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin (blockConstMatrix cls α) v, v⟫_ℝ ≤
      ∑ i : Fin n, α (cls i) * (cellCount cls (cls i) : ℝ) * (v i) ^ 2 := by
  rw [real_inner_blockConstMatrix,
    ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [show ∑ j ∈ clsFib cls a, α (cls j) * (cellCount cls (cls j) : ℝ) * (v j) ^ 2 =
        α a * ((cellCount cls a : ℝ) * ∑ j ∈ clsFib cls a, (v j) ^ 2) by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring]
  exact mul_le_mul_of_nonneg_left (by simpa [cellCount_apply] using
    (sq_sum_le_card_mul_sum_sq (s := clsFib cls a) (f := fun j ↦ v j) : _)) (hα a)

private lemma inner_blockConst_eq_diag_of_mem_span {n M : ℕ} (cls : Fin n → Fin M)
    (α : Fin M → ℝ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Submodule.span ℝ (Set.range (classVec cls))) :
    ⟪Matrix.toEuclideanLin (blockConstMatrix cls α) u, u⟫_ℝ =
      ∑ i : Fin n, α (cls i) * (cellCount cls (cls i) : ℝ) * (u i) ^ 2 := by
  have hu_c : ∀ i j : Fin n, cls i = cls j → u i = u j := Submodule.span_induction
    (by rintro _ ⟨a, rfl⟩ i j hij; simp [classVec_apply, hij]) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ hx hy i j hij ↦ by simp [hx i j hij, hy i j hij])
    (fun _ _ _ hx i j hij ↦ by simp [hx i j hij]) hu
  rw [real_inner_blockConstMatrix,
    ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hne : (clsFib cls a).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hc : ∀ j ∈ clsFib cls a, u j = u j₀ := fun j hj ↦
      hu_c j j₀ ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hj₀).2.symm)
    have hL : ∑ j ∈ clsFib cls a, u j = (clsFib cls a).card • u j₀ := by
      rw [Finset.sum_congr rfl hc, Finset.sum_const]
    have hR : ∑ j ∈ clsFib cls a, α (cls j) * (cellCount cls (cls j) : ℝ) * (u j) ^ 2 =
        (clsFib cls a).card • (α a * (cellCount cls a : ℝ) * (u j₀) ^ 2) := by
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, hc j hj]),
        Finset.sum_const]
    change α a * (∑ j ∈ clsFib cls a, u j) ^ 2 =
      ∑ j ∈ clsFib cls a, α (cls j) * (cellCount cls (cls j) : ℝ) * (u j) ^ 2
    rw [hL, hR, nsmul_eq_mul, nsmul_eq_mul, cellCount_apply]; ring
  · have h0 : clsFib cls a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change α a * (∑ j ∈ clsFib cls a, u j) ^ 2 =
      ∑ j ∈ clsFib cls a, α (cls j) * (cellCount cls (cls j) : ℝ) * (u j) ^ 2
    rw [h0]; simp

/-- **Exact spectral bounds for block-constant partition matrices**: when every class `a : Fin M`
is nonempty and `0 ≤ α a` with `L ≤ α a * cellCount cls a ≤ U`, the top `M` sorted eigenvalues lie
in `[L, U]` and all remaining eigenvalues equal `0`. -/
theorem blockConstMatrix_eigenvalues₀_bounds {n M : ℕ} (cls : Fin n → Fin M) {α : Fin M → ℝ}
    {L U : ℝ} (hα : ∀ a : Fin M, 0 ≤ α a) (hpos : ∀ a : Fin M, 0 < cellCount cls a)
    (hL : ∀ a : Fin M, L ≤ α a * (cellCount cls a : ℝ))
    (hU : ∀ a : Fin M, α a * (cellCount cls a : ℝ) ≤ U) :
    let hA := isHermitian_blockConstMatrix cls α
    (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < M →
        L ≤ hA.eigenvalues₀ k ∧ hA.eigenvalues₀ k ≤ U) ∧
      (∀ k : Fin (Fintype.card (Fin n)), M ≤ (k : ℕ) → hA.eigenvalues₀ k = 0) := by
  intro hA
  have hpsd : (blockConstMatrix cls α).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hA, fun x ↦ by
      rw [show star x ⬝ᵥ (blockConstMatrix cls α *ᵥ x) = ⟪Matrix.toEuclideanLin
          (blockConstMatrix cls α) ((EuclideanSpace.equiv (Fin n) ℝ).symm x),
          (EuclideanSpace.equiv (Fin n) ℝ).symm x⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]; rfl,
        real_inner_blockConstMatrix]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hα a) (sq_nonneg _)⟩
  have hupper : ∀ k, hA.eigenvalues₀ k ≤ U := eigenvalues₀_le_of_inner_le hA fun v ↦
    (inner_blockConst_le_diag cls hα v).trans (by
      rw [euclidean_norm_sq_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hU (cls i)) (sq_nonneg _))
  refine ⟨fun k hk ↦ ⟨?_, hupper k⟩,
    fun k hk ↦ hpsd.eigenvalues₀_eq_zero_of_rank_le (blockConstMatrix_rank_le cls α) k hk⟩
  let V := Submodule.span ℝ (Set.range (classVec cls))
  have hV_dim : Module.finrank ℝ V = M := classSpan_finrank hpos
  obtain ⟨u, hu_mem, hu_norm, hu_le⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    ).exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace k V (by omega)
  refine le_trans ?_ hu_le; rw [inner_blockConst_eq_diag_of_mem_span cls α hu_mem]
  calc L = ∑ i : Fin n, L * (u i) ^ 2 := by
        rw [← Finset.mul_sum, ← euclidean_norm_sq_eq_sum, hu_norm, one_pow, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hL (cls i)) (sq_nonneg _)

/-- **Exact spectral bounds for block-diagonal graph Laplacians**: when every class `a : Fin M`
is nonempty and `0 ≤ α a` with `L ≤ α a * cellCount cls a ≤ U`, the top `M` sorted eigenvalues of
`blockLapMatrix cls α` equal `0`, and all remaining eigenvalues lie in `[-U, -L]`. -/
theorem blockLapMatrix_eigenvalues₀_bounds {n M : ℕ} (cls : Fin n → Fin M) {α : Fin M → ℝ}
    {L U : ℝ} (hα : ∀ a : Fin M, 0 ≤ α a) (hpos : ∀ a : Fin M, 0 < cellCount cls a)
    (hL : ∀ a : Fin M, L ≤ α a * (cellCount cls a : ℝ))
    (hU : ∀ a : Fin M, α a * (cellCount cls a : ℝ) ≤ U) :
    let hLmat := isHermitian_blockLapMatrix cls α
    (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < M → hLmat.eigenvalues₀ k = 0) ∧
      (∀ k : Fin (Fintype.card (Fin n)), M ≤ (k : ℕ) →
        -U ≤ hLmat.eigenvalues₀ k ∧ hLmat.eigenvalues₀ k ≤ -L) := by
  intro hLmat
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i ↦ α (cls i) * (cellCount cls (cls i) : ℝ)
  have hdiag : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanLin D v, v⟫_ℝ = ∑ i : Fin n, D i i * (v i) ^ 2 := fun v ↦ by
    rw [real_inner_toEuclideanLin]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [D, Matrix.diagonal_apply, sq, mul_assoc]
  have hinner_lap : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanLin (blockLapMatrix cls α) v, v⟫_ℝ =
        ⟪Matrix.toEuclideanLin (blockConstMatrix cls α) v, v⟫_ℝ -
          ∑ i : Fin n, (α (cls i) * (cellCount cls (cls i) : ℝ)) * (v i) ^ 2 := fun v ↦ by
    change ⟪Matrix.toEuclideanLin (blockConstMatrix cls α - D) v, v⟫_ℝ = _
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, hdiag]; simp [D]
  have hnonpos : ∀ v, ⟪Matrix.toEuclideanLin (blockLapMatrix cls α) v, v⟫_ℝ ≤ 0 * ‖v‖ ^ 2 :=
    fun v ↦ by rw [zero_mul, hinner_lap, sub_nonpos]; exact inner_blockConst_le_diag cls hα v
  refine ⟨fun k hk ↦ le_antisymm (eigenvalues₀_le_of_inner_le hLmat hnonpos k) ?_,
    fun k hk ↦ ⟨?_, ?_⟩⟩
  · let V := Submodule.span ℝ (Set.range (classVec cls))
    have hV_dim : Module.finrank ℝ V = M := classSpan_finrank hpos
    obtain ⟨u, hu_mem, _, hu_le⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hLmat
      ).exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
        finrank_euclideanSpace k V (by omega)
    change ⟪Matrix.toEuclideanLin (blockLapMatrix cls α) u, u⟫_ℝ ≤ _ at hu_le
    rwa [hinner_lap, inner_blockConst_eq_diag_of_mem_span cls α hu_mem, sub_self] at hu_le
  · obtain ⟨u, _, hu_norm, hu_le⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hLmat
      ).exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace k ⊤
        (by rw [finrank_top, finrank_euclideanSpace]; exact Nat.succ_le_of_lt k.isLt)
    have hH_nn : 0 ≤ ⟪Matrix.toEuclideanLin (blockConstMatrix cls α) u, u⟫_ℝ := by
      rw [real_inner_blockConstMatrix]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hα a) (sq_nonneg _)
    have hD_le : ∑ i : Fin n, (α (cls i) * (cellCount cls (cls i) : ℝ)) * (u i) ^ 2 ≤ U :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hU (cls i)) (sq_nonneg _)).trans_eq
        (by rw [← Finset.mul_sum, ← euclidean_norm_sq_eq_sum, hu_norm, one_pow, mul_one])
    have hlap := hinner_lap u; change ⟪_, u⟫_ℝ ≤ hLmat.eigenvalues₀ k at hu_le; linarith
  · have hnegD : (-D).IsHermitian := (Matrix.isHermitian_diagonal _).neg
    have hrank : (blockLapMatrix cls α - (-D)).rank ≤ M := by
      rw [show blockLapMatrix cls α - (-D) = blockConstMatrix cls α by
        change blockConstMatrix cls α - D - (-D) = _; abel]
      exact blockConstMatrix_rank_le cls α
    let i : Fin (Fintype.card (Fin n)) := ⟨(k : ℕ) - M, by omega⟩
    refine (Matrix.IsHermitian.eigenvalues₀_le_of_rank_sub_le hLmat hnegD hrank
      (show (i : ℕ) + M ≤ (k : ℕ) by dsimp [i]; omega)).trans (eigenvalues₀_le_of_inner_le hnegD
        (fun v ↦ by
          rw [map_neg, LinearMap.neg_apply, inner_neg_left, hdiag, euclidean_norm_sq_eq_sum]
          have hLle : L * ∑ j : Fin n, (v j) ^ 2 ≤ ∑ j : Fin n, D j j * (v j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa [D] using mul_le_mul_of_nonneg_right (hL (cls j)) (sq_nonneg (v j))
          linarith) i)

end BlockPartitionMatrices

/-! ### 2. Random Sampling from a Self-Similar Fractal (Section 6.2) -/

section FractalRandomSampling

open Dynamics MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal InnerProductSpace

/-- **Cellular scale bracket (Section 6.2, L910)**: for any contraction ratio `0 < r < 1` and
target scale `0 < ε ≤ 1`, there exists `m ≥ 1` such that `r ^ m ≤ ε ≤ r ^ (m - 1)`. -/
theorem exists_scale_nat_pow_le_and_le {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ r ^ m ≤ ε ∧ ε ≤ r ^ (m - 1) := by
  classical
  obtain ⟨N, hN_lt⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).2 ε hε0).exists
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at hN_lt
    linarith
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ r ^ k ≤ ε
  have hS_ne : S.Nonempty :=
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩, hN_lt.le⟩⟩
  let m : ℕ := S.min' hS_ne
  obtain ⟨hm_icc, hm_le⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm_icc
  refine ⟨m, hm1, hm_le, ?_⟩
  by_cases hm_eq1 : m = 1
  · rw [hm_eq1]; simpa using hε1
  · have hpred_not : m - 1 ∉ S := fun hp ↦ by have := Finset.min'_le S (m - 1) hp; omega
    exact le_of_not_ge fun hle ↦
      hpred_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)

private lemma measure_ifsCell_inter_eq_zero_of_ne {Sigma X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K)
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ)
    {w₁ w₂ : Word Sigma} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0 := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases w₂ with | nil => simp at hlen | cons b u₂ =>
      by_cases hab : a = b
      · subst hab
        rw [ifsCell_cons, ifsCell_cons, ← Set.image_inter (hinj a),
          hμ.measure_image_eq hπ hinj a
            (Set.inter_subset_left.trans (ifsCell_subset_of_mapsTo hπ.image_subset u₁))
            ((((isCompact_ifsCell hF_cont hK_comp u₁).inter
              (isCompact_ifsCell hF_cont hK_comp u₂)).image (hF_cont a)).isClosed.measurableSet),
          ih (Nat.succ.inj hlen) (fun h ↦ hne (congr_arg (a :: ·) h)), mul_zero]
      · have hsub : ifsCell F K (a :: u₁) ∩ ifsCell F K (b :: u₂) ⊆ F a '' K ∩ F b '' K :=
          Set.inter_subset_inter
            (ifsCell_cons .. ▸ Set.image_mono (ifsCell_subset_of_mapsTo hπ.image_subset u₁))
            (ifsCell_cons .. ▸ Set.image_mono (ifsCell_subset_of_mapsTo hπ.image_subset u₂))
        have h1 : ∀ r s : Sigma, r ≠ s → F r '' K ∩ F s '' K =
            F r '' ifsBoundary F K π ∩ F s '' ifsBoundary F K π := fun r s hrs ↦ by
          simpa [ifsCell_singleton, wordMap_singleton] using ifsCell_inter_ifsCell_eq_of_ne hπ
            hinj (w₁ := [r]) (w₂ := [s]) rfl (fun h ↦ hrs (List.cons.inj h).1)
        have hzero : μ (F a '' K ∩ F b '' K) = 0 := by
          rw [hμ.measure_eq_sum ((hK_comp.image (hF_cont a)).inter
            (hK_comp.image (hF_cont b))).isClosed.measurableSet]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsub_i : F i ⁻¹' (F a '' K ∩ F b '' K) ⊆ Kᶜ ∪ ifsBoundary F K π := fun y hy ↦ by
            by_cases hyK : y ∈ K
            · right; by_cases hia : i = a
              · subst hia; rcases (h1 i b hab ▸ hy).1 with ⟨v, hv, hfv⟩; exact hinj i hfv ▸ hv
              · have hy_ia : F i y ∈ F i '' K ∩ F a '' K := ⟨⟨y, hyK, rfl⟩, hy.1⟩
                rcases (h1 i a hia ▸ hy_ia).1 with ⟨v, hv, hfv⟩; exact hinj i hfv ▸ hv
            · exact Set.mem_union_left _ hyK
          have hi0 : μ (F i ⁻¹' (F a '' K ∩ F b '' K)) = 0 :=
            le_antisymm ((measure_mono hsub_i).trans ((measure_union_le _ _).trans
              (by rw [hμ.measure_compl, hμ.measure_boundary, add_zero]))) bot_le
          rw [hi0, mul_zero]
        exact le_antisymm ((measure_mono hsub).trans hzero.le) bot_le

section CellMatricesDefs
variable {Sigma X : Type*} [Fintype Sigma] {n : ℕ} (F : Sigma → X → X) (K : Set X) (m : ℕ)

/-- Symmetric `m`-cell averaging kernel `h_m(x, y) = N^m ∑_{|w|=m} 1_{C_w}(x) 1_{C_w}(y)`. -/
def cellAveragingKernel (x y : X) : ℝ := ((Fintype.card Sigma : ℝ) ^ m) *
  ∑ w ∈ wordsOfLengthFinset Sigma m,
    (ifsCell F K w).indicator (1 : X → ℝ) x * (ifsCell F K w).indicator (1 : X → ℝ) y
@[simp, grind =]
lemma cellAveragingKernel_apply (x y : X) : cellAveragingKernel F K m x y =
    ((Fintype.card Sigma : ℝ) ^ m) * ∑ w ∈ wordsOfLengthFinset Sigma m,
      (ifsCell F K w).indicator (1 : X → ℝ) x * (ifsCell F K w).indicator (1 : X → ℝ) y := rfl
lemma cellAveragingKernel_symm (x y : X) :
    cellAveragingKernel F K m x y = cellAveragingKernel F K m y x := by
  simp only [cellAveragingKernel_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Empirical Gram matrix `(H_n)_{i,j} = n⁻¹ h_m(S i, S j)` of the `m`-cell averaging kernel. -/
def cellGramMatrix (S : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (n : ℝ)⁻¹ * cellAveragingKernel F K m (S i) (S j)
@[simp, grind =]
lemma cellGramMatrix_apply (S : Fin n → X) (i j : Fin n) :
    cellGramMatrix F K m S i j = (n : ℝ)⁻¹ * cellAveragingKernel F K m (S i) (S j) := rfl
lemma isHermitian_cellGramMatrix (S : Fin n → X) : (cellGramMatrix F K m S).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, cellGramMatrix_apply, cellAveragingKernel_symm]

/-- Diagonal-deleted empirical Koltchinskii–Giné matrix `H_n⁰`. -/
def cellGramMatrixZeroDiag (S : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (n : ℝ)⁻¹ * cellAveragingKernel F K m (S i) (S j)
@[simp, grind =]
lemma cellGramMatrixZeroDiag_apply (S : Fin n → X) (i j : Fin n) :
    cellGramMatrixZeroDiag F K m S i j =
      if i = j then 0 else (n : ℝ)⁻¹ * cellAveragingKernel F K m (S i) (S j) := rfl
lemma isHermitian_cellGramMatrixZeroDiag (S : Fin n → X) :
    (cellGramMatrixZeroDiag F K m S).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, cellGramMatrixZeroDiag_apply]
  by_cases hij : j = i; · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, cellAveragingKernel_symm]

/-- Rescaled unnormalized cell random graph Laplacian `N^m L_n` on `S : Fin n → X`. -/
def cellUnnormGraphLapMatrix (S : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  cellGramMatrix F K m S -
    Matrix.diagonal fun i ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, cellAveragingKernel F K m (S i) (S k)
lemma isHermitian_cellUnnormGraphLapMatrix (S : Fin n → X) :
    (cellUnnormGraphLapMatrix F K m S).IsHermitian :=
  (isHermitian_cellGramMatrix F K m S).sub (Matrix.isHermitian_diagonal _)

/-- Negative rescaled unnormalized cell graph Laplacian equals `abstractGraphLaplacian` with
edge weights `n⁻¹ h_m(S i, S j)`. -/
theorem neg_cellUnnormGraphLapMatrix_eq_abstractGraphLaplacian (S : Fin n → X) :
    -cellUnnormGraphLapMatrix F K m S =
      abstractGraphLaplacian
        (fun i j ↦ (n : ℝ)⁻¹ * cellAveragingKernel F K m (S i) (S j)) := by
  ext i j
  simp only [Matrix.neg_apply, cellUnnormGraphLapMatrix, Matrix.sub_apply, cellGramMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [abstractGraphLaplacian_apply_diag]
    simp only [↓reduceIte, neg_sub]
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ cellAveragingKernel F K m (S i) (S k))
      (Finset.mem_univ i), mul_add, Finset.mul_sum]
    ring
  · rw [abstractGraphLaplacian_apply_offDiag _ hij]
    simp [hij]

/-- Normalized cell random graph Laplacian `L_{ε,n}` on sample points `S : Fin n → X`. -/
def cellNormGraphLapMatrix (S : Fin n → X) : Matrix (Fin n) (Fin n) ℝ := by
  classical exact Matrix.of (fun i j ↦ (∑ w ∈ wordsOfLengthFinset Sigma m,
    (((Finset.univ.filter fun k : Fin n ↦ S k ∈ ifsCell F K w).card : ℝ)⁻¹ *
      ((ifsCell F K w).indicator (1 : X → ℝ) (S i) *
        (ifsCell F K w).indicator (1 : X → ℝ) (S j)))) - if i = j then 1 else 0)
lemma isHermitian_cellNormGraphLapMatrix (S : Fin n → X) :
    (cellNormGraphLapMatrix F K m S).IsHermitian := by
  classical
  ext i j; simp only [conjTranspose_apply, star_trivial, cellNormGraphLapMatrix, Matrix.of_apply]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm ((ifsCell F K w).indicator 1 (S j))]
  · by_cases hij : j = i; · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]

/-- Under unique cell membership for each sample point, `-cellNormGraphLapMatrix` equals
`abstractGraphLaplacian` with normalized cell co-membership edge weights. -/
theorem neg_cellNormGraphLapMatrix_eq_abstractGraphLaplacian (S : Fin n → X)
    (huniq : ∀ i : Fin n, ∃! w ∈ wordsOfLengthFinset Sigma m, S i ∈ ifsCell F K w) :
    -cellNormGraphLapMatrix F K m S =
      abstractGraphLaplacian (fun i j ↦ ∑ w ∈ wordsOfLengthFinset Sigma m,
        ((∑ k : Fin n, (ifsCell F K w).indicator (1 : X → ℝ) (S k))⁻¹ *
          ((ifsCell F K w).indicator (1 : X → ℝ) (S i) *
            (ifsCell F K w).indicator (1 : X → ℝ) (S j)))) := by
  classical
  let wMat : Fin n → Fin n → ℝ := fun i j ↦ ∑ w ∈ wordsOfLengthFinset Sigma m,
    ((∑ k : Fin n, (ifsCell F K w).indicator (1 : X → ℝ) (S k))⁻¹ *
      ((ifsCell F K w).indicator (1 : X → ℝ) (S i) *
        (ifsCell F K w).indicator (1 : X → ℝ) (S j)))
  have hsum_card : ∀ w : Word Sigma,
      (∑ k : Fin n, (ifsCell F K w).indicator (1 : X → ℝ) (S k)) =
        ((Finset.univ.filter fun k : Fin n ↦ S k ∈ ifsCell F K w).card : ℝ) := fun w ↦ by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ by by_cases hl : S l ∈ ifsCell F K w <;> simp [hl]
  have hrow_sum : ∀ i : Fin n, ∑ l : Fin n, wMat i l = 1 := fun i ↦ by
    obtain ⟨w₀, ⟨hw₀_mem, hSi_w₀⟩, hw₀_uniq⟩ := huniq i
    have hwMat_i : ∀ l : Fin n, wMat i l =
        (∑ k : Fin n, (ifsCell F K w₀).indicator (1 : X → ℝ) (S k))⁻¹ *
          (ifsCell F K w₀).indicator (1 : X → ℝ) (S l) := fun l ↦ by
      dsimp only [wMat]
      rw [Finset.sum_eq_single w₀ (fun w hw hne ↦ by
        simp [show S i ∉ ifsCell F K w from fun hm ↦ hne (hw₀_uniq w ⟨hw, hm⟩)])
        (fun hnot ↦ (hnot hw₀_mem).elim)]
      simp [hSi_w₀]
    simp_rw [hwMat_i, ← Finset.mul_sum]
    have hcard_pos : 0 < (Finset.univ.filter fun k : Fin n ↦ S k ∈ ifsCell F K w₀).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSi_w₀⟩⟩
    have hsum_ne : (∑ k : Fin n, (ifsCell F K w₀).indicator (1 : X → ℝ) (S k)) ≠ 0 := by
      rw [hsum_card]; exact Nat.cast_ne_zero.mpr hcard_pos.ne'
    rw [inv_mul_cancel₀ hsum_ne]
  ext i j
  have hcell_eq : cellNormGraphLapMatrix F K m S i j = wMat i j - if i = j then 1 else 0 := by
    dsimp [cellNormGraphLapMatrix, wMat]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hsum_card]
  rw [Matrix.neg_apply, hcell_eq]
  change -(wMat i j - if i = j then 1 else 0) = abstractGraphLaplacian wMat i j
  by_cases hij : i = j
  · subst hij
    rw [abstractGraphLaplacian_apply_diag]
    simp only [↓reduceIte, neg_sub]
    have hs := hrow_sum i
    rw [← Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ wMat i l) (Finset.mem_univ i)] at hs
    linarith
  · rw [abstractGraphLaplacian_apply_offDiag _ hij]
    simp [hij]
end CellMatricesDefs

section ContinuumCellOps
variable {Sigma X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [Fintype Sigma] {F : Sigma → X → X} {K : Set X} {μ : Measure X}

/-- Normalized `L²(μ)` basis function `e_w = N^{m/2} 1_{C_w}` for an `m`-cell `C_w`. -/
def cellBasisLp [IsProbabilityMeasure μ] (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (m : ℕ) (w : wordsOfLengthFinset Sigma m) : Lp ℝ 2 μ :=
  ((Fintype.card Sigma : ℝ) ^ ((m : ℝ) / 2)) •
    indicatorConstLp 2 (isCompact_ifsCell hF_cont hK_comp w.1).isClosed.measurableSet
      (measure_ne_top μ _) (1 : ℝ)

private lemma card_rpow_half_sq (N m : ℕ) : ((N : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (N : ℝ) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
    show ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- The `N^m` cell indicator functions `cellBasisLp` form an orthonormal family in `L²(μ)`
for any probability measure giving uniform cell weights and zero overlap measure. -/
theorem orthonormal_cellBasisLp_of_disjointCells [Nonempty Sigma]
    (hprob : IsProbabilityMeasure μ) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (_hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    (m : ℕ) : Orthonormal ℝ (cellBasisLp (μ := μ) hF_cont hK_comp m) := by
  classical
  have hN_pos : (0 : ℝ) < Fintype.card Sigma := Nat.cast_pos.mpr Fintype.card_pos
  rw [orthonormal_iff_ite]; intro w₁ w₂
  rw [cellBasisLp, cellBasisLp, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases h12 : w₁ = w₂
  · subst h12; have hm := hcell w₁.1; rw [mem_wordsOfLengthFinset_iff.mp w₁.2] at hm
    simp only [↓reduceIte, Set.inter_self, hm, inv_pow]
    rw [← mul_assoc, ← sq, card_rpow_half_sq, mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne')]
  · have hz := hdisj w₁.1 w₂.1
      ((mem_wordsOfLengthFinset_iff.mp w₁.2).trans (mem_wordsOfLengthFinset_iff.mp w₂.2).symm)
      (fun h ↦ h12 (Subtype.ext h))
    simp [h12, Measure.real, hz]

/-- The `N^m` cell indicator functions `cellBasisLp` form an orthonormal family in `L²(μ)`. -/
theorem orthonormal_cellBasisLp [IsProbabilityMeasure μ] [Nonempty Sigma] {π : (ℕ → Sigma) → X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (hπ : IsCodingMap F K π)
    (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    (m : ℕ) : Orthonormal ℝ (cellBasisLp (μ := μ) hF_cont hK_comp m) :=
  orthonormal_cellBasisLp_of_disjointCells hμ.isProbabilityMeasure hF_cont hK_comp hμ.measure_compl
    (hμ.measureReal_ifsCell_of_uniform hF_cont hK_comp hπ hinj (fun _ ↦ rfl))
    (fun _ _ hlen hne ↦ measure_ifsCell_inter_eq_zero_of_ne hF_cont hK_comp hπ hinj hμ hlen hne)
    m

/-- Continuum `m`-cell averaging operator `P_m = L_ε + I` on `L²(μ)`. -/
def cellAveragingOp [IsProbabilityMeasure μ] (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (m : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ w : wordsOfLengthFinset Sigma m,
    ContinuousLinearMap.smulRight (innerSL ℝ (cellBasisLp (μ := μ) hF_cont hK_comp m w))
      (cellBasisLp (μ := μ) hF_cont hK_comp m w)
lemma cellAveragingOp_apply [IsProbabilityMeasure μ] (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (m : ℕ) (f : Lp ℝ 2 μ) :
    cellAveragingOp (μ := μ) hF_cont hK_comp m f = ∑ w : wordsOfLengthFinset Sigma m,
      ⟪cellBasisLp (μ := μ) hF_cont hK_comp m w, f⟫_ℝ •
        cellBasisLp (μ := μ) hF_cont hK_comp m w := by simp [cellAveragingOp]

/-- Continuum `m`-cell averaging Laplacian `L_ε = P_m - I` on `L²(μ)`. -/
def cellAveragingLaplacianOp [IsProbabilityMeasure μ] (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (m : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  cellAveragingOp (μ := μ) hF_cont hK_comp m - ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)

/-- Exact spectrum of `cellAveragingOp` and `cellAveragingLaplacianOp` on `L²(μ)` for any
probability measure with uniform cell weights and zero cell overlap measure. -/
theorem cellAveragingOp_spectrum_of_disjointCells [Nonempty Sigma]
    (hprob : IsProbabilityMeasure μ) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    (m : ℕ) :
    (∀ w : wordsOfLengthFinset Sigma m,
        cellAveragingOp (μ := μ) hF_cont hK_comp m (cellBasisLp (μ := μ) hF_cont hK_comp m w) =
          cellBasisLp (μ := μ) hF_cont hK_comp m w ∧
        cellAveragingLaplacianOp (μ := μ) hF_cont hK_comp m
          (cellBasisLp (μ := μ) hF_cont hK_comp m w) = 0) ∧
      (∀ u ∈ (Submodule.span ℝ (Set.range (cellBasisLp (μ := μ) hF_cont hK_comp m)))ᗮ,
        cellAveragingOp (μ := μ) hF_cont hK_comp m u = 0 ∧
        cellAveragingLaplacianOp (μ := μ) hF_cont hK_comp m u = -u) := by
  classical
  have ho := orthonormal_iff_ite.mp
    (orthonormal_cellBasisLp_of_disjointCells hprob hF_cont hK_comp hcompl hcell hdisj m)
  refine ⟨fun w ↦ ?_, fun u hu ↦ ?_⟩
  · have hP : cellAveragingOp (μ := μ) hF_cont hK_comp m (cellBasisLp hF_cont hK_comp m w) =
        cellBasisLp hF_cont hK_comp m w := by
      rw [cellAveragingOp_apply, Finset.sum_eq_single w
        (fun w' _ hne ↦ by rw [ho w' w]; simp [hne]) (fun hw ↦ (hw (Finset.mem_univ w)).elim),
        ho w w]; simp
    exact ⟨hP, by simp [cellAveragingLaplacianOp, hP]⟩
  · have hP : cellAveragingOp (μ := μ) hF_cont hK_comp m u = 0 := by
      rw [cellAveragingOp_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [(Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span ⟨w, rfl⟩), zero_smul]
    exact ⟨hP, by simp [cellAveragingLaplacianOp, hP]⟩

/-- Exact spectrum of `cellAveragingOp` and `cellAveragingLaplacianOp` on `L²(μ)`. -/
theorem cellAveragingOp_spectrum [IsProbabilityMeasure μ] [Nonempty Sigma] {π : (ℕ → Sigma) → X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (hπ : IsCodingMap F K π)
    (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    (m : ℕ) :
    (∀ w : wordsOfLengthFinset Sigma m,
        cellAveragingOp (μ := μ) hF_cont hK_comp m (cellBasisLp (μ := μ) hF_cont hK_comp m w) =
          cellBasisLp (μ := μ) hF_cont hK_comp m w ∧
        cellAveragingLaplacianOp (μ := μ) hF_cont hK_comp m
          (cellBasisLp (μ := μ) hF_cont hK_comp m w) = 0) ∧
      (∀ u ∈ (Submodule.span ℝ (Set.range (cellBasisLp (μ := μ) hF_cont hK_comp m)))ᗮ,
        cellAveragingOp (μ := μ) hF_cont hK_comp m u = 0 ∧
        cellAveragingLaplacianOp (μ := μ) hF_cont hK_comp m u = -u) :=
  cellAveragingOp_spectrum_of_disjointCells hμ.isProbabilityMeasure hF_cont hK_comp hμ.measure_compl
    (hμ.measureReal_ifsCell_of_uniform hF_cont hK_comp hπ hinj (fun _ ↦ rfl))
    (fun _ _ hlen hne ↦ measure_ifsCell_inter_eq_zero_of_ne hF_cont hK_comp hπ hinj hμ hlen hne)
    m

/-- Almost-everywhere integral representation of `cellAveragingOp` via `cellAveragingKernel`. -/
theorem cellAveragingOp_ae_eq_integral [IsProbabilityMeasure μ]
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (m : ℕ) (f : Lp ℝ 2 μ) :
    (cellAveragingOp (μ := μ) hF_cont hK_comp m f : X → ℝ) =ᵐ[μ]
      fun x ↦ ∫ y, cellAveragingKernel F K m x y * f y ∂μ := by
  classical
  have hf_int : Integrable f μ := (Lp.memLp f).integrable one_le_two
  let c : ℝ := (Fintype.card Sigma : ℝ) ^ ((m : ℝ) / 2)
  let e : wordsOfLengthFinset Sigma m → Lp ℝ 2 μ := cellBasisLp (μ := μ) hF_cont hK_comp m
  have hsum_ae : ∀ s : Finset (wordsOfLengthFinset Sigma m),
      ((∑ w ∈ s, ⟪e w, f⟫_ℝ • e w : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ ∑ w ∈ s, ⟪e w, f⟫_ℝ * (e w : X → ℝ) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x _; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; filter_upwards [Lp.coeFn_add (⟪e a, f⟫_ℝ • e a) _,
        Lp.coeFn_smul ⟪e a, f⟫_ℝ (e a), ih] with x h1 h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, h3, Finset.sum_insert ha]
  have hall_ae : ∀ᵐ x ∂μ, ∀ w : wordsOfLengthFinset Sigma m,
      (e w : X → ℝ) x = c * (ifsCell F K w.1).indicator (1 : X → ℝ) x :=
    ae_all_iff.mpr fun w ↦ by
      have hm := (isCompact_ifsCell hF_cont hK_comp w.1).isClosed.measurableSet
      filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hm (measure_ne_top μ _) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := measure_ne_top μ _) (c := (1 : ℝ))]
        with x hsmul hind
      change ((c • indicatorConstLp 2 _ _ (1 : ℝ) : Lp ℝ 2 μ) : X → ℝ) x = _
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hind]; rfl
  rw [cellAveragingOp_apply]; filter_upwards [hsum_ae Finset.univ, hall_ae] with x hsum hbasis
  rw [hsum]; simp_rw [cellAveragingKernel_apply, mul_assoc, integral_const_mul, Finset.sum_mul]
  rw [integral_finsetSum _ (fun w _ ↦ by
      rw [show (fun y ↦ ((ifsCell F K w).indicator (1 : X → ℝ) x *
            (ifsCell F K w).indicator (1 : X → ℝ) y) * f y) = fun y ↦
          (ifsCell F K w).indicator (1 : X → ℝ) x * (ifsCell F K w).indicator (fun z ↦ f z) y from
        funext fun y ↦ by by_cases hy : y ∈ ifsCell F K w <;> simp [hy]]
      exact (hf_int.indicator (isCompact_ifsCell hF_cont hK_comp w).isClosed.measurableSet
        ).const_mul _),
    Finset.mul_sum, ← Finset.sum_coe_sort (wordsOfLengthFinset Sigma m)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hm := (isCompact_ifsCell hF_cont hK_comp w.1).isClosed.measurableSet
  have hinner : ⟪e w, f⟫_ℝ = c * ∫ y in ifsCell F K w.1, f y ∂μ := by
    rw [show e w = cellBasisLp (μ := μ) hF_cont hK_comp m w from rfl, cellBasisLp,
      inner_smul_left, starRingEnd_apply, star_trivial,
      L2.inner_indicatorConstLp_one hm (measure_ne_top μ _) f]
  have hint : ∫ y, (ifsCell F K w.1).indicator (1 : X → ℝ) x *
        (ifsCell F K w.1).indicator (1 : X → ℝ) y * f y ∂μ =
      (ifsCell F K w.1).indicator (1 : X → ℝ) x * ∫ y in ifsCell F K w.1, f y ∂μ := by
    simp_rw [mul_assoc, integral_const_mul]; congr 1; rw [← integral_indicator hm]
    congr 1; ext y; by_cases hy : y ∈ ifsCell F K w.1 <;> simp [hy]
  rw [hinner, hbasis w, hint, show c * (∫ y in ifsCell F K w.1, f y ∂μ) *
      (c * (ifsCell F K w.1).indicator 1 x) =
    c ^ 2 * ((ifsCell F K w.1).indicator 1 x * ∫ y in ifsCell F K w.1, f y ∂μ) by ring]
  dsimp [c]; rw [card_rpow_half_sq]
end ContinuumCellOps

/-- **Erratum witness for cell kernel normalization**: with a factor `N^{-m}`, integrating `1`
against `N^{-m} 1_{C_w}(y)` yields `N^{-2m} ≠ 1` whenever `2 ≤ N` and `1 ≤ m`, whereas
`N^m 1_{C_w}(y)` integrates to `1`. -/
theorem integral_literal_cellKernel_one_ne_one {Sigma X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K)
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    {m : ℕ} (hcard : 2 ≤ Fintype.card Sigma) (hm : 1 ≤ m)
    {w : Word Sigma} (hw : w.length = m) :
    (∫ y, ((Fintype.card Sigma : ℝ)⁻¹ ^ m) * (ifsCell F K w).indicator (1 : X → ℝ) y ∂μ =
        ((Fintype.card Sigma : ℝ)⁻¹) ^ (2 * m) ∧
      ∫ y, ((Fintype.card Sigma : ℝ)⁻¹ ^ m) * (ifsCell F K w).indicator (1 : X → ℝ) y ∂μ ≠ 1) ∧
      ∫ y, ((Fintype.card Sigma : ℝ) ^ m) * (ifsCell F K w).indicator (1 : X → ℝ) y ∂μ = 1 := by
  have hmeas := (isCompact_ifsCell hF_cont hK_comp w).isClosed.measurableSet
  have hcell : μ.real (ifsCell F K w) = ((Fintype.card Sigma : ℝ)⁻¹) ^ m := by
    simpa [hw] using hμ.measureReal_ifsCell_of_uniform hF_cont hK_comp hπ hinj (fun _ ↦ rfl) w
  have hN_pos : (0 : ℝ) < Fintype.card Sigma := by exact_mod_cast (by omega : 0 < _)
  have hN_gt : (1 : ℝ) < Fintype.card Sigma := by exact_mod_cast (by omega : 1 < _)
  have hlit : ∫ y, ((Fintype.card Sigma : ℝ)⁻¹ ^ m) * (ifsCell F K w).indicator (1 : X → ℝ) y ∂μ =
      ((Fintype.card Sigma : ℝ)⁻¹) ^ (2 * m) := by
    rw [integral_const_mul, integral_indicator_one hmeas, hcell, ← pow_add, two_mul]
  have hlt : ((Fintype.card Sigma : ℝ)⁻¹) ^ (2 * m) < 1 := pow_lt_one₀
    (inv_nonneg.mpr hN_pos.le) ((inv_lt_one_iff₀).mpr (Or.inr hN_gt)) (by omega)
  exact ⟨⟨hlit, hlit.symm ▸ hlt.ne⟩, by
    rw [integral_const_mul, integral_indicator_one hmeas, hcell, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne')]⟩

private lemma cellMatrices_eigenvalues₀_of_close {Sigma X : Type*} [Fintype Sigma]
    [Nonempty Sigma] {F : Sigma → X → X} {K : Set X} (m n : ℕ) (S : Fin n → X) {δ : ℝ}
    (hδ_lt : δ < 1) (huniq : ∀ j : Fin n, ∃! w ∈ wordsOfLengthFinset Sigma m, S j ∈ ifsCell F K w)
    (hclose : ∀ w ∈ wordsOfLengthFinset Sigma m, |((Fintype.card Sigma ^ m : ℕ) : ℝ) *
      ((∑ j : Fin n, (ifsCell F K w).indicator (1 : X → ℝ) (S j)) / (n : ℝ)) - 1| < δ) :
    let M : ℕ := Fintype.card Sigma ^ m
    let hH := isHermitian_cellGramMatrix F K m S
    let hH0 := isHermitian_cellGramMatrixZeroDiag F K m S
    let hLu := isHermitian_cellUnnormGraphLapMatrix F K m S
    let hLn := isHermitian_cellNormGraphLapMatrix F K m S
    (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < M → |hH.eigenvalues₀ k - 1| ≤ δ ∧
      hH0.eigenvalues₀ k = hH.eigenvalues₀ k - (n : ℝ)⁻¹ * (M : ℝ) ∧
      hLu.eigenvalues₀ k = 0 ∧ hLn.eigenvalues₀ k = 0) ∧
    (∀ k : Fin (Fintype.card (Fin n)), M ≤ (k : ℕ) → hH.eigenvalues₀ k = 0 ∧
      hH0.eigenvalues₀ k = -((n : ℝ)⁻¹ * (M : ℝ)) ∧ |hLu.eigenvalues₀ k - (-1)| ≤ δ ∧
      hLn.eigenvalues₀ k = -1) := by
  classical
  intro M hH hH0 hLu hLn
  let W := wordsOfLengthFinset Sigma m; let C := ifsCell F K
  let eWord : Fin M ≃ W :=
    (Fintype.equivFinOfCardEq (by simp [M, W, card_wordsOfLengthFinset])).symm
  choose wOf hwOf_mem hwOf_uniq using huniq
  let cls : Fin n → Fin M := fun j ↦ eWord.symm ⟨wOf j, (hwOf_mem j).1⟩
  have hmem_iff : ∀ j a, S j ∈ C (eWord a).1 ↔ cls j = a := fun j a ↦
    ⟨fun hj ↦ by
      have hs : (eWord a : W) = ⟨wOf j, (hwOf_mem j).1⟩ :=
        Subtype.ext (hwOf_uniq j (eWord a).1 ⟨(eWord a).2, hj⟩)
      dsimp [cls]; rw [← hs, Equiv.symm_apply_apply],
     fun hca ↦ by
      rw [show eWord a = ⟨wOf j, (hwOf_mem j).1⟩ by simpa [cls] using congrArg eWord hca.symm]
      exact (hwOf_mem j).2⟩
  have hcount_eq : ∀ a : Fin M, (cellCount cls a : ℝ) =
      ∑ j : Fin n, (C (eWord a).1).indicator (1 : X → ℝ) (S j) := fun a ↦ by
    rw [cellCount_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hja : cls j = a; · simp [hja, (hmem_iff j a).mpr hja]
      · simp [hja, show S j ∉ C (eWord a).1 from fun h ↦ hja ((hmem_iff j a).mp h)]
  have hsum_ind : ∀ (g : Word Sigma → ℝ) (i j : Fin n), ∑ w ∈ W,
      g w * ((C w).indicator (1 : X → ℝ) (S i) * (C w).indicator 1 (S j)) =
      if cls i = cls j then g (eWord (cls i)).1 else 0 := fun g i j ↦ by
    rw [← Finset.sum_coe_sort W, ← Equiv.sum_comp eWord, Finset.sum_eq_single (cls i)
      (fun a _ ha ↦ by simp [show S i ∉ C (eWord a).1 from fun h ↦ ha ((hmem_iff i a).mp h).symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hi := (hmem_iff i (cls i)).mpr rfl
    by_cases hij : cls i = cls j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim]; simp [hi, (hmem_iff j (cls i)).mpr hij.symm]
    · simp [hij, hi, show S j ∉ C (eWord (cls i)).1 from
        fun h ↦ hij ((hmem_iff j (cls i)).mp h).symm]
  have hkern_eq : ∀ i j : Fin n,
      cellAveragingKernel F K m (S i) (S j) = if cls i = cls j then (M : ℝ) else 0 := fun i j ↦ by
    have h1 := hsum_ind (fun _ ↦ 1) i j; simp only [one_mul] at h1
    rw [cellAveragingKernel_apply, h1]; dsimp [M]; rw [Nat.cast_pow]; split_ifs <;> ring
  let α₀ : Fin M → ℝ := fun _ ↦ (n : ℝ)⁻¹ * (M : ℝ)
  let α₁ : Fin M → ℝ := fun a ↦ (cellCount cls a : ℝ)⁻¹
  have hfreq : ∀ a : Fin M, 1 - δ ≤ α₀ a * (cellCount cls a : ℝ) ∧
      α₀ a * (cellCount cls a : ℝ) ≤ 1 + δ := fun a ↦ by
    have ha := hclose (eWord a).1 (eWord a).2; rw [← hcount_eq a] at ha
    rw [show (M : ℝ) * ((cellCount cls a : ℝ) / (n : ℝ)) = α₀ a * (cellCount cls a : ℝ) by
      dsimp [α₀]; ring, abs_lt] at ha; exact ⟨by linarith, by linarith⟩
  have hpos : ∀ a : Fin M, 0 < cellCount cls a := fun a ↦ by
    have hp : (0 : ℝ) < α₀ a * (cellCount cls a : ℝ) := by linarith [(hfreq a).1]
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero,
      mul_zero] at hp; exact lt_irrefl _ hp
  have hH_eq : cellGramMatrix F K m S = blockConstMatrix cls α₀ := by
    ext i j; rw [cellGramMatrix_apply, hkern_eq,
      blockConstMatrix_apply]; dsimp [α₀]; split_ifs <;> ring
  have hH0_eq : cellGramMatrixZeroDiag F K m S =
      cellGramMatrix F K m S - ((n : ℝ)⁻¹ * (M : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp only [cellGramMatrixZeroDiag_apply, Matrix.sub_apply, cellGramMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hkern_eq]
    by_cases hij : i = j <;> simp [hij]
  have hLu_eq : cellUnnormGraphLapMatrix F K m S = blockLapMatrix cls α₀ := by
    ext i j; simp only [cellUnnormGraphLapMatrix, Matrix.sub_apply, cellGramMatrix_apply,
      Matrix.diagonal_apply, blockLapMatrix_apply, hkern_eq]; dsimp [α₀]
    congr 1; · split_ifs <;> ring
    · by_cases hij : i = j
      · subst hij
        have hs : ∑ k : Fin n, (if cls i = cls k then (M : ℝ) else 0) =
            (M : ℝ) * (cellCount cls (cls i) : ℝ) := by
          rw [cellCount_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
            Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : cls k = cls i <;> simp [h, Ne.symm]
        simp [hs]; ring
      · simp [hij]
  have hLn_eq : cellNormGraphLapMatrix F K m S = blockLapMatrix cls α₁ := by
    ext i j; simp only [cellNormGraphLapMatrix, Matrix.of_apply, blockLapMatrix_apply]; congr 1
    · rw [hsum_ind, show (Finset.univ.filter fun k : Fin n ↦ S k ∈ C (eWord (cls i)).1) =
        Finset.univ.filter fun k : Fin n ↦ cls k = cls i by ext k; simp [hmem_iff]]
      simp [α₁, cellCount_apply]
    · by_cases hij : i = j <;> simp [hij, α₁]
  have hbH := blockConstMatrix_eigenvalues₀_bounds cls (fun _ ↦ by dsimp [α₀]; positivity) hpos
    (fun a ↦ (hfreq a).1) (fun a ↦ (hfreq a).2)
  have hbLu := blockLapMatrix_eigenvalues₀_bounds cls (fun _ ↦ by dsimp [α₀]; positivity) hpos
    (fun a ↦ (hfreq a).1) (fun a ↦ (hfreq a).2)
  have hbLn := blockLapMatrix_eigenvalues₀_bounds cls (α := α₁) (L := 1) (U := 1)
    (fun a ↦ by dsimp [α₁]; positivity) hpos
    (fun a ↦ (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hpos a).ne')).symm.le)
    (fun a ↦ (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hpos a).ne')).le)
  have hH_e : ∀ k, hH.eigenvalues₀ k = (isHermitian_blockConstMatrix cls α₀).eigenvalues₀ k :=
    fun _ ↦ by congr!
  have hH0_e : ∀ k, hH0.eigenvalues₀ k = hH.eigenvalues₀ k - (n : ℝ)⁻¹ * (M : ℝ) := fun k ↦
    (show hH0.eigenvalues₀ k = (hH.sub (Matrix.isHermitian_one.smul
      (isSelfAdjoint_iff.mpr (star_trivial _)))).eigenvalues₀ k by congr!).trans
      (eigenvalues₀_sub_smul_one hH _ k)
  have hLu_e : ∀ k, hLu.eigenvalues₀ k = (isHermitian_blockLapMatrix cls α₀).eigenvalues₀ k :=
    fun _ ↦ by congr!
  have hLn_e : ∀ k, hLn.eigenvalues₀ k = (isHermitian_blockLapMatrix cls α₁).eigenvalues₀ k :=
    fun _ ↦ by congr!
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hbH.1 k hk; rw [← hH_e k] at hlo hhi
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hH0_e k,
      (hLu_e k).trans (hbLu.1 k hk), (hLn_e k).trans (hbLn.1 k hk)⟩
  · have hz : hH.eigenvalues₀ k = 0 := (hH_e k).trans (hbH.2 k hk)
    obtain ⟨hlo, hhi⟩ := hbLu.2 k hk; rw [← hLu_e k] at hlo hhi
    obtain ⟨hlo', hhi'⟩ := hbLn.2 k hk; rw [← hLn_e k] at hlo' hhi'
    exact ⟨hz, by rw [hH0_e k, hz, zero_sub], abs_le.mpr ⟨by linarith, by linarith⟩,
      le_antisymm hhi' hlo'⟩

section RandomMatrixConvergence
variable {Sigma X Ω : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] [Fintype Sigma] [Nonempty Sigma]
  {F : Sigma → X → X} {K : Set X} {μ : Measure X} {P : Measure Ω} {Y : ℕ → Ω → X}

private lemma ae_unique_cell_and_freq (hprob : IsProbabilityMeasure μ)
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (_hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    (hindep : iIndepFun Y P) (hY_law : ∀ j : ℕ, HasLaw (Y j) μ P) (m : ℕ) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, ∃! w ∈ wordsOfLengthFinset Sigma m, Y j ω ∈ ifsCell F K w) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ w ∈ wordsOfLengthFinset Sigma m,
        |((Fintype.card Sigma ^ m : ℕ) : ℝ) * ((∑ j : Fin n,
          (ifsCell F K w).indicator (1 : X → ℝ) (Y j.1 ω)) / (n : ℝ)) - 1| < δ := by
  let _ := hprob; let W := wordsOfLengthFinset Sigma m; let C := ifsCell F K
  have hN_pos : (0 : ℝ) < Fintype.card Sigma := Nat.cast_pos.mpr Fintype.card_pos
  let B : Set X := ⋃ w₁ ∈ W, ⋃ w₂ ∈ W, ⋃ (_ : w₁ ≠ w₂), C w₁ ∩ C w₂
  have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion _ fun w₁ _ ↦
    Finset.measurableSet_biUnion _ fun w₂ _ ↦ MeasurableSet.iUnion fun _ ↦
      ((isCompact_ifsCell hF_cont hK_comp w₁).inter
        (isCompact_ifsCell hF_cont hK_comp w₂)).isClosed.measurableSet
  have hB_zero : μ B = 0 :=
    le_antisymm ((measure_biUnion_finset_le _ _).trans (Finset.sum_eq_zero fun w₁ hw₁ ↦
      le_antisymm ((measure_biUnion_finset_le _ _).trans (Finset.sum_eq_zero fun w₂ hw₂ ↦ by
        by_cases h12 : w₁ = w₂; · simp [h12]
        · simpa [h12] using hdisj w₁ w₂ ((mem_wordsOfLengthFinset_iff.mp hw₁).trans
            (mem_wordsOfLengthFinset_iff.mp hw₂).symm) h12).le) bot_le).le) bot_le
  let U : Set X := ⋃ w : W, C w.1
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun w : W ↦
    (isCompact_ifsCell hF_cont hK_comp w.1).isClosed.measurableSet
  have hU_compl : μ Uᶜ = 0 := (prob_compl_eq_zero_iff (μ := μ) hU_meas).mpr (by
    have hdisj_ae : Pairwise (Function.onFun (AEDisjoint μ) fun w : W ↦ C w.1) := fun w₁ w₂ hne ↦
      hdisj w₁.1 w₂.1 ((mem_wordsOfLengthFinset_iff.mp w₁.2).trans
        (mem_wordsOfLengthFinset_iff.mp w₂.2).symm) (fun h ↦ hne (Subtype.ext h))
    have hrest := Measure.restrict_iUnion_apply_ae hdisj_ae
      (fun w : W ↦ (isCompact_ifsCell hF_cont hK_comp w.1).isClosed.nullMeasurableSet)
      MeasurableSet.univ
    have hsum : μ U = ∑ w : W, μ (C w.1) := by
      simpa [U, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] using hrest
    rw [hsum, Finset.sum_congr rfl fun w _ ↦ by
        rw [← ofReal_measureReal (measure_ne_top μ (C w.1)), hcell w.1,
          mem_wordsOfLengthFinset_iff.mp w.2],
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_wordsOfLengthFinset, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne'), ENNReal.ofReal_one])
  have hae_uniq : ∀ᵐ ω ∂P, ∀ j, ∃! w ∈ W, Y j ω ∈ C w := ae_all_iff.mpr fun j ↦ by
    have hmap0 : ∀ {s : Set X}, MeasurableSet s → μ s = 0 → P (Y j ⁻¹' s) = 0 := fun hs h0 ↦ by
      rw [← Measure.map_apply_of_aemeasurable (hY_law j).aemeasurable hs, (hY_law j).map_eq, h0]
    have hmem_ae : ∀ᵐ ω ∂P, Y j ω ∈ U ∧ Y j ω ∉ B := by
      rw [ae_iff]
      refine le_antisymm ((measure_mono (t := Y j ⁻¹' Uᶜ ∪ Y j ⁻¹' B) fun ω hω ↦ ?_).trans
        ((measure_union_le _ _).trans (by rw [hmap0 hU_meas.compl hU_compl, hmap0 hB_meas hB_zero,
          add_zero]))) bot_le
      by_cases h1 : Y j ω ∈ U; · right; push Not at hω; exact hω h1
      · left; exact h1
    filter_upwards [hmem_ae] with ω ⟨hU_ω, hnotB⟩
    rcases Set.mem_iUnion.mp hU_ω with ⟨⟨w, hwf⟩, hxw⟩
    refine ⟨w, ⟨hwf, hxw⟩, fun w' ⟨hwf', hxw'⟩ ↦ ?_⟩
    by_contra hne; exact hnotB (Set.mem_iUnion₂.mpr ⟨w', hwf',
      Set.mem_iUnion₂.mpr ⟨w, hwf, Set.mem_iUnion.mpr ⟨hne, hxw', hxw⟩⟩⟩)
  have hae_slln : ∀ᵐ ω ∂P, ∀ w ∈ (W : Set (Word Sigma)), Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range n, (C w).indicator (1 : X → ℝ) (Y j ω)) / (n : ℝ))
      atTop (𝓝 (((Fintype.card Sigma : ℝ)⁻¹) ^ m)) := by
    rw [ae_ball_iff W.countable_toSet]; intro w hw
    have hm := (isCompact_ifsCell hF_cont hK_comp w).isClosed.measurableSet
    let g : X → ℝ := (C w).indicator 1; have hg : Measurable g := measurable_const.indicator hm
    have hmean : P[fun ω ↦ g (Y 0 ω)] = ((Fintype.card Sigma : ℝ)⁻¹) ^ m := by
      have hc := hcell w; rw [mem_wordsOfLengthFinset_iff.mp (Finset.mem_coe.mp hw)] at hc
      rw [show (fun ω ↦ g (Y 0 ω)) = g ∘ Y 0 from rfl,
        (hY_law 0).integral_comp hg.aestronglyMeasurable, integral_indicator_one hm, hc]
    simpa [g, hmean] using ProbabilityTheory.strong_law_ae_real (fun j ω ↦ g (Y j ω))
      ((hY_law 0).integrable_comp ((integrable_const (1 : ℝ)).indicator hm))
      (fun i j hij ↦ (hindep.comp (fun _ ↦ g) (fun _ ↦ hg)).indepFun hij)
      (fun i ↦ IdentDistrib.comp ⟨(hY_law i).aemeasurable, (hY_law 0).aemeasurable,
        (hY_law i).map_eq.trans (hY_law 0).map_eq.symm⟩ hg)
  filter_upwards [hae_uniq, hae_slln] with ω h1 h2
  refine ⟨h1, fun δ hδ ↦ ?_⟩; rw [eventually_all_finset]; intro w hw
  have ht := (h2 w (Finset.mem_coe.mp hw)).const_mul ((Fintype.card Sigma ^ m : ℕ) : ℝ)
  rw [show ((Fintype.card Sigma ^ m : ℕ) : ℝ) * ((Fintype.card Sigma : ℝ)⁻¹) ^ m = 1 by
    rw [Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne')]] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht δ hδ
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (ifsCell F K w).indicator (1 : X → ℝ) (Y j ω)) n]
  simpa [Real.dist_eq, C] using hN n hn

/-- **Almost sure spectral convergence of empirical cell Gram matrices (disjoint-cell form)**:
for any probability measure `μ` supported on `K` with uniform `m`-cell measures and null cell
overlaps, the ordered eigenvalues of `cellGramMatrix` and `cellGramMatrixZeroDiag` converge
uniformly almost surely to `1` (multiplicity `N^m`) and `0`. -/
theorem tendsto_eigenvalues₀_cellGramMatrix_ae_of_disjointCells
    (hprob : IsProbabilityMeasure μ) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    (hindep : iIndepFun Y P) (hY_law : ∀ j : ℕ, HasLaw (Y j) μ P) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let S : Fin n → X := fun j ↦ Y j.1 ω
      let hH := isHermitian_cellGramMatrix F K m S
      let hH0 := isHermitian_cellGramMatrixZeroDiag F K m S
      (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card Sigma ^ m →
        |hH.eigenvalues₀ k - 1| < ε ∧ |hH0.eigenvalues₀ k - 1| < ε) ∧
      (∀ k : Fin (Fintype.card (Fin n)), Fintype.card Sigma ^ m ≤ (k : ℕ) →
        hH.eigenvalues₀ k = 0 ∧ |hH0.eigenvalues₀ k| < ε) := by
  let M : ℕ := Fintype.card Sigma ^ m
  filter_upwards [ae_unique_cell_and_freq hprob hF_cont hK_comp hcompl hcell hdisj
    hindep hY_law m] with ω ⟨huniq, hfreq⟩ ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hev_diag : ∀ᶠ n : ℕ in atTop, (M : ℝ) / (n : ℝ) < ε / 2 :=
    (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))).2 (ε / 2) (by positivity)
  filter_upwards [hfreq δ (lt_min (by positivity) (by norm_num)), hev_diag] with n hn_all hn_diag
  intro S hH hH0
  have hb := cellMatrices_eigenvalues₀_of_close m n S ((min_le_right _ _).trans_lt (by norm_num))
    (fun j ↦ huniq j.1) hn_all
  have hdiag_lt : (n : ℝ)⁻¹ * (M : ℝ) < ε / 2 := by rw [← div_eq_inv_mul]; exact hn_diag
  have hdiag_nn : 0 ≤ (n : ℝ)⁻¹ * (M : ℝ) := by positivity
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨h1, h2, _, _⟩ := hb.1 k hk; rw [abs_le] at h1
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      by rw [h2, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h1, h2, _, _⟩ := hb.2 k hk
    exact ⟨h1, by rw [h2, abs_neg, abs_of_nonneg hdiag_nn]; linarith⟩

/-- **Almost sure spectral convergence of empirical cell Gram matrices**: the ordered eigenvalues
of `cellGramMatrix` (`H_n(ω)`) and the diagonal-deleted Koltchinskii–Giné matrix
`cellGramMatrixZeroDiag` (`H_n⁰(ω)`) converge uniformly almost surely to `1` (multiplicity `N^m`)
and `0` (all remaining indices). -/
theorem tendsto_eigenvalues₀_cellGramMatrix_ae {π : (ℕ → Sigma) → X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (hπ : IsCodingMap F K π)
    (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    (hindep : iIndepFun Y P) (hY_law : ∀ j : ℕ, HasLaw (Y j) μ P) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let S : Fin n → X := fun j ↦ Y j.1 ω
      let hH := isHermitian_cellGramMatrix F K m S
      let hH0 := isHermitian_cellGramMatrixZeroDiag F K m S
      (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card Sigma ^ m →
        |hH.eigenvalues₀ k - 1| < ε ∧ |hH0.eigenvalues₀ k - 1| < ε) ∧
      (∀ k : Fin (Fintype.card (Fin n)), Fintype.card Sigma ^ m ≤ (k : ℕ) →
        hH.eigenvalues₀ k = 0 ∧ |hH0.eigenvalues₀ k| < ε) :=
  tendsto_eigenvalues₀_cellGramMatrix_ae_of_disjointCells hμ.isProbabilityMeasure hF_cont hK_comp
    hμ.measure_compl (hμ.measureReal_ifsCell_of_uniform hF_cont hK_comp hπ hinj (fun _ ↦ rfl))
    (fun _ _ hlen hne ↦ measure_ifsCell_inter_eq_zero_of_ne hF_cont hK_comp hπ hinj hμ hlen hne)
    hindep hY_law m

/-- **Almost sure spectral convergence of cell random graph Laplacians (disjoint-cell form)**:
for any probability measure `μ` supported on `K` with uniform `m`-cell measures and null cell
overlaps, the ordered eigenvalues of `cellUnnormGraphLapMatrix` and `cellNormGraphLapMatrix`
converge uniformly almost surely to `0` (multiplicity `N^m`) and `-1`. -/
theorem tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_disjointCells
    (hprob : IsProbabilityMeasure μ) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    (hindep : iIndepFun Y P) (hY_law : ∀ j : ℕ, HasLaw (Y j) μ P) (m : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        let S : Fin n → X := fun j ↦ Y j.1 ω
        let hLu := isHermitian_cellUnnormGraphLapMatrix F K m S
        (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card Sigma ^ m →
          hLu.eigenvalues₀ k = 0) ∧
        (∀ k : Fin (Fintype.card (Fin n)), Fintype.card Sigma ^ m ≤ (k : ℕ) →
          |hLu.eigenvalues₀ k - (-1)| < ε)) ∧
      (∀ᶠ n : ℕ in atTop,
        let S : Fin n → X := fun j ↦ Y j.1 ω
        let hLn := isHermitian_cellNormGraphLapMatrix F K m S
        ∀ k : Fin (Fintype.card (Fin n)),
          hLn.eigenvalues₀ k = if (k : ℕ) < Fintype.card Sigma ^ m then 0 else -1) := by
  filter_upwards [ae_unique_cell_and_freq hprob hF_cont hK_comp hcompl hcell hdisj
    hindep hY_law m] with ω ⟨huniq, hfreq⟩
  constructor
  · intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    filter_upwards [hfreq δ (lt_min (by positivity) (by norm_num))] with n hn_all
    have hb := cellMatrices_eigenvalues₀_of_close m n (fun j : Fin n ↦ Y j.1 ω)
      ((min_le_right _ _).trans_lt (by norm_num)) (fun j ↦ huniq j.1) hn_all
    exact ⟨fun k hk ↦ (hb.1 k hk).2.2.1, fun k hk ↦ (hb.2 k hk).2.2.1.trans_lt hδ_lt⟩
  · filter_upwards [hfreq (1 / 2) (by norm_num)] with n hn_all
    have hb := cellMatrices_eigenvalues₀_of_close m n (fun j : Fin n ↦ Y j.1 ω)
      (by norm_num) (fun j ↦ huniq j.1) hn_all
    intro S hLn k; split_ifs with hk
    · exact (hb.1 k hk).2.2.2
    · exact (hb.2 k (not_lt.mp hk)).2.2.2

/-- **Almost sure spectral convergence of cell random graph Laplacians**: almost surely as
`n → ∞`, the ordered eigenvalues of `N^m L_n(ω)` (`cellUnnormGraphLapMatrix`) and `L_{ε,n}(ω)`
(`cellNormGraphLapMatrix`) converge uniformly to the exact spectrum of `L_ε` on `L²(μ)` (`0` with
multiplicity `N^m` and `-1`). -/
theorem tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae {π : (ℕ → Sigma) → X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K) (hπ : IsCodingMap F K π)
    (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    (hindep : iIndepFun Y P) (hY_law : ∀ j : ℕ, HasLaw (Y j) μ P) (m : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        let S : Fin n → X := fun j ↦ Y j.1 ω
        let hLu := isHermitian_cellUnnormGraphLapMatrix F K m S
        (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card Sigma ^ m →
          hLu.eigenvalues₀ k = 0) ∧
        (∀ k : Fin (Fintype.card (Fin n)), Fintype.card Sigma ^ m ≤ (k : ℕ) →
          |hLu.eigenvalues₀ k - (-1)| < ε)) ∧
      (∀ᶠ n : ℕ in atTop,
        let S : Fin n → X := fun j ↦ Y j.1 ω
        let hLn := isHermitian_cellNormGraphLapMatrix F K m S
        ∀ k : Fin (Fintype.card (Fin n)),
          hLn.eigenvalues₀ k = if (k : ℕ) < Fintype.card Sigma ^ m then 0 else -1) :=
  tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_disjointCells hμ.isProbabilityMeasure
    hF_cont hK_comp hμ.measure_compl
    (hμ.measureReal_ifsCell_of_uniform hF_cont hK_comp hπ hinj (fun _ ↦ rfl))
    (fun _ _ hlen hne ↦ measure_ifsCell_inter_eq_zero_of_ne hF_cont hK_comp hπ hinj hμ hlen hne)
    hindep hY_law m

end RandomMatrixConvergence

/-- **Dyadic `[0, 1]` instantiation of cell random graph Laplacian spectral convergence**: for
i.i.d. uniform samples on `[0, 1]` with `Dynamics.dyadicIFS`, the ordered eigenvalues of the
dyadic cell random graph Laplacians converge almost surely to `0` (multiplicity `2^m`) and `-1`. -/
theorem tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_dyadic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j) (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) P)
    (m : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        let S : Fin n → ℝ := fun j ↦ Y j.1 ω
        let hLu := isHermitian_cellUnnormGraphLapMatrix Dynamics.dyadicIFS (Set.Icc (0 : ℝ) 1) m S
        (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card (Fin 2) ^ m →
          hLu.eigenvalues₀ k = 0) ∧
        (∀ k : Fin (Fintype.card (Fin n)), Fintype.card (Fin 2) ^ m ≤ (k : ℕ) →
          |hLu.eigenvalues₀ k - (-1)| < ε)) ∧
      (∀ᶠ n : ℕ in atTop,
        let S : Fin n → ℝ := fun j ↦ Y j.1 ω
        let hLn := isHermitian_cellNormGraphLapMatrix Dynamics.dyadicIFS (Set.Icc (0 : ℝ) 1) m S
        ∀ k : Fin (Fintype.card (Fin n)),
          hLn.eigenvalues₀ k = if (k : ℕ) < Fintype.card (Fin 2) ^ m then 0 else -1) := by
  have hdy := Dynamics.isSelfSimilarMeasure_dyadic_volume
  have hV0 : ∀ i j : Fin 2, i ≠ j →
      dyadicIFS i '' Set.Icc (0 : ℝ) 1 ∩ dyadicIFS j '' Set.Icc (0 : ℝ) 1 ⊆
        dyadicIFS i '' ({0, 1} : Set ℝ) := by
    rintro i j hij x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · simp only [dyadicIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
        Nat.cast_one] at hba
      exact ⟨1, Or.inr rfl, by simp [dyadicIFS_apply]; linarith [ha.2, hb.1]⟩
    · simp only [dyadicIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
        Nat.cast_one] at hba
      exact ⟨0, Or.inl rfl, by simp [dyadicIFS_apply]; linarith [ha.1, hb.2]⟩
    · exact (hij rfl).elim
  have hcell : ∀ w : Word (Fin 2),
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)).real (ifsCell dyadicIFS (Set.Icc 0 1) w) =
        (Fintype.card (Fin 2) : ℝ)⁻¹ ^ w.length := fun w ↦ by
    have _ := hdy.isProbabilityMeasure
    have hword : ∀ u : Word (Fin 2),
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) (wordMap dyadicIFS u '' Set.Icc 0 1) =
          ENNReal.ofReal ((Fintype.card (Fin 2) : ℝ)⁻¹ ^ u.length) *
            (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1) := by
      intro u; induction u with
      | nil => simp
      | cons i u ih =>
        have hc := Dynamics.isPcfIFS_dyadicIFS.isHyperbolicIFSWith.continuous
        have hm : MeasurableSet (dyadicIFS i '' (wordMap dyadicIFS u '' Set.Icc (0 : ℝ) 1)) :=
          ((isCompact_Icc.image (continuous_wordMap hc u)).image (hc i)).isClosed.measurableSet
        rw [wordMap_cons, Set.image_comp]
        have hstep : (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
            (dyadicIFS i '' (wordMap dyadicIFS u '' Set.Icc (0 : ℝ) 1)) =
            ENNReal.ofReal ((Fintype.card (Fin 2) : ℝ)⁻¹) *
              (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
                (wordMap dyadicIFS u '' Set.Icc (0 : ℝ) 1) := by
          classical
          rw [hdy.measure_eq_sum hm, Finset.sum_eq_single i]
          · rw [Set.preimage_image_eq _ (Dynamics.isPcfIFS_dyadicIFS.isInjectiveIFS i)]; simp
          · intro j _ hji
            have hsub : dyadicIFS j ⁻¹' (dyadicIFS i '' (wordMap dyadicIFS u '' Set.Icc 0 1)) ⊆
                (Set.Icc (0 : ℝ) 1)ᶜ ∪ {0, 1} := fun y hy ↦ by
              by_cases hyK : y ∈ Set.Icc (0 : ℝ) 1
              · right; rcases hy with ⟨z, hz, hfz⟩
                have hzK : z ∈ Set.Icc (0 : ℝ) 1 :=
                  ifsCell_subset_of_mapsTo Dynamics.isCodingMap_dyadicIFS.image_subset u hz
                rcases hV0 j i hji ⟨⟨y, hyK, rfl⟩, ⟨z, hzK, hfz⟩⟩ with ⟨v, hv, hfv⟩
                exact Dynamics.isPcfIFS_dyadicIFS.isInjectiveIFS j hfv ▸ hv
              · exact Or.inl hyK
            have hz0 : (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
                (dyadicIFS j ⁻¹' (dyadicIFS i '' (wordMap dyadicIFS u '' Set.Icc 0 1))) = 0 :=
              le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
                (by rw [hdy.measure_compl, hdy.measure_boundary, add_zero]))) zero_le
            rw [hz0, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hstep, ih, List.length_cons, pow_succ', ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hK1 : (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1) = 1 := by
      have hadd := measure_add_measure_compl
        (μ := Measure.restrict volume (Set.Icc (0 : ℝ) 1))
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
      rw [hdy.measure_compl, add_zero, measure_univ] at hadd; exact hadd
    rw [Measure.real, ifsCell_def, hword w, hK1, mul_one, ENNReal.toReal_ofReal (by positivity)]
  exact tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_disjointCells hdy.isProbabilityMeasure
    Dynamics.isPcfIFS_dyadicIFS.isHyperbolicIFSWith.continuous
    isCompact_Icc hdy.measure_compl hcell
    (fun _ _ hlen hne ↦ measure_ifsCell_inter_eq_zero_of_nullOverlap
      Dynamics.isPcfIFS_dyadicIFS.isHyperbolicIFSWith.continuous
      isCompact_Icc Dynamics.isCodingMap_dyadicIFS
      Dynamics.isPcfIFS_dyadicIFS.isInjectiveIFS hV0 hdy hlen hne)
    hindep hY_law m
end FractalRandomSampling
end Papers.arxiv_2406_19510
end

