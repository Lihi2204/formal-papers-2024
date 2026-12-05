module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Primitive Stochastic Matrices, Smooth Perron Eigenvector, and Two-Patch Explicit Formula

Formalization of the normalized right Perron eigenvector `perronProbVec`, the rank-one Perron
projection `perronRankOneProj`, continuity and `C^1` smoothness of `Y ↦ perronProbVec (M Y)` via
invertibility of `(1 - M)ᵀ * (1 - M) + 1 ⬝ᵥᵀ 1`, and the explicit `2 × 2` two-patch Perron
eigenvector (`ADE2019.tex`, lines 1323–1325) from Sanz, Bravo de la Parra, Marvá, and Sánchez,
*Non-linear population discrete models with two time scales: re-scaling of part of the slow
process* (`arXiv:2402.04803v1`, DOI `10.1186/s13662-019-2303-1`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_04803.IsPrimitiveProbMatrix`: predicate for primitive column-stochastic
  real matrices.
- `Papers.arxiv_2402_04803.perronProbVec`, `Papers.arxiv_2402_04803.perronRankOneProj`:
  normalized right Perron probability eigenvector `((1 - M)ᵀ * (1 - M) + vecMulVec 1 1)⁻¹ *ᵥ 1`
  and rank-one projection `vecMulVec (perronProbVec M) 1`.
- `Papers.arxiv_2402_04803.continuousOn_perronProbVec`,
  `Papers.arxiv_2402_04803.contDiffOn_perronProbVec`: continuity and `C^1` smoothness of the
  normalized Perron eigenvector on domains of primitive column-stochastic matrices.
- `Papers.arxiv_2402_04803.twoPatchDispersalMatrix`,
  `Papers.arxiv_2402_04803.perronProbVec_twoPatchDispersalMatrix`: `2 × 2` dispersal matrix
  and explicit Perron eigenvector `(q / (p + q), p / (p + q))ᵀ` (`ADE2019.tex`, lines 1323–1325).

## Source correspondence

Corresponds to `ADE2019.tex`, Section 3 (lines 759–836) and
Section 4 (lines 1317–1328).
-/

namespace Papers.arxiv_2402_04803

public section
noncomputable section

open scoped Matrix NNReal ENNReal Topology
open Filter Matrix

/-! ### 1. Primitive column-stochastic matrices and Perron projection -/

section PerronProb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `M` is a primitive probability (column-stochastic) matrix if it is
primitive and belongs to `Matrix.colStochastic ℝ n`. -/
@[expose] def IsPrimitiveProbMatrix (M : Matrix n n ℝ) : Prop :=
  M.IsPrimitive ∧ M ∈ Matrix.colStochastic ℝ n

theorem isPrimitiveProbMatrix_def (M : Matrix n n ℝ) :
    IsPrimitiveProbMatrix M ↔ M.IsPrimitive ∧ M ∈ Matrix.colStochastic ℝ n := Iff.rfl

@[simp, grind =]
theorem isPrimitiveProbMatrix_iff (M : Matrix n n ℝ) :
    IsPrimitiveProbMatrix M ↔ M.IsPrimitive ∧ M ∈ Matrix.colStochastic ℝ n := Iff.rfl

theorem IsPrimitiveProbMatrix.isPrimitive {M : Matrix n n ℝ} (hM : IsPrimitiveProbMatrix M) :
    M.IsPrimitive := hM.1

theorem IsPrimitiveProbMatrix.colStochastic {M : Matrix n n ℝ} (hM : IsPrimitiveProbMatrix M) :
    M ∈ Matrix.colStochastic ℝ n := hM.2

theorem IsPrimitiveProbMatrix.one_vecMul {M : Matrix n n ℝ} (hM : IsPrimitiveProbMatrix M) :
    (1 : n → ℝ) ᵥ* M = 1 := Matrix.one_vecMul_of_mem_colStochastic hM.2

theorem IsPrimitiveProbMatrix.transpose_mulVec_one {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : Mᵀ *ᵥ (1 : n → ℝ) = 1 := by
  rw [Matrix.mulVec_transpose, hM.one_vecMul]

/-- Normalized right Perron eigenvector of a column-stochastic matrix `M`, given explicitly by
`((1 - M)ᵀ * (1 - M) + vecMulVec 1 1)⁻¹ *ᵥ 1`. -/
@[expose] def perronProbVec (M : Matrix n n ℝ) : n → ℝ :=
  (((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1)⁻¹) *ᵥ 1

theorem perronProbVec_def (M : Matrix n n ℝ) :
    perronProbVec M = (((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1)⁻¹) *ᵥ 1 := rfl

/-- The rank-one Perron projection `v 1ᵀ` of a column-stochastic matrix `M`. -/
@[expose] def perronRankOneProj (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.vecMulVec (perronProbVec M) 1

theorem perronRankOneProj_def (M : Matrix n n ℝ) :
    perronRankOneProj M = Matrix.vecMulVec (perronProbVec M) 1 := rfl

@[simp, grind =]
theorem perronRankOneProj_apply (M : Matrix n n ℝ) (i j : n) :
    perronRankOneProj M i j = perronProbVec M i := by
  simp [perronRankOneProj]

section NonemptyIndex

variable [Nonempty n]

/-- The Perron root of any primitive column-stochastic matrix on a nonempty index type is `1`. -/
theorem IsPrimitiveProbMatrix.perronRoot_eq_one {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : M.perronRoot = 1 := by
  obtain ⟨r, _, hr_eq, v, _, hv, _, hMv, _, _⟩ :=
    hM.isPrimitive.isIrreducible.exists_normalized_perron_eigenvectors
  have hsum_pos : 0 < (1 : n → ℝ) ⬝ᵥ v := by
    simp only [dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hdot : (1 : n → ℝ) ⬝ᵥ (M *ᵥ v) = r * ((1 : n → ℝ) ⬝ᵥ v) := by
    rw [hMv, dotProduct_smul, smul_eq_mul]
  rw [Matrix.dotProduct_mulVec (1 : n → ℝ) M v, hM.one_vecMul] at hdot
  rw [← hr_eq]
  exact mul_right_cancel₀ hsum_pos.ne' (by linarith)

omit [Nonempty n] in
private lemma gram_add_one_mulVec_eq_zero_iff {M : Matrix n n ℝ} (x : n → ℝ) :
    ((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1) *ᵥ x = 0 ↔
      M *ᵥ x = x ∧ (1 : n → ℝ) ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    have h0 : x ⬝ᵥ (((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1) *ᵥ x) = 0 := by
      rw [hx, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x (1 - M)ᵀ ((1 - M) *ᵥ x),
      Matrix.vecMul_transpose (1 - M) x,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x 1] at h0
    have hsq1 : 0 ≤ ((1 - M) *ᵥ x) ⬝ᵥ ((1 - M) *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hsq2 : 0 ≤ ((1 : n → ℝ) ⬝ᵥ x) * ((1 : n → ℝ) ⬝ᵥ x) := mul_self_nonneg _
    have h1 : ((1 - M) *ᵥ x) ⬝ᵥ ((1 - M) *ᵥ x) = 0 := by linarith
    have h2 : ((1 : n → ℝ) ⬝ᵥ x) * ((1 : n → ℝ) ⬝ᵥ x) = 0 := by linarith
    have h1x : (1 - M) *ᵥ x = 0 := by
      ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg _)).mp h1 i (Finset.mem_univ i))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1x
    exact ⟨h1x.symm, mul_self_eq_zero.mp h2⟩
  · rintro ⟨hMx, h1x⟩
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hMx,
      sub_self, Matrix.mulVec_zero, zero_add, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      h1x, zero_smul]

/-- For a primitive column-stochastic matrix `M`, the Gram-type matrix
`(1 - M)ᵀ * (1 - M) + vecMulVec 1 1` is invertible. -/
theorem IsPrimitiveProbMatrix.isUnit_gram_add_one {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    IsUnit ((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hMx, h1x⟩ := (gram_add_one_mulVec_eq_zero_iff x).mp hx
  obtain ⟨r, _, hr_eq, v, _, hv, _, hMv, _, _⟩ :=
    hM.isPrimitive.isIrreducible.exists_normalized_perron_eigenvectors
  rw [hr_eq.trans hM.perronRoot_eq_one, one_smul] at hMv
  obtain ⟨c, rfl⟩ := hM.isPrimitive.isIrreducible.exists_eq_smul_of_mulVec_eq_smul
    hv (by rw [one_smul]; exact hMv) (by rw [one_smul]; exact hMx)
  rw [dotProduct_smul, smul_eq_mul] at h1x
  have hsum_pos : 0 < (1 : n → ℝ) ⬝ᵥ v := by
    simp only [dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hc : c = 0 := (mul_eq_zero.mp h1x).resolve_right hsum_pos.ne'
  exact hx0 (by simp [hc])

theorem IsPrimitiveProbMatrix.det_gram_add_one_ne_zero {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    ((1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit_gram_add_one)

private lemma IsPrimitiveProbMatrix.exists_pos_right_prob_eigenvector {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = v ∧ (1 : n → ℝ) ⬝ᵥ v = 1 := by
  obtain ⟨r, _, hr_eq, v₀, _, hv₀, _, hMv₀, _, _⟩ :=
    hM.isPrimitive.isIrreducible.exists_normalized_perron_eigenvectors
  rw [hr_eq.trans hM.perronRoot_eq_one, one_smul] at hMv₀
  set s : ℝ := (1 : n → ℝ) ⬝ᵥ v₀
  have hs_pos : 0 < s := by
    simp only [s, dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_pos (fun i _ ↦ hv₀ i) Finset.univ_nonempty
  exact ⟨s⁻¹ • v₀, fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv₀ i),
    by rw [Matrix.mulVec_smul, hMv₀],
    by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hs_pos.ne']⟩

/-- Any eigenvector `v` of a primitive column-stochastic matrix `M` satisfying `M *ᵥ v = v` and
`∑ i, v i = 1` equals `perronProbVec M`. -/
theorem IsPrimitiveProbMatrix.eq_perronProbVec_of_mulVec_eq_self {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) {v : n → ℝ} (hv : M *ᵥ v = v) (hsum : ∑ i, v i = 1) :
    v = perronProbVec M := by
  set G := (1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1
  have h1v : (1 : n → ℝ) ⬝ᵥ v = 1 := by simpa [dotProduct] using hsum
  have hGv : G *ᵥ v = 1 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv,
      sub_self, Matrix.mulVec_zero, zero_add, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      h1v, one_smul]
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hM.isUnit_gram_add_one
  calc
    v = (G⁻¹ * G) *ᵥ v := by rw [Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]
    _ = G⁻¹ *ᵥ (G *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = perronProbVec M := by rw [hGv]; rfl

theorem IsPrimitiveProbMatrix.perronProbVec_pos {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) (i : n) : 0 < perronProbVec M i := by
  obtain ⟨v, hv, hMv, h1v⟩ := hM.exists_pos_right_prob_eigenvector
  rw [← hM.eq_perronProbVec_of_mulVec_eq_self hMv (by simpa [dotProduct] using h1v)]
  exact hv i

theorem IsPrimitiveProbMatrix.mulVec_perronProbVec {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : M *ᵥ perronProbVec M = perronProbVec M := by
  obtain ⟨v, _, hMv, h1v⟩ := hM.exists_pos_right_prob_eigenvector
  rwa [← hM.eq_perronProbVec_of_mulVec_eq_self hMv (by simpa [dotProduct] using h1v)]

theorem IsPrimitiveProbMatrix.sum_perronProbVec {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : ∑ i, perronProbVec M i = 1 := by
  obtain ⟨v, _, hMv, h1v⟩ := hM.exists_pos_right_prob_eigenvector
  have hsum : ∑ j, v j = 1 := by simpa [dotProduct] using h1v
  rwa [← hM.eq_perronProbVec_of_mulVec_eq_self hMv hsum]

theorem IsPrimitiveProbMatrix.dotProduct_one_perronProbVec {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : (1 : n → ℝ) ⬝ᵥ perronProbVec M = 1 := by
  simpa [dotProduct] using hM.sum_perronProbVec

theorem IsPrimitiveProbMatrix.existsUnique_perronProbVec {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    ∃! v : n → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = v ∧ ∑ i, v i = 1 :=
  ⟨perronProbVec M, ⟨hM.perronProbVec_pos, hM.mulVec_perronProbVec, hM.sum_perronProbVec⟩,
    fun _ ⟨_, hMv, hsum⟩ ↦ hM.eq_perronProbVec_of_mulVec_eq_self hMv hsum⟩

theorem IsPrimitiveProbMatrix.perronRankOneProj_eq_perronProjection {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    perronRankOneProj M = hM.isPrimitive.isIrreducible.perronProjection :=
  hM.isPrimitive.isIrreducible.vecMulVec_eq_perronProjection
    hM.perronProbVec_pos (fun _ ↦ zero_lt_one)
    (by rw [one_smul]; exact hM.mulVec_perronProbVec)
    (by rw [one_smul]; exact hM.transpose_mulVec_one)
    hM.dotProduct_one_perronProbVec

theorem IsPrimitiveProbMatrix.perronRankOneProj_mul_self {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    perronRankOneProj M * perronRankOneProj M = perronRankOneProj M := by
  rw [hM.perronRankOneProj_eq_perronProjection,
    hM.isPrimitive.isIrreducible.perronProjection_mul_self]

theorem IsPrimitiveProbMatrix.mul_perronRankOneProj {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : M * perronRankOneProj M = perronRankOneProj M := by
  rw [hM.perronRankOneProj_eq_perronProjection,
    hM.isPrimitive.isIrreducible.mul_perronProjection, hM.perronRoot_eq_one, one_smul]

theorem IsPrimitiveProbMatrix.perronRankOneProj_mul {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) : perronRankOneProj M * M = perronRankOneProj M := by
  rw [hM.perronRankOneProj_eq_perronProjection,
    hM.isPrimitive.isIrreducible.perronProjection_mul, hM.perronRoot_eq_one, one_smul]

/-- Power convergence `M ^ k → perronRankOneProj M` as `k → ∞` for any primitive
column-stochastic matrix `M`. -/
theorem IsPrimitiveProbMatrix.tendsto_pow_perronRankOneProj {M : Matrix n n ℝ}
    (hM : IsPrimitiveProbMatrix M) :
    Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 (perronRankOneProj M)) := by
  have hlim := hM.isPrimitive.tendsto_pow_perronRoot_inv_smul
  rw [hM.perronRoot_eq_one, inv_one, one_smul, ← hM.perronRankOneProj_eq_perronProjection] at hlim
  exact hlim

end NonemptyIndex

end PerronProb

/-! ### 2. Continuity and `C^1` smoothness of `perronProbVec` and `perronRankOneProj` -/

section Smoothness

open scoped Matrix.Norms.Elementwise

private def entryLM {m : Type*} (a b : m) : Matrix m m ℝ →ₗ[ℝ] ℝ where
  toFun A := A a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def entryCLM {m : Type*} [Fintype m] (a b : m) : Matrix m m ℝ →L[ℝ] ℝ :=
  (entryLM a b).mkContinuous 1 fun A ↦ by
    change |A a b| ≤ 1 * ‖A‖
    rw [one_mul]
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := a) (j := b)

private def gramAddOne {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 - M)ᵀ * (1 - M) + Matrix.vecMulVec (1 : n → ℝ) 1

section Continuity

variable {E n : Type*} [TopologicalSpace E] [Fintype n] [DecidableEq n]

private lemma continuousOn_sum_finset {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (t : Finset ι) {s : Set E}
    {f : ι → E → F} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun Y ↦ ∑ i ∈ t, f i Y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    have hf' : ∀ i ∈ t, ContinuousOn (f i) s := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih hf')

private lemma continuousOn_prod_finset {ι : Type*} (t : Finset ι) {s : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun Y ↦ ∏ i ∈ t, f i Y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    have hf' : ∀ i ∈ t, ContinuousOn (f i) s := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih hf')

private lemma continuousOn_gramAddOne_entry {M : E → Matrix n n ℝ} {s : Set E}
    (hM : ContinuousOn M s) (i j : n) :
    ContinuousOn (fun Y ↦ gramAddOne (M Y) i j) s := by
  have hentry : ∀ a b : n, ContinuousOn (fun Y ↦ M Y a b) s := fun a b ↦
    (Continuous.matrix_elem continuous_id a b).comp_continuousOn hM
  simp only [gramAddOne, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  refine (continuousOn_sum_finset Finset.univ fun k _ ↦ ?_).add continuousOn_const
  exact (continuousOn_const.sub (hentry k i)).mul (continuousOn_const.sub (hentry k j))

private lemma continuousOn_matrix_det {A : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContinuousOn (fun Y ↦ A Y i j) s) :
    ContinuousOn (fun Y ↦ (A Y).det) s := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine continuousOn_sum_finset Finset.univ fun σ _ ↦ continuousOn_const.mul ?_
  exact continuousOn_prod_finset Finset.univ fun i _ ↦ hA (σ i) i

private lemma continuousOn_matrix_adjugate_entry {A : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContinuousOn (fun Y ↦ A Y i j) s) (i j : n) :
    ContinuousOn (fun Y ↦ (A Y).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine continuousOn_matrix_det (A := fun Y ↦ (A Y).updateRow j (Pi.single i 1)) fun a b ↦ ?_
  by_cases ha : a = j
  · simp [Matrix.updateRow_apply, ha, continuousOn_const]
  · simp [Matrix.updateRow_apply, ha, hA a b]

private lemma perronProbVec_apply_eq_det_inv_mul_sum_adjugate (M : Matrix n n ℝ) (i : n) :
    perronProbVec M i = (gramAddOne M).det⁻¹ * ∑ j, (gramAddOne M).adjugate i j := by
  rw [perronProbVec_def]
  change (((gramAddOne M)⁻¹) *ᵥ (1 : n → ℝ)) i = _
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct]

private lemma perronRankOneProj_eq_sum (M : Matrix n n ℝ) :
    perronRankOneProj M = ∑ i : n, ∑ j : n, perronProbVec M i • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp only [perronRankOneProj_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Continuity of `Y ↦ perronProbVec (M Y)` on any set `s` where `M` is continuous and takes
primitive column-stochastic values. -/
theorem continuousOn_perronProbVec [Nonempty n] {M : E → Matrix n n ℝ} {s : Set E}
    (hM_cont : ContinuousOn M s) (hM_prim : ∀ Y ∈ s, IsPrimitiveProbMatrix (M Y)) :
    ContinuousOn (fun Y ↦ perronProbVec (M Y)) s := by
  rw [continuousOn_pi]
  intro i
  simp_rw [perronProbVec_apply_eq_det_inv_mul_sum_adjugate]
  have hG : ∀ a b : n, ContinuousOn (fun Y ↦ gramAddOne (M Y) a b) s :=
    continuousOn_gramAddOne_entry hM_cont
  exact ((continuousOn_matrix_det hG).inv₀
    (fun Y hY ↦ (hM_prim Y hY).det_gram_add_one_ne_zero)).mul
    (continuousOn_sum_finset Finset.univ fun j _ ↦ continuousOn_matrix_adjugate_entry hG i j)

/-- Continuity of `Y ↦ perronRankOneProj (M Y)` on any set `s` where `M` is continuous and takes
primitive column-stochastic values. -/
theorem continuousOn_perronRankOneProj [Nonempty n] {M : E → Matrix n n ℝ} {s : Set E}
    (hM_cont : ContinuousOn M s) (hM_prim : ∀ Y ∈ s, IsPrimitiveProbMatrix (M Y)) :
    ContinuousOn (fun Y ↦ perronRankOneProj (M Y)) s := by
  simp_rw [perronRankOneProj_eq_sum]
  refine continuousOn_sum_finset Finset.univ fun i _ ↦
    continuousOn_sum_finset Finset.univ fun j _ ↦ ?_
  exact ((continuous_apply i).comp_continuousOn
    (continuousOn_perronProbVec hM_cont hM_prim)).smul continuousOn_const

end Continuity

section Differentiability

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]

private lemma contDiffOn_prod_finset {ι : Type*} (t : Finset ι) {s : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ t, ContDiffOn ℝ 1 (f i) s) :
    ContDiffOn ℝ 1 (fun Y ↦ ∏ i ∈ t, f i Y) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | insert a t ha ih =>
    have hf' : ∀ i ∈ t, ContDiffOn ℝ 1 (f i) s := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih hf')

private lemma contDiffOn_gramAddOne_entry {M : E → Matrix n n ℝ} {s : Set E}
    (hM : ContDiffOn ℝ 1 M s) (i j : n) :
    ContDiffOn ℝ 1 (fun Y ↦ gramAddOne (M Y) i j) s := by
  have hentry : ∀ a b : n, ContDiffOn ℝ 1 (fun Y ↦ M Y a b) s := fun a b ↦
    (entryCLM a b).contDiff.comp_contDiffOn hM
  simp only [gramAddOne, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  refine (ContDiffOn.sum fun k _ ↦ ?_).add contDiffOn_const
  exact (contDiffOn_const.sub (hentry k i)).mul (contDiffOn_const.sub (hentry k j))

private lemma contDiffOn_matrix_det {A : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun Y ↦ A Y i j) s) :
    ContDiffOn ℝ 1 (fun Y ↦ (A Y).det) s := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  exact contDiffOn_prod_finset Finset.univ fun i _ ↦ hA (σ i) i

private lemma contDiffOn_matrix_adjugate_entry {A : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun Y ↦ A Y i j) s) (i j : n) :
    ContDiffOn ℝ 1 (fun Y ↦ (A Y).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det (A := fun Y ↦ (A Y).updateRow j (Pi.single i 1)) fun a b ↦ ?_
  by_cases ha : a = j
  · simp [Matrix.updateRow_apply, ha, contDiffOn_const]
  · simp [Matrix.updateRow_apply, ha, hA a b]

/-- `C^1` smoothness of `Y ↦ perronProbVec (M Y)` on any set `s` where `M` is `C^1` and takes
primitive column-stochastic values. -/
theorem contDiffOn_perronProbVec [Nonempty n] {M : E → Matrix n n ℝ} {s : Set E}
    (hM_diff : ContDiffOn ℝ 1 M s) (hM_prim : ∀ Y ∈ s, IsPrimitiveProbMatrix (M Y)) :
    ContDiffOn ℝ 1 (fun Y ↦ perronProbVec (M Y)) s := by
  rw [contDiffOn_pi]
  intro i
  simp_rw [perronProbVec_apply_eq_det_inv_mul_sum_adjugate]
  have hG : ∀ a b : n, ContDiffOn ℝ 1 (fun Y ↦ gramAddOne (M Y) a b) s :=
    contDiffOn_gramAddOne_entry hM_diff
  exact ((contDiffOn_matrix_det hG).inv
    (fun Y hY ↦ (hM_prim Y hY).det_gram_add_one_ne_zero)).mul
    (ContDiffOn.sum fun j _ ↦ contDiffOn_matrix_adjugate_entry hG i j)

/-- `C^1` smoothness of `Y ↦ perronRankOneProj (M Y)` on any set `s` where `M` is `C^1` and takes
primitive column-stochastic values. -/
theorem contDiffOn_perronRankOneProj [Nonempty n] {M : E → Matrix n n ℝ} {s : Set E}
    (hM_diff : ContDiffOn ℝ 1 M s) (hM_prim : ∀ Y ∈ s, IsPrimitiveProbMatrix (M Y)) :
    ContDiffOn ℝ 1 (fun Y ↦ perronRankOneProj (M Y)) s := by
  simp_rw [perronRankOneProj_eq_sum]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact ((contDiffOn_pi.mp (contDiffOn_perronProbVec hM_diff hM_prim) i).smul
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E ↦ Matrix.single i j (1 : ℝ)) s))

end Differentiability

end Smoothness

/-! ### 3. Explicit `2 × 2` primitive column-stochastic Perron eigenvector -/

section TwoByTwo

/-- The `2 × 2` two-patch dispersal matrix `![![1 - p, q], ![p, 1 - q]]` with migration rates `p`
(from patch `1` to `2`) and `q` (from patch `2` to `1`) (`ADE2019.tex`, lines 1323–1328). -/
@[expose] def twoPatchDispersalMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - p, q], ![p, 1 - q]]

theorem twoPatchDispersalMatrix_def (p q : ℝ) :
    twoPatchDispersalMatrix p q = Matrix.of ![![1 - p, q], ![p, 1 - q]] := rfl

@[simp, grind =]
theorem twoPatchDispersalMatrix_apply_zero_zero (p q : ℝ) :
    twoPatchDispersalMatrix p q 0 0 = 1 - p := rfl

@[simp, grind =]
theorem twoPatchDispersalMatrix_apply_zero_one (p q : ℝ) :
    twoPatchDispersalMatrix p q 0 1 = q := rfl

@[simp, grind =]
theorem twoPatchDispersalMatrix_apply_one_zero (p q : ℝ) :
    twoPatchDispersalMatrix p q 1 0 = p := rfl

@[simp, grind =]
theorem twoPatchDispersalMatrix_apply_one_one (p q : ℝ) :
    twoPatchDispersalMatrix p q 1 1 = 1 - q := rfl

/-- For `p, q ∈ (0, 1]` with `(1 - p) + (1 - q) > 0`, `twoPatchDispersalMatrix p q` is a primitive
column-stochastic matrix (its square has all strictly positive entries). -/
theorem isPrimitiveProbMatrix_twoPatchDispersalMatrix {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hstay : 0 < (1 - p) + (1 - q)) :
    IsPrimitiveProbMatrix (twoPatchDispersalMatrix p q) := by
  refine ⟨⟨fun i j ↦ ?_, 2, by omega, fun i j ↦ ?_⟩,
    Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [twoPatchDispersalMatrix] <;> linarith
  · fin_cases i <;> fin_cases j <;>
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        twoPatchDispersalMatrix_apply_zero_zero, twoPatchDispersalMatrix_apply_zero_one,
        twoPatchDispersalMatrix_apply_one_zero, twoPatchDispersalMatrix_apply_one_one]
    · nlinarith
    · have h : (1 - p) * q + q * (1 - q) = q * ((1 - p) + (1 - q)) := by ring
      rw [h]; exact mul_pos hq0 hstay
    · have h : p * (1 - p) + (1 - q) * p = p * ((1 - p) + (1 - q)) := by ring
      rw [h]; exact mul_pos hp0 hstay
    · nlinarith
  · fin_cases i <;> fin_cases j <;> simp [twoPatchDispersalMatrix] <;> linarith
  · fin_cases j <;> simp [Fin.sum_univ_two, twoPatchDispersalMatrix]

theorem isPrimitiveProbMatrix_twoPatchDispersalMatrix_of_add_le_one {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q ≤ 1) :
    IsPrimitiveProbMatrix (twoPatchDispersalMatrix p q) :=
  isPrimitiveProbMatrix_twoPatchDispersalMatrix hp0 hq0 (by linarith) (by linarith) (by linarith)

/-- Closed-form normalized right Perron eigenvector `(q / (p + q), p / (p + q))ᵀ` of the `2 × 2`
dispersal matrix (`ADE2019.tex`, lines 1323–1325). -/
theorem perronProbVec_twoPatchDispersalMatrix {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hstay : 0 < (1 - p) + (1 - q)) :
    perronProbVec (twoPatchDispersalMatrix p q) = ![q / (p + q), p / (p + q)] := by
  have hM := isPrimitiveProbMatrix_twoPatchDispersalMatrix hp0 hq0 hp1 hq1 hstay
  have hpq : p + q ≠ 0 := (add_pos hp0 hq0).ne'
  symm
  refine hM.eq_perronProbVec_of_mulVec_eq_self ?_ ?_
  · ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        twoPatchDispersalMatrix_apply_zero_zero, twoPatchDispersalMatrix_apply_zero_one,
        twoPatchDispersalMatrix_apply_one_zero, twoPatchDispersalMatrix_apply_one_one] <;>
      field_simp <;> ring
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring

end TwoByTwo

end
end

end Papers.arxiv_2402_04803
