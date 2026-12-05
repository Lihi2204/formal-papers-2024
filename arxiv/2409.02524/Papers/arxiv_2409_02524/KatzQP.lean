module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import Papers.arxiv_2409_02524.Katz
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quadratic Programming Formulation for Katz Centrality Enforcement

Section 3.1 (`\label{sec:QP-Katz}`) of Cipolla–Durastante–Meini
(`arXiv:2409.02524v2`): Kronecker vectorization (`eq:p1katz_ref`), pattern projector `P_M`
(`eq:p1katz_ref2`), shifted nonnegative QP (`eq:QP1`), standard convex QP block form
(`eq:p1katz_standard_form_L1_Final`, `eq:Katz_QP_Formulation_Blocks`), and symmetric
lower-triangular reduction (Remark 2).

## Main declarations

* `kroneckerRowMulId`, `allOnesMatrix`, `PatternVecIdx`, `patternProj`, `patternMatrix`.
* `IsKatzQPRefFeasible`, `IsKatzReducedFeasible`, `IsKatzShiftedFeasible`, `katzShiftedObjective`,
  `isKatzLinearFeasible_iff_katzQPRefFeasible`, `isKatzLinearFeasible_iff_katzReducedFeasible`,
  `isKatzReducedFeasible_iff_katzShiftedFeasible`.
* `KatzQPVar`, `KatzQPCon`, `katzQPQ`, `katzQPc`, `katzQPL`, `katzQPb`, `katzQPQ_posSemidef`,
  `IsKatzStandardQPFeasible`, `katzStandardQPObjective`,
  `isMin_katzShiftedObjective_iff_isMin_katzStandardQPObjective`.
* `LowerPatternVecIdx`, `lowerPatternProj`, `symmFromLower`, `frobeniusNorm_sq_symmFromLower`,
  `entryL1Norm_symmFromLower`, `isKatzLinearFeasible_symmFromLower_iff`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`),
Section 3.1 (`\label{sec:QP-Katz}`), including Remark 2.
-/

public section
namespace Papers.arxiv_2409_02524
open scoped BigOperators Matrix Kronecker

section VectorizationOperators
variable {ι : Type*}

/-- Kronecker operator `uᵀ ⊗ I` acting on column-wise vectorizations `Δ.vec`. -/
def kroneckerRowMulId [DecidableEq ι] (u : ι → ℝ) : Matrix ι (ι × ι) ℝ :=
  Matrix.reindex (Equiv.punitProd ι) (Equiv.refl _)
    (Matrix.replicateRow Unit u ⊗ₖ (1 : Matrix ι ι ℝ))
theorem kroneckerRowMulId_def [DecidableEq ι] (u : ι → ℝ) :
    kroneckerRowMulId u = Matrix.reindex (Equiv.punitProd ι) (Equiv.refl _)
      (Matrix.replicateRow Unit u ⊗ₖ (1 : Matrix ι ι ℝ)) := by rfl
@[simp] theorem kroneckerRowMulId_apply [DecidableEq ι] (u : ι → ℝ) (i : ι) (p : ι × ι) :
    kroneckerRowMulId u i p = if i = p.2 then u p.1 else 0 := by
  rw [kroneckerRowMulId_def, Matrix.reindex_apply]
  simp [Matrix.replicateRow_apply, Matrix.one_apply]
theorem kroneckerRowMulId_mulVec_vec [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    kroneckerRowMulId u *ᵥ Δ.vec = Δ *ᵥ u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerRowMulId_apply,
    Matrix.vec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [mul_comm]

/-- All-ones square matrix `J = 1 * 1ᵀ`. -/
def allOnesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
theorem allOnesMatrix_def (ι : Type*) :
    allOnesMatrix ι = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by rfl
@[simp] theorem allOnesMatrix_apply (ι : Type*) (i j : ι) : allOnesMatrix ι i j = 1 := by
  simp [allOnesMatrix_def, Matrix.vecMulVec_apply]
/-- For `{0, 1}`-valued `M`, `diag(vec(1 1ᵀ - M ⊙ 1 1ᵀ)) vec(Δ) = 0 ↔ Δ ∈ 𝕊(M)`. -/
theorem diagonal_vec_allOnes_sub_hadamard_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (Δ : Matrix ι ι ℝ) :
    Matrix.diagonal (allOnesMatrix ι - M ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ↔
      InPattern M Δ := by
  rw [funext_iff, Prod.forall, @forall_comm ι ι, inPattern_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.mulVec_diagonal, Matrix.vec, Matrix.sub_apply, Matrix.hadamard_apply,
    allOnesMatrix_apply, mul_one, Pi.zero_apply]
  rcases hM i j with h | h <;> simp [h]
theorem katzObjective_eq_vec [Fintype ι] (β : ℝ) (Δ : Matrix ι ι ℝ) :
    katzObjective β Δ = β * Matrix.vecL2Norm Δ.vec ^ 2 + (1 - β) * Matrix.l1VecNorm Δ.vec := by
  rw [katzObjective_apply, frobeniusNorm_eq_vecL2Norm_vec, entryL1Norm_eq_l1VecNorm_vec]
end VectorizationOperators

section PatternProjector
variable {ι : Type*}

/-- Column-wise vectorization indices of nonzero entries of `M`: pairs `(j, i)` with `M i j ≠ 0`.
-/
@[expose] def PatternVecIdx (M : Matrix ι ι ℝ) : Type _ := {p : ι × ι // M p.2 p.1 ≠ 0}
/-- `Fintype` instance on `PatternVecIdx M` inherited from `ι × ι`. -/
noncomputable instance instFintypePatternVecIdx [Fintype ι] (M : Matrix ι ι ℝ) :
    Fintype (PatternVecIdx M) := by
  classical exact Subtype.fintype fun p : ι × ι ↦ M p.2 p.1 ≠ 0
/-- `DecidableEq` instance on `PatternVecIdx M`. -/
instance instDecidableEqPatternVecIdx [DecidableEq ι] (M : Matrix ι ι ℝ) :
    DecidableEq (PatternVecIdx M) := Subtype.instDecidableEq

section
variable [Fintype ι]
/-- Bijection between `PatternVecIdx M` (column-major) and `supportPairs M` (row-major). -/
noncomputable def patternVecIdxEquiv (M : Matrix ι ι ℝ) : PatternVecIdx M ≃ supportPairs M where
  toFun q := ⟨(q.1.2, q.1.1), (mem_supportPairs_iff M (q.1.2, q.1.1)).mpr q.2⟩
  invFun r := ⟨(r.1.2, r.1.1), (mem_supportPairs_iff M r.1).mp r.2⟩
  left_inv q := by cases q; rfl
  right_inv r := by cases r; rfl
theorem card_patternVecIdx (M : Matrix ι ι ℝ) :
    Fintype.card (PatternVecIdx M) = patternCount M := by
  rw [Fintype.card_congr (patternVecIdxEquiv M), Fintype.card_coe, patternCount_def]
theorem card_le_patternCount_of_degreeVec_pos {M : Matrix ι ι ℝ}
    (hrow : ∀ i, 0 < degreeVec M i) : Fintype.card ι ≤ patternCount M := by
  have hex : ∀ i, ∃ j, M i j ≠ 0 := fun i ↦ by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by simpa [rowSupportCount_apply] using rowSupportCount_pos_of_degreeVec_pos (hrow i))
    exact ⟨j, (mem_rowSupport_iff M i j).mp hj⟩
  choose f hf using hex; rw [← card_patternVecIdx M]
  exact Fintype.card_le_of_injective (fun i ↦ (⟨(f i, i), hf i⟩ : PatternVecIdx M))
    fun _ _ h ↦ congrArg (fun q : PatternVecIdx M ↦ q.1.2) h
end

variable [DecidableEq ι]
/-- Orthogonal pattern projector `P_M` selecting the entries indexed by `PatternVecIdx M`. -/
def patternProj (M : Matrix ι ι ℝ) : Matrix (PatternVecIdx M) (ι × ι) ℝ :=
  fun q p ↦ if q.1 = p then 1 else 0
theorem patternProj_def (M : Matrix ι ι ℝ) :
    patternProj M = fun q p ↦ if q.1 = p then 1 else 0 := by rfl
@[simp] theorem patternProj_apply (M : Matrix ι ι ℝ) (q : PatternVecIdx M) (p : ι × ι) :
    patternProj M q p = if q.1 = p then 1 else 0 := by rfl
theorem patternProj_mem_zero_one (M : Matrix ι ι ℝ) (q : PatternVecIdx M) (p : ι × ι) :
    patternProj M q p = 0 ∨ patternProj M q p = 1 := by rw [patternProj_apply]; split_ifs <;> simp

variable [Fintype ι]
@[simp] theorem patternProj_mulVec (M : Matrix ι ι ℝ) (v : ι × ι → ℝ) (q : PatternVecIdx M) :
    (patternProj M *ᵥ v) q = v q.1 := by simp [Matrix.mulVec, dotProduct, patternProj_apply]
theorem transpose_patternProj_mulVec_of_ne_zero (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ)
    {p : ι × ι} (hp : M p.2 p.1 ≠ 0) : ((patternProj M)ᵀ *ᵥ x) p = x ⟨p, hp⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, patternProj_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨p, hp⟩ (fun q _ hq ↦ by simp [show q.1 ≠ p from fun h ↦
    hq (Subtype.ext h)]) fun h ↦ (h (Finset.mem_univ _)).elim]; simp
theorem transpose_patternProj_mulVec_of_eq_zero (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ)
    {p : ι × ι} (hp : M p.2 p.1 = 0) : ((patternProj M)ᵀ *ᵥ x) p = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, patternProj_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by have hq : q.1 ≠ p := fun h ↦ q.2 (h ▸ hp); simp [hq]
@[simp] theorem patternProj_mul_transpose (M : Matrix ι ι ℝ) :
    patternProj M * (patternProj M)ᵀ = 1 := by
  ext q₁ q₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, patternProj_apply,
    Matrix.one_apply]
  by_cases h : q₁ = q₂
  · subst h; simp
  · have hsum : ∑ p : ι × ι,
        (if q₁.1 = p then (1 : ℝ) else 0) * (if q₂.1 = p then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hne : q₁.1 ≠ q₂.1 := fun heq ↦ h (Subtype.ext heq); split_ifs <;> simp_all
    simp only [hsum, h, ↓reduceIte]
theorem patternProj_mulVec_transpose_mulVec (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    patternProj M *ᵥ ((patternProj M)ᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, patternProj_mul_transpose, Matrix.one_mulVec]

private lemma sum_comp_transpose_patternProj (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ)
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ p : ι × ι, f (((patternProj M)ᵀ *ᵥ x) p) = ∑ q : PatternVecIdx M, f (x q) :=
  (Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (fun q ↦ f (x q)) (fun p ↦ f (((patternProj M)ᵀ *ᵥ x) p))
    (fun p hp ↦ by
      rw [transpose_patternProj_mulVec_of_eq_zero M x (not_not.mp fun h ↦ hp ⟨⟨p, h⟩, rfl⟩), hf])
    fun q ↦ congrArg f (transpose_patternProj_mulVec_of_ne_zero M x q.2).symm).symm
theorem vecL2Norm_transpose_mulVec_patternProj (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    Matrix.vecL2Norm ((patternProj M)ᵀ *ᵥ x) = Matrix.vecL2Norm x := by
  rw [vecL2Norm_eq_sqrt_sum_sq, vecL2Norm_eq_sqrt_sum_sq,
    sum_comp_transpose_patternProj M x (f := (· ^ 2)) (by norm_num)]
theorem l1VecNorm_transpose_mulVec_patternProj (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    Matrix.l1VecNorm ((patternProj M)ᵀ *ᵥ x) = Matrix.l1VecNorm x := by
  rw [Matrix.l1VecNorm_def, Matrix.l1VecNorm_def, sum_comp_transpose_patternProj M x abs_zero]
theorem transpose_patternProj_mulVec_patternProj_vec_of_inPattern {M Δ : Matrix ι ι ℝ}
    (hΔ : InPattern M Δ) : (patternProj M)ᵀ *ᵥ (patternProj M *ᵥ Δ.vec) = Δ.vec := by
  ext p; by_cases hp : M p.2 p.1 = 0
  · rw [transpose_patternProj_mulVec_of_eq_zero M _ hp]; exact (hΔ.eq_zero hp).symm
  · rw [transpose_patternProj_mulVec_of_ne_zero M _ hp]; exact patternProj_mulVec M Δ.vec ⟨p, hp⟩

/-- Reconstruct a matrix in `𝕊(M)` from its compressed coordinate vector `x` via `P_Mᵀ x`. -/
noncomputable def patternMatrix (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ((patternProj M)ᵀ *ᵥ x) (j, i)
theorem patternMatrix_def (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    patternMatrix M x = Matrix.of fun i j ↦ ((patternProj M)ᵀ *ᵥ x) (j, i) := by rfl
@[simp] theorem patternMatrix_apply (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) (i j : ι) :
    patternMatrix M x i j = ((patternProj M)ᵀ *ᵥ x) (j, i) := by rfl
@[simp] theorem vec_patternMatrix (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    (patternMatrix M x).vec = (patternProj M)ᵀ *ᵥ x := by ext p; rfl
theorem inPattern_patternMatrix (M : Matrix ι ι ℝ) (x : PatternVecIdx M → ℝ) :
    InPattern M (patternMatrix M x) :=
  (inPattern_iff).mpr fun _ _ hij ↦ transpose_patternProj_mulVec_of_eq_zero M x hij
theorem patternMatrix_patternProj_vec_of_inPattern {M Δ : Matrix ι ι ℝ} (hΔ : InPattern M Δ) :
    patternMatrix M (patternProj M *ᵥ Δ.vec) = Δ := by
  rw [← Matrix.vec_inj, vec_patternMatrix]
  exact transpose_patternProj_mulVec_patternProj_vec_of_inPattern hΔ
end PatternProjector

section ReformulationChain
/-- Scaled shifted objective `‖xBar - a‖₂² + τ ‖xBar - a‖₁` (`eq:QP1`). -/
noncomputable def katzShiftedObjective {n : Type*} [Fintype n] (τ : ℝ) (a xBar : n → ℝ) : ℝ :=
  Matrix.vecL2Norm (xBar - a) ^ 2 + τ * Matrix.l1VecNorm (xBar - a)
theorem katzShiftedObjective_def {n : Type*} [Fintype n] (τ : ℝ) (a : n → ℝ) :
    katzShiftedObjective τ a =
      fun xBar ↦ Matrix.vecL2Norm (xBar - a) ^ 2 + τ * Matrix.l1VecNorm (xBar - a) := by rfl
@[simp] theorem katzShiftedObjective_apply {n : Type*} [Fintype n] (τ : ℝ) (a xBar : n → ℝ) :
    katzShiftedObjective τ a xBar =
      Matrix.vecL2Norm (xBar - a) ^ 2 + τ * Matrix.l1VecNorm (xBar - a) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Feasibility predicate for the full vectorized Katz problem (`eq:p1katz_ref`). -/
def IsKatzQPRefFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) : Prop :=
  kroneckerRowMulId μHat *ᵥ Δ.vec = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧
    Matrix.diagonal (allOnesMatrix ι - M ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧ -(A.vec) ≤ Δ.vec
theorem isKatzQPRefFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzQPRefFeasible M A α μHat Δ ↔ kroneckerRowMulId μHat *ᵥ Δ.vec =
      α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧
        Matrix.diagonal (allOnesMatrix ι - M ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧
        -(A.vec) ≤ Δ.vec := by rfl
@[simp] theorem isKatzQPRefFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ}
    {Δ : Matrix ι ι ℝ} : IsKatzQPRefFeasible M A α μHat Δ ↔ kroneckerRowMulId μHat *ᵥ Δ.vec =
      α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧
        Matrix.diagonal (allOnesMatrix ι - M ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧
        -(A.vec) ≤ Δ.vec := by rfl
/-- Feasibility predicate for the pattern-reduced formulation (`eq:p1katz_ref2`). -/
def IsKatzReducedFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (x : PatternVecIdx M → ℝ) : Prop :=
  (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ x = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧
    -(patternProj M *ᵥ A.vec) ≤ x
theorem isKatzReducedFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (x : PatternVecIdx M → ℝ) : IsKatzReducedFeasible M A α μHat x ↔
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ x =
        α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧ -(patternProj M *ᵥ A.vec) ≤ x := by rfl
@[simp] theorem isKatzReducedFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ}
    {x : PatternVecIdx M → ℝ} : IsKatzReducedFeasible M A α μHat x ↔
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ x =
        α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat ∧ -(patternProj M *ᵥ A.vec) ≤ x := by rfl
/-- Feasibility predicate for the shifted nonnegative QP formulation (`eq:QP1`). -/
def IsKatzShiftedFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (xBar : PatternVecIdx M → ℝ) : Prop :=
  (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ xBar = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
      kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)) ∧
    (0 : PatternVecIdx M → ℝ) ≤ xBar
theorem isKatzShiftedFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (xBar : PatternVecIdx M → ℝ) : IsKatzShiftedFeasible M A α μHat xBar ↔
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ xBar = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
        kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)) ∧
        (0 : PatternVecIdx M → ℝ) ≤ xBar := by rfl
@[simp] theorem isKatzShiftedFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ}
    {xBar : PatternVecIdx M → ℝ} : IsKatzShiftedFeasible M A α μHat xBar ↔
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ xBar = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
        kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)) ∧
        (0 : PatternVecIdx M → ℝ) ≤ xBar := by rfl

private lemma katzLinearEq_iff_kronecker {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    (μHat : ι → ℝ) : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) ↔
      kroneckerRowMulId μHat *ᵥ Δ.vec = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat := by
  rw [kroneckerRowMulId_mulVec_vec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, funext_iff, funext_iff]
  refine forall_congr' fun _ ↦ ?_; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply]; constructor <;> intro h <;> field_simp [hα] at h ⊢ <;> linarith

/-- Equivalence between `eq:p1katz` and `eq:p1katz_ref` when `α ≠ 0` and `M ∈ {0, 1}^{n × n}`. -/
theorem isKatzLinearFeasible_iff_katzQPRefFeasible {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzLinearFeasible M A α μHat Δ ↔ IsKatzQPRefFeasible M A α μHat Δ := by
  have hle : -(A.vec) ≤ Δ.vec ↔ ∀ i j, 0 ≤ (A + Δ) i j := by
    rw [Pi.le_def, Prod.forall, @forall_comm ι ι]
    exact forall₂_congr fun i j ↦ by simp only [Pi.neg_apply, Matrix.vec, Matrix.add_apply]; exact
      neg_le_iff_add_nonneg'
  rw [isKatzLinearFeasible_def, isKatzQPRefFeasible_def, katzLinearEq_iff_kronecker hα μHat,
    ← diagonal_vec_allOnes_sub_hadamard_mulVec_eq_zero_iff hM Δ, ← hle]; tauto

/-- Equivalence between `eq:p1katz` on `patternMatrix M x` and `eq:p1katz_ref2`. -/
theorem isKatzLinearFeasible_patternMatrix_iff {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    (hA : ∀ i j, 0 ≤ A i j) (μHat : ι → ℝ) (x : PatternVecIdx M → ℝ) :
    IsKatzLinearFeasible M A α μHat (patternMatrix M x) ↔
      IsKatzReducedFeasible M A α μHat x := by
  rw [isKatzLinearFeasible_def, isKatzReducedFeasible_def, katzLinearEq_iff_kronecker hα μHat,
    vec_patternMatrix, Matrix.mulVec_mulVec]
  refine ⟨fun ⟨_, hlin, hnn⟩ ↦ ⟨hlin, fun ⟨⟨j, i⟩, hM⟩ ↦ ?_⟩,
    fun ⟨hlin, hle⟩ ↦ ⟨inPattern_patternMatrix M x, hlin, fun i j ↦ ?_⟩⟩
  · have hq := hnn i j; rw [Matrix.add_apply, patternMatrix_apply,
      transpose_patternProj_mulVec_of_ne_zero M x hM] at hq
    have hproj := patternProj_mulVec M A.vec ⟨(j, i), hM⟩
    change -((patternProj M *ᵥ A.vec) ⟨(j, i), hM⟩) ≤ x ⟨(j, i), hM⟩
    rw [hproj]; exact neg_le_iff_add_nonneg'.mpr hq
  · by_cases hM : M i j = 0
    · rw [Matrix.add_apply, (inPattern_patternMatrix M x).eq_zero hM, add_zero]; exact hA i j
    · have hq := hle ⟨(j, i), hM⟩; have hproj := patternProj_mulVec M A.vec ⟨(j, i), hM⟩
      change -((patternProj M *ᵥ A.vec) ⟨(j, i), hM⟩) ≤ x ⟨(j, i), hM⟩ at hq; rw [hproj] at hq
      rw [Matrix.add_apply, patternMatrix_apply, transpose_patternProj_mulVec_of_ne_zero M x hM]
      exact neg_le_iff_add_nonneg'.mp hq

/-- Equivalence between `eq:p1katz` on `Δ ∈ 𝕊(M)` and `eq:p1katz_ref2` on `P_M vec(Δ)`. -/
theorem isKatzLinearFeasible_iff_katzReducedFeasible {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    (hA : ∀ i j, 0 ≤ A i j) (μHat : ι → ℝ) {Δ : Matrix ι ι ℝ} (hΔ : InPattern M Δ) :
    IsKatzLinearFeasible M A α μHat Δ ↔
      IsKatzReducedFeasible M A α μHat (patternProj M *ᵥ Δ.vec) := by
  conv_lhs => rw [← patternMatrix_patternProj_vec_of_inPattern hΔ]
  exact isKatzLinearFeasible_patternMatrix_iff hα hA μHat _
/-- Existence of a linear Katz-feasible perturbation `Δ` is equivalent to reduced-coordinate
feasibility. -/
theorem exists_isKatzLinearFeasible_iff_exists_katzReducedFeasible {M A : Matrix ι ι ℝ} {α : ℝ}
    (hα : α ≠ 0) (hA : ∀ i j, 0 ≤ A i j) (μHat : ι → ℝ) :
    (∃ Δ : Matrix ι ι ℝ, IsKatzLinearFeasible M A α μHat Δ) ↔
      ∃ x : PatternVecIdx M → ℝ, IsKatzReducedFeasible M A α μHat x :=
  ⟨fun ⟨Δ, hΔ⟩ ↦ ⟨patternProj M *ᵥ Δ.vec, (isKatzLinearFeasible_iff_katzReducedFeasible hα hA μHat
      ((isKatzLinearFeasible_def M A α μHat Δ).mp hΔ).1).mp hΔ⟩,
    fun ⟨x, hx⟩ ↦ ⟨patternMatrix M x,
      (isKatzLinearFeasible_patternMatrix_iff hα hA μHat x).mpr hx⟩⟩

/-- Equivalence between `eq:p1katz_ref2` and `eq:QP1` via `xBar = x + P_M vec(A)`. -/
theorem isKatzReducedFeasible_iff_katzShiftedFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (x : PatternVecIdx M → ℝ) : IsKatzReducedFeasible M A α μHat x ↔
      IsKatzShiftedFeasible M A α μHat (x + patternProj M *ᵥ A.vec) := by
  rw [isKatzReducedFeasible_def, isKatzShiftedFeasible_def, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec (patternProj M *ᵥ A.vec) (kroneckerRowMulId μHat) (patternProj M)ᵀ]
  exact and_congr ⟨fun h ↦ by rw [h], add_right_cancel⟩ (by
    simp only [Pi.le_def, Pi.neg_apply, Pi.zero_apply, Pi.add_apply]
    exact forall_congr' fun _ ↦ neg_le_iff_add_nonneg)
/-- Identity relating `katzObjective β` on `patternMatrix M x` to `katzShiftedObjective`. -/
theorem katzObjective_patternMatrix_eq_mul_katzShiftedObjective {M A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : β ≠ 0) (x : PatternVecIdx M → ℝ) :
    katzObjective β (patternMatrix M x) = β * katzShiftedObjective ((1 - β) / β)
      (patternProj M *ᵥ A.vec) (x + patternProj M *ᵥ A.vec) := by
  rw [katzObjective_eq_vec, vec_patternMatrix, vecL2Norm_transpose_mulVec_patternProj,
    l1VecNorm_transpose_mulVec_patternProj, katzShiftedObjective_apply, add_sub_cancel_right]
  field_simp [hβ]
end ReformulationChain

section StandardQP
variable {ι : Type*}

/-- Variable index type `(n_{P_M} ⊕ n_{P_M}) ⊕ n_{P_M}` for `eq:p1katz_standard_form_L1_Final`. -/
abbrev KatzQPVar (M : Matrix ι ι ℝ) : Type _ :=
  (PatternVecIdx M ⊕ PatternVecIdx M) ⊕ PatternVecIdx M
/-- Constraint index type `ι ⊕ n_{P_M}` for the standard QP equality constraints. -/
abbrev KatzQPCon (M : Matrix ι ι ℝ) : Type _ := ι ⊕ PatternVecIdx M
section
variable [Fintype ι]
theorem card_katzQPVar (M : Matrix ι ι ℝ) : Fintype.card (KatzQPVar M) = 3 * patternCount M := by
  simp only [Fintype.card_sum, card_patternVecIdx]; ring
theorem card_katzQPCon (M : Matrix ι ι ℝ) :
    Fintype.card (KatzQPCon M) = Fintype.card ι + patternCount M := by
  simp only [Fintype.card_sum, card_patternVecIdx]
end

variable [DecidableEq ι]
/-- Quadratic Hessian matrix `Q = blkdiag(2 I, 0, 0)` in `eq:Katz_QP_Formulation_Blocks`. -/
def katzQPQ (M : Matrix ι ι ℝ) : Matrix (KatzQPVar M) (KatzQPVar M) ℝ :=
  Matrix.fromBlocks3 ((2 : ℝ) • 1) 0 0 0 0 0 0 0 0
theorem katzQPQ_def (M : Matrix ι ι ℝ) :
    katzQPQ M = Matrix.fromBlocks3 ((2 : ℝ) • 1) 0 0 0 0 0 0 0 0 := by rfl
theorem katzQPQ_isSymm (M : Matrix ι ι ℝ) : (katzQPQ M).IsSymm := by
  rw [Matrix.IsSymm, katzQPQ_def, Matrix.fromBlocks3_transpose]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero]
theorem katzQPQ_mulVec_vec3 [Fintype ι] (M : Matrix ι ι ℝ) (xBar lPos lNeg : PatternVecIdx M → ℝ) :
    katzQPQ M *ᵥ Matrix.vec3 xBar lPos lNeg = Matrix.vec3 ((2 : ℝ) • xBar) 0 0 := by
  rw [katzQPQ_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]
/-- Positive semidefiniteness of the standard QP Hessian `katzQPQ M`. -/
theorem katzQPQ_posSemidef [Finite ι] (M : Matrix ι ι ℝ) : (katzQPQ M).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (katzQPQ_isSymm M)) fun x ↦ ?_
  rw [← Matrix.vec3_surjective x, star_trivial, katzQPQ_mulVec_vec3, Matrix.dotProduct_vec3,
    dotProduct_zero, dotProduct_zero, add_zero, add_zero]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun q _ ↦ by nlinarith [sq_nonneg (x (Sum.inl (Sum.inl q)))]

variable [Fintype ι]
/-- Linear cost vector `c = (-2 P_M vec(A); τ 1; τ 1)` with `τ = (1 - β) / β`. -/
noncomputable def katzQPc (M A : Matrix ι ι ℝ) (β : ℝ) : KatzQPVar M → ℝ :=
  Matrix.vec3 ((-2 : ℝ) • (patternProj M *ᵥ A.vec)) (fun _ ↦ (1 - β) / β) (fun _ ↦ (1 - β) / β)
theorem katzQPc_def (M A : Matrix ι ι ℝ) (β : ℝ) :
    katzQPc M A β = Matrix.vec3 ((-2 : ℝ) • (patternProj M *ᵥ A.vec))
      (fun _ ↦ (1 - β) / β) (fun _ ↦ (1 - β) / β) := by rfl
/-- Constraint matrix `L = [(μHatᵀ ⊗ I) P_Mᵀ, 0, 0; -I, I, -I]`. -/
noncomputable def katzQPL (M : Matrix ι ι ℝ) (μHat : ι → ℝ) :
    Matrix (KatzQPCon M) (KatzQPVar M) ℝ :=
  Matrix.fromBlocks (Matrix.fromCols (kroneckerRowMulId μHat * (patternProj M)ᵀ) 0) 0
    (Matrix.fromCols (-1) 1) (-1)
theorem katzQPL_def (M : Matrix ι ι ℝ) (μHat : ι → ℝ) :
    katzQPL M μHat = Matrix.fromBlocks (Matrix.fromCols
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) 0) 0 (Matrix.fromCols (-1) 1) (-1) := by rfl
/-- Right-hand side vector `b` in `eq:Katz_QP_Formulation_Blocks`. -/
noncomputable def katzQPb (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ) : KatzQPCon M → ℝ :=
  Sum.elim (α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
    kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)))
    (-(patternProj M *ᵥ A.vec))
theorem katzQPb_def (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ) :
    katzQPb M A α μHat = Sum.elim (α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
      kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)))
      (-(patternProj M *ᵥ A.vec)) := by rfl
/-- Standard QP objective `(1/2) xᵀ Q x + cᵀ x` (`eq:p1katz_standard_form_L1_Final`). -/
noncomputable def katzStandardQPObjective (M A : Matrix ι ι ℝ) (β : ℝ)
    (x : KatzQPVar M → ℝ) : ℝ := (1 / 2 : ℝ) * (x ⬝ᵥ katzQPQ M *ᵥ x) + katzQPc M A β ⬝ᵥ x
theorem katzStandardQPObjective_def (M A : Matrix ι ι ℝ) (β : ℝ) :
    katzStandardQPObjective M A β =
      fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ katzQPQ M *ᵥ x) + katzQPc M A β ⬝ᵥ x := by rfl
@[simp] theorem katzStandardQPObjective_apply (M A : Matrix ι ι ℝ) (β : ℝ)
    (x : KatzQPVar M → ℝ) : katzStandardQPObjective M A β x =
      (1 / 2 : ℝ) * (x ⬝ᵥ katzQPQ M *ᵥ x) + katzQPc M A β ⬝ᵥ x := by rfl
/-- Feasibility predicate `L x = b ∧ 0 ≤ x` for `eq:p1katz_standard_form_L1_Final`. -/
def IsKatzStandardQPFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (x : KatzQPVar M → ℝ) : Prop :=
  katzQPL M μHat *ᵥ x = katzQPb M A α μHat ∧ (0 : KatzQPVar M → ℝ) ≤ x
theorem isKatzStandardQPFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (x : KatzQPVar M → ℝ) : IsKatzStandardQPFeasible M A α μHat x ↔
      katzQPL M μHat *ᵥ x = katzQPb M A α μHat ∧ (0 : KatzQPVar M → ℝ) ≤ x := by rfl
@[simp] theorem isKatzStandardQPFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ}
    {x : KatzQPVar M → ℝ} : IsKatzStandardQPFeasible M A α μHat x ↔
      katzQPL M μHat *ᵥ x = katzQPb M A α μHat ∧ (0 : KatzQPVar M → ℝ) ≤ x := by rfl

@[simp] theorem katzQPL_mulVec_vec3 (M : Matrix ι ι ℝ) (μHat : ι → ℝ)
    (xBar lPos lNeg : PatternVecIdx M → ℝ) : katzQPL M μHat *ᵥ Matrix.vec3 xBar lPos lNeg =
      Sum.elim ((kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ xBar) (-xBar + lPos - lNeg) := by
  rw [katzQPL_def, Matrix.vec3_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  refine congrArg₂ Sum.elim ?_ ?_ <;>
    rw [← Sum.elim_comp_inl_inr (Sum.elim xBar lPos), Matrix.fromCols_mulVec_sumElim] <;>
    simp [Matrix.neg_mulVec, sub_eq_add_neg, add_assoc]

theorem katzQPL_mulVec_vec3_eq_katzQPb_iff (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (xBar lPos lNeg : PatternVecIdx M → ℝ) :
    katzQPL M μHat *ᵥ Matrix.vec3 xBar lPos lNeg = katzQPb M A α μHat ↔
      (kroneckerRowMulId μHat * (patternProj M)ᵀ) *ᵥ xBar = α⁻¹ • (μHat - fun _ ↦ 1) - A *ᵥ μHat +
          kroneckerRowMulId μHat *ᵥ ((patternProj M)ᵀ *ᵥ (patternProj M *ᵥ A.vec)) ∧
        lPos - lNeg = xBar - patternProj M *ᵥ A.vec := by
  rw [katzQPL_mulVec_vec3, katzQPb_def, funext_iff, Sum.forall, funext_iff, funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma posPart_sub_negPart (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with h | h <;> simp [h]
private lemma posPart_add_negPart (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]

private lemma isKatzStandardQPFeasible_posPart_negPart {M A : Matrix ι ι ℝ} {α : ℝ}
    {μHat : ι → ℝ} {xBar : PatternVecIdx M → ℝ} (h : IsKatzShiftedFeasible M A α μHat xBar) :
    let a := patternProj M *ᵥ A.vec; IsKatzStandardQPFeasible M A α μHat
      (Matrix.vec3 xBar (fun q ↦ max (xBar q - a q) 0) (fun q ↦ max (-(xBar q - a q)) 0)) := by
  obtain ⟨hlin, hx⟩ := (isKatzShiftedFeasible_def M A α μHat xBar).mp h
  refine ⟨(katzQPL_mulVec_vec3_eq_katzQPb_iff ..).mpr
    ⟨hlin, funext fun _ ↦ posPart_sub_negPart _⟩, ?_⟩
  rintro ((q | q) | q)
  · rw [Pi.zero_apply, Matrix.vec3_inl_inl]; exact hx q
  · rw [Pi.zero_apply, Matrix.vec3_inl_inr]; exact le_max_right _ _
  · rw [Pi.zero_apply, Matrix.vec3_inr]; exact le_max_right _ _

/-- Feasibility equivalence between `eq:QP1` (`IsKatzShiftedFeasible`) and
`eq:p1katz_standard_form_L1_Final` (`IsKatzStandardQPFeasible`). -/
theorem isKatzShiftedFeasible_iff_exists_standardQP (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (xBar : PatternVecIdx M → ℝ) : IsKatzShiftedFeasible M A α μHat xBar ↔
      ∃ lPos lNeg : PatternVecIdx M → ℝ,
        IsKatzStandardQPFeasible M A α μHat (Matrix.vec3 xBar lPos lNeg) := by
  refine ⟨fun h ↦ ⟨_, _, isKatzStandardQPFeasible_posPart_negPart h⟩, fun ⟨_, _, hL, hnn⟩ ↦ ?_⟩
  rw [katzQPL_mulVec_vec3_eq_katzQPb_iff] at hL
  exact ⟨hL.1, fun q ↦ by simpa using hnn (Sum.inl (Sum.inl q))⟩

theorem katzStandardQPObjective_vec3_eq (M A : Matrix ι ι ℝ) (β : ℝ)
    (xBar lPos lNeg : PatternVecIdx M → ℝ) :
    katzStandardQPObjective M A β (Matrix.vec3 xBar lPos lNeg) =
      Matrix.vecL2Norm (xBar - patternProj M *ᵥ A.vec) ^ 2 -
        Matrix.vecL2Norm (patternProj M *ᵥ A.vec) ^ 2 +
        ((1 - β) / β) * (∑ q, lPos q + ∑ q, lNeg q) := by
  set a := patternProj M *ᵥ A.vec
  have hsq (v : PatternVecIdx M → ℝ) : Matrix.vecL2Norm v ^ 2 = ∑ q, v q ^ 2 :=
    vecL2Norm_sq_eq_sum_sq v
  rw [katzStandardQPObjective_apply, katzQPQ_mulVec_vec3, katzQPc_def, Matrix.dotProduct_vec3,
    Matrix.dotProduct_vec3, dotProduct_zero, dotProduct_zero, add_zero, add_zero, hsq, hsq]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have h1 : (1 / 2 : ℝ) * ∑ q, xBar q * (2 * xBar q) + ∑ q, (-2 : ℝ) * a q * xBar q =
      ∑ q, (xBar q - a q) ^ 2 - ∑ q, a q ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ q, ((1 - β) / β) * lPos q + ∑ q, ((1 - β) / β) * lNeg q =
      ((1 - β) / β) * (∑ q, lPos q + ∑ q, lNeg q) := by simp only [← Finset.mul_sum, mul_add]
  linarith [h1, h2]

theorem katzShiftedObjective_sub_le_katzStandardQPObjective (M A : Matrix ι ι ℝ) (α : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (μHat : ι → ℝ) (xBar lPos lNeg : PatternVecIdx M → ℝ)
    (hfeas : IsKatzStandardQPFeasible M A α μHat (Matrix.vec3 xBar lPos lNeg)) :
    katzShiftedObjective ((1 - β) / β) (patternProj M *ᵥ A.vec) xBar -
        Matrix.vecL2Norm (patternProj M *ᵥ A.vec) ^ 2 ≤
      katzStandardQPObjective M A β (Matrix.vec3 xBar lPos lNeg) := by
  set a := patternProj M *ᵥ A.vec
  obtain ⟨hL, hnn⟩ := (isKatzStandardQPFeasible_def M A α μHat _).mp hfeas
  have hdiff := ((katzQPL_mulVec_vec3_eq_katzQPb_iff M A α μHat xBar lPos lNeg).mp hL).2
  have hl1 : Matrix.l1VecNorm (xBar - a) ≤ ∑ q, lPos q + ∑ q, lNeg q := by
    rw [Matrix.l1VecNorm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hp : 0 ≤ lPos q := by simpa using hnn (Sum.inl (Sum.inr q))
    have hm : 0 ≤ lNeg q := by simpa using hnn (Sum.inr q)
    rw [Pi.sub_apply, show xBar q - a q = lPos q - lNeg q from (congrFun hdiff q).symm]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hm])
  rw [katzStandardQPObjective_vec3_eq, katzShiftedObjective_apply]
  linarith [mul_le_mul_of_nonneg_left hl1 (div_nonneg (sub_nonneg.mpr hβ1) hβ0.le)]

theorem katzStandardQPObjective_vec3_eq_of_posPart_negPart (M A : Matrix ι ι ℝ) (β : ℝ)
    (xBar : PatternVecIdx M → ℝ) : let a := patternProj M *ᵥ A.vec
    katzStandardQPObjective M A β
        (Matrix.vec3 xBar (fun q ↦ max (xBar q - a q) 0) (fun q ↦ max (-(xBar q - a q)) 0)) =
      katzShiftedObjective ((1 - β) / β) a xBar - Matrix.vecL2Norm a ^ 2 := by
  intro a
  have hl1 : ∑ q, max (xBar q - a q) 0 + ∑ q, max (-(xBar q - a q)) 0 =
      Matrix.l1VecNorm (xBar - a) := by
    rw [Matrix.l1VecNorm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ posPart_add_negPart _
  rw [katzStandardQPObjective_vec3_eq, katzShiftedObjective_apply, hl1]; ring

/-- Global-minimizer equivalence between `eq:QP1` and `eq:p1katz_standard_form_L1_Final`. -/
theorem isMin_katzShiftedObjective_iff_isMin_katzStandardQPObjective (M A : Matrix ι ι ℝ) (α : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (μHat : ι → ℝ) {xBar : PatternVecIdx M → ℝ} :
    let a := patternProj M *ᵥ A.vec
    (∀ yBar, IsKatzShiftedFeasible M A α μHat yBar →
        katzShiftedObjective ((1 - β) / β) a xBar ≤ katzShiftedObjective ((1 - β) / β) a yBar) ↔
      (∀ z : KatzQPVar M → ℝ, IsKatzStandardQPFeasible M A α μHat z →
        katzStandardQPObjective M A β (Matrix.vec3 xBar
            (fun q ↦ max (xBar q - a q) 0) (fun q ↦ max (-(xBar q - a q)) 0)) ≤
          katzStandardQPObjective M A β z) := by
  intro a; have heq_x := katzStandardQPObjective_vec3_eq_of_posPart_negPart M A β xBar
  refine ⟨fun hmin z hz ↦ ?_, fun hmin yBar hyBar ↦ ?_⟩
  · rw [← Matrix.vec3_surjective z] at hz ⊢
    linarith [hmin _ ((isKatzShiftedFeasible_iff_exists_standardQP M A α μHat _).mpr ⟨_, _, hz⟩),
      katzShiftedObjective_sub_le_katzStandardQPObjective M A α hβ0 hβ1 μHat _ _ _ hz]
  · have heq_y := katzStandardQPObjective_vec3_eq_of_posPart_negPart M A β yBar
    linarith [hmin _ (isKatzStandardQPFeasible_posPart_negPart hyBar)]
end StandardQP

section SymmetricPattern
variable {ι : Type*}

section
variable [LE ι]
/-- Lower-triangular pattern indices `{p : ι × ι // p.1 ≤ p.2 ∧ M p.2 p.1 ≠ 0}`. -/
@[expose] def LowerPatternVecIdx (M : Matrix ι ι ℝ) : Type _ :=
  {p : ι × ι // p.1 ≤ p.2 ∧ M p.2 p.1 ≠ 0}
/-- `Fintype` instance on `LowerPatternVecIdx M` inherited from `ι × ι`. -/
noncomputable instance instFintypeLowerPatternVecIdx [Fintype ι] (M : Matrix ι ι ℝ) :
    Fintype (LowerPatternVecIdx M) := by
  classical exact Subtype.fintype fun p : ι × ι ↦ p.1 ≤ p.2 ∧ M p.2 p.1 ≠ 0
/-- `DecidableEq` instance on `LowerPatternVecIdx M`. -/
instance instDecidableEqLowerPatternVecIdx [DecidableEq ι] (M : Matrix ι ι ℝ) :
    DecidableEq (LowerPatternVecIdx M) := Subtype.instDecidableEq
variable [DecidableEq ι]
/-- Projector onto the lower-triangular part of the sparsity pattern of `M`. -/
def lowerPatternProj (M : Matrix ι ι ℝ) : Matrix (LowerPatternVecIdx M) (ι × ι) ℝ :=
  fun q p ↦ if q.1 = p then 1 else 0
theorem lowerPatternProj_def (M : Matrix ι ι ℝ) :
    lowerPatternProj M = fun q p ↦ if q.1 = p then 1 else 0 := by rfl
@[simp] theorem lowerPatternProj_apply (M : Matrix ι ι ℝ) (q : LowerPatternVecIdx M)
    (p : ι × ι) : lowerPatternProj M q p = if q.1 = p then 1 else 0 := by rfl
@[simp] theorem lowerPatternProj_mulVec [Fintype ι] (M : Matrix ι ι ℝ) (v : ι × ι → ℝ)
    (q : LowerPatternVecIdx M) : (lowerPatternProj M *ᵥ v) q = v q.1 := by
  simp [Matrix.mulVec, dotProduct, lowerPatternProj_apply]
end

variable [LinearOrder ι]
/-- Reconstruct a symmetric matrix from its lower-triangular pattern coordinates. -/
noncomputable def symmFromLower (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) :
    Matrix ι ι ℝ := by
  classical exact fun i j ↦
    if hji : j ≤ i then (if hM : M i j ≠ 0 then x ⟨(j, i), hji, hM⟩ else 0)
    else (if hM : M j i ≠ 0 then x ⟨(i, j), le_of_not_ge hji, hM⟩ else 0)
theorem symmFromLower_def (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) :
    symmFromLower M x = by
      classical exact fun i j ↦
        if hji : j ≤ i then (if hM : M i j ≠ 0 then x ⟨(j, i), hji, hM⟩ else 0)
        else (if hM : M j i ≠ 0 then x ⟨(i, j), le_of_not_ge hji, hM⟩ else 0) := by rfl
@[simp] theorem symmFromLower_apply_le (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ)
    {i j : ι} (hji : j ≤ i) (hM : M i j ≠ 0) : symmFromLower M x i j = x ⟨(j, i), hji, hM⟩ := by
  classical rw [symmFromLower_def]; simp [hji, hM]
@[simp] theorem symmFromLower_apply_lt (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ)
    {i j : ι} (hij : i < j) (hM : M j i ≠ 0) :
    symmFromLower M x i j = x ⟨(i, j), hij.le, hM⟩ := by
  classical rw [symmFromLower_def]; simp [not_le.mpr hij, hM]

theorem symmFromLower_isSymm (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) :
    (symmFromLower M x).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, symmFromLower_def]; dsimp only
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.le, hij.not_ge]
  · rfl
  · simp [hji.le, hji.not_ge]
theorem inPattern_symmFromLower {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x : LowerPatternVecIdx M → ℝ) : InPattern M (symmFromLower M x) := by
  classical rw [inPattern_iff]; intro i j hij; have := (hM.apply i j).trans hij
  rw [symmFromLower_def]; dsimp only; split_ifs <;> simp_all

variable [Fintype ι]
private lemma sum_symmFromLower (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) {f : ℝ → ℝ}
    (hf : f 0 = 0) : ∑ i : ι, ∑ j : ι, f (symmFromLower M x i j) =
      ∑ q : LowerPatternVecIdx M, (if q.1.1 = q.1.2 then (1 : ℝ) else 2) * f (x q) := by
  classical
  let φ : ι × ι → {p : ι × ι // p.1 ≤ p.2} := fun (i, j) ↦
    if h : j ≤ i then ⟨(j, i), h⟩ else ⟨(i, j), le_of_not_ge h⟩
  let g (y : {p : ι × ι // p.1 ≤ p.2}) : ℝ :=
    if hM : M y.1.2 y.1.1 ≠ 0 then f (x ⟨y.1, y.2, hM⟩) else 0
  have hfg (p : ι × ι) : f (symmFromLower M x p.1 p.2) = g (φ p) := by
    rcases p with ⟨i, j⟩
    by_cases hji : j ≤ i <;> simp [φ, hji, g, symmFromLower_def] <;> split_ifs <;> simp [hf]
  have hcard (y : {p : ι × ι // p.1 ≤ p.2}) :
      Fintype.card {p : ι × ι // φ p = y} = if y.1.1 = y.1.2 then 1 else 2 := by
    rcases y with ⟨⟨a, b⟩, hab⟩; dsimp only; split_ifs with heq
    · subst heq; refine Fintype.card_eq_one_iff.mpr ⟨⟨(a, a), by simp [φ]⟩, fun ⟨⟨i, j⟩, hij⟩ ↦
        Subtype.ext (by simp only [φ] at hij; split_ifs at hij <;> cases hij <;> rfl)⟩
    · let e : {p : ι × ι // φ p = ⟨(a, b), hab⟩} ≃ Bool := ⟨fun p ↦ decide (p.1 = (b, a)),
        fun c ↦ if c then ⟨(b, a), by simp [φ, hab]⟩
          else ⟨(a, b), by simp [φ, not_le.mpr (lt_of_le_of_ne hab heq)]⟩,
        fun ⟨⟨i, j⟩, hij⟩ ↦ by simp only [φ] at hij; split_ifs at hij <;> cases hij <;> simp [heq],
        fun c ↦ by cases c <;> simp [heq]⟩
      exact (Fintype.card_congr e).trans Fintype.card_bool
  rw [← Fintype.sum_prod_type']
  simp_rw [hfg, ← Fintype.sum_fiberwise' φ g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard]
  exact (Fintype.sum_of_injective (fun q : LowerPatternVecIdx M ↦ (⟨q.1, q.2.1⟩ : _))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun p : {p : ι × ι // p.1 ≤ p.2} ↦ p.1) h)) _ _
    (fun y hy ↦ by
      by_cases hM : M y.1.2 y.1.1 ≠ 0
      · exact False.elim (hy ⟨⟨y.1, y.2, hM⟩, Subtype.ext rfl⟩)
      · simp [g, hM]) fun ⟨⟨a, b⟩, hab, hM⟩ ↦ by simp [g, hM]).symm

/-- Frobenius norm squared of a symmetric perturbation reconstructed from lower-triangular pattern
coordinates. -/
theorem frobeniusNorm_sq_symmFromLower (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) :
    frobeniusNorm (symmFromLower M x) ^ 2 =
      ∑ q : LowerPatternVecIdx M, (if q.1.1 = q.1.2 then (1 : ℝ) else 2) * (x q) ^ 2 := by
  rw [frobeniusNorm_sq, sum_symmFromLower M x (f := (· ^ 2)) (by norm_num)]
/-- Entrywise `ℓ¹` norm of a symmetric perturbation reconstructed from lower-triangular pattern
coordinates. -/
theorem entryL1Norm_symmFromLower (M : Matrix ι ι ℝ) (x : LowerPatternVecIdx M → ℝ) :
    Matrix.entryL1Norm (symmFromLower M x) =
      ∑ q : LowerPatternVecIdx M, (if q.1.1 = q.1.2 then (1 : ℝ) else 2) * |x q| := by
  rw [Matrix.entryL1Norm_def, sum_symmFromLower M x abs_zero]

variable [DecidableEq ι]
theorem symmFromLower_lowerPatternProj_vec {M Δ : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hΔ_symm : Δ.IsSymm) (hΔ_pat : InPattern M Δ) :
    symmFromLower M (lowerPatternProj M *ᵥ Δ.vec) = Δ := by
  have hle : ∀ a b, b ≤ a → symmFromLower M (lowerPatternProj M *ᵥ Δ.vec) a b = Δ a b := by
    intro a b hba; by_cases hMab : M a b = 0
    · rw [(inPattern_symmFromLower hM _).eq_zero hMab, hΔ_pat.eq_zero hMab]
    · rw [symmFromLower_apply_le M _ hba hMab]; exact lowerPatternProj_mulVec M Δ.vec _
  ext i j; rcases le_total j i with hji | hij
  · exact hle i j hji
  · rw [← (symmFromLower_isSymm M _).apply i j, ← hΔ_symm.apply i j]; exact hle j i hij
@[simp] theorem lowerPatternProj_mulVec_symmFromLower_vec (M : Matrix ι ι ℝ)
    (x : LowerPatternVecIdx M → ℝ) : lowerPatternProj M *ᵥ (symmFromLower M x).vec = x := by
  ext ⟨⟨j, i⟩, hji, hM⟩
  simpa only [Matrix.vec, symmFromLower_apply_le M x hji hM] using
    lowerPatternProj_mulVec M (symmFromLower M x).vec ⟨(j, i), hji, hM⟩
/-- Equivalence between linear Katz feasibility of `symmFromLower M x` and the reduced lower-
triangular constraints (Section 3.1, Remark 2). -/
theorem isKatzLinearFeasible_symmFromLower_iff {M A : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hA_symm : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) (α : ℝ) (μHat : ι → ℝ)
    (x : LowerPatternVecIdx M → ℝ) : IsKatzLinearFeasible M A α μHat (symmFromLower M x) ↔
      ((1 : Matrix ι ι ℝ) - α • (A + symmFromLower M x)) *ᵥ μHat = (fun _ ↦ 1) ∧
        ∀ q : LowerPatternVecIdx M, -A q.1.2 q.1.1 ≤ x q := by
  rw [isKatzLinearFeasible_def]
  refine ⟨fun ⟨_, hlin, hnn⟩ ↦ ⟨hlin, fun ⟨⟨j, i⟩, hji, hMij⟩ ↦ ?_⟩,
    fun ⟨hlin, hle⟩ ↦ ⟨inPattern_symmFromLower hM x, hlin, fun i j ↦ ?_⟩⟩
  · have h := hnn i j; rw [Matrix.add_apply, symmFromLower_apply_le M x hji hMij] at h; linarith
  · have hdiag : ∀ a b, b ≤ a → 0 ≤ (A + symmFromLower M x) a b := fun a b hba ↦ by
      by_cases hMab : M a b = 0
      · rw [Matrix.add_apply, (inPattern_symmFromLower hM x).eq_zero hMab, add_zero]; exact hA a b
      · have hq := hle ⟨(b, a), hba, hMab⟩
        rw [Matrix.add_apply, symmFromLower_apply_le M x hba hMab]; linarith
    rcases le_total j i with hji | hij
    · exact hdiag i j hji
    · rw [← (hA_symm.add (symmFromLower_isSymm M x)).apply i j]; exact hdiag j i hij
/-- If `symmFromLower M x` is linearly Katz-feasible, the perturbed symmetric network attains
desired Katz centrality `μHat`. -/
theorem katzCentrality_add_symmFromLower [Nonempty ι] {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) (x : LowerPatternVecIdx M → ℝ)
    (hfeas : IsKatzLinearFeasible M A α μHat (symmFromLower M x)) :
    katzCentrality α (A + symmFromLower M x) = μHat :=
  katzCentrality_add_eq_of_isKatzLinearFeasible hα hμ hfeas
end SymmetricPattern

end Papers.arxiv_2409_02524
