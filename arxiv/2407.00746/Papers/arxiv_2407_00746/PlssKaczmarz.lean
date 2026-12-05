module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2407_00746.Foundations
public import Papers.arxiv_2407_00746.Kaczmarz

/-!
# Multi-Step PLSS Kaczmarz Recurrence

This module formalizes the multi-step PLSS Kaczmarz recurrence along a row-selection sequence
`idx : ℕ → m` with expanding identity-column sketches `S_k = [e_{idx 0} ⋯ e_{idx (k-1)}]` and
stored $B$-orthogonal update history `P_k = [p_1 ⋯ p_k]` from Brust and Saunders,
"Structured Sketching for Linear Systems" (`arXiv:2407.00746v1`).

## Main declarations

- **Expanding identity-column sketch and multi-step PLSS Kaczmarz sequence**:
  `Papers.«arxiv-2407.00746».plssKaczmarzSketch`,
  `Papers.«arxiv-2407.00746».prefixCols_plssKaczmarzSketch`,
  `Papers.«arxiv-2407.00746».PlssKaczmarzState`,
  `Papers.«arxiv-2407.00746».plssKaczmarzCore`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq`,
  `Papers.«arxiv-2407.00746».plssKaczmarzDirMatrix`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_zero`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_succ`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_succ_p`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_succ_x`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_residual`.
- **Multi-step inductive equivalence, orthogonality, SPD specialization, and finite termination**:
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_properties`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_posDef_properties`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_finite_termination_of_square`.
- **Erratum counterexample and concrete multi-step `Fin 3` witness**:
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_zero_selected_residual_counterexample`,
  `Papers.«arxiv-2407.00746».plssKaczmarzSeq_fin_three_witness`.

## Source correspondence

- `article.tex` (`arXiv:2407.00746v1`):
  - `\label{subsec:kaczmarz}` / `\label{eq:plssKZ}` (Section 2.6, multi-step recurrence):
    `Papers.«arxiv-2407.00746».plssKaczmarzSketch`,
    `Papers.«arxiv-2407.00746».PlssKaczmarzState`,
    `Papers.«arxiv-2407.00746».plssKaczmarzCore`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq`,
    `Papers.«arxiv-2407.00746».plssKaczmarzDirMatrix`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq_properties`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq_posDef_properties`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq_finite_termination_of_square`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq_zero_selected_residual_counterexample`,
    `Papers.«arxiv-2407.00746».plssKaczmarzSeq_fin_three_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Matrix

/-! ### 1. Expanding Identity-Column Sketch and Multi-Step Sequence -/

section MultiStepDefs

variable {m n : Type*}

/-- Expanding identity-column sketch matrix `S_k = [e_{idx 0} ⋯ e_{idx (k-1)}]` of width `k` along
a row-selection sequence `idx : ℕ → m`. -/
def plssKaczmarzSketch [DecidableEq m] (idx : ℕ → m) (k : ℕ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun r t ↦ if r = idx t.1 then 1 else 0

/-- Definitional formula for `plssKaczmarzSketch`. -/
theorem plssKaczmarzSketch_def [DecidableEq m] (idx : ℕ → m) (k : ℕ) :
    plssKaczmarzSketch idx k = Matrix.of fun r t ↦ if r = idx t.1 then 1 else 0 := rfl

@[simp]
theorem plssKaczmarzSketch_apply [DecidableEq m] (idx : ℕ → m) (k : ℕ) (r : m) (t : Fin k) :
    plssKaczmarzSketch idx k r t = if r = idx t.1 then 1 else 0 := rfl

/-- Prefix restriction of `plssKaczmarzSketch` recovers the earlier sketch matrix. -/
theorem prefixCols_plssKaczmarzSketch [DecidableEq m] (idx : ℕ → m) {i k : ℕ} (hik : i ≤ k) :
    prefixCols (plssKaczmarzSketch idx k) i hik = plssKaczmarzSketch idx i := by
  ext r t
  rfl

/-- State `(x, p, r)` of the multi-step PLSS Kaczmarz iteration at step `k`. -/
@[ext]
structure PlssKaczmarzState (m n : Type*) where
  /-- Current iterate `x_k : n → ℝ`. -/
  x : n → ℝ
  /-- Current update step `p_k : n → ℝ` (`0` at `k = 0`). -/
  p : n → ℝ
  /-- Current residual `r_k = b - A *ᵥ x_k : m → ℝ`. -/
  r : m → ℝ

/-- Primitive recursive state-and-history pair `(s_k, pHist_k)` of the multi-step PLSS Kaczmarz
iteration along `idx : ℕ → m`. -/
noncomputable def plssKaczmarzCore [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) :
    (k : ℕ) → PlssKaczmarzState m n × (Fin k → n → ℝ)
  | 0 => ({ x := x₀, p := 0, r := residual A b x₀ }, Fin.elim0)
  | k + 1 =>
    let prev := plssKaczmarzCore W B A b x₀ idx k
    let P_prev : Matrix n (Fin k) ℝ := Matrix.of fun j t ↦ prev.2 t j
    let p_next := plssKaczmarzUpdate W B A P_prev prev.1.r (idx k)
    let x_next := prev.1.x + p_next
    ({ x := x_next, p := p_next, r := residual A b x_next }, Fin.snoc prev.2 p_next)

/-- Multi-step PLSS Kaczmarz iterate, update, and residual sequence starting from `x₀` along row
selection `idx : ℕ → m`. -/
noncomputable def plssKaczmarzSeq [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) : PlssKaczmarzState m n :=
  (plssKaczmarzCore W B A b x₀ idx k).1

/-- Stored $B$-orthogonal update-history matrix `P_k = [p_1 ⋯ p_k] : Matrix n (Fin k) ℝ` built from
steps `1, ..., k` of `plssKaczmarzSeq`. -/
noncomputable def plssKaczmarzDirMatrix [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) : Matrix n (Fin k) ℝ :=
  Matrix.of fun j t ↦ (plssKaczmarzSeq W B A b x₀ idx (t.1 + 1)).p j

private lemma plssKaczmarzCore_snd_eq [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) (t : Fin k) :
    (plssKaczmarzCore W B A b x₀ idx k).2 t =
      (plssKaczmarzSeq W B A b x₀ idx (t.1 + 1)).p := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · simp [plssKaczmarzCore, plssKaczmarzSeq]
      · simp [plssKaczmarzCore, Fin.snoc_castSucc, ih s]

@[simp]
theorem plssKaczmarzDirMatrix_apply [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) (j : n) (t : Fin k) :
    plssKaczmarzDirMatrix W B A b x₀ idx k j t =
      (plssKaczmarzSeq W B A b x₀ idx (t.1 + 1)).p j := rfl

@[simp]
theorem plssKaczmarzDirMatrix_col [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) (t : Fin k) :
    (plssKaczmarzDirMatrix W B A b x₀ idx k).col t =
      (plssKaczmarzSeq W B A b x₀ idx (t.1 + 1)).p := rfl

@[simp]
theorem plssKaczmarzSeq_zero [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) :
    plssKaczmarzSeq W B A b x₀ idx 0 = { x := x₀, p := 0, r := residual A b x₀ } := rfl

/-- Step-`(k + 1)` recurrence equation for `plssKaczmarzSeq` in terms of `plssKaczmarzDirMatrix`. -/
theorem plssKaczmarzSeq_succ [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) :
    let prev := plssKaczmarzSeq W B A b x₀ idx k
    let P_k := plssKaczmarzDirMatrix W B A b x₀ idx k
    let p_next := plssKaczmarzUpdate W B A P_k prev.r (idx k)
    plssKaczmarzSeq W B A b x₀ idx (k + 1) =
      { x := prev.x + p_next, p := p_next, r := residual A b (prev.x + p_next) } := by
  have hP : (Matrix.of fun j (t : Fin k) ↦ (plssKaczmarzCore W B A b x₀ idx k).2 t j) =
      plssKaczmarzDirMatrix W B A b x₀ idx k := by
    ext j t
    exact congrFun (plssKaczmarzCore_snd_eq W B A b x₀ idx k t) j
  simp only [plssKaczmarzSeq, plssKaczmarzCore, hP]

/-- Step-`(k + 1)` update formula `(s_{k+1}).p = plssKaczmarzUpdate W B A P_k s_k.r (idx k)`. -/
theorem plssKaczmarzSeq_succ_p [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) :
    (plssKaczmarzSeq W B A b x₀ idx (k + 1)).p =
      plssKaczmarzUpdate W B A (plssKaczmarzDirMatrix W B A b x₀ idx k)
        (plssKaczmarzSeq W B A b x₀ idx k).r (idx k) := by
  rw [plssKaczmarzSeq_succ]

/-- Step-`(k + 1)` iterate formula `(s_{k+1}).x = s_k.x + (s_{k+1}).p`. -/
theorem plssKaczmarzSeq_succ_x [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) :
    (plssKaczmarzSeq W B A b x₀ idx (k + 1)).x =
      (plssKaczmarzSeq W B A b x₀ idx k).x + (plssKaczmarzSeq W B A b x₀ idx (k + 1)).p := by
  rw [plssKaczmarzSeq_succ_p, plssKaczmarzSeq_succ]

/-- Exact residual invariant `s_k.r = residual A b s_k.x` at every step `k`. -/
@[simp]
theorem plssKaczmarzSeq_residual [Fintype n] (W B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x₀ : n → ℝ) (idx : ℕ → m) (k : ℕ) :
    (plssKaczmarzSeq W B A b x₀ idx k).r =
      residual A b (plssKaczmarzSeq W B A b x₀ idx k).x := by
  cases k <;> rfl

end MultiStepDefs

/-! ### 2. Inductive Multi-Step Equivalence and Orthogonality -/

section MultiStepEquivalence

private def finSumUnitEquiv (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last k)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by
    rcases x with t | ⟨⟩
    · exact Fin.lastCases_castSucc t
    · exact Fin.lastCases_last
  right_inv x := by
    refine Fin.lastCases ?_ (fun t ↦ ?_) x
    · simp [Fin.lastCases_last]
    · simp [Fin.lastCases_castSucc]

private lemma plssKaczmarzSketch_submatrix_finSumUnit {m : Type*} [DecidableEq m]
    (idx : ℕ → m) (k : ℕ) :
    (plssKaczmarzSketch idx (k + 1)).submatrix id (finSumUnitEquiv k) =
      Matrix.fromCols (plssKaczmarzSketch idx k)
        (Matrix.of fun r (_ : Unit) ↦ if r = idx k then 1 else 0) := by
  ext r x
  rcases x with t | ⟨⟩ <;> simp [finSumUnitEquiv, plssKaczmarzSketch]

private lemma isUnit_gram_submatrix_equiv {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] (e : k₁ ≃ k₂)
    {M : Matrix k₂ k₂ ℝ} (hM : IsUnit M) :
    IsUnit (M.submatrix e e) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rwa [Matrix.det_submatrix_equiv_self e M]

private lemma transpose_mul_mul_apply_eq_col_dot {n : Type*} [Fintype n] {q : ℕ}
    (B : Matrix n n ℝ) (M : Matrix n (Fin q) ℝ) (a b_idx : Fin q) :
    (Mᵀ * B * M) a b_idx = (M.col a) ⬝ᵥ (B *ᵥ M.col b_idx) := by
  have h1 : (Mᵀ * B * M) a b_idx = (Mᵀ * (B * M)) a b_idx := by rw [Matrix.mul_assoc]
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.mul_apply, mulVec, dotProduct, Matrix.col_apply]

private lemma plssUpdate_submatrix_cols {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (e : k₁ ≃ k₂) {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k₂ ℝ} (r : m → ℝ)
    (hS : IsUnit (Sᵀ * A * W * Aᵀ * S)) :
    Matrix.weightedMinNormSol W ((S.submatrix id e)ᵀ * A) ((S.submatrix id e)ᵀ *ᵥ r) =
      plssUpdate W A S r := by
  let S' := S.submatrix id e
  have hS'_gram : S'ᵀ * A * W * Aᵀ * S' = (Sᵀ * A * W * Aᵀ * S).submatrix e e := by
    ext i j
    simp only [S', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  let G := Sᵀ * A * W * Aᵀ * S
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hS
  let z : k₂ → ℝ := G⁻¹ *ᵥ (Sᵀ *ᵥ r)
  have hGz : G *ᵥ z = Sᵀ *ᵥ r := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdetG, Matrix.one_mulVec]
  let z' : k₁ → ℝ := z ∘ e
  have hG'z' : (S'ᵀ * A * W * Aᵀ * S') *ᵥ z' = S'ᵀ *ᵥ r := by
    rw [hS'_gram]
    ext i
    have hi := congrFun hGz (e i)
    simp only [mulVec, dotProduct, Matrix.submatrix_apply, z', Function.comp_apply,
      Matrix.transpose_apply, S', id_eq] at hi ⊢
    rw [← e.sum_comp] at hi
    exact hi
  have hdetG' : IsUnit (S'ᵀ * A * W * Aᵀ * S').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS'_gram ▸ isUnit_gram_submatrix_equiv e hS)
  have hz'_eq : (S'ᵀ * A * W * Aᵀ * S')⁻¹ *ᵥ (S'ᵀ *ᵥ r) = z' := by
    have h := congrArg ((S'ᵀ * A * W * Aᵀ * S')⁻¹ *ᵥ ·) hG'z'
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetG', Matrix.one_mulVec]
      using h.symm
  have hG'_assoc : (S'ᵀ * A) * W * (S'ᵀ * A)ᵀ = S'ᵀ * A * W * Aᵀ * S' := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have lhs_eq : (W * (S'ᵀ * A)ᵀ * (S'ᵀ * A * W * Aᵀ * S')⁻¹) *ᵥ (S'ᵀ *ᵥ r) =
      (W * Aᵀ * S') *ᵥ z' := by
    rw [← Matrix.mulVec_mulVec, hz'_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have rhs_eq : plssUpdate W A S r = (W * Aᵀ * S) *ᵥ z := by
    rw [plssUpdate_eq]
    dsimp only [z, G]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.weightedMinNormSol_def, hG'_assoc, lhs_eq, rhs_eq]
  ext j
  simp only [mulVec, dotProduct, z', Function.comp_apply]
  have hcol : ∀ i : k₁, (W * Aᵀ * S') j i = (W * Aᵀ * S) j (e i) := by
    intro i
    simp only [S', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  simp_rw [hcol]
  exact e.sum_comp (fun x ↦ (W * Aᵀ * S) j x * z x)

private lemma symm_quad_comm {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB_symm : B.IsSymm)
    (u v : n → ℝ) :
    u ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B *ᵥ u) := by
  have h : u ⬝ᵥ (Bᵀ *ᵥ v) = v ⬝ᵥ (B *ᵥ u) := Matrix.dotProduct_transpose_mulVec B u v
  rwa [hB_symm.eq] at h

private lemma dotProduct_mulVec_plssKaczmarzDir_eq {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {P : Matrix n (Fin k) ℝ}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) (a : n → ℝ) :
    plssKaczmarzDir W B P a ⬝ᵥ (B *ᵥ plssKaczmarzDir W B P a) =
      a ⬝ᵥ plssKaczmarzDir W B P a := by
  let d := plssKaczmarzDir W B P a
  have horth : Pᵀ *ᵥ (B *ᵥ d) = 0 :=
    transpose_mulVec_mulVec_plssKaczmarzDir hB_unit hW hPBP hdiag a
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBWa : B *ᵥ (W *ᵥ a) = a := by
    rw [hW, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
  have hWa_Bd : (W *ᵥ a) ⬝ᵥ (B *ᵥ d) = a ⬝ᵥ d := by
    rw [symm_quad_comm hB_symm, hBWa, dotProduct_comm]
  let c : Fin k → ℝ := (plssKaczmarzGram B P)⁻¹ *ᵥ (Pᵀ *ᵥ a)
  have hPc_Bd : (P *ᵥ c) ⬝ᵥ (B *ᵥ d) = 0 := by
    have h1 : c ⬝ᵥ (Pᵀ *ᵥ (B *ᵥ d)) = (B *ᵥ d) ⬝ᵥ (P *ᵥ c) :=
      Matrix.dotProduct_transpose_mulVec P c (B *ᵥ d)
    rw [horth, dotProduct_zero] at h1
    rw [dotProduct_comm, ← h1]
  have hd_eq : d = W *ᵥ a - P *ᵥ c := by
    simp only [d, c, plssKaczmarzDir_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  calc d ⬝ᵥ (B *ᵥ d)
      = (W *ᵥ a - P *ᵥ c) ⬝ᵥ (B *ᵥ d) := by nth_rw 1 [hd_eq]
    _ = (W *ᵥ a) ⬝ᵥ (B *ᵥ d) - (P *ᵥ c) ⬝ᵥ (B *ᵥ d) := sub_dotProduct _ _ _
    _ = a ⬝ᵥ d := by rw [hWa_Bd, hPc_Bd, sub_zero]

private lemma eq_plssUpdate_of_mem_range_and_sketched {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ}
    {r : m → ℝ} {p : n → ℝ}
    (hS : IsUnit (Sᵀ * A * W * Aᵀ * S))
    (hp_mem : p ∈ LinearMap.range (W * Aᵀ * S).mulVecLin)
    (hp_sys : (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r) :
    p = plssUpdate W A S r := by
  obtain ⟨z, hz⟩ := hp_mem
  rw [Matrix.mulVecLin_apply] at hz
  have hGz : (Sᵀ * A * W * Aᵀ * S) *ᵥ z = Sᵀ *ᵥ r := by
    calc (Sᵀ * A * W * Aᵀ * S) *ᵥ z
        = (Sᵀ * A) *ᵥ ((W * Aᵀ * S) *ᵥ z) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Sᵀ * A) *ᵥ p := by rw [hz]
      _ = Sᵀ *ᵥ r := hp_sys
  have hdet : IsUnit (Sᵀ * A * W * Aᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hz_eq : z = (Sᵀ * A * W * Aᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ r) := by
    have h := congrArg ((Sᵀ * A * W * Aᵀ * S)⁻¹ *ᵥ ·) hGz
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h
  rw [← hz, hz_eq, plssUpdate_eq, Matrix.mulVec_mulVec]

private lemma injective_prefix_sketch {m n : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {idx : ℕ → m} {k K : ℕ} (hkK : k ≤ K)
    (hRank : Function.Injective (Aᵀ * plssKaczmarzSketch idx K).mulVec) :
    Function.Injective (Aᵀ * plssKaczmarzSketch idx k).mulVec := by
  let E : Matrix (Fin K) (Fin k) ℝ := Matrix.of fun t s ↦ if t.1 = s.1 then 1 else 0
  have hSE : plssKaczmarzSketch idx K * E = plssKaczmarzSketch idx k := by
    ext r s
    simp only [Matrix.mul_apply, plssKaczmarzSketch_apply, E, Matrix.of_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single (⟨s.1, by omega⟩ : Fin K)]
    · simp
    · intro t _ hne
      have hval : t.1 ≠ s.1 := fun hv ↦ hne (Fin.ext hv)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hE_inj : Function.Injective E.mulVec := by
    intro u v huv
    ext s
    have hs := congrFun huv ⟨s.1, by omega⟩
    have heval : ∀ w : Fin k → ℝ, (E *ᵥ w) ⟨s.1, by omega⟩ = w s := by
      intro w
      simp only [E, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hrs
        have hval : s.1 ≠ r.1 := fun hv ↦ hrs (Fin.ext hv.symm)
        simp [hval]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rwa [heval u, heval v] at hs
  intro u v huv
  apply hE_inj
  apply hRank
  have hmul : ∀ w : Fin k → ℝ,
      (Aᵀ * plssKaczmarzSketch idx K) *ᵥ (E *ᵥ w) =
        (Aᵀ * plssKaczmarzSketch idx k) *ᵥ w := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hSE]
  rw [hmul u, hmul v]
  exact huv

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Multi-step inductive equivalence and orthogonality of PLSS Kaczmarz.**
Suppose `B` is symmetric and invertible, `W = B⁻¹`, all prefix sketched Schur complements
`(plssKaczmarzSketch idx k)ᵀ * A * W * Aᵀ * plssKaczmarzSketch idx k` are invertible for
`1 ≤ k ≤ K`, and the intermediate selected residual entries `(s_t.r) (idx t)` are nonzero for
`t + 1 < K`. Then all internal inductive invariants hold up to step `K`:
1. for every `k ≤ K`, `P_kᵀ * B * P_k = plssKaczmarzGram B P_k`, `S_kᵀ *ᵥ s_k.r = 0`, and whenever
   `k < K`, `P_k` has nonzero $B$-Gram diagonal entries and
   `range P_k = range (W * Aᵀ * S_k)`;
2. for every `1 ≤ k ≤ K`, `s_k.p = plssUpdate W A S_k s_{k-1}.r = Matrix.weightedMinNormSol W
   (S_kᵀ * A) (S_kᵀ *ᵥ s_{k-1}.r)`, and
   `s_k.x = plssIterate W A S_k b s_{k-1}.x = plssIterate W A S_k b x₀`;
3. the updates are pairwise $B$-orthogonal: `s_i.p ⬝ᵥ (B *ᵥ s_k.p) = 0` for `1 ≤ i < k ≤ K`. -/
theorem plssKaczmarzSeq_properties [DecidableEq m] [DecidableEq n]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {b : m → ℝ} {x₀ : n → ℝ} {idx : ℕ → m} {K : ℕ}
    (hSchur : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      IsUnit ((plssKaczmarzSketch idx k)ᵀ * A * W * Aᵀ * plssKaczmarzSketch idx k))
    (hsel : ∀ t : ℕ, t + 1 < K → (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0) :
    (∀ k : ℕ, k ≤ K →
      let P_k := plssKaczmarzDirMatrix W B A b x₀ idx k
      let S_k := plssKaczmarzSketch idx k
      P_kᵀ * B * P_k = plssKaczmarzGram B P_k ∧
        S_kᵀ *ᵥ (plssKaczmarzSeq W B A b x₀ idx k).r = 0 ∧
        (k < K → (∀ t : Fin k, (P_k.col t) ⬝ᵥ (B *ᵥ P_k.col t) ≠ 0) ∧
          LinearMap.range P_k.mulVecLin = LinearMap.range (W * Aᵀ * S_k).mulVecLin)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ K →
      let S_k := plssKaczmarzSketch idx k
      (plssKaczmarzSeq W B A b x₀ idx k).p =
        plssUpdate W A S_k (plssKaczmarzSeq W B A b x₀ idx (k - 1)).r ∧
      (plssKaczmarzSeq W B A b x₀ idx k).p =
        Matrix.weightedMinNormSol W (S_kᵀ * A)
          (S_kᵀ *ᵥ (plssKaczmarzSeq W B A b x₀ idx (k - 1)).r) ∧
      (plssKaczmarzSeq W B A b x₀ idx k).x =
        plssIterate W A S_k b (plssKaczmarzSeq W B A b x₀ idx (k - 1)).x ∧
      (plssKaczmarzSeq W B A b x₀ idx k).x = plssIterate W A S_k b x₀) ∧
    (∀ i k : ℕ, 1 ≤ i → i < k → k ≤ K →
      (plssKaczmarzSeq W B A b x₀ idx i).p ⬝ᵥ
        (B *ᵥ (plssKaczmarzSeq W B A b x₀ idx k).p) = 0) := by
  have hmain : ∀ k : ℕ, k ≤ K →
      let P_k := plssKaczmarzDirMatrix W B A b x₀ idx k
      let S_k := plssKaczmarzSketch idx k
      P_kᵀ * B * P_k = plssKaczmarzGram B P_k ∧
        (k < K → ∀ t : Fin k, (P_k.col t) ⬝ᵥ (B *ᵥ P_k.col t) ≠ 0) ∧
        (k < K → LinearMap.range P_k.mulVecLin = LinearMap.range (W * Aᵀ * S_k).mulVecLin) ∧
        S_kᵀ *ᵥ (plssKaczmarzSeq W B A b x₀ idx k).r = 0 ∧
        (plssKaczmarzSeq W B A b x₀ idx k).x - x₀ ∈
          LinearMap.range (W * Aᵀ * S_k).mulVecLin ∧
        (1 ≤ k → (plssKaczmarzSeq W B A b x₀ idx k).p =
          plssUpdate W A S_k (plssKaczmarzSeq W B A b x₀ idx (k - 1)).r ∧
          (plssKaczmarzSeq W B A b x₀ idx k).x =
            plssIterate W A S_k b (plssKaczmarzSeq W B A b x₀ idx (k - 1)).x) := by
    intro k
    induction k with
    | zero =>
        intro _
        dsimp only
        refine ⟨?_, fun _ t ↦ Fin.elim0 t, fun _ ↦ ?_, ?_, ?_, fun h1 ↦ by omega⟩
        · ext t s; exact Fin.elim0 t
        · ext v
          simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨0, by rw [← h]; ext j; simp [mulVec, dotProduct]⟩,
            fun ⟨_, h⟩ ↦ ⟨0, by rw [← h]; ext j; simp [mulVec, dotProduct]⟩⟩
        · ext t; exact Fin.elim0 t
        · rw [plssKaczmarzSeq_zero, sub_self]
          exact Submodule.zero_mem _
    | succ k ih =>
        intro hk1
        obtain ⟨hPBP, hdiag_lt, hRange_lt, hPrevR, hx_mem, -⟩ := ih (by omega)
        have hk_lt : k < K := by omega
        have hdiag := hdiag_lt hk_lt
        have hRange := hRange_lt hk_lt
        let P_k := plssKaczmarzDirMatrix W B A b x₀ idx k
        let S_k := plssKaczmarzSketch idx k
        let S_next := plssKaczmarzSketch idx (k + 1)
        let S_cur : Matrix m (Fin k ⊕ Unit) ℝ :=
          Matrix.fromCols S_k (Matrix.of fun r _ ↦ if r = idx k then 1 else 0)
        have hS_sub : S_next.submatrix id (finSumUnitEquiv k) = S_cur :=
          plssKaczmarzSketch_submatrix_finSumUnit idx k
        have hNextUnit : IsUnit (S_nextᵀ * A * W * Aᵀ * S_next) :=
          hSchur (k + 1) (by omega) hk1
        have hCurUnit : IsUnit (S_curᵀ * A * W * Aᵀ * S_cur) := by
          have hgram : S_curᵀ * A * W * Aᵀ * S_cur =
              (S_nextᵀ * A * W * Aᵀ * S_next).submatrix
                (finSumUnitEquiv k) (finSumUnitEquiv k) := by
            rw [← hS_sub]
            ext a b_idx
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
          rw [hgram]
          exact isUnit_gram_submatrix_equiv (finSumUnitEquiv k) hNextUnit
        obtain ⟨-, -, hd_denom, hp_sol, -, hp_orth⟩ :=
          plssKaczmarzUpdate_properties hB_symm hB_unit hW hPBP hdiag hRange hPrevR hCurUnit
        let s_k := plssKaczmarzSeq W B A b x₀ idx k
        let s_next := plssKaczmarzSeq W B A b x₀ idx (k + 1)
        have hp_def : s_next.p = plssKaczmarzUpdate W B A P_k s_k.r (idx k) :=
          plssKaczmarzSeq_succ_p W B A b x₀ idx k
        have hx_def : s_next.x = s_k.x + s_next.p :=
          plssKaczmarzSeq_succ_x W B A b x₀ idx k
        have hp_eq_upd : s_next.p = plssUpdate W A S_next s_k.r := by
          have hp_sol' : plssKaczmarzUpdate W B A P_k s_k.r (idx k) =
              Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ s_k.r) := hp_sol
          rw [hp_def, hp_sol', ← hS_sub]
          exact plssUpdate_submatrix_cols (finSumUnitEquiv k) s_k.r hNextUnit
        have hx_eq_iter : s_next.x = plssIterate W A S_next b s_k.x := by
          rw [hx_def, hp_eq_upd, show s_k.r = residual A b s_k.x from
            plssKaczmarzSeq_residual W B A b x₀ idx k, plssIterate_def]
        let P_next := plssKaczmarzDirMatrix W B A b x₀ idx (k + 1)
        have hP_next_orth : ∀ t : Fin k, (P_k.col t) ⬝ᵥ (B *ᵥ s_next.p) = 0 := by
          intro t
          have ht : (P_kᵀ *ᵥ (B *ᵥ s_next.p)) t = 0 := by
            rw [hp_def]
            exact congrFun hp_orth t
          simpa only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply] using ht
        have hPBP_next : P_nextᵀ * B * P_next = plssKaczmarzGram B P_next := by
          ext a b_idx
          rw [transpose_mul_mul_apply_eq_col_dot]
          by_cases hab : a = b_idx
          · subst hab
            simp [plssKaczmarzGram_def]
          · rw [plssKaczmarzGram_def, Matrix.diagonal_apply_ne _ hab]
            revert hab
            refine Fin.lastCases ?_ (fun a' ↦ ?_) a
            · refine Fin.lastCases ?_ (fun b' _ ↦ ?_) b_idx
              · intro hab; exact (hab rfl).elim
              · rw [symm_quad_comm hB_symm]
                simpa [P_next, P_k, s_next] using hP_next_orth b'
            · refine Fin.lastCases ?_ (fun b' hab ↦ ?_) b_idx
              · intro _; simpa [P_next, P_k, s_next] using hP_next_orth a'
              · have hab' : a' ≠ b' := fun h ↦ hab (congrArg Fin.castSucc h)
                have hprev_entry := congrFun (congrFun hPBP a') b'
                rw [transpose_mul_mul_apply_eq_col_dot, plssKaczmarzGram_def,
                  Matrix.diagonal_apply_ne _ hab'] at hprev_entry
                exact hprev_entry
        have hNextR : S_nextᵀ *ᵥ s_next.r = 0 := by
          have hr_eq : s_next.r = s_k.r - A *ᵥ s_next.p := by
            change (plssKaczmarzSeq W B A b x₀ idx (k + 1)).r = _
            rw [plssKaczmarzSeq_residual, hx_def, residual_add_update,
              ← plssKaczmarzSeq_residual W B A b x₀ idx k]
          rw [hr_eq, Matrix.mulVec_sub, hp_eq_upd, Matrix.mulVec_mulVec,
            sketchedResidual_plssUpdate hNextUnit, sub_self]
        have hRange_mono : LinearMap.range (W * Aᵀ * S_k).mulVecLin ≤
            LinearMap.range (W * Aᵀ * S_next).mulVecLin := by
          rintro v ⟨c, rfl⟩
          refine ⟨Fin.snoc c 0, ?_⟩
          ext j
          simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hcol : (W * Aᵀ * S_next) j t.castSucc = (W * Aᵀ * S_k) j t := by
            simp only [S_next, S_k, Matrix.mul_apply, plssKaczmarzSketch_apply, Fin.val_castSucc]
          rw [hcol]
        have hp_mem : s_next.p ∈ LinearMap.range (W * Aᵀ * S_next).mulVecLin := by
          rw [hp_eq_upd, plssUpdate_eq]
          exact ⟨(S_nextᵀ * A * W * Aᵀ * S_next)⁻¹ *ᵥ (S_nextᵀ *ᵥ s_k.r),
            by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
        have hx_next_mem : s_next.x - x₀ ∈ LinearMap.range (W * Aᵀ * S_next).mulVecLin := by
          have hsplit : s_next.x - x₀ = (s_k.x - x₀) + s_next.p := by rw [hx_def]; abel
          rw [hsplit]
          exact Submodule.add_mem _ (hRange_mono hx_mem) hp_mem
        have hlt_props : k + 1 < K →
            (∀ t : Fin (k + 1), (P_next.col t) ⬝ᵥ (B *ᵥ P_next.col t) ≠ 0) ∧
              LinearMap.range P_next.mulVecLin =
                LinearMap.range (W * Aᵀ * S_next).mulVecLin := by
          intro hk1_lt
          have hrsel : s_k.r (idx k) ≠ 0 := hsel k hk1_lt
          let d := plssKaczmarzDir W B P_k (A (idx k))
          let η : ℝ := s_k.r (idx k) / (A (idx k) ⬝ᵥ d)
          have hη_ne : η ≠ 0 := div_ne_zero hrsel hd_denom
          have hp_eta : s_next.p = η • d := by rw [hp_def, plssKaczmarzUpdate_def]
          have hdBd : d ⬝ᵥ (B *ᵥ d) = A (idx k) ⬝ᵥ d :=
            dotProduct_mulVec_plssKaczmarzDir_eq hB_symm hB_unit hW hPBP hdiag (A (idx k))
          have hpBp_ne : s_next.p ⬝ᵥ (B *ᵥ s_next.p) ≠ 0 := by
            rw [hp_eta, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, hdBd]
            exact mul_ne_zero hη_ne (mul_ne_zero hη_ne hd_denom)
          have hdiag_next : ∀ t : Fin (k + 1), (P_next.col t) ⬝ᵥ (B *ᵥ P_next.col t) ≠ 0 := by
            intro t
            refine Fin.lastCases ?_ (fun s ↦ ?_) t
            · simpa [P_next, s_next] using hpBp_ne
            · simpa [P_next, P_k] using hdiag s
          have hRange_next : LinearMap.range P_next.mulVecLin =
              LinearMap.range (W * Aᵀ * S_next).mulVecLin := by
            apply le_antisymm
            · rintro v ⟨c, rfl⟩
              have hv_split : P_next *ᵥ c =
                  P_k *ᵥ (fun s : Fin k ↦ c s.castSucc) + c (Fin.last k) • s_next.p := by
                ext j
                simp only [P_next, P_k, s_next, mulVec, dotProduct, Fin.sum_univ_castSucc,
                  plssKaczmarzDirMatrix_apply, Fin.val_castSucc, Fin.val_last, Pi.add_apply,
                  Pi.smul_apply, smul_eq_mul, mul_comm (c (Fin.last k))]
              rw [Matrix.mulVecLin_apply, hv_split]
              have h1 : P_k *ᵥ (fun s : Fin k ↦ c s.castSucc) ∈
                  LinearMap.range (W * Aᵀ * S_next).mulVecLin :=
                hRange_mono (hRange ▸ ⟨fun s ↦ c s.castSucc, rfl⟩)
              exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ hp_mem)
            · rintro v ⟨c, rfl⟩
              have hv_split : (W * Aᵀ * S_next) *ᵥ c =
                  (W * Aᵀ * S_k) *ᵥ (fun s : Fin k ↦ c s.castSucc) +
                    c (Fin.last k) • (W *ᵥ A (idx k)) := by
                ext j
                have hlast_col : (W * Aᵀ * S_next) j (Fin.last k) = (W *ᵥ A (idx k)) j := by
                  simp only [S_next, Matrix.mul_apply, Matrix.transpose_apply,
                    plssKaczmarzSketch_apply, Fin.val_last, mul_ite, mul_one, mul_zero,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mulVec, dotProduct]
                have hcast_col : ∀ s : Fin k,
                    (W * Aᵀ * S_next) j s.castSucc = (W * Aᵀ * S_k) j s := by
                  intro s
                  simp only [S_next, S_k, Matrix.mul_apply, plssKaczmarzSketch_apply,
                    Fin.val_castSucc]
                simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, hlast_col, hcast_col,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (c (Fin.last k))]
              rw [Matrix.mulVecLin_apply, hv_split]
              have hsub_P : ∀ w ∈ LinearMap.range P_k.mulVecLin,
                  w ∈ LinearMap.range P_next.mulVecLin := by
                rintro w ⟨u, rfl⟩
                refine ⟨Fin.snoc u 0, ?_⟩
                ext j
                simp [P_next, P_k, mulVec, dotProduct, Fin.sum_univ_castSucc]
              have h1 : (W * Aᵀ * S_k) *ᵥ (fun s : Fin k ↦ c s.castSucc) ∈
                  LinearMap.range P_next.mulVecLin :=
                hsub_P _ (hRange.symm ▸ ⟨fun s ↦ c s.castSucc, rfl⟩)
              have hWa_decomp : W *ᵥ A (idx k) =
                  η⁻¹ • s_next.p +
                    P_k *ᵥ ((plssKaczmarzGram B P_k)⁻¹ *ᵥ (P_kᵀ *ᵥ A (idx k))) := by
                rw [hp_eta, inv_smul_smul₀ hη_ne]
                simp only [d, plssKaczmarzDir_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
                abel
              have hp_in_Pnext : s_next.p ∈ LinearMap.range P_next.mulVecLin := by
                refine ⟨Fin.snoc 0 1, ?_⟩
                ext j
                simp [P_next, s_next, mulVec, dotProduct, Fin.sum_univ_castSucc]
              have hWa_in : W *ᵥ A (idx k) ∈ LinearMap.range P_next.mulVecLin := by
                rw [hWa_decomp]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp_in_Pnext)
                  (hsub_P _ ⟨_, rfl⟩)
              exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ hWa_in)
          exact ⟨hdiag_next, hRange_next⟩
        refine ⟨hPBP_next, fun hlt ↦ (hlt_props hlt).1, fun hlt ↦ (hlt_props hlt).2,
          hNextR, hx_next_mem, fun _ ↦ ?_⟩
        rw [Nat.add_sub_cancel]
        exact ⟨hp_eq_upd, hx_eq_iter⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hmain k hk
    exact ⟨h1, h4, fun hlt ↦ ⟨h2 hlt, h3 hlt⟩⟩
  · intro k hk1 hkK
    obtain ⟨-, -, -, hSkR, hx_mem, hstep⟩ := hmain k hkK
    obtain ⟨hp_upd, hx_iter⟩ := hstep hk1
    let S_k := plssKaczmarzSketch idx k
    have hSk_unit : IsUnit (S_kᵀ * A * W * Aᵀ * S_k) := hSchur k hk1 hkK
    have hx0_upd : (plssKaczmarzSeq W B A b x₀ idx k).x - x₀ =
        plssUpdate W A S_k (residual A b x₀) := by
      refine eq_plssUpdate_of_mem_range_and_sketched hSk_unit hx_mem ?_
      have hdiff : A *ᵥ ((plssKaczmarzSeq W B A b x₀ idx k).x - x₀) =
          residual A b x₀ - (plssKaczmarzSeq W B A b x₀ idx k).r := by
        rw [plssKaczmarzSeq_residual, residual_def, residual_def, Matrix.mulVec_sub]
        abel
      rw [← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_sub, hSkR, sub_zero]
    have hx0_iter : (plssKaczmarzSeq W B A b x₀ idx k).x = plssIterate W A S_k b x₀ := by
      rw [plssIterate_def, ← hx0_upd, add_sub_cancel]
    exact ⟨hp_upd, hp_upd, hx_iter, hx0_iter⟩
  · intro i k hi1 hik hkK
    obtain ⟨hPBP_K, -, -, -, -, -⟩ := hmain K le_rfl
    let P_K := plssKaczmarzDirMatrix W B A b x₀ idx K
    let ti : Fin K := ⟨i - 1, by omega⟩
    let tk : Fin K := ⟨k - 1, by omega⟩
    have hne : ti ≠ tk := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [ti, tk] at hv
      omega
    have hentry := congrFun (congrFun hPBP_K ti) tk
    rw [transpose_mul_mul_apply_eq_col_dot, plssKaczmarzGram_def,
      Matrix.diagonal_apply_ne _ hne] at hentry
    have hcol_i : P_K.col ti = (plssKaczmarzSeq W B A b x₀ idx i).p := by
      simp [P_K, ti, Nat.sub_add_cancel hi1]
    have hcol_k : P_K.col tk = (plssKaczmarzSeq W B A b x₀ idx k).p := by
      simp [P_K, tk, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rwa [hcol_i, hcol_k] at hentry

/-- **SPD specialization of multi-step PLSS Kaczmarz.** When `B` is symmetric positive definite,
`W = B⁻¹`, `(Aᵀ * plssKaczmarzSketch idx K)` has full column rank, and `(s_t.r) (idx t) ≠ 0` for
`t + 1 < K`, all prefix Schur complements are automatically invertible and every step `1 ≤ k ≤ K`
coincides with `plssUpdate` and `plssIterate`. -/
theorem plssKaczmarzSeq_posDef_properties [DecidableEq m] [DecidableEq n]
    {W B : Matrix n n ℝ} (hB : B.PosDef) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {b : m → ℝ} {x₀ : n → ℝ} {idx : ℕ → m} {K : ℕ}
    (hRank : Function.Injective (Aᵀ * plssKaczmarzSketch idx K).mulVec)
    (hsel : ∀ t : ℕ, t + 1 < K → (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0) :
    (∀ k : ℕ, 1 ≤ k → k ≤ K →
      let S_k := plssKaczmarzSketch idx k
      (plssKaczmarzSeq W B A b x₀ idx k).p =
        plssUpdate W A S_k (plssKaczmarzSeq W B A b x₀ idx (k - 1)).r ∧
      (plssKaczmarzSeq W B A b x₀ idx k).x = plssIterate W A S_k b x₀) ∧
    (∀ i k : ℕ, 1 ≤ i → i < k → k ≤ K →
      (plssKaczmarzSeq W B A b x₀ idx i).p ⬝ᵥ
        (B *ᵥ (plssKaczmarzSeq W B A b x₀ idx k).p) = 0) := by
  have hB_symm : B.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB.isHermitian.eq
  have hSchur : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      IsUnit ((plssKaczmarzSketch idx k)ᵀ * A * W * Aᵀ * plssKaczmarzSketch idx k) := by
    intro k _ hkK
    rw [hW]
    exact isUnit_schur_of_posDef_fullRank hB (injective_prefix_sketch hkK hRank)
  obtain ⟨-, hstep, horth⟩ := plssKaczmarzSeq_properties hB_symm hB.isUnit hW hSchur hsel
  exact ⟨fun k hk1 hkK ↦ ⟨(hstep k hk1 hkK).1, (hstep k hk1 hkK).2.2.2⟩, horth⟩

/-- **Finite termination of multi-step PLSS Kaczmarz on nonsingular square systems.**
For SPD `B`, `W = B⁻¹`, nonsingular `A : Matrix n n ℝ`, and `K = Fintype.card n` distinct selected
rows (`Function.Injective (fun t : Fin (Fintype.card n) ↦ idx t.1)`), if `(s_t.r) (idx t) ≠ 0` for
`t + 1 < Fintype.card n`, then step `Fintype.card n` reaches the exact solution `A⁻¹ *ᵥ b` with zero
residual. -/
theorem plssKaczmarzSeq_finite_termination_of_square [DecidableEq n]
    {W B A : Matrix n n ℝ} (hB : B.PosDef) (hW : W = B⁻¹) (hA : IsUnit A)
    {b x₀ : n → ℝ} {idx : ℕ → n}
    (hidx : Function.Injective (fun t : Fin (Fintype.card n) ↦ idx t.1))
    (hsel : ∀ t : ℕ, t + 1 < Fintype.card n →
      (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0) :
    (plssKaczmarzSeq W B A b x₀ idx (Fintype.card n)).x = A⁻¹ *ᵥ b ∧
      (plssKaczmarzSeq W B A b x₀ idx (Fintype.card n)).r = 0 ∧
      A *ᵥ (plssKaczmarzSeq W B A b x₀ idx (Fintype.card n)).x = b := by
  let N := Fintype.card n
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have hemp : IsEmpty n := Fintype.card_eq_zero_iff.mp hN0
    refine ⟨?_, ?_, ?_⟩
    · ext i; exact hemp.elim i
    · ext i; exact hemp.elim i
    · ext i; exact hemp.elim i
  · let f : Fin N → n := fun t ↦ idx t.1
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hidx, Fintype.card_fin N⟩
    let e : Fin N ≃ n := Equiv.ofBijective f hf_bij
    let S_N := plssKaczmarzSketch idx N
    have hSN_mulVec_inj : Function.Injective S_N.mulVec := by
      intro u v huv
      ext t
      have ht := congrFun huv (e t)
      have hsum : ∀ w : Fin N → ℝ, (S_N *ᵥ w) (e t) = w t := by
        intro w
        simp only [S_N, mulVec, dotProduct, plssKaczmarzSketch_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single t]
        · have he : e t = idx t.1 := rfl
          simp [he]
        · intro s _ hst
          have hne : e t ≠ idx s.1 := fun h ↦ hst (e.injective h).symm
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rwa [hsum u, hsum v] at ht
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hAT_unit : IsUnit Aᵀ :=
      (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by rwa [Matrix.det_transpose])
    have hdetAT : IsUnit Aᵀ.det := (Matrix.isUnit_iff_isUnit_det Aᵀ).mp hAT_unit
    have hRank : Function.Injective (Aᵀ * S_N).mulVec := by
      intro u v huv
      apply hSN_mulVec_inj
      have h := congrArg (Aᵀ⁻¹ *ᵥ ·) huv
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Aᵀ hdetAT, Matrix.one_mul] using h
    obtain ⟨hstep, -⟩ := plssKaczmarzSeq_posDef_properties hB hW hRank hsel
    have hx_eq := (hstep N hN_pos le_rfl).2
    have hSNT_inj : Function.Injective S_Nᵀ.mulVec := by
      intro u v huv
      ext r
      obtain ⟨t, ht⟩ := e.surjective r
      have h_at_t := congrFun huv t
      have hsum : ∀ w : n → ℝ, (S_Nᵀ *ᵥ w) t = w (e t) := by
        intro w
        simp only [S_N, mulVec, dotProduct, Matrix.transpose_apply, plssKaczmarzSketch_apply,
          ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (e t)]
        · have he : e t = idx t.1 := rfl
          simp [he]
        · intro s _ hs
          have hne : s ≠ idx t.1 := hs
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum u, hsum v, ht] at h_at_t
      exact h_at_t
    have hSchur_N : IsUnit (S_Nᵀ * A * W * Aᵀ * S_N) := by
      rw [hW]
      exact isUnit_schur_of_posDef_fullRank hB hRank
    have hres_zero : residual A b (plssIterate W A S_N b x₀) = 0 := by
      apply hSNT_inj
      rw [Matrix.mulVec_zero]
      exact sketchedResidual_plssIterate hSchur_N b x₀
    have hAx : A *ᵥ (plssKaczmarzSeq W B A b x₀ idx N).x = b := by
      rw [hx_eq]
      exact (residual_eq_zero_iff A b _).mp hres_zero
    have hx_inv : (plssKaczmarzSeq W B A b x₀ idx N).x = A⁻¹ *ᵥ b := by
      have h := congrArg (A⁻¹ *ᵥ ·) hAx
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec] using h
    refine ⟨hx_inv, ?_, hAx⟩
    rw [plssKaczmarzSeq_residual, residual_def, hAx, sub_self]

end MultiStepEquivalence

/-! ### 3. Erratum Counterexample and Concrete Multi-Step Witness -/

section MultiStepWitnesses

/-- **Erratum counterexample for zero intermediate selected residual in multi-step PLSS Kaczmarz.**
On `Fin 2` with invertible `A = ![![1, 1], ![0, 1]]`, `B = W = 1`, `b = ![0, 1]`, `x₀ = 0`, and row
order `idx 0 = 0`, `idx 1 = 1`, all prefix Schur complements `S_kᵀ * A * W * Aᵀ * S_k` (`k = 1, 2`)
are invertible, yet `(s_0.r) (idx 0) = 0` produces `p_1 = 0`, singular `G_1 = 0`, and step-2 update
`p_2 = ![0, 1] ≠ ![-1, 1] = plssUpdate 1 A S_2 s_1.r` (leaving `s_2.r = ![-1, 0] ≠ 0`). -/
theorem plssKaczmarzSeq_zero_selected_residual_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![0, 1]
    let x₀ : Fin 2 → ℝ := 0
    let idx : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
    let S₁ := plssKaczmarzSketch idx 1
    let S₂ := plssKaczmarzSketch idx 2
    B.PosDef ∧ W = B⁻¹ ∧ IsUnit A ∧
      IsUnit (S₁ᵀ * A * W * Aᵀ * S₁) ∧ IsUnit (S₂ᵀ * A * W * Aᵀ * S₂) ∧
      (plssKaczmarzSeq W B A b x₀ idx 0).r (idx 0) = 0 ∧
      (plssKaczmarzSeq W B A b x₀ idx 1).p = 0 ∧
      plssKaczmarzGram B (plssKaczmarzDirMatrix W B A b x₀ idx 1) = 0 ∧
      (plssKaczmarzSeq W B A b x₀ idx 2).p = ![0, 1] ∧
      plssUpdate W A S₂ (plssKaczmarzSeq W B A b x₀ idx 1).r = ![-1, 1] ∧
      (plssKaczmarzSeq W B A b x₀ idx 2).p ≠
        plssUpdate W A S₂ (plssKaczmarzSeq W B A b x₀ idx 1).r ∧
      (plssKaczmarzSeq W B A b x₀ idx 2).r ≠ 0 := by
  intro A B W b x₀ idx S₁ S₂
  have hB : B.PosDef := Matrix.PosDef.one
  have hW : W = B⁻¹ := (Matrix.inv_eq_right_inv (Matrix.mul_one 1)).symm
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [A]
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hS₂_eq : S₂ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [S₂, idx, plssKaczmarzSketch]
  have hS₁_gram : S₁ᵀ * A * W * Aᵀ * S₁ = Matrix.of ![![(2 : ℝ)]] := by
    ext r c; fin_cases r; fin_cases c
    simp [S₁, A, W, idx, plssKaczmarzSketch, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hS₁_unit : IsUnit (S₁ᵀ * A * W * Aᵀ * S₁) := by
    rw [hS₁_gram, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_unique]
  have hS₂_unit : IsUnit (S₂ᵀ * A * W * Aᵀ * S₂) := by
    rw [hS₂_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_mul, Matrix.det_transpose]; exact hdetA.mul hdetA)
  have hr0 : (plssKaczmarzSeq W B A b x₀ idx 0).r = ![0, 1] := by
    rw [plssKaczmarzSeq_zero]; dsimp only
    rw [residual_def]; ext i; fin_cases i <;> simp [b, x₀]
  have hr0_sel : (plssKaczmarzSeq W B A b x₀ idx 0).r (idx 0) = 0 := by
    rw [hr0]; simp [idx]
  have hp1 : (plssKaczmarzSeq W B A b x₀ idx 1).p = 0 := by
    rw [plssKaczmarzSeq_succ_p, plssKaczmarzUpdate_def, hr0_sel, zero_div, zero_smul]
  have hx1 : (plssKaczmarzSeq W B A b x₀ idx 1).x = 0 := by
    rw [plssKaczmarzSeq_succ_x, hp1, plssKaczmarzSeq_zero, add_zero]
  have hr1 : (plssKaczmarzSeq W B A b x₀ idx 1).r = ![0, 1] := by
    rw [plssKaczmarzSeq_residual, hx1, ← hr0, plssKaczmarzSeq_zero]
  have hP1 : plssKaczmarzDirMatrix W B A b x₀ idx 1 = 0 := by
    ext j t; fin_cases t; simp [hp1]
  have hG1 : plssKaczmarzGram B (plssKaczmarzDirMatrix W B A b x₀ idx 1) = 0 := by
    rw [hP1]; ext t s; fin_cases t; fin_cases s; simp [plssKaczmarzGram_def]
  have hp2 : (plssKaczmarzSeq W B A b x₀ idx 2).p = ![0, 1] := by
    rw [plssKaczmarzSeq_succ_p, hP1, hr1]
    have hd2 : plssKaczmarzDir W B (0 : Matrix (Fin 2) (Fin 1) ℝ) (A (idx 1)) = ![0, 1] := by
      rw [plssKaczmarzDir_def]
      simp only [Matrix.zero_mul, Matrix.zero_mulVec, sub_zero, W, Matrix.one_mulVec]
      ext j; fin_cases j <;> simp [A, idx]
    rw [plssKaczmarzUpdate_def, hd2]
    have hden : A (idx 1) ⬝ᵥ (![0, 1] : Fin 2 → ℝ) = 1 := by
      simp [A, idx, dotProduct, Fin.sum_univ_two]
    rw [hden]
    ext j; fin_cases j <;> simp [idx]
  have hupd2 : plssUpdate W A S₂ (plssKaczmarzSeq W B A b x₀ idx 1).r = ![-1, 1] := by
    have hinv_upd := plssUpdate_eq_inv_mulVec_of_square (W := W) (A := A) (S := S₂)
      isUnit_one hA (hS₂_eq ▸ isUnit_one) (plssKaczmarzSeq W B A b x₀ idx 1).r
    rw [hinv_upd, hr1]
    have hA_mul : A *ᵥ (![-1, 1] : Fin 2 → ℝ) = ![0, 1] := by
      ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    have h := congrArg (A⁻¹ *ᵥ ·) hA_mul
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
      using h.symm
  have hne : (plssKaczmarzSeq W B A b x₀ idx 2).p ≠
      plssUpdate W A S₂ (plssKaczmarzSeq W B A b x₀ idx 1).r := by
    rw [hp2, hupd2]; intro h; have h0 := congrFun h 0; norm_num at h0
  have hr2_ne : (plssKaczmarzSeq W B A b x₀ idx 2).r ≠ 0 := by
    have hx2 : (plssKaczmarzSeq W B A b x₀ idx 2).x = ![0, 1] := by
      rw [plssKaczmarzSeq_succ_x, hx1, hp2, zero_add]
    rw [plssKaczmarzSeq_residual, hx2, residual_def]
    intro h
    have h0 := congrFun h 0
    simp [A, b] at h0
  exact ⟨hB, hW, hA, hS₁_unit, hS₂_unit, hr0_sel, hp1, hG1, hp2, hupd2, hne, hr2_ne⟩

/-- **Concrete 3-step `Fin 3` witness for `plssKaczmarzSeq_properties` and finite termination.**
With non-diagonal SPD `B = ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]`, nonsingular non-identity
`A = ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]`, `b = ![2, 3, 3]`, `x₀ = 0`, and `idx = ![0, 1, 2]`,
all hypotheses of `plssKaczmarzSeq_posDef_properties` and
`plssKaczmarzSeq_finite_termination_of_square` hold (`(s_t.r) (idx t) ≠ 0` for `t < 2`), every step
`1 ≤ k ≤ 3` matches `plssUpdate` and `plssIterate`, updates are pairwise $B$-orthogonal, and step
`3` terminates at the exact solution `![1, 1, 2] = A⁻¹ *ᵥ b`. -/
theorem plssKaczmarzSeq_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2 / 3, -1 / 3, 0], ![-1 / 3, 2 / 3, 0], ![0, 0, 1 / 2]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]
    let b : Fin 3 → ℝ := ![2, 3, 3]
    let x₀ : Fin 3 → ℝ := 0
    let idx : ℕ → Fin 3 := fun k ↦
      if k = 0 then 0 else if k = 1 then 1 else 2
    B.PosDef ∧ W = B⁻¹ ∧ IsUnit A ∧
      (∀ t : ℕ, t + 1 < 3 → (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        (plssKaczmarzSeq W B A b x₀ idx k).p =
          plssUpdate W A (plssKaczmarzSketch idx k)
            (plssKaczmarzSeq W B A b x₀ idx (k - 1)).r ∧
        (plssKaczmarzSeq W B A b x₀ idx k).x =
          plssIterate W A (plssKaczmarzSketch idx k) b x₀) ∧
      (∀ i k : ℕ, 1 ≤ i → i < k → k ≤ 3 →
        (plssKaczmarzSeq W B A b x₀ idx i).p ⬝ᵥ
          (B *ᵥ (plssKaczmarzSeq W B A b x₀ idx k).p) = 0) ∧
      (plssKaczmarzSeq W B A b x₀ idx 3).x = ![1, 1, 2] ∧
      (plssKaczmarzSeq W B A b x₀ idx 3).r = 0 := by
  intro B W A b x₀ idx
  obtain ⟨hB, -, -, -, -, hW, -, -, -, -, -, -, -⟩ := plssKaczmarz_fin_three_witness
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    norm_num [A]
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hidx : Function.Injective (fun t : Fin (Fintype.card (Fin 3)) ↦ idx t.1) := by
    intro t₁ t₂ h
    fin_cases t₁ <;> fin_cases t₂ <;> simp [idx] at h ⊢
  have hr0 : (plssKaczmarzSeq W B A b x₀ idx 0).r = ![2, 3, 3] := by
    rw [plssKaczmarzSeq_zero]; dsimp only
    rw [residual_def]; ext j; fin_cases j <;> simp [b, x₀]
  have hd0 : plssKaczmarzDir W B (plssKaczmarzDirMatrix W B A b x₀ idx 0) (A 0) =
      ![1 / 3, 1 / 3, 0] := by
    rw [plssKaczmarzDir_def]
    have hP0 : (plssKaczmarzDirMatrix W B A b x₀ idx 0 *
        (plssKaczmarzGram B (plssKaczmarzDirMatrix W B A b x₀ idx 0))⁻¹ *
        (plssKaczmarzDirMatrix W B A b x₀ idx 0)ᵀ) *ᵥ A 0 = 0 := by
      ext j; simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [hP0, sub_zero]
    ext j; fin_cases j <;> simp [W, A, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hp1 : (plssKaczmarzSeq W B A b x₀ idx 1).p = ![1, 1, 0] := by
    rw [plssKaczmarzSeq_succ_p]
    have hidx0 : idx 0 = 0 := rfl
    rw [hidx0, plssKaczmarzUpdate_def, hd0, hr0]
    have hden : A 0 ⬝ᵥ (![1 / 3, 1 / 3, 0] : Fin 3 → ℝ) = 2 / 3 := by
      simp [A, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hden]
    ext j; fin_cases j <;> simp
  have hr1 : (plssKaczmarzSeq W B A b x₀ idx 1).r = ![0, 2, 2] := by
    have hx1 : (plssKaczmarzSeq W B A b x₀ idx 1).x = ![1, 1, 0] := by
      rw [plssKaczmarzSeq_succ_x, hp1, plssKaczmarzSeq_zero]; simp [x₀]
    rw [plssKaczmarzSeq_residual, hx1, residual_def]
    ext j; fin_cases j <;> simp [A, b] <;> norm_num
  have hsel : ∀ t : ℕ, t + 1 < 3 → (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0 := by
    intro t ht
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · rw [hr0]; simp [idx]
    · rw [hr1]; simp [idx]
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hsel' : ∀ t : ℕ, t + 1 < Fintype.card (Fin 3) →
      (plssKaczmarzSeq W B A b x₀ idx t).r (idx t) ≠ 0 := by
    rwa [hcard]
  obtain ⟨hx3_inv, hr3_zero, hAx3⟩ :=
    plssKaczmarzSeq_finite_termination_of_square hB hW hA hidx hsel'
  rw [hcard] at hx3_inv hr3_zero hAx3
  have hSN_eq : plssKaczmarzSketch idx 3 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [idx, plssKaczmarzSketch]
  have hRank3 : Function.Injective (Aᵀ * plssKaczmarzSketch idx 3).mulVec := by
    rw [hSN_eq, Matrix.mul_one]
    have hAT_unit : IsUnit Aᵀ :=
      (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by rw [Matrix.det_transpose]; exact hdetA)
    have hdetAT : IsUnit Aᵀ.det := (Matrix.isUnit_iff_isUnit_det Aᵀ).mp hAT_unit
    intro u v huv
    have h := congrArg (Aᵀ⁻¹ *ᵥ ·) huv
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Aᵀ hdetAT, Matrix.one_mulVec] using h
  obtain ⟨hstep, horth⟩ := plssKaczmarzSeq_posDef_properties hB hW hRank3 hsel
  have hx3_val : (plssKaczmarzSeq W B A b x₀ idx 3).x = ![1, 1, 2] := by
    have hAb : A *ᵥ (![1, 1, 2] : Fin 3 → ℝ) = b := by
      ext j
      fin_cases j <;>
        simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    rw [hx3_inv, ← hAb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
  exact ⟨hB, hW, hA, hsel, hstep, horth, hx3_val, hr3_zero⟩

end MultiStepWitnesses

end Papers.arxiv_2407_00746
