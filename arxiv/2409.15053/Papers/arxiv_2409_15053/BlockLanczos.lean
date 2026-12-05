module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2409_15053.BlockKrylov

/-!
# Symmetric Block Lanczos Process, Rayleigh–Ritz Projection, and Ritz Residuals

Formalization of the symmetric block Lanczos decomposition and its constructive existence,
Rayleigh–Ritz tridiagonal compression, projected eigendecompositions, Ritz vectors, Rayleigh
quotient eigenvalue recovery, Poincaré eigenvalue interlacing, and the exact $r$-dimensional Ritz
residual norm identity from Jared L. Aurentz, Vassilis Kalantzis, and Yousef Saad, *Cucheb: a GPU
implementation of the filtered Lanczos procedure*
(`intro_paper.tex`).

## Main declarations

- **Symmetric block Lanczos decomposition and constructive existence**:
  `IsBlockLanczosDecomp`, `IsBlockLanczosDecomp.firstBlockCols_isUnitaryCols`,
  `IsBlockLanczosDecomp.lastBlockCols_isUnitaryCols`,
  `IsBlockLanczosDecomp.transpose_firstBlockCols_mul_lastBlockCols`,
  `IsBlockLanczosDecomp.isSymm_tridiag`, `IsBlockLanczosDecomp.isHermitian_tridiag`,
  `IsBlockLanczosDecomp.isBanded_tridiag`, `IsBlockLanczosDecomp.rayleighRitz_eq`,
  `exists_isBlockLanczosDecomp`, `exists_isBlockLanczosDecomp_fin_six_two_two`.
- **Projected eigendecomposition, Ritz vectors, interlacing, and residual identity**:
  `ritzVectorMatrix`, `aeval_mulVec_eq_smul_of_mulVec_eq_smul`,
  `rayleighQuotient_eq_of_mulVec_eq_smul`, `IsBlockLanczosDecomp.exists_projected_eigendecomp`,
  `IsBlockLanczosDecomp.ritzVectorMatrix_isUnitaryCols`,
  `IsBlockLanczosDecomp.range_ritzVectorMatrix`,
  `IsBlockLanczosDecomp.rayleighRitz_ritzVectorMatrix`,
  `IsBlockLanczosDecomp.rayleighQuotient_ritzVector_col`,
  `IsBlockLanczosDecomp.interlaces_tridiag`, `IsBlockLanczosDecomp.ritz_residual_eq`,
  `IsBlockLanczosDecomp.norm_ritz_residual_col_eq`.

## Source correspondence

- `intro_paper.tex`, Section 2.3 (`lines 441–498`) and Section
  3.2.2 (`lines 610–614`):
  - Symmetric block Lanczos relation and Rayleigh–Ritz compression (`\label{eq:lanczos}`,
    `lines 441–474`): `IsBlockLanczosDecomp`, `IsBlockLanczosDecomp.rayleighRitz_eq`,
    `exists_isBlockLanczosDecomp`.
  - Polynomial eigenvector invariance and Rayleigh quotient recovery (`\label{eq:rayleigh}`,
    `lines 478–484`): `aeval_mulVec_eq_smul_of_mulVec_eq_smul`,
    `rayleighQuotient_eq_of_mulVec_eq_smul`.
  - Projected eigendecomposition, Ritz vectors, interlacing, and convergence residual check
    (`\label{eq:proj}`, `lines 486–497` and `lines 610–614`): `ritzVectorMatrix`,
    `IsBlockLanczosDecomp.exists_projected_eigendecomp`,
    `IsBlockLanczosDecomp.ritzVectorMatrix_isUnitaryCols`,
    `IsBlockLanczosDecomp.range_ritzVectorMatrix`,
    `IsBlockLanczosDecomp.rayleighRitz_ritzVectorMatrix`,
    `IsBlockLanczosDecomp.interlaces_tridiag`, `IsBlockLanczosDecomp.ritz_residual_eq`,
    `IsBlockLanczosDecomp.norm_ritz_residual_col_eq`.

-/

public section
open scoped InnerProductSpace Matrix
open Polynomial
namespace Papers.arxiv_2409_15053
/-! ### 1. Symmetric Block Lanczos Decomposition, Rayleigh–Ritz Projection, and Existence -/

section AssembleBlocks
variable {n : Type*}

private def assembleLanczosBlocks {m r : ℕ} (X : Fin (m + 1) → Matrix n (Fin r) ℝ) :
    Matrix n (Fin ((m + 1) * r)) ℝ :=
  Matrix.of fun row p ↦
    let au : Fin (m + 1) × Fin r := finProdFinEquiv.symm p
    X au.1 row au.2

@[simp]
private lemma assembleLanczosBlocks_finProdFinEquiv {m r : ℕ}
    (X : Fin (m + 1) → Matrix n (Fin r) ℝ) (row : n) (a : Fin (m + 1)) (u : Fin r) :
    assembleLanczosBlocks X row (finProdFinEquiv (a, u)) = X a row u := by
  unfold assembleLanczosBlocks; rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

private lemma finProdFinEquiv_castSucc {k r : ℕ} (i : Fin k) (u : Fin r) :
    (finProdFinEquiv (i.castSucc, u) : Fin ((k + 1) * r)) =
      Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ k)) (finProdFinEquiv (i, u)) :=
  Fin.ext rfl

private lemma firstBlockCols_assembleLanczosBlocks {k r : ℕ}
    (X : Fin (k + 1) → Matrix n (Fin r) ℝ) (row : n) (i : Fin k) (u : Fin r) :
    firstBlockCols (assembleLanczosBlocks X) row (finProdFinEquiv (i, u)) = X i.castSucc row u := by
  rw [firstBlockCols_apply, ← finProdFinEquiv_castSucc, assembleLanczosBlocks_finProdFinEquiv]

private def snocBlock {d : ℕ} {α : Type*} (f : Fin d → α) (x : α) (i : Fin (d + 1)) : α :=
  if h : i.val < d then f ⟨i.val, h⟩ else x

@[simp]
private lemma snocBlock_castSucc {d : ℕ} {α : Type*} (f : Fin d → α) (x : α) (i : Fin d) :
    snocBlock f x i.castSucc = f i := by simp [snocBlock, i.isLt]
@[simp]
private lemma snocBlock_last {d : ℕ} {α : Type*} (f : Fin d → α) (x : α) :
    snocBlock f x (Fin.last d) = x := by simp [snocBlock]

end AssembleBlocks

section OrthogonalHelpers

private lemma finrank_iSup_le_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d r : ℕ} (f : Fin d → Submodule ℝ V)
    (hf : ∀ a : Fin d, Module.finrank ℝ (f a) ≤ r) :
    Module.finrank ℝ (⨆ a : Fin d, f a : Submodule ℝ V) ≤ d * r := by
  induction d with
  | zero =>
    have h0 : (⨆ a : Fin 0, f a : Submodule ℝ V) = ⊥ := by simp
    rw [h0]; simp
  | succ d ih =>
    have hsplit : (⨆ a : Fin (d + 1), f a : Submodule ℝ V) =
        (⨆ a : Fin d, f a.castSucc) ⊔ f (Fin.last d) := by
      refine le_antisymm (iSup_le fun a ↦ ?_) (sup_le (iSup_le fun a ↦ le_iSup f a.castSucc)
        (le_iSup f (Fin.last d)))
      cases a using Fin.lastCases with
      | last => exact le_sup_right
      | cast b => exact (le_iSup (fun c : Fin d ↦ f c.castSucc) b).trans le_sup_left
    rw [hsplit, Nat.succ_mul]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (⨆ a : Fin d, f a.castSucc)
      (f (Fin.last d))
    have hprev := ih (fun a ↦ f a.castSucc) (fun a ↦ hf a.castSucc)
    have hlast := hf (Fin.last d)
    omega

variable {n : Type*} [Fintype n]

private lemma exists_orthogonal_basis_matrix (W : Submodule ℝ (EuclideanSpace ℝ n)) {d_perp : ℕ}
    (hd : Module.finrank ℝ W + d_perp = Fintype.card n) :
    ∃ U : Matrix n (Fin d_perp) ℝ,
      U.IsUnitaryCols ∧
        (∀ l : Fin d_perp, WithLp.toLp 2 (U.col l) ∈ Wᗮ) ∧
        ∀ v : EuclideanSpace ℝ n, v ∈ Wᗮ → U *ᵥ (Uᵀ *ᵥ v.ofLp) = v.ofLp := by
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Fintype.card n := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_add_finrank_orthogonal W
  let b : OrthonormalBasis (Fin d_perp) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr (by omega : Module.finrank ℝ Wᗮ = d_perp))
  let U : Matrix n (Fin d_perp) ℝ :=
    Matrix.of fun row l ↦ ((b l : Wᗮ) : EuclideanSpace ℝ n).ofLp row
  refine ⟨U, ?_, fun l ↦ (b l).2, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]; ext l₁ l₂
    have horth := orthonormal_iff_ite.mp b.orthonormal l₁ l₂
    have hinner : ⟪b l₁, b l₂⟫_ℝ = ∑ row : n, U row l₁ * U row l₂ := by
      change ⟪((b l₁ : Wᗮ) : EuclideanSpace ℝ n), ((b l₂ : Wᗮ) : EuclideanSpace ℝ n)⟫_ℝ = _
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun row _ ↦ by simp [U, mul_comm]
    rw [hinner] at horth; simpa [Matrix.mul_apply, Matrix.one_apply] using horth
  · intro v hv
    have hval : ∑ l : Fin d_perp, (⟪b l, ⟨v, hv⟩⟫_ℝ : ℝ) • ((b l : Wᗮ) : EuclideanSpace ℝ n) = v :=
      by simpa using congrArg Subtype.val (b.sum_repr' ⟨v, hv⟩)
    ext row
    have hrow := congrArg (fun x : EuclideanSpace ℝ n ↦ x.ofLp row) hval
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      at hrow
    rw [← hrow, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcoef : ⟪b l, (⟨v, hv⟩ : Wᗮ)⟫_ℝ = (Uᵀ *ᵥ v.ofLp) l := by
      change ⟪((b l : Wᗮ) : EuclideanSpace ℝ n), v⟫_ℝ = _
      rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [U, mul_comm]
    rw [hcoef]; dsimp [U]; ring

private lemma exists_orthonormal_qr_in_orthogonal {m r : ℕ}
    (X : Fin (m + 1) → Matrix n (Fin r) ℝ) (hcard : (m + 2) * r ≤ Fintype.card n)
    {R_mat : Matrix n (Fin r) ℝ} (hR_orth : ∀ a : Fin (m + 1), (X a)ᵀ * R_mat = 0) :
    ∃ (X_next : Matrix n (Fin r) ℝ) (S_mat : Matrix (Fin r) (Fin r) ℝ),
      X_next.IsUnitaryCols ∧ (∀ a : Fin (m + 1), (X a)ᵀ * X_next = 0) ∧
        S_mat.BlockTriangular id ∧ R_mat = X_next * S_mat := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ n) :=
    ⨆ a : Fin (m + 1), LinearMap.range (X a).toEuclideanLin
  have hW_le : Module.finrank ℝ W ≤ (m + 1) * r := finrank_iSup_le_mul _ fun a ↦ by
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_le (X a).toEuclideanLin
  let d_perp : ℕ := Fintype.card n - Module.finrank ℝ W
  have hW_card : Module.finrank ℝ W ≤ Fintype.card n := by
    simpa [finrank_euclideanSpace] using W.finrank_le
  have hr_le : r ≤ d_perp := by
    have : (m + 1) * r + r = (m + 2) * r := by ring
    omega
  obtain ⟨U, hU_unit, hU_perp, hU_proj⟩ :=
    exists_orthogonal_basis_matrix W (d_perp := d_perp) (by omega)
  obtain ⟨P, S_mat, hP_unit, hS_tri, -, hQR, -⟩ :=
    Matrix.exists_thin_qr_factorization hr_le (Uᵀ * R_mat)
  have hmem_perp_iff : ∀ v : EuclideanSpace ℝ n,
      v ∈ Wᗮ ↔ ∀ a : Fin (m + 1), (X a)ᵀ *ᵥ v.ofLp = 0 := by
    intro v; rw [Submodule.mem_orthogonal]; constructor
    · intro hv a; ext u
      have hw : (X a).toEuclideanLin (EuclideanSpace.single u 1) ∈ W :=
        le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).toEuclideanLin) a ⟨_, rfl⟩
      have h0 := hv _ hw; rw [PiLp.inner_apply] at h0
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.mulVec, dotProduct, mul_comm]
        using h0
    · intro hv w hw
      refine Submodule.iSup_induction (fun a ↦ LinearMap.range (X a).toEuclideanLin)
        (motive := fun w ↦ ⟪w, v⟫_ℝ = 0) hw ?_ (by simp)
        fun x y hx hy ↦ by rw [inner_add_left, hx, hy, add_zero]
      rintro a _ ⟨c, rfl⟩
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have h0 : (X a)ᵀ.toEuclideanLin v = 0 := WithLp.ofLp_injective 2 (hv a)
      rw [h0, inner_zero_right]
  refine ⟨U * P, S_mat, hU_unit.mul hP_unit, fun a ↦ ?_, hS_tri, ?_⟩
  · have hU_orth : (X a)ᵀ * U = 0 := by
      ext u l; have hl := (hmem_perp_iff (WithLp.toLp 2 (U.col l))).mp (hU_perp l) a
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hl u
    rw [← Matrix.mul_assoc, hU_orth, Matrix.zero_mul]
  · have hUU_R : U * (Uᵀ * R_mat) = R_mat := by
      ext row c
      have hc_perp : WithLp.toLp 2 (R_mat.col c) ∈ Wᗮ := by
        rw [hmem_perp_iff]; intro a; ext u
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun₂ (hR_orth a) u c
      simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        using congr_fun (hU_proj (WithLp.toLp 2 (R_mat.col c)) hc_perp) row
    rw [Matrix.mul_assoc U P S_mat, ← hQR, hUU_R]

private lemma lanczos_residual_orthogonality {m r : ℕ} {B : Matrix n n ℝ} (hB : B.IsSymm)
    {X : Fin (m + 1) → Matrix n (Fin r) ℝ} {D S : Fin m → Matrix (Fin r) (Fin r) ℝ}
    (hX_orth : ∀ a b : Fin (m + 1), (X a)ᵀ * X b = if a = b then 1 else 0)
    (hrec : ∀ i : Fin m, B * X i.castSucc =
      (if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩ * (S ⟨i.val - 1, by omega⟩)ᵀ) +
        X i.castSucc * D i + X i.succ * S i)
    (a : Fin (m + 1)) :
    let xLast : Fin (m + 1) := Fin.last m
    let prevTerm : Matrix n (Fin r) ℝ :=
      if hm0 : m = 0 then 0 else X ⟨m - 1, by omega⟩ * (S ⟨m - 1, by omega⟩)ᵀ
    (X a)ᵀ * (B * X xLast - prevTerm - X xLast * ((X xLast)ᵀ * B * X xLast)) = 0 := by
  intro xLast prevTerm
  have hmul_orth : ∀ (b c : Fin (m + 1)) (M : Matrix (Fin r) (Fin r) ℝ),
      (X b)ᵀ * (X c * M) = if b = c then M else 0 := fun b c M ↦ by
    rw [← Matrix.mul_assoc, hX_orth]; split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.mul_sub]
  by_cases ha_last : a = xLast
  · subst ha_last
    have h2 : (X xLast)ᵀ * prevTerm = 0 := by
      dsimp only [prevTerm]; split_ifs with hm0
      · simp
      · have hne : xLast ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp [xLast] at this; omega
        simp [hmul_orth, hne]
    rw [← Matrix.mul_assoc (X xLast)ᵀ B, h2, hmul_orth]; simp
  · have ha_lt : a.val < m := by
      have := a.isLt; have : a.val ≠ m := fun h ↦ ha_last (Fin.ext h); omega
    let ia : Fin m := ⟨a.val, ha_lt⟩
    have hia_cast : ia.castSucc = a := Fin.ext rfl
    have h3 : (X a)ᵀ * (X xLast * ((X xLast)ᵀ * B * X xLast)) = 0 := by simp [hmul_orth, ha_last]
    have hsymm : ((X a)ᵀ * (B * X xLast))ᵀ = (X xLast)ᵀ * (B * X ia.castSucc) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
        hia_cast, Matrix.mul_assoc]
    have hp0 : (X xLast)ᵀ * (if hi : ia.val = 0 then 0
        else X ⟨ia.val - 1, by omega⟩ * (S ⟨ia.val - 1, by omega⟩)ᵀ) = 0 := by
      split_ifs with hi
      · simp
      · have hne : xLast ≠ ⟨ia.val - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp [xLast, ia] at this; omega
        simp [hmul_orth, hne]
    have hd0 : (X xLast)ᵀ * (X ia.castSucc * D ia) = 0 := by
      rw [hia_cast]; simp [hmul_orth, Ne.symm ha_last]
    have h1_tr : (X xLast)ᵀ * (B * X ia.castSucc) = if a.val + 1 = m then S ia else 0 := by
      rw [hrec ia, Matrix.mul_add, Matrix.mul_add, hp0, hd0, zero_add, zero_add, hmul_orth]
      by_cases hap : a.val + 1 = m
      · have hs : xLast = ia.succ := Fin.ext (by simp [xLast, ia, hap])
        simp [hap, hs]
      · have hs : xLast ≠ ia.succ := fun h ↦
          hap (by have := congrArg Fin.val h; simp [xLast, ia] at this; omega)
        simp [hap, hs]
    have h2 : (X a)ᵀ * prevTerm = if a.val + 1 = m then (S ia)ᵀ else 0 := by
      have hm0 : m ≠ 0 := by omega
      simp only [prevTerm, hm0, ↓reduceDIte]
      by_cases hap : a.val + 1 = m
      · have ha_eq : (⟨m - 1, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by simp; omega)
        have hia_eq : (⟨m - 1, by omega⟩ : Fin m) = ia := Fin.ext (by simp [ia]; omega)
        rw [ha_eq, hia_eq, hmul_orth]; simp [hap]
      · have hne : a ≠ ⟨m - 1, by omega⟩ := fun h ↦
          hap (by have := congrArg Fin.val h; simp at this; omega)
        simp [hmul_orth, hne, hap]
    have h1 : (X a)ᵀ * (B * X xLast) = if a.val + 1 = m then (S ia)ᵀ else 0 := by
      rw [← Matrix.transpose_transpose ((X a)ᵀ * (B * X xLast)), hsymm, h1_tr]; split_ifs <;> simp
    rw [h1, h2, h3, sub_self, sub_zero]
end OrthogonalHelpers

section BlockLanczosDecomp
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A $k$-step **symmetric block Lanczos decomposition** of `B : Matrix n n ℝ` with starting block
`Q : Matrix n (Fin r) ℝ`, extended orthonormal basis `Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ`,
diagonal blocks `D : Fin k → Matrix (Fin r) (Fin r) ℝ`, and subdiagonal blocks `S`. -/
def IsBlockLanczosDecomp {k r : ℕ} (B : Matrix n n ℝ) (Q : Matrix n (Fin r) ℝ)
    (Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ) (D S : Fin k → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Q_ext.IsUnitaryCols ∧
    LinearMap.range (firstBlockCols Q_ext).mulVecLin = blockKrylovSubspace B Q k ∧
    ((∀ i : Fin k, (D i).IsSymm) ∧ (∀ i : Fin k, (S i).BlockTriangular id)) ∧
    B * firstBlockCols Q_ext = Q_ext * blockLanczosExtTridiag D S

theorem isBlockLanczosDecomp_def {k r : ℕ} (B : Matrix n n ℝ) (Q : Matrix n (Fin r) ℝ)
    (Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ) (D S : Fin k → Matrix (Fin r) (Fin r) ℝ) :
    IsBlockLanczosDecomp B Q Q_ext D S ↔ Q_ext.IsUnitaryCols ∧
      LinearMap.range (firstBlockCols Q_ext).mulVecLin = blockKrylovSubspace B Q k ∧
      ((∀ i : Fin k, (D i).IsSymm) ∧ (∀ i : Fin k, (S i).BlockTriangular id)) ∧
      B * firstBlockCols Q_ext = Q_ext * blockLanczosExtTridiag D S := by rfl

@[simp, grind =]
theorem isBlockLanczosDecomp_iff {k r : ℕ} {B : Matrix n n ℝ} {Q : Matrix n (Fin r) ℝ}
    {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ} {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} :
    IsBlockLanczosDecomp B Q Q_ext D S ↔ Q_ext.IsUnitaryCols ∧
      LinearMap.range (firstBlockCols Q_ext).mulVecLin = blockKrylovSubspace B Q k ∧
      ((∀ i : Fin k, (D i).IsSymm) ∧ (∀ i : Fin k, (S i).BlockTriangular id)) ∧
      B * firstBlockCols Q_ext = Q_ext * blockLanczosExtTridiag D S := by rfl

/-- In any block Lanczos decomposition, `firstBlockCols Q_ext` has orthonormal columns. -/
theorem IsBlockLanczosDecomp.firstBlockCols_isUnitaryCols {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (firstBlockCols Q_ext).IsUnitaryCols := by
  have hU := Matrix.isUnitaryCols_iff.mp hL.1; rw [Matrix.isUnitaryCols_iff]; ext p q
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, firstBlockCols_apply, Matrix.one_apply,
    Fin.castLE_inj] using congr_fun₂ hU (Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ k)) p)
      (Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ k)) q)

/-- In any block Lanczos decomposition, `lastBlockCols Q_ext` has orthonormal columns. -/
theorem IsBlockLanczosDecomp.lastBlockCols_isUnitaryCols {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (lastBlockCols Q_ext).IsUnitaryCols := by
  have hU := Matrix.isUnitaryCols_iff.mp hL.1; rw [Matrix.isUnitaryCols_iff]; ext u v
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, lastBlockCols_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] using
      congr_fun₂ hU (finProdFinEquiv (Fin.last k, u)) (finProdFinEquiv (Fin.last k, v))

/-- Mutual orthogonality `Q_kᵀ * X_k = 0` between the first `k * r` columns and the `(k + 1)`-st
block. -/
theorem IsBlockLanczosDecomp.transpose_firstBlockCols_mul_lastBlockCols {k r : ℕ}
    {B : Matrix n n ℝ} {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (firstBlockCols Q_ext)ᵀ * lastBlockCols Q_ext = 0 := by
  have hU := Matrix.isUnitaryCols_iff.mp hL.1; ext p u
  have hne : Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ k)) p ≠
      finProdFinEquiv (Fin.last k, u) := fun h ↦ by
    have hv : p.val = u.val + r * k := congrArg Fin.val h
    have hp := p.isLt; have hmul : r * k = k * r := Nat.mul_comm r k; omega
  have hpu := congr_fun₂ hU (Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ k)) p)
    (finProdFinEquiv (Fin.last k, u))
  rw [Matrix.one_apply_ne hne] at hpu
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    star_trivial, firstBlockCols_apply, lastBlockCols_apply, Matrix.zero_apply] using hpu

/-- Symmetry of `blockLanczosTridiag D S` in any block Lanczos decomposition. -/
theorem IsBlockLanczosDecomp.isSymm_tridiag {k r : ℕ} {B : Matrix n n ℝ} {Q : Matrix n (Fin r) ℝ}
    {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ} {D S : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hL : IsBlockLanczosDecomp B Q Q_ext D S) : (blockLanczosTridiag D S).IsSymm :=
  isSymm_blockLanczosTridiag hL.2.2.1.1

/-- Hermiticity of `blockLanczosTridiag D S` in any block Lanczos decomposition. -/
theorem IsBlockLanczosDecomp.isHermitian_tridiag {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (blockLanczosTridiag D S).IsHermitian := isHermitian_blockLanczosTridiag hL.2.2.1.1

/-- Scalar `(r, r)`-bandedness of `blockLanczosTridiag D S` in any block Lanczos decomposition. -/
theorem IsBlockLanczosDecomp.isBanded_tridiag {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (blockLanczosTridiag D S).IsBanded r r := isBanded_blockLanczosTridiag hL.2.2.1.2

/-- **Rayleigh–Ritz Projection Identity**: compressing `B` onto `firstBlockCols Q_ext` recovers
`blockLanczosTridiag D S` (`Q_kᵀ * B * Q_k = T_k`). -/
theorem IsBlockLanczosDecomp.rayleighRitz_eq {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    (firstBlockCols Q_ext)ᵀ * B * firstBlockCols Q_ext = blockLanczosTridiag D S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext p; exact Fin.elim0 (Fin.cast (Nat.zero_mul r) p)
  · have hQ1 : (firstBlockCols Q_ext)ᵀ * firstBlockCols Q_ext = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isUnitaryCols_iff.mp hL.firstBlockCols_isUnitaryCols
    rw [Matrix.mul_assoc, hL.2.2.2, mul_blockLanczosExtTridiag hk, Matrix.mul_add,
      ← Matrix.mul_assoc, hQ1, Matrix.one_mul, ← Matrix.mul_assoc,
      hL.transpose_firstBlockCols_mul_lastBlockCols, Matrix.zero_mul, add_zero]

private lemma lanczos_span_succ_eq {k m r : ℕ} {B : Matrix n n ℝ} {Q : Matrix n (Fin r) ℝ}
    (hm_le : m + 1 ≤ k) (hm2_lt : m + 1 < k)
    (hrank : Module.finrank ℝ (blockKrylovSubspace B Q k) = k * r)
    {X : Fin (m + 1) → Matrix n (Fin r) ℝ} {D S : Fin m → Matrix (Fin r) (Fin r) ℝ}
    {X_next : Matrix n (Fin r) ℝ} {D_m S_m : Matrix (Fin r) (Fin r) ℝ}
    (hX0 : X 0 = Q)
    (hrec : ∀ i : Fin m, B * X i.castSucc =
      (if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩ * (S ⟨i.val - 1, by omega⟩)ᵀ) +
        X i.castSucc * D i + X i.succ * S i)
    (hB_last : B * X (Fin.last m) =
      (if hm0 : m = 0 then 0 else X ⟨m - 1, by omega⟩ * (S ⟨m - 1, by omega⟩)ᵀ) +
        X (Fin.last m) * D_m + X_next * S_m)
    (hspan_m : (⨆ (a : Fin (m + 1)) (_ : a.val ≤ m), LinearMap.range (X a).mulVecLin) =
      blockKrylovSubspace B Q (m + 1)) :
    (⨆ (a : Fin (m + 2)) (_ : a.val ≤ m + 1),
      LinearMap.range (snocBlock X X_next a).mulVecLin) = blockKrylovSubspace B Q (m + 2) := by
  let U_prev : Submodule ℝ (n → ℝ) := ⨆ a : Fin (m + 1), LinearMap.range (X a).mulVecLin
  have hU_prev_eq : U_prev = blockKrylovSubspace B Q (m + 1) := by
    rw [← hspan_m]
    exact le_antisymm
      (iSup_le fun a ↦ le_iSup₂_of_le a (Nat.le_of_lt_succ a.isLt) le_rfl)
      (iSup₂_le fun a _ ↦ le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin) a)
  have hsup_X' : (⨆ (a : Fin (m + 2)) (_ : a.val ≤ m + 1),
      LinearMap.range (snocBlock X X_next a).mulVecLin) =
      U_prev ⊔ LinearMap.range X_next.mulVecLin := by
    refine le_antisymm (iSup₂_le fun a _ ↦ ?_) (sup_le (iSup_le fun b ↦ ?_) ?_)
    · cases a using Fin.lastCases with
      | last => simp only [snocBlock_last]; exact le_sup_right
      | cast b =>
        simp only [snocBlock_castSucc]
        exact (le_iSup (fun c : Fin (m + 1) ↦ LinearMap.range (X c).mulVecLin) b).trans le_sup_left
    · refine le_iSup₂_of_le b.castSucc (by rw [Fin.val_castSucc]; omega) ?_
      simp [snocBlock_castSucc]
    · refine le_iSup₂_of_le (Fin.last (m + 1)) (Nat.le_refl _) ?_
      simp [snocBlock_last]
  rw [hsup_X']
  have hmul_range : ∀ (M : Matrix n (Fin r) ℝ) (N : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ),
      (M * N) *ᵥ v ∈ LinearMap.range M.mulVecLin :=
    fun M N v ↦ ⟨N *ᵥ v, Matrix.mulVec_mulVec v M N⟩
  let U_next : Submodule ℝ (n → ℝ) := U_prev ⊔ LinearMap.range X_next.mulVecLin
  have hle_next : blockKrylovSubspace B Q (m + 2) ≤ U_next := by
    rw [blockKrylovSubspace_succ_eq_sup_map, ← hU_prev_eq]
    refine sup_le (hX0 ▸ (le_iSup (fun c : Fin (m + 1) ↦ LinearMap.range (X c).mulVecLin)
      0).trans le_sup_left) ?_
    rw [Submodule.map_iSup, iSup_le_iff]; intro a; rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    change B *ᵥ (X a *ᵥ c) ∈ _; rw [Matrix.mulVec_mulVec]
    cases a using Fin.lastCases with
    | last =>
      change (B * X (Fin.last m)) *ᵥ c ∈ _; rw [hB_last, Matrix.add_mulVec, Matrix.add_mulVec]
      refine Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left ?_) (Submodule.mem_sup_left ?_))
        (Submodule.mem_sup_right (hmul_range _ _ c))
      · split_ifs with hm0
        · simp
        · exact le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin)
            ⟨m - 1, by omega⟩ (hmul_range _ _ c)
      · exact le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin)
          (Fin.last m) (hmul_range _ _ c)
    | cast i' =>
      rw [hrec i', Matrix.add_mulVec, Matrix.add_mulVec]
      refine Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      · split_ifs with hi
        · simp
        · exact le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin)
            ⟨i'.val - 1, by omega⟩ (hmul_range _ _ c)
      · exact le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin)
          i'.castSucc (hmul_range _ _ c)
      · exact le_iSup (fun b : Fin (m + 1) ↦ LinearMap.range (X b).mulVecLin)
          i'.succ (hmul_range _ _ c)
  have hdim_krylov : Module.finrank ℝ (blockKrylovSubspace B Q (m + 2)) = (m + 2) * r :=
    finrank_blockKrylovSubspace_eq_of_le hrank hm2_lt
  have hdim_prev : Module.finrank ℝ U_prev = (m + 1) * r := by
    rw [hU_prev_eq]; exact finrank_blockKrylovSubspace_eq_of_le hrank hm_le
  have hdim_sup_le : Module.finrank ℝ U_next ≤ (m + 2) * r := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U_prev (LinearMap.range X_next.mulVecLin)
    have hran : Module.finrank ℝ (LinearMap.range X_next.mulVecLin) ≤ r := by
      simpa using (LinearMap.finrank_range_le X_next.mulVecLin).trans_eq
        (Module.finrank_fintype_fun_eq_card ℝ)
    change Module.finrank ℝ ↥(U_prev ⊔ LinearMap.range X_next.mulVecLin) ≤ _
    have : (m + 1) * r + r = (m + 2) * r := by ring
    omega
  have hdim_ge : (m + 2) * r ≤ Module.finrank ℝ U_next :=
    hdim_krylov ▸ Submodule.finrank_mono hle_next
  exact (Submodule.eq_of_le_of_finrank_eq hle_next (by omega)).symm

private lemma lanczos_step_induction {k r : ℕ} {B : Matrix n n ℝ} (hB : B.IsSymm)
    {Q : Matrix n (Fin r) ℝ} (hQ : Q.IsUnitaryCols) (hcard : (k + 1) * r ≤ Fintype.card n)
    (hrank : Module.finrank ℝ (blockKrylovSubspace B Q k) = k * r) :
    ∀ m ≤ k, ∃ (X : Fin (m + 1) → Matrix n (Fin r) ℝ) (D S : Fin m → Matrix (Fin r) (Fin r) ℝ),
      X 0 = Q ∧ (∀ a b : Fin (m + 1), (X a)ᵀ * X b = if a = b then 1 else 0) ∧
        (∀ i : Fin m, (D i).IsSymm) ∧ (∀ i : Fin m, (S i).BlockTriangular id) ∧
        (∀ i : Fin m, B * X i.castSucc =
          (if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩ * (S ⟨i.val - 1, by omega⟩)ᵀ) +
            X i.castSucc * D i + X i.succ * S i) ∧
        (∀ t ≤ m, t < k →
          (⨆ (a : Fin (m + 1)) (_ : a.val ≤ t), LinearMap.range (X a).mulVecLin) =
            blockKrylovSubspace B Q (t + 1)) := by
  intro m hm_le
  induction m with
  | zero =>
    refine ⟨fun _ ↦ Q, Fin.elim0, Fin.elim0, rfl, ?_, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    · intro a b; fin_cases a; fin_cases b
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
    · intro t ht0 _; obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht0; rw [blockKrylovSubspace_one]
      exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl)
        (le_iSup₂_of_le (0 : Fin 1) (Nat.le_refl 0) le_rfl)
  | succ m ih =>
    obtain ⟨X, D, S, hX0, hX_orth, hD_symm, hS_tri, hrec, hspan⟩ := ih (Nat.le_of_succ_le hm_le)
    let xLast : Fin (m + 1) := Fin.last m
    let D_m : Matrix (Fin r) (Fin r) ℝ := (X xLast)ᵀ * B * X xLast
    let prevTerm : Matrix n (Fin r) ℝ :=
      if hm0 : m = 0 then 0 else X ⟨m - 1, by omega⟩ * (S ⟨m - 1, by omega⟩)ᵀ
    have hR_orth : ∀ a : Fin (m + 1), (X a)ᵀ * (B * X xLast - prevTerm - X xLast * D_m) = 0 :=
      lanczos_residual_orthogonality hB hX_orth hrec
    have hcard_m : (m + 2) * r ≤ Fintype.card n :=
      (Nat.mul_le_mul_right r (Nat.succ_le_succ hm_le)).trans hcard
    obtain ⟨X_next, S_m, hX_next_unit, hX_next_orth, hS_m_tri, hR_eq⟩ :=
      exists_orthonormal_qr_in_orthogonal X hcard_m hR_orth
    let X' : Fin (m + 2) → Matrix n (Fin r) ℝ := snocBlock X X_next
    let D' : Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ := snocBlock D D_m
    let S' : Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ := snocBlock S S_m
    have hDm_symm : D_m.IsSymm := by
      rw [Matrix.IsSymm]
      simp only [D_m, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq, Matrix.mul_assoc]
    have hB_last : B * X xLast = prevTerm + X xLast * D_m + X_next * S_m := by
      calc B * X xLast
          = prevTerm + X xLast * D_m + (B * X xLast - prevTerm - X xLast * D_m) := by abel
        _ = prevTerm + X xLast * D_m + X_next * S_m := by rw [hR_eq]
    refine ⟨X', D', S', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change snocBlock X X_next (0 : Fin (m + 1)).castSucc = Q; rw [snocBlock_castSucc]; exact hX0
    · intro a b
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last =>
          simpa [X', snocBlock_last, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isUnitaryCols_iff.mp hX_next_unit
        | cast b' =>
          have hne : Fin.last (m + 1) ≠ b'.castSucc := (Fin.castSucc_lt_last b').ne'
          simp only [X', hne, ↓reduceIte, snocBlock_last, snocBlock_castSucc]
          rw [← Matrix.transpose_transpose (X_nextᵀ * X b'), Matrix.transpose_mul,
            Matrix.transpose_transpose, hX_next_orth b', Matrix.transpose_zero]
      | cast a' =>
        cases b using Fin.lastCases with
        | last =>
          have hne : a'.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last a').ne
          simp only [X', hne, ↓reduceIte, snocBlock_castSucc, snocBlock_last]
          exact hX_next_orth a'
        | cast b' => simp only [X', snocBlock_castSucc, Fin.castSucc_inj]; exact hX_orth a' b'
    · intro i; cases i using Fin.lastCases <;> simp [D', hDm_symm, hD_symm]
    · intro i; cases i using Fin.lastCases <;> simp [S', hS_m_tri, hS_tri]
    · intro i
      cases i using Fin.lastCases with
      | last =>
        have hsucc_last : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
        simp only [X', D', S', hsucc_last, snocBlock_last, Fin.val_last]
        rw [show snocBlock X X_next (Fin.last m).castSucc = X xLast from snocBlock_castSucc _ _ _]
        have hprev_eq : (if hi : m = 0 then (0 : Matrix n (Fin r) ℝ)
            else snocBlock X X_next ⟨m - 1, by omega⟩ *
              (snocBlock S S_m ⟨m - 1, by omega⟩)ᵀ) = prevTerm := by
          dsimp only [prevTerm]; split_ifs with hm0
          · rfl
          · simp [snocBlock, show m - 1 < m + 1 by omega, show m - 1 < m by omega]
        rw [hprev_eq, hB_last]
      | cast i' =>
        have hsucc : i'.castSucc.succ = (i'.succ : Fin (m + 1)).castSucc := Fin.ext rfl
        simp only [X', D', S', hsucc, snocBlock_castSucc, Fin.val_castSucc]
        rw [hrec i']; congr 2; split_ifs with hi
        · rfl
        · have hi'_lt := i'.isLt
          simp [snocBlock, show i'.val - 1 < m + 1 by omega, show i'.val - 1 < m by omega]
    · intro t ht_le ht_lt
      rcases Nat.of_le_succ ht_le with htm | rfl
      · rw [← hspan t htm (Nat.lt_of_le_of_lt htm hm_le)]
        refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
        · let b : Fin (m + 1) := ⟨a.val, by omega⟩
          rw [show a = b.castSucc from Fin.ext rfl,
            show X' b.castSucc = X b from snocBlock_castSucc X X_next b]
          exact le_iSup₂_of_le b ha le_rfl
        · rw [show X b = X' b.castSucc from (snocBlock_castSucc X X_next b).symm]
          exact le_iSup₂_of_le b.castSucc hb le_rfl
      · exact lanczos_span_succ_eq hm_le ht_lt hrank hX0 hrec hB_last
          (hspan m (Nat.le_refl m) (Nat.lt_of_succ_le hm_le))

end BlockLanczosDecomp

section BlockLanczosAssembleMul
variable {n : Type*} [Fintype n]

private lemma assembleLanczosBlocks_mul_extTridiag {k r : ℕ} {B : Matrix n n ℝ} (hk : 1 ≤ k)
    {X : Fin (k + 1) → Matrix n (Fin r) ℝ} {D S : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hrec : ∀ i : Fin k, B * X i.castSucc =
      (if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩ * (S ⟨i.val - 1, by omega⟩)ᵀ) +
        X i.castSucc * D i + X i.succ * S i) :
    B * firstBlockCols (assembleLanczosBlocks X) =
      assembleLanczosBlocks X * blockLanczosExtTridiag D S := by
  let Q_ext := assembleLanczosBlocks X
  ext row q; obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hlhs : (B * firstBlockCols Q_ext) row (finProdFinEquiv (j, v)) =
      (if hi : j.val = 0 then (0 : Matrix n (Fin r) ℝ)
        else X ⟨j.val - 1, by omega⟩ * (S ⟨j.val - 1, by omega⟩)ᵀ) row v +
        (X j.castSucc * D j) row v + (X j.succ * S j) row v := by
    have hmul_col : (B * firstBlockCols Q_ext) row (finProdFinEquiv (j, v)) =
        (B * X j.castSucc) row v := by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [show firstBlockCols Q_ext s (finProdFinEquiv (j, v)) = X j.castSucc s v from
          firstBlockCols_assembleLanczosBlocks X s j v]
    rw [hmul_col, hrec j, Matrix.add_apply, Matrix.add_apply]
  have hbot : (lastBlockCols Q_ext *
        (S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector (R := ℝ) k r)ᵀ)) row
        (finProdFinEquiv (j, v)) = if j.val + 1 = k then (X j.succ * S j) row v else 0 := by
    rw [Matrix.mul_apply]; simp_rw [mul_transpose_lastBlockSelector_finProdFinEquiv]
    split_ifs with hjk
    · have hj_last : Fin.last k = j.succ := Fin.ext (by simp [hjk])
      have hj_idx : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = j := Fin.ext (by simp; omega)
      rw [hj_idx, Matrix.mul_apply]; exact Finset.sum_congr rfl fun u _ ↦ by
        rw [show lastBlockCols Q_ext row u = X j.succ row u by
          rw [lastBlockCols_apply, hj_last]; exact assembleLanczosBlocks_finProdFinEquiv X row _ u]
    · simp
  have htop : (firstBlockCols Q_ext * blockLanczosTridiag D S) row (finProdFinEquiv (j, v)) =
      ((if hi : j.val = 0 then (0 : Matrix n (Fin r) ℝ)
          else X ⟨j.val - 1, by omega⟩ * (S ⟨j.val - 1, by omega⟩)ᵀ) row v) +
        (X j.castSucc * D j) row v + (if j.val + 1 < k then (X j.succ * S j) row v else 0) := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin k,
        (∑ u : Fin r, firstBlockCols Q_ext row (finProdFinEquiv (i, u)) *
            blockLanczosTridiag D S (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v))) =
          (if i = j then (X j.castSucc * D j) row v else 0) +
            (if j.val = i.val + 1 then (X i.castSucc * (S i)ᵀ) row v else 0) +
            (if i.val = j.val + 1 then (X j.succ * S j) row v else 0) := by
      intro i
      simp_rw [show ∀ u : Fin r, firstBlockCols Q_ext row (finProdFinEquiv (i, u)) =
        X i.castSucc row u from firstBlockCols_assembleLanczosBlocks X row i]
      split_ifs
      · subst ‹i = j›; omega
      · subst ‹i = j›; omega
      · subst ‹i = j›; omega
      · subst ‹i = j›; simp [Matrix.mul_apply]
      · omega
      · simp [blockLanczosTridiag_finProdFinEquiv_superdiag D S ‹j.val = i.val + 1›,
          Matrix.mul_apply]
      · have hi_succ : i.castSucc = j.succ := Fin.ext (by simp [‹i.val = j.val + 1›])
        simp [hi_succ, blockLanczosTridiag_finProdFinEquiv_subdiag D S ‹i.val = j.val + 1›,
          Matrix.mul_apply]
      · have hdist : 1 < Nat.dist i.val j.val := by rw [Nat.dist_eq_max_sub_min]; omega
        simp [blockLanczosTridiag_finProdFinEquiv_of_dist_gt_one D S hdist]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin k, if i = j then (X j.castSucc * D j) row v else 0) =
        (X j.castSucc * D j) row v := by simp
    have hs2 : (∑ i : Fin k, if j.val = i.val + 1 then (X i.castSucc * (S i)ᵀ) row v else 0) =
        (if hi : j.val = 0 then (0 : Matrix n (Fin r) ℝ)
          else X ⟨j.val - 1, by omega⟩ * (S ⟨j.val - 1, by omega⟩)ᵀ) row v := by
      split_ifs with hj0
      · simp [hj0]
      · have hj_lt := j.isLt; let ip : Fin k := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single ip]
        · have hip : j.val = ip.val + 1 := by change j.val = (j.val - 1) + 1; omega
          simp [hip]; rfl
        · intro i _ hip_ne
          have hne : ¬ j.val = i.val + 1 := fun h ↦
            hip_ne (Fin.ext (show i.val = j.val - 1 by omega))
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ ip) h
    have hs3 : (∑ i : Fin k, if i.val = j.val + 1 then (X j.succ * S j) row v else 0) =
        if j.val + 1 < k then (X j.succ * S j) row v else 0 := by
      split_ifs with hjk
      · let is : Fin k := ⟨j.val + 1, hjk⟩
        rw [Finset.sum_eq_single is]
        · simp [is]
        · intro i _ his_ne; simp [show ¬ i.val = j.val + 1 from fun h ↦ his_ne (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ is) h
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [show ¬ i.val = j.val + 1 by have := i.isLt; omega]
    rw [hs1, hs2, hs3]; ring
  rw [hlhs, mul_blockLanczosExtTridiag hk, Matrix.add_apply, htop, hbot]
  have hj_lt := j.isLt; by_cases hjk : j.val + 1 = k
  · simp [hjk]
  · simp [hjk, show j.val + 1 < k by omega]
end BlockLanczosAssembleMul

section BlockLanczosExistence
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Constructive Existence of the Symmetric Block Lanczos Decomposition**: for every symmetric
`B : Matrix n n ℝ`, orthonormal-column starting block `Q : Matrix n (Fin r) ℝ`, and `k ≥ 1` with
`(k + 1) * r ≤ Fintype.card n` and `Module.finrank ℝ (blockKrylovSubspace B Q k) = k * r`, there
exist `Q_ext`, symmetric `D i`, and upper-triangular `S i` satisfying
`IsBlockLanczosDecomp B Q Q_ext D S`. -/
theorem exists_isBlockLanczosDecomp {k r : ℕ} {B : Matrix n n ℝ} (hB : B.IsSymm)
    {Q : Matrix n (Fin r) ℝ} (hQ : Q.IsUnitaryCols) (hk : 1 ≤ k)
    (hcard : (k + 1) * r ≤ Fintype.card n)
    (hrank : Module.finrank ℝ (blockKrylovSubspace B Q k) = k * r) :
    ∃ (Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ) (D S : Fin k → Matrix (Fin r) (Fin r) ℝ),
      IsBlockLanczosDecomp B Q Q_ext D S := by
  obtain ⟨X, D, S, -, hX_orth, hD_symm, hS_tri, hrec, hspan⟩ :=
    lanczos_step_induction hB hQ hcard hrank k (Nat.le_refl k)
  let Q_ext := assembleLanczosBlocks X
  refine ⟨Q_ext, D, S, ?_, ?_, ⟨hD_symm, hS_tri⟩, assembleLanczosBlocks_mul_extTridiag hk hrec⟩
  · rw [Matrix.isUnitaryCols_iff]; ext p q
    obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨b, v⟩, rfl⟩ := finProdFinEquiv.surjective q
    have hab := congr_fun₂ (hX_orth a b) u v
    simp only [Q_ext, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      star_trivial, assembleLanczosBlocks_finProdFinEquiv, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hab ⊢
    rw [hab]; by_cases h1 : a = b <;> [subst h1; skip] <;> simp [Matrix.one_apply, *]
  · have hspan_k := hspan (k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hk] at hspan_k; rw [← hspan_k]
    refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ?_)
    · rintro _ ⟨c, rfl⟩
      have hdecomp : firstBlockCols Q_ext *ᵥ c =
          ∑ i : Fin k, (X i.castSucc) *ᵥ fun u : Fin r ↦ c (finProdFinEquiv (i, u)) := by
        ext row; rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
          Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Q_ext, firstBlockCols_assembleLanczosBlocks, Matrix.mulVec, dotProduct]
      change firstBlockCols Q_ext *ᵥ c ∈ _; rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hi_le : i.castSucc.val ≤ k - 1 := by rw [Fin.val_castSucc]; have := i.isLt; omega
      have hle : LinearMap.range (X i.castSucc).mulVecLin ≤
          ⨆ (a : Fin (k + 1)) (_ : a.val ≤ k - 1), LinearMap.range (X a).mulVecLin :=
        le_iSup₂_of_le i.castSucc hi_le le_rfl
      exact hle ⟨_, rfl⟩
    · let i : Fin k := ⟨a.val, by omega⟩
      rw [show a = i.castSucc from Fin.ext rfl]; rintro _ ⟨v, rfl⟩
      let c : Fin (k * r) → ℝ := fun p ↦
        if (finProdFinEquiv.symm p).1 = i then v (finProdFinEquiv.symm p).2 else 0
      have hc : ∀ (j : Fin k) (u : Fin r), c (finProdFinEquiv (j, u)) = if j = i then v u else 0 :=
        fun j u ↦ by dsimp only [c]; rw [finProdFinEquiv.symm_apply_apply]
      refine ⟨c, ?_⟩; ext row
      change (firstBlockCols Q_ext *ᵥ c) row = (X i.castSucc *ᵥ v) row
      rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single i]
      · simp only [hc, ↓reduceIte, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [show firstBlockCols Q_ext row (finProdFinEquiv (i, u)) = X i.castSucc row u from
            firstBlockCols_assembleLanczosBlocks X row i u]
      · intro j _ hji; simp [hc, hji]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
end BlockLanczosExistence

section BlockLanczosWitness

/-- Concrete intended-domain non-vacuity witness (`n = Fin 6`, block size `r = 2`, steps `k = 2`):
a symmetric `6 × 6` matrix `B` and `6 × 2` orthonormal-column block `Q` whose `2`-step block Krylov
subspace has full dimension `4 = 2 * 2` and admits a symmetric block Lanczos decomposition. -/
theorem exists_isBlockLanczosDecomp_fin_six_two_two :
    ∃ (B : Matrix (Fin 6) (Fin 6) ℝ) (Q : Matrix (Fin 6) (Fin 2) ℝ)
      (Q_ext : Matrix (Fin 6) (Fin ((2 + 1) * 2)) ℝ) (D S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      B.IsSymm ∧ Q.IsUnitaryCols ∧ Module.finrank ℝ (blockKrylovSubspace B Q 2) = 4 ∧
        IsBlockLanczosDecomp B Q Q_ext D S := by
  let B : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0
  let Q : Matrix (Fin 6) (Fin 2) ℝ := Matrix.of fun i u ↦ if i.val = u.val then 1 else 0
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext u v
    fin_cases u <;> fin_cases v <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_six]
  let E4 : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of fun i c ↦ if i.val = c.val then 1 else 0
  have hE4_unit : E4.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext c₁ c₂
    fin_cases c₁ <;> fin_cases c₂ <;> simp [E4, Matrix.mul_apply, Fin.sum_univ_six]
  have hK2 : blockKrylovSubspace B Q 2 = LinearMap.range E4.mulVecLin := by
    rw [blockKrylovSubspace_succ B Q 1, blockKrylovSubspace_one, pow_one]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨c, rfl⟩
      refine ⟨fun k : Fin 4 ↦ if k = 0 then c 0 else if k = 1 then c 1 else 0, ?_⟩
      ext i; fin_cases i <;> simp [E4, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_two]
    · rintro _ ⟨c, rfl⟩
      refine ⟨fun k : Fin 4 ↦ if k = 2 then c 0 else if k = 3 then c 1 else 0, ?_⟩
      ext i; fin_cases i <;> simp [E4, B, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_two]
    · rintro _ ⟨c, rfl⟩
      let c₁ : Fin 2 → ℝ := fun u ↦ if u = 0 then c 0 else c 1
      let c₂ : Fin 2 → ℝ := fun u ↦ if u = 0 then c 2 else c 3
      have hsplit : E4 *ᵥ c = Q *ᵥ c₁ + (B * Q) *ᵥ c₂ := by
        ext i; fin_cases i <;> simp [E4, B, Q, c₁, c₂, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_two]
      change E4 *ᵥ c ∈ _; rw [hsplit]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨c₁, rfl⟩)
        (Submodule.mem_sup_right ⟨c₂, rfl⟩)
  have hrank : Module.finrank ℝ (blockKrylovSubspace B Q 2) = 4 := by
    rw [hK2, LinearMap.finrank_range_of_inj hE4_unit.mulVecLin_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨Q_ext, D, S, hL⟩ := exists_isBlockLanczosDecomp hB hQ (by decide) (by decide) hrank
  exact ⟨B, Q, Q_ext, D, S, hB, hQ, hrank, hL⟩

end BlockLanczosWitness

/-! ### 2. Projected Eigendecomposition, Ritz Vectors, Interlacing, and Residual Identity -/

section RitzDefs
variable {n m_cols : Type*} [Fintype m_cols]
/-- The **Ritz vector matrix** `\hat{V}_k = Q_k * W_k` associated with `Q_k : Matrix n m_cols ℝ` and
`W_k : Matrix m_cols m_cols ℝ`. -/
def ritzVectorMatrix (Q_k : Matrix n m_cols ℝ) (W_k : Matrix m_cols m_cols ℝ) :
    Matrix n m_cols ℝ := Q_k * W_k
theorem ritzVectorMatrix_def (Q_k : Matrix n m_cols ℝ) (W_k : Matrix m_cols m_cols ℝ) :
    ritzVectorMatrix Q_k W_k = Q_k * W_k := by rfl
@[simp, grind =]
theorem ritzVectorMatrix_one [DecidableEq m_cols] (Q_k : Matrix n m_cols ℝ) :
    ritzVectorMatrix Q_k 1 = Q_k := Matrix.mul_one Q_k
@[simp, grind =]
theorem ritzVectorMatrix_zero (Q_k : Matrix n m_cols ℝ) :
    ritzVectorMatrix Q_k 0 = 0 := Matrix.mul_zero Q_k
@[simp, grind =]
theorem col_ritzVectorMatrix (Q_k : Matrix n m_cols ℝ) (W_k : Matrix m_cols m_cols ℝ)
    (j : m_cols) : (ritzVectorMatrix Q_k W_k).col j = Q_k *ᵥ W_k.col j := by
  ext row; simp [ritzVectorMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
end RitzDefs

section RayleighRecovery

/-- **Rayleigh Quotient Eigenvalue Recovery**: if `v ≠ 0` satisfies `A *ᵥ v = lam • v`, then
`Matrix.rayleighQuotient A v = lam`. -/
theorem rayleighQuotient_eq_of_mulVec_eq_smul {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {v : n → ℝ} (hv_ne : v ≠ 0) {lam : ℝ} (hv : A *ᵥ v = lam • v) :
    Matrix.rayleighQuotient A v = lam := by
  have hpos : v ⬝ᵥ v ≠ 0 := fun h0 ↦ hv_ne <| funext fun i ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0 i (Finset.mem_univ i)
  rw [Matrix.rayleighQuotient_def, hv, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hpos]

/-- Polynomial eigenvector invariance: if `A *ᵥ v = lam • v`, then `(aeval A p) *ᵥ v = p(lam) • v`
for every polynomial `p : ℝ[X]`. -/
theorem aeval_mulVec_eq_smul_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ} (hv : A *ᵥ v = lam • v) (p : ℝ[X]) :
    (aeval A p) *ᵥ v = p.eval lam • v := by
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (lam ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
        pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial m c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow m, eval_monomial, smul_smul]

private lemma norm_toEuclideanLin_of_isUnitaryCols {n m_cols : Type*} [Fintype n] [Fintype m_cols]
    [DecidableEq m_cols] {U : Matrix n m_cols ℝ} (hU : U.IsUnitaryCols)
    (x : EuclideanSpace ℝ m_cols) : ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, (Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin) x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      Matrix.isUnitaryCols_iff.mp hU, Matrix.toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end RayleighRecovery

section RitzAndResiduals
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Projected Eigendecomposition**: `blockLanczosTridiag D S` admits an orthogonal matrix
`W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ` and real Ritz values `θ : Fin (k * r) → ℝ`
satisfying `blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ`. -/
theorem IsBlockLanczosDecomp.exists_projected_eigendecomp {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S) :
    ∃ W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ, ∃ θ : Fin (k * r) → ℝ,
      blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ := by
  have hT := hL.isSymm_tridiag
  let U := (Matrix.isHermitian_iff_isSymm.mpr hT).eigenvectorUnitary
  exact ⟨(U : Matrix (Fin (k * r)) (Fin (k * r)) ℝ), U.2,
    (Matrix.isHermitian_iff_isSymm.mpr hT).eigenvalues,
    Matrix.isSymm_mul_eigenvectorUnitary_eq_mul_diagonal hT⟩

/-- If `W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ`, then
`ritzVectorMatrix (firstBlockCols Q_ext) W_k` has orthonormal columns. -/
theorem IsBlockLanczosDecomp.ritzVectorMatrix_isUnitaryCols {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) :
    (ritzVectorMatrix (firstBlockCols Q_ext) W_k).IsUnitaryCols :=
  hL.firstBlockCols_isUnitaryCols.mul (Matrix.IsUnitaryCols.of_mem_unitaryGroup hW)

/-- For orthogonal `W_k`, the columns of `ritzVectorMatrix (firstBlockCols Q_ext) W_k` span
`blockKrylovSubspace B Q k`. -/
theorem IsBlockLanczosDecomp.range_ritzVectorMatrix {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) :
    LinearMap.range (ritzVectorMatrix (firstBlockCols Q_ext) W_k).mulVecLin =
      blockKrylovSubspace B Q k := by
  have hWW : W_k * W_kᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hW
  have hsurj : Function.Surjective W_k.mulVecLin := fun y ↦
    ⟨W_kᵀ *ᵥ y, by change W_k *ᵥ (W_kᵀ *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]⟩
  rw [ritzVectorMatrix_def, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hsurj), hL.2.1]

/-- **Rayleigh–Ritz Diagonalization in the Ritz Basis**: compressing `B` onto the Ritz vectors
yields `Matrix.diagonal θ`. -/
theorem IsBlockLanczosDecomp.rayleighRitz_ritzVectorMatrix {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ) :
    (ritzVectorMatrix (firstBlockCols Q_ext) W_k)ᵀ * B *
      ritzVectorMatrix (firstBlockCols Q_ext) W_k = Matrix.diagonal θ := by
  have hWTW : W_kᵀ * W_k = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hW
  calc (ritzVectorMatrix (firstBlockCols Q_ext) W_k)ᵀ * B *
          ritzVectorMatrix (firstBlockCols Q_ext) W_k
      = W_kᵀ * ((firstBlockCols Q_ext)ᵀ * B * firstBlockCols Q_ext) * W_k := by
        simp only [ritzVectorMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = W_kᵀ * (blockLanczosTridiag D S * W_k) := by rw [hL.rayleighRitz_eq, Matrix.mul_assoc]
    _ = (W_kᵀ * W_k) * Matrix.diagonal θ := by rw [hproj, Matrix.mul_assoc]
    _ = Matrix.diagonal θ := by rw [hWTW, Matrix.one_mul]

/-- Each column `j` of `ritzVectorMatrix (firstBlockCols Q_ext) W_k` (for orthogonal `W_k` solving
`T_k W_k = W_k diagonal θ`) has `B`-Rayleigh quotient equal to `θ j`. -/
theorem IsBlockLanczosDecomp.rayleighQuotient_ritzVector_col {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ) (j : Fin (k * r)) :
    Matrix.rayleighQuotient B ((ritzVectorMatrix (firstBlockCols Q_ext) W_k).col j) = θ j := by
  let V := ritzVectorMatrix (firstBlockCols Q_ext) W_k
  have hVV : Vᵀ * V = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp (hL.ritzVectorMatrix_isUnitaryCols hW)
  have hden : V.col j ⬝ᵥ V.col j = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congr_fun₂ hVV j j
  have hnum : V.col j ⬝ᵥ B *ᵥ V.col j = θ j := by
    have hjj : (Vᵀ * (B * V)) j j = θ j := by
      rw [← Matrix.mul_assoc]
      simpa using congr_fun₂ (hL.rayleighRitz_ritzVectorMatrix hW hproj) j j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hjj
  rw [Matrix.rayleighQuotient_def, hnum, hden, div_one]

/-- **Poincaré Eigenvalue Interlacing of Block Lanczos Ritz Values**: for any symmetric `B`, the
ascending eigenvalues of `blockLanczosTridiag D S` interlace the ascending eigenvalues of `B`. -/
theorem IsBlockLanczosDecomp.interlaces_tridiag {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    (hB : B.IsSymm) :
    Matrix.Interlaces hL.isHermitian_tridiag (Matrix.isHermitian_iff_isSymm.mpr hB) := by
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hU : (firstBlockCols Q_ext)ᴴ * firstBlockCols Q_ext = 1 :=
    Matrix.isUnitaryCols_iff.mp hL.firstBlockCols_isUnitaryCols
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hB_herm hU
  have heq : (firstBlockCols Q_ext)ᴴ * B * firstBlockCols Q_ext = blockLanczosTridiag D S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.rayleighRitz_eq
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq
    (Matrix.isHermitian_conjTranspose_mul_mul (firstBlockCols Q_ext) hB_herm)
    hL.isHermitian_tridiag
  exact (Matrix.interlaces_iff _ _).mpr ⟨hinter.card_le, fun i ↦ by
    rw [← hcongr]; exact ⟨hinter.le_eigenvaluesInc i, hinter.eigenvaluesInc_le i⟩⟩

/-- **Exact Block Lanczos Ritz Residual Matrix Identity**: for any `W_k` and `θ` satisfying
`blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ` with `1 ≤ k`,
`B * \hat{V}_k - \hat{V}_k * diagonal θ = X_k * (S_{k-1} * E_kᵀ * W_k)`. -/
theorem IsBlockLanczosDecomp.ritz_residual_eq {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    (hk : 1 ≤ k) {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ} {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ) :
    B * ritzVectorMatrix (firstBlockCols Q_ext) W_k -
      ritzVectorMatrix (firstBlockCols Q_ext) W_k * Matrix.diagonal θ =
        lastBlockCols Q_ext *
          (S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector (R := ℝ) k r)ᵀ * W_k) := by
  let M : Matrix (Fin r) (Fin (k * r)) ℝ :=
    S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector (R := ℝ) k r)ᵀ
  calc B * ritzVectorMatrix (firstBlockCols Q_ext) W_k -
          ritzVectorMatrix (firstBlockCols Q_ext) W_k * Matrix.diagonal θ
      = (B * firstBlockCols Q_ext) * W_k - firstBlockCols Q_ext * (W_k * Matrix.diagonal θ) := by
        rw [ritzVectorMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (firstBlockCols Q_ext * blockLanczosTridiag D S + lastBlockCols Q_ext * M) * W_k -
          firstBlockCols Q_ext * (blockLanczosTridiag D S * W_k) := by
        rw [hL.2.2.2, mul_blockLanczosExtTridiag hk, ← hproj]
    _ = (firstBlockCols Q_ext * (blockLanczosTridiag D S * W_k) +
          lastBlockCols Q_ext * (M * W_k)) -
          firstBlockCols Q_ext * (blockLanczosTridiag D S * W_k) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = lastBlockCols Q_ext * (M * W_k) := add_sub_cancel_left _ _

/-- **Block Lanczos Small-Block Ritz Residual Norm Identity**: for each Ritz column
`j : Fin (k * r)` (`1 ≤ k`), the `n`-dimensional Euclidean residual norm equals the small
`r`-dimensional Euclidean norm `‖S_{k-1} E_kᵀ w_j‖_2`. -/
theorem IsBlockLanczosDecomp.norm_ritz_residual_col_eq {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    (hk : 1 ≤ k) {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ} {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ) (j : Fin (k * r)) :
    ‖B.toEuclideanLin
        (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)) -
      θ j • WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)‖ =
      ‖(S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector (R := ℝ) k r)ᵀ).toEuclideanLin
        (WithLp.toLp 2 (Matrix.col W_k j))‖ := by
  let V_hat := ritzVectorMatrix (firstBlockCols Q_ext) W_k
  let M : Matrix (Fin r) (Fin (k * r)) ℝ :=
    S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector (R := ℝ) k r)ᵀ
  have hmat := hL.ritz_residual_eq hk hproj
  have hlhs : B.toEuclideanLin (WithLp.toLp 2 (V_hat.col j)) - θ j • WithLp.toLp 2 (V_hat.col j) =
      WithLp.toLp 2 ((B * V_hat - V_hat * Matrix.diagonal θ).col j) := by
    ext row
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, Matrix.toLpLin_apply,
      Matrix.col_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm (θ j)]
  have hrhs : WithLp.toLp 2 ((lastBlockCols Q_ext * (M * W_k)).col j) =
      (lastBlockCols Q_ext).toEuclideanLin (M.toEuclideanLin (WithLp.toLp 2 (W_k.col j))) := by
    apply WithLp.ofLp_injective 2; rfl
  rw [hlhs, hmat, hrhs]
  exact norm_toEuclideanLin_of_isUnitaryCols hL.lastBlockCols_isUnitaryCols _
end RitzAndResiduals
end Papers.arxiv_2409_15053
