module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.Defs

import Mathlib.Analysis.Matrix.PosDef

/-!
# Block GSVD Properties, Range Projection, Eq. (2.6), and Induced Operators

This module formalizes Sections 1–3.1 of `arXiv:2404.00655v1`, establishing:

1. Existence of the block-partitioned `PaperGSVD` for any real matrix pair `(A, L)` sharing `n`
   columns (`exists_paperGSVD`, Theorem 1.1).
2. Vector-form GSVD relations for nontrivial and trivial generalized singular vectors
   (`PaperGSVD.mulVec_col_X_nontrivial`, `PaperGSVD.mulVec_col_X_trivial`,
   `PaperGSVD.transpose_mulVec_col_trivial`), the null-space characterization
   $\mathcal{R}(X_2) = \mathcal{N}(M)$ and range-projected right basis
   $\bar{X} = (\bar{X}_1\ X_2)$ for $M = A^\top A + L^\top L$ (`PaperGSVD.range_X₂_eq_ker_M`,
   `PaperGSVD.exists_proj_X`, Proposition 2.1), and the full-column-rank SVD characterization of
   $A L^\dag = P_A (C_A S_L^\dag) P_L^\top$ (`PaperGSVD.mul_pinv_eq_svd_of_fullColRank_L`,
   Eq. (2.6)).
3. Inner-product structure on $\mathcal{R}(M)$, matrix representations of induced operators and
   their Hilbert-space adjoints, and the pseudoinverse identity $M^\dag = W_r W_r^\top$
   (`mInner_pos_of_mem_range`, `mInner_isInnerProduct_on_range`, `matrix_rep_op_and_adjoint`,
   `inducedOpAdjointVec_inner`, `pinv_eq_mul_transpose_of_isMOrthonormalCols`, Lemmas 3.1–3.3).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Sections 1–3.1 (`\label{thm_gsvd}`, `\label{lem:gsvd_new}`, `\label{SVD1}`,
`\label{lem:matrix_op}`, `\label{lem:pseudo}`).

Note: in `manuscript.tex:228-231` (eq. (2.3)), $L^\top p_{L,i} = \mathbf{0}$ holds for
$1 \le i \le p - (q_2 + q_3)$ (the zero rows at the top of $\Sigma_L$) rather than all
$i = r + 1, \dots, n$; `PaperGSVD.mulVec_col_X_trivial` and
`PaperGSVD.transpose_mulVec_col_trivial` state these sharp identities.
-/

public section

namespace Papers.arxiv_2404_00655

open scoped Matrix

/-! ### 1. Existence and Basic Identities of `PaperGSVD` (Theorem 1.1) -/

section Existence

private lemma factorCA_eq_padColsZero_gsvdSigmaB {m n r s k : ℕ} (hk : k = r + s + (k - r - s))
    (hr_n : r + s + (k - r - s) ≤ n) (hk_n : k ≤ n) (β : Fin s → ℝ) :
    factorCA hr_n r s β = Matrix.padColsZero hk_n (Matrix.gsvdSigmaB m k r s β) := by
  ext i j
  simp only [factorCA_apply, sigmaA_apply, Matrix.padColsZero_apply, Matrix.gsvdSigmaB_apply,
    ← hk]

private lemma factorSL_eq_padColsZero_gsvdSigmaC {p n r s k : ℕ} (hk : k = r + s + (k - r - s))
    (hr_n : r + s + (k - r - s) ≤ n) (hk_n : k ≤ n) (γ : Fin s → ℝ) :
    factorSL hr_n r s γ = Matrix.padColsZero hk_n (Matrix.gsvdSigmaC p k r s γ) := by
  ext i j
  simp only [factorSL_apply, sigmaL_apply, Matrix.padColsZero_apply, Matrix.gsvdSigmaC_apply,
    ← hk]

/-- **Theorem 1.1 (`\label{thm_gsvd}`)**: Every pair of real matrices
`A : Matrix (Fin m) (Fin n) ℝ` and `L : Matrix (Fin p) (Fin n) ℝ` with the same number of
columns admits a block-partitioned generalized singular value decomposition `PaperGSVD A L`. -/
theorem exists_paperGSVD {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) : Nonempty (PaperGSVD A L) := by
  obtain ⟨hk_le_n, r, s, β, γ, U, V, X, hU, hV, hX, hrsk, hrsm, hkrp, hbg, hβ, hγ, hA, hL⟩ :=
    Matrix.exists_paigeSaundersGSVD_equivM A Lᵀ
  have hLtt : Lᵀᵀ = L := Matrix.transpose_transpose L
  let k := (Matrix.stackRows A Lᵀᵀ).rank
  have hk_rank : (Matrix.stackRows A L).rank = k := by dsimp [k]; rw [hLtt]
  have hk_eq : k = r + s + (k - r - s) := by omega
  have hle_n : r + s + (k - r - s) ≤ n := hk_eq ▸ hk_le_n
  have hU_mul_t : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hV_mul_t : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hfac : ∀ {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n) ℝ),
      W * Wᵀ = 1 → B = W * (Wᵀ * B * X) * X⁻¹ := fun W B hW ↦ by
    calc B = (W * Wᵀ) * B * (X * X⁻¹) := by
          rw [hW, Matrix.mul_nonsing_inv X hX_det, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᵀ * B * X) * X⁻¹ := by simp only [Matrix.mul_assoc]
  exact ⟨{
    q₁ := r, q₂ := s, q₃ := k - r - s, rank_eq := hk_rank.trans hk_eq,
    le_n := hle_n, le_m := hrsm, le_p := by omega, cMid := β, sMid := γ,
    P_A := U, P_L := V, X := X, P_A_mem_orth := hU, P_L_mem_orth := hV,
    X_isUnit := hX, mid_spec := hbg, cMid_anti := hβ, sMid_mono := hγ,
    A_eq := by
      rw [factorCA_eq_padColsZero_gsvdSigmaB hk_eq hle_n hk_le_n β, ← hA]
      exact hfac U A hU_mul_t,
    L_eq := by
      rw [factorSL_eq_padColsZero_gsvdSigmaC hk_eq hle_n hk_le_n γ, ← hL, hLtt]
      exact hfac V L hV_mul_t
  }⟩

/-- Fundamental Gram identity $\Sigma_A^\top \Sigma_A + \Sigma_L^\top \Sigma_L = I_r$. -/
theorem PaperGSVD.sigmaA_transpose_mul_self_add_sigmaL {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    (sigmaA m D.rank D.q₁ D.q₂ D.cMid)ᵀ * sigmaA m D.rank D.q₁ D.q₂ D.cMid +
      (sigmaL p D.rank D.q₁ D.q₂ D.sMid)ᵀ * sigmaL p D.rank D.q₁ D.q₂ D.sMid = 1 := by
  have hkrp : D.rank - D.q₁ ≤ p := by have := D.le_p; rw [PaperGSVD.rank_def] at *; omega
  exact Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC D.le_m hkrp
    (fun i ↦ (D.mid_spec i).2.2.2.2)

/-- Pythagorean identity $c_i^2 + s_i^2 = 1$ for every nontrivial index $1 \le i \le r$. -/
theorem PaperGSVD.gsvdCos_sq_add_gsvdSin_sq {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) (i : Fin D.rank) :
    gsvdCos D.rank D.q₁ D.q₂ D.cMid i ^ 2 + gsvdSin D.rank D.q₁ D.q₂ D.sMid i ^ 2 = 1 := by
  by_cases h₁ : i.1 < D.q₁
  · simp [h₁]
  · by_cases h₂ : i.1 < D.q₁ + D.q₂
    · simp only [gsvdCos_of_mid D.cMid (Nat.not_lt.mp h₁) h₂,
        gsvdSin_of_mid D.sMid (Nat.not_lt.mp h₁) h₂]
      exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).2.2.2.2
    · simp [Nat.not_lt.mp h₂]

private lemma gsvdCos_le_one {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (i : Fin D.rank) :
    gsvdCos D.rank D.q₁ D.q₂ D.cMid i ≤ 1 := by
  rw [gsvdCos_def]; split_ifs with h₁ h₂
  · exact le_rfl
  · exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).2.1.le
  · exact zero_le_one

/-- Nonnegativity of `gsvdCos` on `PaperGSVD`. -/
theorem PaperGSVD.gsvdCos_nonneg {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) (i : Fin D.rank) :
    0 ≤ gsvdCos D.rank D.q₁ D.q₂ D.cMid i := by
  rw [gsvdCos_def]; split_ifs with h₁ h₂
  · exact zero_le_one
  · exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).1.le
  · exact le_rfl

/-- Antitonicity (nonincreasing order) of `gsvdCos` on `PaperGSVD`. -/
theorem PaperGSVD.gsvdCos_anti {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    Antitone (gsvdCos D.rank D.q₁ D.q₂ D.cMid) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
  by_cases hi₁ : i.1 < D.q₁
  · rw [gsvdCos_of_lt D.cMid hi₁]; exact gsvdCos_le_one D j
  · by_cases hi₂ : i.1 < D.q₁ + D.q₂
    · rw [gsvdCos_of_mid D.cMid (Nat.not_lt.mp hi₁) hi₂]
      by_cases hj₂ : j.1 < D.q₁ + D.q₂
      · rw [gsvdCos_of_mid D.cMid (by omega) hj₂]
        exact D.cMid_anti (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij' D.q₁))
      · rw [gsvdCos_of_ge D.cMid (Nat.not_lt.mp hj₂)]
        exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).1.le
    · rw [gsvdCos_of_ge D.cMid (Nat.not_lt.mp hi₂), gsvdCos_of_ge D.cMid (by omega)]

/-- Nonnegativity of `gsvdSin` on `PaperGSVD`. -/
theorem PaperGSVD.gsvdSin_nonneg {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) (i : Fin D.rank) :
    0 ≤ gsvdSin D.rank D.q₁ D.q₂ D.sMid i := by
  rw [gsvdSin_def]; split_ifs with h₁ h₂
  · exact le_rfl
  · exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).2.2.1.le
  · exact zero_le_one

/-- Monotonicity (nondecreasing order) of `gsvdSin` on `PaperGSVD`. -/
theorem PaperGSVD.gsvdSin_mono {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    Monotone (gsvdSin D.rank D.q₁ D.q₂ D.sMid) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
  by_cases hi₁ : i.1 < D.q₁
  · rw [gsvdSin_of_lt D.sMid hi₁]; exact D.gsvdSin_nonneg j
  · by_cases hi₂ : i.1 < D.q₁ + D.q₂
    · rw [gsvdSin_of_mid D.sMid (Nat.not_lt.mp hi₁) hi₂]
      by_cases hj₂ : j.1 < D.q₁ + D.q₂
      · rw [gsvdSin_of_mid D.sMid (by omega) hj₂]
        exact D.sMid_mono (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij' D.q₁))
      · rw [gsvdSin_of_ge D.sMid (Nat.not_lt.mp hj₂)]
        exact (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).2.2.2.1.le
    · rw [gsvdSin_of_ge D.sMid (Nat.not_lt.mp hi₂), gsvdSin_of_ge D.sMid (by omega)]

end Existence

/-! ### 2. Vector-Form GSVD Relations and Proposition 2.1 -/

section VectorRelationsAndProp21

private lemma mulVec_injective_of_left_mul_eq_one {r n : ℕ}
    {L : Matrix (Fin r) (Fin n) ℝ} {B : Matrix (Fin n) (Fin r) ℝ} (hLB : L * B = 1) :
    Function.Injective B.mulVec := fun c₁ c₂ hc ↦ by
  have hmul := congrArg (L *ᵥ ·) hc
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLB,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul

private lemma mulVec_submatrix_inj {m r k : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    {f : Fin k → Fin r} (hf : Function.Injective f) (w : Fin k → ℝ)
    (u : Fin r → ℝ) (hu_range : ∀ a : Fin k, u (f a) = w a)
    (hu_zero : ∀ j : Fin r, (∀ a : Fin k, f a ≠ j) → u j = 0) :
    (M.submatrix id f) *ᵥ w = M *ᵥ u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  symm
  calc ∑ j : Fin r, M i j * u j
      = ∑ j ∈ Finset.univ.image f, M i j * u j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        simp [hu_zero j (fun a ha ↦ hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩))]
    _ = ∑ a : Fin k, M i (f a) * u (f a) := Finset.sum_image (fun _ _ _ _ h ↦ hf h)
    _ = ∑ a : Fin k, M i (f a) * w a := Finset.sum_congr rfl fun a _ ↦ by rw [hu_range a]

private lemma mulVec_submatrix_tail {m r d : ℕ} (hdr : d ≤ r)
    (M : Matrix (Fin m) (Fin r) ℝ) (w : Fin (r - d) → ℝ) :
    (M.submatrix id (fun j : Fin (r - d) ↦ ⟨d + j.1, by omega⟩)) *ᵥ w =
      M *ᵥ (fun j : Fin r ↦ if hj : d ≤ j.1 then w ⟨j.1 - d, by omega⟩ else 0) :=
  mulVec_submatrix_inj M (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)) w _
    (fun a ↦ by
      simp only [Nat.le_add_right, dite_eq_left]; congr 1; exact Fin.ext (by dsimp; omega))
    (fun j hj ↦ by
      simp [show ¬ d ≤ j.1 from fun h ↦ hj ⟨j.1 - d, by omega⟩ (Fin.ext (by dsimp; omega))])

private lemma mul_submatrix_sigmaA {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (M : Matrix (Fin n) (Fin n) ℝ)
    (hAM : A * M = D.P_A * factorCA D.le_n D.q₁ D.q₂ D.cMid) :
    A * M.submatrix id (Fin.castLE D.le_n) = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid := by
  ext i j
  have h := congrFun (congrFun hAM i) (Fin.castLE D.le_n j)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, factorCA_apply,
    Fin.val_castLE] at h ⊢
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := j.2
  simp only [dite_eq_left hj]; rfl

private lemma sigmaA_eq_diagCos (m r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) (i : Fin m) (j : Fin r) :
    sigmaA m r q₁ q₂ cMid i j = if i.1 = j.1 then gsvdCos r q₁ q₂ cMid j else 0 := by
  rw [sigmaA_apply, gsvdCos_def]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp; omega))

private lemma sigmaL_eq_diagSin (p r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) (i : Fin p) (j : Fin r) :
    sigmaL p r q₁ q₂ sMid i j = if i.1 + r = j.1 + p then gsvdSin r q₁ q₂ sMid j else 0 := by
  rw [sigmaL_apply, gsvdSin_def]
  have hj : j.1 < r := j.2
  split_ifs <;> first | rfl | omega

private lemma mul_submatrix_sigmaL {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (M : Matrix (Fin n) (Fin n) ℝ)
    (hLM : L * M = D.P_L * factorSL D.le_n D.q₁ D.q₂ D.sMid) :
    L * M.submatrix id (Fin.castLE D.le_n) = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid := by
  ext i j
  have h := congrFun (congrFun hLM i) (Fin.castLE D.le_n j)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, factorSL_apply,
    Fin.val_castLE] at h ⊢
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := j.2
  simp only [dite_eq_left hj]; rfl

/-- Leading `r = D.rank` columns $X_1 \in \mathbb{R}^{n \times r}$ of the invertible
factor $X$. -/
@[expose] def PaperGSVD.X₁ {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) : Matrix (Fin n) (Fin D.rank) ℝ :=
  D.X.submatrix id (Fin.castLE D.le_n)

/-- Definitional expansion of `PaperGSVD.X₁`. -/
theorem PaperGSVD.X₁_def {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) :
    D.X₁ = D.X.submatrix id (Fin.castLE D.le_n) := rfl

@[simp, grind =]
theorem PaperGSVD.X₁_apply {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (i : Fin n) (j : Fin D.rank) :
    D.X₁ i j = D.X i (Fin.castLE D.le_n j) := rfl

/-- Trailing `n - r` columns $X_2 \in \mathbb{R}^{n \times (n - r)}$ of the invertible
factor $X$. -/
@[expose] def PaperGSVD.X₂ {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) : Matrix (Fin n) (Fin (n - D.rank)) ℝ :=
  D.X.submatrix id fun j ↦
    ⟨D.rank + j.1, by have := D.le_n; rw [PaperGSVD.rank_def] at *; omega⟩

/-- Definitional expansion of `PaperGSVD.X₂`. -/
theorem PaperGSVD.X₂_def {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) :
    D.X₂ = D.X.submatrix id fun j ↦
      ⟨D.rank + j.1, by have := D.le_n; rw [PaperGSVD.rank_def] at *; omega⟩ := rfl

@[simp, grind =]
theorem PaperGSVD.X₂_apply {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (i : Fin n) (j : Fin (n - D.rank)) :
    D.X₂ i j =
      D.X i ⟨D.rank + j.1, by have := D.le_n; rw [PaperGSVD.rank_def] at *; omega⟩ := rfl

/-- Right-multiplied GSVD equations $A X = P_A C_A$ and $L X = P_L S_L$. -/
theorem PaperGSVD.mul_X_eq {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    A * D.X = D.P_A * factorCA D.le_n D.q₁ D.q₂ D.cMid ∧
      L * D.X = D.P_L * factorSL D.le_n D.q₁ D.q₂ D.sMid := by
  have hX_inv : D.X⁻¹ * D.X = 1 :=
    Matrix.nonsing_inv_mul D.X ((Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit)
  exact ⟨by rw [congrArg (· * D.X) D.A_eq]; simp only [Matrix.mul_assoc, hX_inv, Matrix.mul_one],
    by rw [congrArg (· * D.X) D.L_eq]; simp only [Matrix.mul_assoc, hX_inv, Matrix.mul_one]⟩

/-- Block-column GSVD identities $A X_1 = P_A \Sigma_A$ and $L X_1 = P_L \Sigma_L$. -/
theorem PaperGSVD.mul_X₁_eq {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    A * D.X₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid ∧
      L * D.X₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid := by
  obtain ⟨hAX, hLX⟩ := D.mul_X_eq
  exact ⟨mul_submatrix_sigmaA D D.X hAX, mul_submatrix_sigmaL D D.X hLX⟩

/-- Null-space block equations $A X_2 = \mathbf{0}$ and $L X_2 = \mathbf{0}$. -/
theorem PaperGSVD.mul_X₂_eq {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    A * D.X₂ = 0 ∧ L * D.X₂ = 0 := by
  obtain ⟨hAX, hLX⟩ := D.mul_X_eq
  have hr_def : D.rank = D.q₁ + D.q₂ + D.q₃ := PaperGSVD.rank_def D
  refine ⟨?_, ?_⟩
  · ext i j; have hnot : ¬ (D.rank + j.1 < D.q₁ + D.q₂ + D.q₃) := by omega
    simpa [Matrix.mul_apply, PaperGSVD.X₂_apply, factorCA_apply, hnot] using
      congrFun (congrFun hAX i) ⟨D.rank + j.1, by have := D.le_n; omega⟩
  · ext i j; have hnot : ¬ (D.rank + j.1 < D.q₁ + D.q₂ + D.q₃) := by omega
    simpa [Matrix.mul_apply, PaperGSVD.X₂_apply, factorSL_apply, hnot] using
      congrFun (congrFun hLX i) ⟨D.rank + j.1, by have := D.le_n; omega⟩

/-- **Vector-form GSVD relations (eq. (2.2))** for nontrivial components $1 \le i \le r$:
$A x_i = c_i p_{A,i}$, $L x_i = s_i p_{L,i}$, and $s_i A^\top p_{A,i} = c_i L^\top p_{L,i}$,
with boundary columns guarded when $m < r$ or $p < r$. -/
theorem PaperGSVD.mulVec_col_X_nontrivial {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (i : Fin D.rank) :
    let xᵢ : Fin n → ℝ := fun j ↦ D.X j (Fin.castLE D.le_n i)
    let cᵢ : ℝ := gsvdCos D.rank D.q₁ D.q₂ D.cMid i
    let sᵢ : ℝ := gsvdSin D.rank D.q₁ D.q₂ D.sMid i
    let pAᵢ : Fin m → ℝ := if hi : i.1 < m then fun j ↦ D.P_A j ⟨i.1, hi⟩ else 0
    let pLᵢ : Fin p → ℝ :=
      if hi : D.rank ≤ i.1 + p then fun j ↦ D.P_L j ⟨i.1 + p - D.rank, by omega⟩ else 0
    A *ᵥ xᵢ = cᵢ • pAᵢ ∧
      L *ᵥ xᵢ = sᵢ • pLᵢ ∧
      sᵢ • (Aᵀ *ᵥ pAᵢ) = cᵢ • (Lᵀ *ᵥ pLᵢ) := by
  intro xᵢ cᵢ sᵢ pAᵢ pLᵢ
  have hr_def : D.rank = D.q₁ + D.q₂ + D.q₃ := PaperGSVD.rank_def D
  obtain ⟨hAX₁, hLX₁⟩ := D.mul_X₁_eq
  have hxᵢ_eq : xᵢ = D.X₁ *ᵥ Pi.single i 1 := funext fun j ↦ by simp [xᵢ, Matrix.mulVec_single]
  have hsigA_col : sigmaA m D.rank D.q₁ D.q₂ D.cMid *ᵥ Pi.single i 1 =
      if hi : i.1 < m then cᵢ • Pi.single (⟨i.1, hi⟩ : Fin m) 1 else 0 := by
    ext row
    simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
      sigmaA_eq_diagCos]
    by_cases him : i.1 < m
    · by_cases hri : row.1 = i.1
      · simp [him, show row = ⟨i.1, him⟩ from Fin.ext hri, cᵢ]
      · simp [him, hri, show row ≠ ⟨i.1, him⟩ from fun h ↦ hri (congrArg Fin.val h)]
    · simp [him, show row.1 ≠ i.1 by omega]
  have hsigL_col : sigmaL p D.rank D.q₁ D.q₂ D.sMid *ᵥ Pi.single i 1 =
      if hi : D.rank ≤ i.1 + p then sᵢ • Pi.single (⟨i.1 + p - D.rank, by omega⟩ : Fin p) 1
      else 0 := by
    ext row
    simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
      sigmaL_eq_diagSin]
    by_cases hip : D.rank ≤ i.1 + p
    · by_cases hri : row.1 + D.rank = i.1 + p
      · simp [hip, show row = ⟨i.1 + p - D.rank, by omega⟩ from Fin.ext (by dsimp; omega), sᵢ]
      · simp [hip, hri, show row ≠ ⟨i.1 + p - D.rank, by omega⟩ from
          fun h ↦ hri (by have := congrArg Fin.val h; dsimp at this; omega)]
    · simp [hip, show row.1 + D.rank ≠ i.1 + p by omega]
  have hAx : A *ᵥ xᵢ = cᵢ • pAᵢ := by
    rw [hxᵢ_eq, Matrix.mulVec_mulVec, hAX₁, ← Matrix.mulVec_mulVec, hsigA_col]
    by_cases him : i.1 < m
    · simp only [dite_eq_left him, Matrix.mulVec_smul, pAᵢ]; ext row; simp [Matrix.mulVec_single]
    · simp [him, pAᵢ]
  have hLx : L *ᵥ xᵢ = sᵢ • pLᵢ := by
    rw [hxᵢ_eq, Matrix.mulVec_mulVec, hLX₁, ← Matrix.mulVec_mulVec, hsigL_col]
    by_cases hip : D.rank ≤ i.1 + p
    · simp only [dite_eq_left hip, Matrix.mulVec_smul, pLᵢ]; ext row; simp [Matrix.mulVec_single]
    · simp [hip, pLᵢ]
  have hPA_orth : D.P_Aᵀ * D.P_A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth
  have hPL_orth : D.P_Lᵀ * D.P_L = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth
  have hAT : Aᵀ * D.P_A = (D.X⁻¹)ᵀ * (factorCA D.le_n D.q₁ D.q₂ D.cMid)ᵀ := by
    rw [congrArg (·ᵀ * D.P_A) D.A_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hPA_orth, Matrix.mul_one]
  have hLT : Lᵀ * D.P_L = (D.X⁻¹)ᵀ * (factorSL D.le_n D.q₁ D.q₂ D.sMid)ᵀ := by
    rw [congrArg (·ᵀ * D.P_L) D.L_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hPL_orth, Matrix.mul_one]
  have hAT_col : ∀ hi : i.1 < m, Aᵀ *ᵥ (fun j ↦ D.P_A j ⟨i.1, hi⟩) =
      cᵢ • ((D.X⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE D.le_n i) 1) := fun hi ↦ by
    rw [show (fun j ↦ D.P_A j ⟨i.1, hi⟩) = D.P_A *ᵥ Pi.single ⟨i.1, hi⟩ 1 by
      ext j; simp [Matrix.mulVec_single], Matrix.mulVec_mulVec, hAT, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_smul]
    congr 1; ext j
    simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
      Matrix.transpose_apply, factorCA_apply, sigmaA_eq_diagCos]
    by_cases hij : j.1 = i.1
    · have hjr : j.1 < D.q₁ + D.q₂ + D.q₃ := by omega
      simp only [dite_eq_left hjr, hij.symm, ↓reduceIte]
      conv_rhs =>
        rw [show Fin.castLE D.le_n i = j from Fin.ext hij.symm]
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact congrArg (gsvdCos D.rank D.q₁ D.q₂ D.cMid)
        (Fin.ext hij : (⟨j.1, hjr⟩ : Fin D.rank) = i)
    · simp [Ne.symm hij, show j ≠ Fin.castLE D.le_n i from fun h ↦ hij (congrArg Fin.val h)]
  have hLT_col : ∀ hi : D.rank ≤ i.1 + p,
      Lᵀ *ᵥ (fun j ↦ D.P_L j ⟨i.1 + p - D.rank, by omega⟩) =
        sᵢ • ((D.X⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE D.le_n i) 1) := fun hi ↦ by
    rw [show (fun j ↦ D.P_L j ⟨i.1 + p - D.rank, by omega⟩) =
        D.P_L *ᵥ Pi.single ⟨i.1 + p - D.rank, by omega⟩ 1 by ext j; simp [Matrix.mulVec_single],
      Matrix.mulVec_mulVec, hLT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1; ext j
    simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
      Matrix.transpose_apply, factorSL_apply, sigmaL_eq_diagSin]
    by_cases hij : j.1 = i.1
    · have hjr : j.1 < D.q₁ + D.q₂ + D.q₃ := by omega
      have hsum :
          (⟨i.1 + p - D.rank, by omega⟩ : Fin p).1 + (D.q₁ + D.q₂ + D.q₃) = j.1 + p := by
        dsimp; omega
      simp only [dite_eq_left hjr, hsum, ↓reduceIte]
      conv_rhs =>
        rw [show Fin.castLE D.le_n i = j from Fin.ext hij.symm]
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact congrArg (gsvdSin D.rank D.q₁ D.q₂ D.sMid)
        (Fin.ext hij : (⟨j.1, hjr⟩ : Fin D.rank) = i)
    · have hnsum :
          (⟨i.1 + p - D.rank, by omega⟩ : Fin p).1 + (D.q₁ + D.q₂ + D.q₃) ≠ j.1 + p := by
        dsimp; omega
      simp [hnsum, show j ≠ Fin.castLE D.le_n i from fun h ↦ hij (congrArg Fin.val h)]
  refine ⟨hAx, hLx, ?_⟩
  by_cases him : i.1 < m <;> by_cases hip : D.rank ≤ i.1 + p
  · simp only [pAᵢ, pLᵢ, dite_eq_left him, dite_eq_left hip]
    rw [hAT_col him, hLT_col hip, smul_smul, smul_smul, mul_comm]
  · have hs0 : sᵢ = 0 := gsvdSin_of_lt D.sMid (by have := D.le_p; omega)
    simp [pAᵢ, pLᵢ, him, hip, hs0]
  · have hc0 : cᵢ = 0 := gsvdCos_of_ge D.cMid (by have := D.le_m; omega)
    simp [pAᵢ, pLᵢ, him, hip, hc0]
  · simp [pAᵢ, pLᵢ, him, hip]

/-- **Corrected trivial GSVD relations (eq. (2.3))**: For $r + 1 \le i \le n$ (0-indexed
`D.rank ≤ i.1`), $A x_i = \mathbf{0}$ and $L x_i = \mathbf{0}$. -/
theorem PaperGSVD.mulVec_col_X_trivial {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (i : Fin n) (hi : D.rank ≤ i.1) :
    A *ᵥ (fun j ↦ D.X j i) = 0 ∧ L *ᵥ (fun j ↦ D.X j i) = 0 := by
  obtain ⟨hAX₂, hLX₂⟩ := D.mul_X₂_eq
  let k : Fin (n - D.rank) := ⟨i.1 - D.rank, by omega⟩
  have hcol : (fun j ↦ D.X j i) = fun j ↦ D.X₂ j k := by
    ext j; simp only [PaperGSVD.X₂_apply, k]; congr 1; exact Fin.ext (by dsimp; omega)
  rw [hcol]; refine ⟨?_, ?_⟩
  · ext row
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAX₂ row) k
  · ext row
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hLX₂ row) k

/-- **Corrected trivial GSVD left-vector relations (eq. (2.3))**: $A^\top p_{A,i} = \mathbf{0}$
for $q_1 + q_2 \le i$ and $L^\top p_{L,i} = \mathbf{0}$ for $i < p - (q_2 + q_3)$. -/
theorem PaperGSVD.transpose_mulVec_col_trivial {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    (∀ i : Fin m, D.q₁ + D.q₂ ≤ i.1 → Aᵀ *ᵥ (fun row ↦ D.P_A row i) = 0) ∧
      (∀ i : Fin p, i.1 < p - (D.q₂ + D.q₃) → Lᵀ *ᵥ (fun row ↦ D.P_L row i) = 0) := by
  have hPA := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth
  have hPL := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth
  have hAT := congrArg Matrix.transpose D.A_eq; have hLT := congrArg Matrix.transpose D.L_eq
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [show (fun row ↦ D.P_A row i) = D.P_A *ᵥ Pi.single i 1 from
        funext fun r ↦ by simp [Matrix.mulVec_single],
      Matrix.mulVec_mulVec, hAT, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, hPA, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [show (factorCA D.le_n D.q₁ D.q₂ D.cMid)ᵀ *ᵥ Pi.single i 1 = 0 by
      ext j; simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
        Matrix.transpose_apply, factorCA_apply, sigmaA_apply, Pi.zero_apply]
      split_ifs <;> first | rfl | omega, Matrix.mulVec_zero]
  · rw [show (fun row ↦ D.P_L row i) = D.P_L *ᵥ Pi.single i 1 from
        funext fun r ↦ by simp [Matrix.mulVec_single],
      Matrix.mulVec_mulVec, hLT, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, hPL, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [show (factorSL D.le_n D.q₁ D.q₂ D.sMid)ᵀ *ᵥ Pi.single i 1 = 0 by
      ext j; simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
        Matrix.transpose_apply, factorSL_apply, sigmaL_apply, Pi.zero_apply]
      have hr : D.rank = D.q₁ + D.q₂ + D.q₃ := D.rank_def; split_ifs <;> first | rfl | omega,
      Matrix.mulVec_zero]

/-- Properties of $M = A^\top A + L^\top L$: $M = K^\top K$ for $K = (A^\top, L^\top)^\top$,
$M \succeq 0$, $\mathrm{rank}(M) = \mathrm{rank}(K)$, and
$\mathcal{N}(M) = \mathcal{N}(A) \cap \mathcal{N}(L)$. -/
theorem gram_stack_posSemidef_and_rank {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    let M := Aᵀ * A + Lᵀ * L
    M = (Matrix.stackRows A L)ᵀ * Matrix.stackRows A L ∧
      M.PosSemidef ∧
      M.rank = (Matrix.stackRows A L).rank ∧
      LinearMap.ker M.mulVecLin = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker L.mulVecLin := by
  intro M
  have hM_eq : M = (Matrix.stackRows A L)ᵀ * Matrix.stackRows A L :=
    (Matrix.transpose_stackRows_mul_stackRows A L).symm
  have hM_psd : M.PosSemidef := by
    rw [hM_eq]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.stackRows A L)
  have hM_rank : M.rank = (Matrix.stackRows A L).rank := by
    rw [hM_eq, Matrix.rank_transpose_mul_self]
  have hker :
      LinearMap.ker M.mulVecLin = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker L.mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hdot : dotProduct v (M *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      have hsum : dotProduct (A *ᵥ v) (A *ᵥ v) + dotProduct (L *ᵥ v) (L *ᵥ v) = 0 := by
        simpa only [M, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] using hdot
      have hA_nn : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hL_nn : 0 ≤ (L *ᵥ v) ⬝ᵥ (L *ᵥ v) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hzero_vec : ∀ {k : ℕ} (w : Fin k → ℝ), w ⬝ᵥ w = 0 → w = 0 := fun w hw ↦ funext fun i ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
          hw i (Finset.mem_univ i))
      exact ⟨hzero_vec (A *ᵥ v) (by linarith), hzero_vec (L *ᵥ v) (by linarith)⟩
    · rintro ⟨hA, hL⟩
      simp only [M, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hA, hL,
        Matrix.mulVec_zero, add_zero]
  exact ⟨hM_eq, hM_psd, hM_rank, hker⟩

private lemma rank_eq_card_of_mulVec_injective {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : Function.Injective B.mulVec) : B.rank = n := by
  have hsum := B.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot_of_injective hB, finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_fin] at hsum
  exact hsum

/-- **Proposition 2.1 (`\label{lem:gsvd_new}`, part 1)**: The range of the trailing $n - r$
columns $X_2$ of $X$ equals the null space $\mathcal{N}(M)$ of $M = A^\top A + L^\top L$. -/
theorem PaperGSVD.range_X₂_eq_ker_M {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    LinearMap.range D.X₂.mulVecLin = LinearMap.ker (Aᵀ * A + Lᵀ * L).mulVecLin := by
  let M := Aᵀ * A + Lᵀ * L
  obtain ⟨_, _, hM_rank, hker⟩ := gram_stack_posSemidef_and_rank A L
  have hle : LinearMap.range D.X₂.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨c, rfl⟩; obtain ⟨hAX₂, hLX₂⟩ := D.mul_X₂_eq
    rw [hker, Submodule.mem_inf]; simp [Matrix.mulVec_mulVec, hAX₂, hLX₂]
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit
  have hlen : D.rank ≤ n := by rw [PaperGSVD.rank_def]; exact D.le_n
  have hX₂_inj : Function.Injective D.X₂.mulVec := fun c₁ c₂ hc ↦ by
    have hsum := mulVec_submatrix_tail hlen D.X
    have he_eq := congrArg (D.X⁻¹ *ᵥ ·) ((hsum c₁).symm.trans (hc.trans (hsum c₂)))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D.X hX_det,
      Matrix.one_mulVec, Matrix.one_mulVec] at he_eq
    ext k; simpa using congrFun he_eq ⟨D.rank + k.1, by omega⟩
  have hfin_ker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = n - D.rank := by
    have hsum := M.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℝ (LinearMap.range M.mulVecLin) = D.rank by
      rw [← Matrix.rank, hM_rank, D.rank_eq, PaperGSVD.rank_def],
      Module.finrank_pi, Fintype.card_fin] at hsum; omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((rank_eq_card_of_mulVec_injective hX₂_inj).trans hfin_ker.symm)

private lemma mul_rangeProj_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : M * rangeProj M = M := by
  have h1 : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv M).eq
  have h2 : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc M * rangeProj M = Mᵀ * (M * M.pinv)ᵀ := by rw [rangeProj_def, h1, h2]
    _ = (M * M.pinv * M)ᵀ := (Matrix.transpose_mul (M * M.pinv) M).symm
    _ = M := by rw [Matrix.mul_pinv_mul_self, h2]

/-- **Proposition 2.1 (`\label{lem:gsvd_new}`, part 2)**: Projecting the first $r$ columns of $X$
onto $\mathcal{R}(M)$ via $\mathcal{P}_{\mathcal{R}(M)} = M M^\dag$ yields an invertible matrix
$\bar{X} = (\bar{X}_1\ X_2)$ satisfying $A = P_A C_A \bar{X}^{-1}$, $L = P_L S_L \bar{X}^{-1}$,
and $M$-orthonormality of the columns of $\bar{X}_1$ in $\mathcal{R}(M)$. -/
theorem PaperGSVD.exists_proj_X {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    let M := Aᵀ * A + Lᵀ * L
    ∃ Xbar : Matrix (Fin n) (Fin n) ℝ,
      IsUnit Xbar ∧
      (∀ (j : Fin n), D.rank ≤ j.1 → ∀ (i : Fin n), Xbar i j = D.X i j) ∧
      (∀ (j : Fin D.rank) (i : Fin n),
        Xbar i (Fin.castLE D.le_n j) =
          (rangeProj M *ᵥ (fun a ↦ D.X a (Fin.castLE D.le_n j))) i) ∧
      A = D.P_A * factorCA D.le_n D.q₁ D.q₂ D.cMid * Xbar⁻¹ ∧
      L = D.P_L * factorSL D.le_n D.q₁ D.q₂ D.sMid * Xbar⁻¹ ∧
      IsMOrthonormalCols M (Xbar.submatrix id (Fin.castLE D.le_n)) := by
  intro M; obtain ⟨_, hM_psd, _, hker⟩ := gram_stack_posSemidef_and_rank A L
  have hM_rp : M * rangeProj M = M := mul_rangeProj_of_isHermitian hM_psd.isHermitian
  have hM_kp : M * kerProj M = 0 := by
    change M * (1 - rangeProj M) = 0; rw [Matrix.mul_sub, Matrix.mul_one, hM_rp, sub_self]
  let Xbar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hj : j.1 < D.rank then (rangeProj M *ᵥ (fun a ↦ D.X a j)) i else D.X i j
  have hXbar_tail : ∀ (j : Fin n), D.rank ≤ j.1 → ∀ (i : Fin n), Xbar i j = D.X i j :=
    fun j hj i ↦ by simp [Xbar, Nat.not_lt.mpr hj]
  have hXbar_head : ∀ (j : Fin D.rank) (i : Fin n), Xbar i (Fin.castLE D.le_n j) =
      (rangeProj M *ᵥ (fun a ↦ D.X a (Fin.castLE D.le_n j))) i :=
    fun j i ↦ by have hj : (Fin.castLE D.le_n j : Fin n).1 < D.rank := j.2; simp [Xbar, hj]
  have hkp_ker : ∀ v : Fin n → ℝ, kerProj M *ᵥ v ∈ LinearMap.ker M.mulVecLin := fun v ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM_kp,
      Matrix.zero_mulVec]
  have hrp_eq : ∀ v : Fin n → ℝ, rangeProj M *ᵥ v = v - kerProj M *ᵥ v := fun v ↦ by
    rw [kerProj_def, ← rangeProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
  have hAL_rp : ∀ v : Fin n → ℝ,
      A *ᵥ (rangeProj M *ᵥ v) = A *ᵥ v ∧ L *ᵥ (rangeProj M *ᵥ v) = L *ᵥ v := fun v ↦ by
    have hv := hkp_ker v; rw [hker, Submodule.mem_inf] at hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    simp only [hrp_eq, Matrix.mulVec_sub, hv.1, hv.2, sub_zero, and_self]
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit
  have hXbar_unit : IsUnit Xbar := by
    let N : Matrix (Fin n) (Fin n) ℝ := 1 - D.X⁻¹ * Xbar
    have hN_eq : N = D.X⁻¹ * (D.X - Xbar) := by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul D.X hX_det]
    have hN_col : ∀ j : Fin n, (fun a ↦ N a j) = D.X⁻¹ *ᵥ (fun a ↦ D.X a j - Xbar a j) :=
      fun j ↦ funext fun i ↦ by simp [hN_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hN_tail : ∀ (j : Fin n), D.rank ≤ j.1 → ∀ (i : Fin n), N i j = 0 := fun j hj i ↦ by
      simp [congrFun (hN_col j) i, show (fun a ↦ D.X a j - Xbar a j) = 0 from
        funext fun a ↦ sub_eq_zero.mpr (hXbar_tail j hj a).symm]
    have hN_head : ∀ (j : Fin n), j.1 < D.rank → ∀ (i : Fin n), i.1 < D.rank → N i j = 0 := by
      intro j hj i hi
      have hdiff : (fun a ↦ D.X a j - Xbar a j) = kerProj M *ᵥ (fun a ↦ D.X a j) := by
        ext a; simp [Xbar, hj, hrp_eq]
      rcases (show (fun a ↦ D.X a j - Xbar a j) ∈ LinearMap.range D.X₂.mulVecLin by
        rw [hdiff, D.range_X₂_eq_ker_M]; exact hkp_ker _) with ⟨c, hc⟩
      have hlen : D.rank ≤ n := by rw [PaperGSVD.rank_def]; exact D.le_n
      rw [congrFun (hN_col j) i, ← hc, Matrix.mulVecLin_apply, PaperGSVD.X₂_def,
        mulVec_submatrix_tail hlen D.X c, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul D.X hX_det, Matrix.one_mulVec]; simp [Nat.not_le.mpr hi]
    have hNN : N * N = 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < D.rank
      · rw [show N k j = 0 from if hj : j.1 < D.rank then hN_head j hj k hk else
          hN_tail j (Nat.not_lt.mp hj) k, mul_zero]
      · rw [hN_tail k (Nat.not_lt.mp hk) i, zero_mul]
    have hunit_inner : IsUnit (D.X⁻¹ * Xbar) := by
      rw [show D.X⁻¹ * Xbar = 1 - N by simp [N]]
      exact ⟨⟨1 - N, 1 + N, by noncomm_ring; simp [hNN], by noncomm_ring; simp [hNN]⟩, rfl⟩
    rw [show Xbar = D.X * (D.X⁻¹ * Xbar) by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D.X hX_det, Matrix.one_mul]]
    exact D.X_isUnit.mul hunit_inner
  have hmul_Xbar : ∀ {q : ℕ} (B : Matrix (Fin q) (Fin n) ℝ),
      (∀ v : Fin n → ℝ, B *ᵥ (rangeProj M *ᵥ v) = B *ᵥ v) → B * Xbar = B * D.X := by
    intro q B hBrp; ext i j; have hcol : B *ᵥ (fun a ↦ Xbar a j) = B *ᵥ (fun a ↦ D.X a j) := by
      by_cases hj : j.1 < D.rank
      · rw [show (fun a ↦ Xbar a j) = rangeProj M *ᵥ (fun a ↦ D.X a j) by
          funext a; simp [Xbar, hj], hBrp]
      · exact congrArg (B *ᵥ ·) (funext fun a ↦ hXbar_tail j (Nat.not_lt.mp hj) a)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hcol i
  have hAXbar := (hmul_Xbar A fun v ↦ (hAL_rp v).1).trans D.mul_X_eq.1
  have hLXbar := (hmul_Xbar L fun v ↦ (hAL_rp v).2).trans D.mul_X_eq.2
  have hXbar_det : IsUnit Xbar.det := (Matrix.isUnit_iff_isUnit_det Xbar).mp hXbar_unit
  let Xbar₁ : Matrix (Fin n) (Fin D.rank) ℝ := Xbar.submatrix id (Fin.castLE D.le_n)
  refine ⟨Xbar, hXbar_unit, hXbar_tail, hXbar_head,
    by rw [← hAXbar, Matrix.mul_assoc, Matrix.mul_nonsing_inv Xbar hXbar_det, Matrix.mul_one],
    by rw [← hLXbar, Matrix.mul_assoc, Matrix.mul_nonsing_inv Xbar hXbar_det, Matrix.mul_one],
    ⟨fun j ↦ ⟨M.pinv *ᵥ (fun a ↦ D.X a (Fin.castLE D.le_n j)), funext fun i ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← rangeProj_def]
      exact (hXbar_head j i).symm⟩, ?_⟩⟩
  calc Xbar₁ᵀ * M * Xbar₁ = (A * Xbar₁)ᵀ * (A * Xbar₁) + (L * Xbar₁)ᵀ * (L * Xbar₁) := by
        simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
        have hAXbar₁ : A * Xbar₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid :=
          mul_submatrix_sigmaA D Xbar hAXbar
        have hLXbar₁ : L * Xbar₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid :=
          mul_submatrix_sigmaL D Xbar hLXbar
        rw [hAXbar₁, hLXbar₁, Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.P_Aᵀ D.P_A,
          (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth, Matrix.one_mul,
          ← Matrix.mul_assoc D.P_Lᵀ D.P_L,
          (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth, Matrix.one_mul]
        exact D.sigmaA_transpose_mul_self_add_sigmaL

/-- **Equation (2.6) (`\label{SVD1}`)**: When $L \in \mathbb{R}^{p \times n}$ has full column
rank $\mathrm{rank}(L) = n$, the matrix pair $\{A, L\}$ is regular ($r = n$) with $q_1 = 0$,
$A L^\dag = P_A (C_A S_L^\dag) P_L^\top$, and permuting the columns of $P_L$ to align the bottom
$n$ rows of $S_L$ gives the full SVD of $A L^\dag$ with singular values
$\gamma_i = c_i / s_i$ (`F.V = D.P_L` whenever $p = n$). -/
theorem PaperGSVD.mul_pinv_eq_svd_of_fullColRank_L {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (D : PaperGSVD A L) (hL : L.rank = n) :
    D.rank = n ∧ D.q₁ = 0 ∧
      A * L.pinv =
        D.P_A * (factorCA D.le_n D.q₁ D.q₂ D.cMid *
          (factorSL D.le_n D.q₁ D.q₂ D.sMid).pinv : Matrix (Fin m) (Fin p) ℝ) * D.P_Lᵀ ∧
      (∀ (i : Fin m) (k : Fin p),
        (factorCA D.le_n D.q₁ D.q₂ D.cMid *
          (factorSL D.le_n D.q₁ D.q₂ D.sMid).pinv) i k =
          if h : i.1 + p = k.1 + n ∧ i.1 < D.q₂ then
            D.cMid ⟨i.1, h.2⟩ / D.sMid ⟨i.1, h.2⟩
          else 0) ∧
      ∃ (F : Matrix.FullSVD m p) (π : Equiv.Perm (Fin p)),
        (∀ j : Fin p, (π j).1 = (j.1 + (p - n)) % p) ∧
        F.U = D.P_A ∧ F.V = D.P_L.submatrix id π ∧ (p = n → F.V = D.P_L) ∧
        F.IsFullSVD (A * L.pinv) ∧
        ∀ (i : Fin (min m p)) (hi : i.1 < D.rank),
          F.s i =
            gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1, hi⟩ /
              gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨i.1, hi⟩ ∧
          (A * L.pinv).toEuclideanLin.singularValues i = F.s i ∧
          ENNReal.ofReal ((A * L.pinv).toEuclideanLin.singularValues i) =
            gsvdVal D.rank D.q₁ D.q₂ D.cMid D.sMid ⟨i.1, hi⟩ := by
  have hL_le_r : L.rank ≤ D.rank := by
    rw [Matrix.rank, PaperGSVD.rank_def, ← D.rank_eq, Matrix.rank]; have hker_le :
        LinearMap.ker (Matrix.stackRows A L).mulVecLin ≤ LinearMap.ker L.mulVecLin := by
      intro w hw; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢; ext i
      simpa [Matrix.mulVec, dotProduct, Matrix.stackRows_apply] using congrFun hw (Fin.natAdd m i)
    have h1 := (Matrix.stackRows A L).mulVecLin.finrank_range_add_finrank_ker
    have h2 := L.mulVecLin.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_mono hker_le; omega
  have hr_eq : D.rank = n := le_antisymm (by rw [PaperGSVD.rank_def]; exact D.le_n) (by linarith)
  let C : Matrix (Fin m) (Fin n) ℝ := factorCA D.le_n D.q₁ D.q₂ D.cMid
  let S : Matrix (Fin p) (Fin n) ℝ := factorSL D.le_n D.q₁ D.q₂ D.sMid
  have hPL_orth : D.P_Lᵀ * D.P_L = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth
  have hPL_mul_t : D.P_L * D.P_Lᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp D.P_L_mem_orth
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit
  have hL_inj : Function.Injective L.mulVec := by
    change Function.Injective L.mulVecLin
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hsum := L.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℝ (LinearMap.range L.mulVecLin) = n from hL,
      Module.finrank_pi, Fintype.card_fin] at hsum; omega
  have hS_inj : Function.Injective S.mulVec := fun v₁ v₂ hv ↦ by
    have hLv : L *ᵥ (D.X *ᵥ v₁) = L *ᵥ (D.X *ᵥ v₂) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.mul_X_eq.2,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
    have hmul := congrArg (D.X⁻¹ *ᵥ ·) (hL_inj hLv)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D.X hX_det,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  have hq₁_eq : D.q₁ = 0 := by
    by_contra hq₁_ne; have hq₁_pos : 0 < D.q₁ := Nat.pos_of_ne_zero hq₁_ne
    have hn_pos : 0 < n := by rw [← hr_eq, PaperGSVD.rank_def]; omega
    let e₀ : Fin n → ℝ := Pi.single ⟨0, hn_pos⟩ 1; have hSe₀ : S *ᵥ e₀ = 0 := by
      ext i; have h0r : (0 : ℕ) < D.q₁ + D.q₂ + D.q₃ := by omega
      simp [S, e₀, Matrix.mulVec_single, factorSL_apply, h0r, sigmaL_apply, hq₁_pos, hq₁_ne]
    simpa [e₀] using congrFun (hS_inj (hSe₀.trans (Matrix.mulVec_zero S).symm)) ⟨0, hn_pos⟩
  have hgram_det : ∀ {k : ℕ} (B : Matrix (Fin k) (Fin n) ℝ),
      Function.Injective B.mulVec → IsUnit (Bᵀ * B).det := fun B hB ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hB)
  have hLT_eq : Lᵀ = (D.X⁻¹)ᵀ * Sᵀ * D.P_Lᵀ := by
    rw [congrArg Matrix.transpose D.L_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  have hLTL : Lᵀ * L = (D.X⁻¹)ᵀ * (Sᵀ * S) * D.X⁻¹ := by
    rw [congrArg (Lᵀ * ·) D.L_eq, hLT_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.P_Lᵀ D.P_L, hPL_orth, Matrix.one_mul]
  have hL_pinv : L.pinv = D.X * S.pinv * D.P_Lᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hL_inj, Matrix.pinv_eq_of_mulVec_injective hS_inj]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : (Lᵀ * L) * (D.X * ((Sᵀ * S)⁻¹ * Sᵀ) * D.P_Lᵀ) = Lᵀ := by
      rw [hLTL, hLT_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.X⁻¹ D.X, Matrix.nonsing_inv_mul D.X hX_det, Matrix.one_mul,
        ← Matrix.mul_assoc Sᵀ S, ← Matrix.mul_assoc (Sᵀ * S),
        Matrix.mul_nonsing_inv _ (hgram_det S hS_inj), Matrix.one_mul]
    conv_lhs => rhs; rw [← hmul]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hgram_det L hL_inj), Matrix.one_mul]
  have hAL_eq : A * L.pinv = D.P_A * (C * S.pinv) * D.P_Lᵀ := by
    rw [hL_pinv, congrArg (· * (D.X * S.pinv * D.P_Lᵀ)) D.A_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.X⁻¹ D.X, Matrix.nonsing_inv_mul D.X hX_det, Matrix.one_mul]
  have hr_def : D.rank = D.q₁ + D.q₂ + D.q₃ := PaperGSVD.rank_def D
  have hn_p : n ≤ p := by have := D.le_p; omega
  let s : Fin n → ℝ := fun j ↦ gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨j.1, by omega⟩
  have hs_pos : ∀ j : Fin n, 0 < s j := fun j ↦ by
    dsimp [s]; rw [gsvdSin_def]
    split_ifs with h1 h2
    · dsimp at h1; omega
    · exact (D.mid_spec ⟨j.1 - D.q₁, by dsimp at h1 h2; omega⟩).2.2.1
    · exact zero_lt_one
  have hS_entry : ∀ (k : Fin p) (j : Fin n),
      S k j = if k.1 + n = j.1 + p then s j else 0 := fun k j ↦ by
    have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := by omega
    dsimp only [S]
    rw [factorSL_apply, dite_eq_left hj, sigmaL_eq_diagSin]
    have hadd : k.1 + (D.q₁ + D.q₂ + D.q₃) = j.1 + p ↔ k.1 + n = j.1 + p := by omega
    by_cases hkn : k.1 + n = j.1 + p
    · rw [ite_eq_left (hadd.mpr hkn), ite_eq_left hkn]
      exact congrArg (gsvdSin D.rank D.q₁ D.q₂ D.sMid) (Fin.ext rfl)
    · rw [ite_eq_right (mt hadd.mp hkn), ite_eq_right hkn]
  let S_pinv : Matrix (Fin n) (Fin p) ℝ :=
    Matrix.of fun j k ↦ if j.1 + p = k.1 + n then (s j)⁻¹ else 0
  have hSpS : S_pinv * S = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    let k₀ : Fin p := ⟨a.1 + (p - n), by omega⟩
    rw [Finset.sum_eq_single k₀ (fun t _ ht ↦ by
        simp [S_pinv, show a.1 + p ≠ t.1 + n from fun h ↦ ht (Fin.ext (by dsimp [k₀]; omega))])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp only [S_pinv, Matrix.of_apply, show a.1 + p = k₀.1 + n by dsimp [k₀]; omega,
      ↓reduceIte, hS_entry]
    by_cases hab : a = b
    · subst hab; simp [show k₀.1 + n = a.1 + p by dsimp [k₀]; omega, (hs_pos a).ne']
    · have hne : k₀.1 + n ≠ b.1 + p := fun h ↦ hab (Fin.ext (by dsimp [k₀] at h; omega))
      simp [hab, hne]
  have hSSp : S * S_pinv = Matrix.of fun k₁ k₂ ↦ if k₁ = k₂ ∧ p - n ≤ k₁.1 then 1 else 0 := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hk₁ : p - n ≤ k₁.1
    · let j₀ : Fin n := ⟨k₁.1 - (p - n), by omega⟩
      rw [Finset.sum_eq_single j₀ (fun t _ ht ↦ by
          rw [hS_entry]; simp [show k₁.1 + n ≠ t.1 + p from
            fun h ↦ ht (Fin.ext (by dsimp [j₀]; omega))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      rw [hS_entry]; simp only [S_pinv, Matrix.of_apply, hk₁, and_true,
        show k₁.1 + n = j₀.1 + p by dsimp [j₀]; omega, ↓reduceIte]
      by_cases hk : k₁ = k₂
      · subst hk; simp [show j₀.1 + p = k₁.1 + n by dsimp [j₀]; omega, (hs_pos j₀).ne']
      · have hne : j₀.1 + p ≠ k₂.1 + n := fun h ↦ hk (Fin.ext (by dsimp [j₀] at h; omega))
        simp [hk, hne]
    · simp only [hk₁, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hS_entry]; simp [show k₁.1 + n ≠ j.1 + p by omega]
  have hS_pinv : S.pinv = S_pinv := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hSSp]; ext k b; rw [Matrix.mul_apply]
      by_cases hk : p - n ≤ k.1
      · rw [Finset.sum_eq_single k (fun t _ ht ↦ by
            simp only [Matrix.of_apply, ht.symm, false_and, ↓reduceIte, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp only [Matrix.of_apply, hk, and_self, ↓reduceIte, one_mul]
      · rw [Finset.sum_eq_zero fun t _ ↦ by
          simp only [Matrix.of_apply, hk, and_false, ↓reduceIte, zero_mul]]
        symm; rw [hS_entry, ite_eq_right_iff]; intro h; omega
    · rw [hSpS, Matrix.one_mul]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSSp]
      ext k₁ k₂; simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hk : k₂ = k₁
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSpS]; simp
  have hCSp : ∀ (i : Fin m) (k : Fin p),
      (C * S.pinv) i k =
        if h : i.1 + p = k.1 + n ∧ i.1 < D.q₂ then D.cMid ⟨i.1, h.2⟩ / D.sMid ⟨i.1, h.2⟩
        else 0 := fun i k ↦ by
    rw [hS_pinv, Matrix.mul_apply]
    by_cases hi2 : i.1 < D.q₂
    · have hi_n : i.1 < n := by omega
      let j₀ : Fin n := ⟨i.1, hi_n⟩
      rw [Finset.sum_eq_single j₀ (fun t _ ht ↦ by
          have ht_lt : t.1 < D.q₁ + D.q₂ + D.q₃ := by omega
          dsimp only [C]; rw [factorCA_apply, dite_eq_left ht_lt, sigmaA_eq_diagCos]
          simp [show i.1 ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      have hj₀_lt : j₀.1 < D.q₁ + D.q₂ + D.q₃ := by dsimp [j₀]; omega
      dsimp only [C]; rw [factorCA_apply, dite_eq_left hj₀_lt, sigmaA_eq_diagCos]
      simp only [show i.1 = j₀.1 from rfl, ↓reduceIte, S_pinv, Matrix.of_apply]
      have hlo : D.q₁ ≤ (⟨j₀.1, hj₀_lt⟩ : Fin (D.q₁ + D.q₂ + D.q₃)).1 := by dsimp [j₀]; omega
      have hhi : (⟨j₀.1, hj₀_lt⟩ : Fin (D.q₁ + D.q₂ + D.q₃)).1 < D.q₁ + D.q₂ := by
        dsimp [j₀]; omega
      have hc_eq : gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid ⟨j₀.1, hj₀_lt⟩ =
          D.cMid ⟨i.1, hi2⟩ := by
        rw [gsvdCos_of_mid D.cMid (i := ⟨j₀.1, hj₀_lt⟩) hlo hhi]
        congr 1; exact Fin.ext (by dsimp [j₀]; omega)
      have hlo' : D.q₁ ≤ (⟨j₀.1, by omega⟩ : Fin D.rank).1 := by dsimp [j₀]; omega
      have hhi' : (⟨j₀.1, by omega⟩ : Fin D.rank).1 < D.q₁ + D.q₂ := by dsimp [j₀]; omega
      have hs_eq : s j₀ = D.sMid ⟨i.1, hi2⟩ := by
        dsimp [s]; rw [gsvdSin_of_mid D.sMid hlo' hhi']
        congr 1; exact Fin.ext (by dsimp [j₀]; omega)
      by_cases hik : i.1 + p = k.1 + n
      · rw [dite_eq_left ⟨hik, hi2⟩]
        simp only [show j₀.1 + p = k.1 + n from hik, ↓reduceIte, hc_eq, hs_eq, div_eq_mul_inv]
        rfl
      · rw [dite_eq_right fun h : i.1 + p = k.1 + n ∧ i.1 < D.q₂ ↦ hik h.1]
        simp only [show j₀.1 + p ≠ k.1 + n from hik, ↓reduceIte, mul_zero]
    · have hc_zero : ∀ j : Fin n, C i j = 0 := fun j ↦ by
        dsimp only [C]
        by_cases hjr : j.1 < D.q₁ + D.q₂ + D.q₃
        · rw [factorCA_apply, dite_eq_left hjr, sigmaA_eq_diagCos]
          split_ifs with hij
          · have hij' : i.1 = j.1 := hij
            have hj_ge : D.q₁ + D.q₂ ≤ (⟨j.1, hjr⟩ : Fin (D.q₁ + D.q₂ + D.q₃)).1 := by
              dsimp; omega
            rw [gsvdCos_of_ge D.cMid (i := ⟨j.1, hjr⟩) hj_ge]
          · rfl
        · simp [factorCA_apply, hjr]
      simp [hc_zero, hi2]
  let π : Equiv.Perm (Fin p) := {
    toFun := fun j ↦ ⟨(j.1 + (p - n)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
    invFun := fun j ↦ ⟨(j.1 + n) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
    left_inv := fun j ↦ by
      ext; dsimp only
      have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      rw [Nat.mod_add_mod, show j.1 + (p - n) + n = j.1 + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    right_inv := fun j ↦ by
      ext; dsimp only
      have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      rw [Nat.mod_add_mod, show j.1 + n + (p - n) = j.1 + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2] }
  let σ : Fin (min m p) → ℝ := fun i ↦
    if hi : i.1 < D.rank then
      gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1, hi⟩ / gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨i.1, hi⟩
    else 0
  let V : Matrix (Fin p) (Fin p) ℝ := D.P_L.submatrix id π
  let F : Matrix.FullSVD m p := { U := D.P_A, s := σ, V := V }
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [V, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp π (fun k ↦ D.P_L a k * D.P_L b k)]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hPL_mul_t a) b
  have hσ_nn : ∀ i : Fin (min m p), 0 ≤ F.s i := fun i ↦ by
    dsimp [F, σ]; split_ifs
    · exact div_nonneg (D.gsvdCos_nonneg _) (D.gsvdSin_nonneg _)
    · exact le_rfl
  have hs_rank_pos : ∀ k : Fin D.rank, 0 < gsvdSin D.rank D.q₁ D.q₂ D.sMid k := fun k ↦ by
    have hpos := hs_pos ⟨k.1, by omega⟩
    dsimp [s] at hpos; exact hpos
  have hσ_anti : Antitone F.s := fun a b hab ↦ by
    dsimp [F, σ]; by_cases hb : b.1 < D.rank
    · have ha : a.1 < D.rank := lt_of_le_of_lt hab hb
      simp only [dite_eq_left ha, dite_eq_left hb]
      have hc : gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨b.1, hb⟩ ≤
          gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨a.1, ha⟩ := D.gsvdCos_anti hab
      have hs : gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨a.1, ha⟩ ≤
          gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨b.1, hb⟩ := D.gsvdSin_mono hab
      have hsb := hs_rank_pos ⟨b.1, hb⟩; have hsa := hs_rank_pos ⟨a.1, ha⟩
      calc gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨b.1, hb⟩ /
            gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨b.1, hb⟩
          ≤ gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨a.1, ha⟩ /
              gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨b.1, hb⟩ :=
            div_le_div_of_nonneg_right hc hsb.le
        _ ≤ gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨a.1, ha⟩ /
              gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨a.1, ha⟩ :=
            div_le_div_of_nonneg_left (D.gsvdCos_nonneg _) hsa hs
    · simp only [dite_eq_right hb]; exact hσ_nn a
  have hsub_eq : (C * S.pinv).submatrix id π = F.sigmaMatrix := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, hCSp, Matrix.FullSVD.sigmaMatrix_apply,
      F, σ]
    by_cases hij : i.1 = j.1
    · rw [dite_eq_left hij]
      by_cases hjn : j.1 < n
      · have hπj : (π j).1 = j.1 + (p - n) := Nat.mod_eq_of_lt (by omega)
        have hcond : i.1 + p = (π j).1 + n := by omega
        have hir : i.1 < D.rank := by omega
        rw [dite_eq_left hir]
        by_cases hj2 : i.1 < D.q₂
        · rw [dite_eq_left ⟨hcond, hj2⟩]
          have hlo : D.q₁ ≤ (⟨i.1, hir⟩ : Fin D.rank).1 := by dsimp; omega
          have hhi : (⟨i.1, hir⟩ : Fin D.rank).1 < D.q₁ + D.q₂ := by dsimp; omega
          rw [gsvdCos_of_mid D.cMid (i := ⟨i.1, hir⟩) hlo hhi,
            gsvdSin_of_mid D.sMid (i := ⟨i.1, hir⟩) hlo hhi]
          congr 2 <;> exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right fun h : i.1 + p = (π j).1 + n ∧ i.1 < D.q₂ ↦ hj2 h.2]
          have hge : D.q₁ + D.q₂ ≤ (⟨i.1, hir⟩ : Fin D.rank).1 := by dsimp; omega
          rw [gsvdCos_of_ge D.cMid (i := ⟨i.1, hir⟩) hge, zero_div]
      · have hπj : (π j).1 = j.1 - n := by
          dsimp [π]; rw [show j.1 + (p - n) = (j.1 - n) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hne : ¬(i.1 + p = (π j).1 + n ∧ i.1 < D.q₂) := fun h ↦ by omega
        have hnr : ¬(i.1 < D.rank) := by omega
        rw [dite_eq_right hne, dite_eq_right hnr]
    · rw [dite_eq_right hij]
      by_cases hjn : j.1 < n
      · have hπj : (π j).1 = j.1 + (p - n) := Nat.mod_eq_of_lt (by omega)
        have hne : ¬(i.1 + p = (π j).1 + n ∧ i.1 < D.q₂) := fun h ↦ hij (by omega)
        rw [dite_eq_right hne]
      · have hπj : (π j).1 = j.1 - n := by
          dsimp [π]; rw [show j.1 + (p - n) = (j.1 - n) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hne : ¬(i.1 + p = (π j).1 + n ∧ i.1 < D.q₂) := fun h ↦ by omega
        rw [dite_eq_right hne]
  have hFeval : A * L.pinv = F.eval := by
    rw [hAL_eq, Matrix.FullSVD.eval_def]; change _ = D.P_A * F.sigmaMatrix * Vᵀ
    rw [Matrix.mul_assoc D.P_A (C * S.pinv), Matrix.mul_assoc D.P_A F.sigmaMatrix]
    refine congrArg (D.P_A * ·) ?_
    ext i k; rw [Matrix.mul_apply, Matrix.mul_apply, ← hsub_eq]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, V]
    exact (Equiv.sum_comp π (fun t ↦ (C * S.pinv) i t * D.P_L k t)).symm
  have hF_full : F.IsFullSVD (A * L.pinv) :=
    (Matrix.FullSVD.isFullSVD_iff F _).mpr ⟨D.P_A_mem_orth, hV_orth, hσ_nn, hσ_anti, hFeval⟩
  refine ⟨hr_eq, hq₁_eq, hAL_eq, hCSp, F, π, fun _ ↦ rfl, rfl, rfl, fun hpn ↦ ?_, hF_full,
    fun i hi ↦ ?_⟩
  · change D.P_L.submatrix id π = D.P_L
    ext a b; simp only [Matrix.submatrix_apply, id_eq]
    exact congrArg (D.P_L a) (Fin.ext (by dsimp [π]; subst hpn; simp [Nat.mod_eq_of_lt b.2]))
  · have hfs : F.s i =
        gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1, hi⟩ /
          gsvdSin D.rank D.q₁ D.q₂ D.sMid ⟨i.1, hi⟩ := by
      dsimp [F, σ]; rw [dite_eq_left hi]
    have hsv := (hF_full.singularValues_eq i).symm
    refine ⟨hfs, hsv, ?_⟩
    rw [hsv, hfs, gsvdVal_def, ite_eq_right_iff.mpr (by omega)]

end VectorRelationsAndProp21

/-! ### 3. Weighted Inner Products, Induced Operators, and Pseudoinverse (Lemmas 3.1–3.3) -/

section InducedOperators

/-- **Lemma 3.1**: For a symmetric positive semidefinite matrix $M \in \mathbb{R}^{n \times n}$,
$\langle v, v \rangle_M \ge 0$ for all $v$, and if $v \in \mathcal{R}(M)$ satisfies
$\langle v, v \rangle_M \le 0$, then $v = \mathbf{0}$. Hence
$(\mathcal{R}(M), \langle \cdot, \cdot \rangle_M)$ is a Hilbert space of dimension
$\mathrm{rank}(M)$. -/
theorem mInner_pos_of_mem_range {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {v : Fin n → ℝ} (hv : v ∈ LinearMap.range M.mulVecLin) (hvv : mInner M v v ≤ 0) :
    v = 0 := by
  have hzero : mInner M v v = 0 := le_antisymm hvv
    (by simpa only [mInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg v)
  have hMsymm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hsymm : ∀ a b : Fin n → ℝ, mInner M a b = mInner M b a := fun a b ↦ by
    rw [mInner_def, mInner_def, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hMsymm]
  have hMv : M *ᵥ v = 0 := by
    ext i; let u : Fin n → ℝ := Pi.single i 1
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * mInner M v u + t ^ 2 * mInner M u u := fun t ↦ by
      have hq : 0 ≤ mInner M (v + t • u) (v + t • u) := by
        simpa only [mInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg (v + t • u)
      rw [show mInner M (v + t • u) (v + t • u) =
          mInner M v v + t * mInner M u v + (t * mInner M v u + t ^ 2 * mInner M u u) by
        simp only [mInner_def, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring,
        hzero, hsymm u v] at hq; linarith
    have huu : 0 ≤ mInner M u u := by
      simpa only [mInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg u
    have hvu : mInner M v u = 0 := by
      by_contra hne; let t : ℝ := -(mInner M v u) / (mInner M u u + 1)
      have hden : 0 < mInner M u u + 1 := by linarith
      have ht := hquad t
      rw [show 2 * t * mInner M v u + t ^ 2 * mInner M u u =
          -(mInner M v u) ^ 2 * (mInner M u u + 2) / (mInner M u u + 1) ^ 2 by
        dsimp [t]; field_simp [hden.ne']; ring,
        le_div_iff₀ (sq_pos_of_pos hden), zero_mul] at ht
      have hnum : 0 < (mInner M v u) ^ 2 * (mInner M u u + 2) := by positivity
      linarith
    rw [show (M *ᵥ v) i = mInner M u v by simp [u, mInner_def], hsymm u v, hvu, Pi.zero_apply]
  rcases hv with ⟨w, rfl⟩; have hdot : dotProduct (M *ᵥ w) (M *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm]
    change (M *ᵥ M.mulVecLin w) ⬝ᵥ w = 0; rw [hMv, zero_dotProduct]
  ext i; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_self_nonneg ((M *ᵥ w) j))).mp hdot i (Finset.mem_univ i))

/-- **Lemma 3.1 (inner product and dimension)**: for symmetric positive semidefinite `M`,
`mInner M` is symmetric, bilinear, nonnegative, definite on `LinearMap.range M.mulVecLin`,
and `Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank`. -/
theorem mInner_isInnerProduct_on_range {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    (∀ u v, mInner M u v = mInner M v u) ∧
      (∀ u v w, mInner M (u + v) w = mInner M u w + mInner M v w) ∧
      (∀ a u v, mInner M (a • u) v = a * mInner M u v) ∧
      (∀ v, 0 ≤ mInner M v v) ∧
      (∀ v ∈ LinearMap.range M.mulVecLin, mInner M v v = 0 → v = 0) ∧
      Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := by
  have hMs : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  exact ⟨fun u v ↦ by rw [mInner_def, mInner_def, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hMs],
    fun u v w ↦ by simp [mInner_def, add_dotProduct], fun a u v ↦ mInner_smul_left M a u v,
    fun v ↦ by simpa only [mInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg v,
    fun v hv h0 ↦ mInner_pos_of_mem_range hM hv h0.le, rfl⟩

private lemma range_eq_range_of_isMOrthonormalCols {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    (hMr : M.rank = r) (hW : IsMOrthonormalCols M W) :
    LinearMap.range W.mulVecLin = LinearMap.range M.mulVecLin := by
  have hle : LinearMap.range W.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨c, rfl⟩; have hcomb : W *ᵥ c = ∑ j : Fin r, c j • (fun i ↦ W i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hcomb]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (hW.1 j)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_; rw [← Matrix.rank, ← Matrix.rank, hMr,
    rank_eq_card_of_mulVec_injective (mulVec_injective_of_left_mul_eq_one hW.2)]

/-- **Lemma 3.3 (`\label{lem:pseudo}`)**: If $M \in \mathbb{R}^{n \times n}$ is symmetric
positive semidefinite of rank $r$ and $W_r \in \mathbb{R}^{n \times r}$ has $M$-orthonormal
columns in $\mathcal{R}(M)$, then $M^\dag = W_r W_r^\top$. -/
theorem pinv_eq_mul_transpose_of_isMOrthonormalCols {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    (hM : M.PosSemidef) (hMr : M.rank = r) (hW : IsMOrthonormalCols M W) :
    M.pinv = W * Wᵀ := by
  have hMsymm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hW_eq_M := range_eq_range_of_isMOrthonormalCols hMr hW
  let P : Matrix (Fin n) (Fin n) ℝ := W * Wᵀ * M; have hPM : P * M = M := by
    ext i j; rcases (show (fun a ↦ M a j) ∈ LinearMap.range W.mulVecLin by
      rw [hW_eq_M]; exact ⟨Pi.single j 1, by ext a; simp [Matrix.mulVec_single]⟩) with ⟨c, hc⟩
    have hPc : P *ᵥ (W *ᵥ c) = W *ᵥ c := by
      rw [Matrix.mulVec_mulVec,
        show P * W = W * (Wᵀ * M * W) by simp only [P, Matrix.mul_assoc], hW.2, Matrix.mul_one]
    rw [Matrix.mulVecLin_apply] at hc; rw [hc] at hPc
    simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hPc i
  have hPT : Pᵀ = M * W * Wᵀ := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hMsymm, Matrix.mul_assoc]
  have hPPT : P * Pᵀ = Pᵀ := by rw [hPT]; simp only [← Matrix.mul_assoc, hPM]
  have hP_symm : Pᵀ = P := by
    calc Pᵀ = P * Pᵀ := hPPT.symm
      _ = (Pᵀ)ᵀ * Pᵀ := by rw [Matrix.transpose_transpose P]
      _ = (P * Pᵀ)ᵀ := (Matrix.transpose_mul P Pᵀ).symm
      _ = P := by rw [hPPT, Matrix.transpose_transpose P]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc M * (W * Wᵀ) * M = (M * W * Wᵀ) * M := by simp only [Matrix.mul_assoc]
      _ = P * M := by rw [← hPT, hP_symm]
      _ = M := hPM
  · calc (W * Wᵀ) * M * (W * Wᵀ) = W * (Wᵀ * M * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hW.2, Matrix.mul_one]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc,
      ← hPT, Matrix.transpose_transpose, hP_symm]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP_symm

/-- **Lemma 3.2 (`\label{lem:matrix_op}`)**: Under $M$-orthonormal basis $W_r$ of $\mathcal{R}(M)$
and $G$-orthonormal basis $Z$ of $\mathbb{R}^m$, the matrix representations of the induced
operator $\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^m, \langle \cdot, \cdot \rangle_G)$ and its adjoint $\mathcal{A}^*$ are
$[\mathcal{A}] = Z^{-1} A W_r$ and
$[\mathcal{A}^*] = W_r^\top A^\top G Z = [\mathcal{A}]^\top$. -/
theorem matrix_rep_op_and_adjoint {m n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    {Z : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hMr : M.rank = r) (hG : G.PosDef)
    (hW : IsMOrthonormalCols M W) (hZ : Zᵀ * G * Z = 1) :
    let repA := Z⁻¹ * A * W
    let repAdj := Wᵀ * Aᵀ * G * Z
    (∀ x : Fin r → ℝ, A *ᵥ (W *ᵥ x) = Z *ᵥ (repA *ᵥ x)) ∧
      (∀ y : Fin m → ℝ, inducedOpAdjointVec M G A (Z *ᵥ y) = W *ᵥ (repAdj *ᵥ y)) ∧
      repAdj = repAᵀ := by
  intro repA repAdj; have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (mulVec_injective_of_left_mul_eq_one hZ))
  have hZinv : Z⁻¹ = Zᵀ * G := Matrix.inv_eq_left_inv hZ; have hGsymm : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hMpinv : M.pinv = W * Wᵀ := pinv_eq_mul_transpose_of_isMOrthonormalCols hM hMr hW
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
    calc A * W = (Z * Z⁻¹) * A * W := by rw [Matrix.mul_nonsing_inv Z hZ_det, Matrix.one_mul]
      _ = Z * (Z⁻¹ * A * W) := by simp only [Matrix.mul_assoc]
  · rw [inducedOpAdjointVec_def, hMpinv]
    simp only [Matrix.mulVec_mulVec, repAdj, Matrix.mul_assoc]
  · simp only [repA, repAdj, hZinv, Matrix.transpose_mul, hGsymm, Matrix.transpose_transpose,
      Matrix.mul_assoc]

/-- Hilbert-space adjoint characterization $\langle \mathcal{A} v, u \rangle_G =
\langle \mathcal{A}^* u, v \rangle_M$ for $v \in \mathcal{R}(M)$ and $u \in \mathbb{R}^m$. -/
theorem inducedOpAdjointVec_inner {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (G : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : v ∈ LinearMap.range M.mulVecLin) (u : Fin m → ℝ) :
    mInner G (A *ᵥ v) u = mInner M (inducedOpAdjointVec M G A u) v := by
  rcases hv with ⟨z, rfl⟩
  have hMpT : M.pinvᵀ = M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose M).symm.trans (congrArg Matrix.pinv hM.eq)
  have hMpM : M.pinv * M = M * M.pinv := by
    have hH : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul M).eq
    rw [← hH, Matrix.transpose_mul, hM.eq, hMpT]
  rw [inducedOpAdjointVec_def, mInner_def, mInner_def, Matrix.mulVecLin_apply,
    dotProduct_comm _ (G *ᵥ u), ← Matrix.dotProduct_transpose_mulVec A (M *ᵥ z) (G *ᵥ u),
    dotProduct_comm _ (M *ᵥ (M *ᵥ z)),
    ← Matrix.dotProduct_transpose_mulVec M.pinv (Aᵀ *ᵥ (G *ᵥ u)) (M *ᵥ (M *ᵥ z)), hMpT,
    Matrix.mulVec_mulVec (M *ᵥ z), hMpM, Matrix.mulVec_mulVec z (M * M.pinv) M,
    Matrix.mul_pinv_mul_self, dotProduct_comm]

end InducedOperators

end Papers.arxiv_2404_00655
