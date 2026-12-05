module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.DistinctAndRepeatedSubspaces

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Normal Real Schur Assembly (`§3.6`, `alg:schur_decomposition`)

Formalization of Section `§3.6` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: constructive
assembly of `Q ∈ O(n)` and the real normal Schur block matrix from `skewPart A`, block
decoupling `eq:structure_M`, fiberwise multiplicity-`> 1` skew-Hamiltonian solves, Set-1 Rayleigh
quotients, and `r = 1` triviality.

## Main declarations

* `Papers.arxiv_2410_12421.threeBlockOrthoTransform`,
  `Papers.arxiv_2410_12421.threeBlockOrthoTransform_def`.
* `Papers.arxiv_2410_12421.rsd_from_skewPart_and_block_structure`,
  `Papers.arxiv_2410_12421.alg_schur_decomposition`.

## Source correspondence (`ELA9957.tex`, Section `§3.6`)

- `\label{alg:schur_decomposition}`: `threeBlockOrthoTransform`, `threeBlockOrthoTransform_def`,
  `rsd_from_skewPart_and_block_structure`, `alg_schur_decomposition`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix

/-! ### Private Algebraic, Normality, and Fiber-Block Helpers -/

private lemma mul_t_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ

private lemma t_mul_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ

private lemma t_mem_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by rw [transpose_transpose]; exact t_mul_orth hQ

private lemma reindex_mem_orth {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) :
    Q.submatrix e.symm e.symm ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Q Qᵀ e.symm e.symm e.symm, hQ, submatrix_one_equiv]

private lemma isStarNormal_real_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ :=
  ⟨fun h ↦ by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h.star_comm_self,
   fun h ↦ ⟨by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h⟩⟩

private lemma isStarNormal_conj_orth {n : Type*} [Fintype n] [DecidableEq n]
    {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hA : IsStarNormal A) :
    IsStarNormal (Qᵀ * A * Q) := by
  have hQQT := mul_t_orth hQ; rw [isStarNormal_real_iff] at hA ⊢
  calc (Qᵀ * A * Q)ᵀ * (Qᵀ * A * Q)
      = Qᵀ * (Aᵀ * (Q * Qᵀ) * A) * Q := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Qᵀ * (A * (Q * Qᵀ) * Aᵀ) * Q := by
        simp only [hQQT, Matrix.mul_one, Matrix.mul_assoc, hA]
    _ = (Qᵀ * A * Q) * (Qᵀ * A * Q)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma isStarNormal_submatrix {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {A : Matrix n n ℝ} (hA : IsStarNormal A) : IsStarNormal (A.submatrix e e) := by
  rw [isStarNormal_real_iff] at hA ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Aᵀ A e e e, hA, ← submatrix_mul_equiv A Aᵀ e e e]

private lemma skewPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    skewPart M = (2 : ℝ)⁻¹ • (M - Mᵀ) := by ext i j; simp [skewPart_apply]

private lemma symPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := by ext i j; simp [symPart_apply]

private lemma skewPart_t_eq {m : Type*} (M : Matrix m m ℝ) : (skewPart M)ᵀ = -skewPart M := by
  ext i j; simp [skewPart_apply]; ring

private lemma skewPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ)
    (M : Matrix m m ℝ) : skewPart (Q * M * Qᵀ) = Q * skewPart M * Qᵀ := by
  simp only [skewPart_eq_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma skewPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    skewPart (M.submatrix e e) = (skewPart M).submatrix e e := by ext i j; simp [skewPart_apply]

private lemma symPart_comm_skewPart_of_isStarNormal {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : IsStarNormal M) : symPart M * skewPart M = skewPart M * symPart M := by
  have hMc := isStarNormal_real_iff.mp hM
  rw [symPart_eq_smul, skewPart_eq_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_add, hMc]
  ext i j; simp; ring

/-! ### Exact-Arithmetic Algorithm (`§3.6`, `alg:schur_decomposition`) -/

section SchurAssemblyAlgorithm

/-- Orthogonal block-assembly matrix `[Ra, 0, Rb; 0, Rbreve, 0; Rc, 0, Rd]` on `ι ⊕ κ ⊕ ι`
matching Equation `\label{eq:structure_M}` and Section `§3.6`. -/
def threeBlockOrthoTransform {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl i, Sum.inl j => Ra i j
    | Sum.inl i, Sum.inr (Sum.inr j) => Rb i j
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inl l) => Rbreve k l
    | Sum.inr (Sum.inr i), Sum.inl j => Rc i j
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => Rd i j
    | _, _ => 0

/-- Definitional expansion of `threeBlockOrthoTransform`. -/
theorem threeBlockOrthoTransform_def {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) :
    threeBlockOrthoTransform Ra Rb Rc Rd Rbreve = Matrix.of fun x y ↦ match x, y with
      | Sum.inl i, Sum.inl j => Ra i j
      | Sum.inl i, Sum.inr (Sum.inr j) => Rb i j
      | Sum.inr (Sum.inl k), Sum.inr (Sum.inl l) => Rbreve k l
      | Sum.inr (Sum.inr i), Sum.inl j => Rc i j
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => Rd i j
      | _, _ => 0 := by rfl

@[simp] theorem threeBlockOrthoTransform_inl_inl {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) (i j : ι) :
    threeBlockOrthoTransform Ra Rb Rc Rd Rbreve (Sum.inl i) (Sum.inl j) = Ra i j := by rfl

@[simp] theorem threeBlockOrthoTransform_inl_inr_inl {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) (i : ι) (k : κ) :
    threeBlockOrthoTransform Ra Rb Rc Rd Rbreve (Sum.inl i) (Sum.inr (Sum.inl k)) = 0 := by rfl

@[simp] theorem threeBlockOrthoTransform_inl_inr_inr {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) (i j : ι) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inl i) (Sum.inr (Sum.inr j)) = Rb i j := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inl_inl {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) (k : κ) (j : ι) :
    threeBlockOrthoTransform Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inl k)) (Sum.inl j) = 0 := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inl_inr_inl {ι κ : Type*}
    (Ra Rb Rc Rd : Matrix ι ι ℝ) (Rbreve : Matrix κ κ ℝ) (k l : κ) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) = Rbreve k l := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inl_inr_inr {ι κ : Type*}
    (Ra Rb Rc Rd : Matrix ι ι ℝ) (Rbreve : Matrix κ κ ℝ) (k : κ) (j : ι) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0 := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inr_inl {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) (i j : ι) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inr i)) (Sum.inl j) = Rc i j := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inr_inr_inl {ι κ : Type*}
    (Ra Rb Rc Rd : Matrix ι ι ℝ) (Rbreve : Matrix κ κ ℝ) (i : ι) (k : κ) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)) = 0 := by rfl

@[simp] theorem threeBlockOrthoTransform_inr_inr_inr_inr {ι κ : Type*}
    (Ra Rb Rc Rd : Matrix ι ι ℝ) (Rbreve : Matrix κ κ ℝ) (i j : ι) : threeBlockOrthoTransform
      Ra Rb Rc Rd Rbreve (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = Rd i j := by rfl

private lemma threeBlockOrthoTransform_transpose {ι κ : Type*} (Ra Rb Rc Rd : Matrix ι ι ℝ)
    (Rbreve : Matrix κ κ ℝ) :
    (threeBlockOrthoTransform Ra Rb Rc Rd Rbreve)ᵀ =
      threeBlockOrthoTransform Raᵀ Rcᵀ Rbᵀ Rdᵀ Rbreveᵀ := by
  ext (i | k | i) (j | l | j) <;> simp

private lemma threeBlockOrthoTransform_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ra₁ Rb₁ Rc₁ Rd₁ Ra₂ Rb₂ Rc₂ Rd₂ : Matrix ι ι ℝ) (R₁ R₂ : Matrix κ κ ℝ) :
    threeBlockOrthoTransform Ra₁ Rb₁ Rc₁ Rd₁ R₁ * threeBlockOrthoTransform Ra₂ Rb₂ Rc₂ Rd₂ R₂ =
      threeBlockOrthoTransform (Ra₁ * Ra₂ + Rb₁ * Rc₂) (Ra₁ * Rb₂ + Rb₁ * Rd₂)
        (Rc₁ * Ra₂ + Rd₁ * Rc₂) (Rc₁ * Rb₂ + Rd₁ * Rd₂) (R₁ * R₂) := by
  ext (i | k | i) (j | l | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma threeBlockOrthoTransform_add {ι κ : Type*} (Ra₁ Rb₁ Rc₁ Rd₁ Ra₂ Rb₂ Rc₂ Rd₂ :
    Matrix ι ι ℝ) (R₁ R₂ : Matrix κ κ ℝ) :
    threeBlockOrthoTransform Ra₁ Rb₁ Rc₁ Rd₁ R₁ + threeBlockOrthoTransform Ra₂ Rb₂ Rc₂ Rd₂ R₂ =
      threeBlockOrthoTransform (Ra₁ + Ra₂) (Rb₁ + Rb₂) (Rc₁ + Rc₂) (Rd₁ + Rd₂) (R₁ + R₂) := by
  ext (i | k | i) (j | l | j) <;> simp

private lemma realNormalSchurBlock_eq_threeBlock {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (a b : ι → ℝ) (μ : κ → ℝ) :
    realNormalSchurBlock a b μ =
      threeBlockOrthoTransform (diagonal a) (-diagonal b) (diagonal b) (diagonal a)
        (diagonal μ) := by
  ext (i | k | i) (j | l | j) <;> simp [diagonal_apply]; split_ifs <;> simp

private lemma threeBlockOrthoTransform_mem_orthogonal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Ra Rb Rc Rd : Matrix ι ι ℝ} {Rbreve : Matrix κ κ ℝ}
    (hC : fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (ι ⊕ ι) ℝ)
    (hR : Rbreve ∈ orthogonalGroup κ ℝ) :
    threeBlockOrthoTransform Ra Rb Rc Rd Rbreve ∈ orthogonalGroup (ι ⊕ κ ⊕ ι) ℝ := by
  have hCT := t_mul_orth hC
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hCT
  rcases hCT with ⟨h11, h12, h21, h22⟩
  rw [mem_orthogonalGroup_iff', threeBlockOrthoTransform_transpose,
    threeBlockOrthoTransform_mul, h11, h12, h21, h22, t_mul_orth hR]
  ext (i | k | i) (j | l | j) <;> simp [Matrix.one_apply]

/-- **Block-assembled RSD factorization (`§3.6`)**: given an RSD `(Q, S)` of `A` and
`Qhat ∈ O(n)` with
`skewPart A * Qhat = Qhat * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm`,
`block_structure_of_skewPart_mul_eq` yields `[Ra, 0, Rb; 0, Rbreve, 0; Rc, 0, Rd]` assembling
`A = Qhat * M * S * Mᵀ * Qhatᵀ` with `Qhat_rᵀ * A * Qhat_r = Rbreve * diagonal μ * Rbreveᵀ`. -/
theorem rsd_from_skewPart_and_block_structure {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q Qhat : Matrix n n ℝ}
    {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hQhat : Qhat ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hQhat_skew : skewPart A * Qhat =
      Qhat * (realNormalSchurBlock 0 (fun j ↦ lam j * Real.sin (θ j)) 0).submatrix
        e.symm e.symm) :
    let R : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ := (Qhatᵀ * Q).submatrix e e
    let Ra : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inl i) (Sum.inl j)
    let Rb : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inl i) (Sum.inr (Sum.inr j))
    let Rc : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inr (Sum.inr i)) (Sum.inl j)
    let Rd : Matrix (Fin p) (Fin p) ℝ :=
      fun i j ↦ R (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
    let Rbreve : Matrix (Fin r) (Fin r) ℝ :=
      fun k l ↦ R (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l))
    let M : Matrix n n ℝ :=
      (threeBlockOrthoTransform Ra Rb Rc Rd Rbreve).submatrix e.symm e.symm
    let Qhat_r : Matrix n (Fin r) ℝ := fun i k ↦ Qhat i (e (Sum.inr (Sum.inl k)))
    M ∈ orthogonalGroup n ℝ ∧ fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (Fin p ⊕ Fin p) ℝ ∧
    Rbreve ∈ orthogonalGroup (Fin r) ℝ ∧ Q = Qhat * M ∧
    Qhat_rᵀ * A * Qhat_r = Rbreve * diagonal μ * Rbreveᵀ ∧
    A = Qhat * M * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Mᵀ * Qhatᵀ := by
  intro R Ra Rb Rc Rd Rbreve M Qhat_r
  rcases block_structure_of_skewPart_mul_eq e hQ hQhat hlam hθ hA hQhat_skew with
    ⟨-, -, h1, h2, h3, h4, hC_orth, hRb_orth⟩
  have hR_eq : R = threeBlockOrthoTransform Ra Rb Rc Rd Rbreve := by
    ext (i | k | i) (j | l | j) <;>
      first | rfl | exact h1 _ _ | exact h2 _ _ | exact h3 _ _ | exact h4 _ _
  have hM_eq : M = Qhatᵀ * Q := by
    ext i j
    change threeBlockOrthoTransform Ra Rb Rc Rd Rbreve (e.symm i) (e.symm j) = (Qhatᵀ * Q) i j
    rw [← hR_eq]; simp [R]
  have hQ_eq : Q = Qhat * M := by rw [hM_eq, ← Matrix.mul_assoc, mul_t_orth hQhat, Matrix.one_mul]
  have hM_orth : M ∈ orthogonalGroup n ℝ := hM_eq ▸ mul_mem (t_mem_orth hQhat) hQ
  have hQhatr_orth : Qhat_rᵀ * Qhat_r = 1 := by
    ext k l
    have h := congrFun (congrFun (t_mul_orth hQhat) (e (Sum.inr (Sum.inl k))))
      (e (Sum.inr (Sum.inl l)))
    rw [Matrix.mul_apply] at h ⊢; simp_rw [transpose_apply] at h ⊢
    simpa [Qhat_r, Matrix.one_apply, e.apply_eq_iff_eq] using h
  have hQhatr_evd : Qhat_rᵀ * A * Qhat_r = Rbreve * diagonal μ * Rbreveᵀ := by
    have hQhatr_mul : Qhat_r * Rbreve = Matrix.of fun i l ↦ Q i (e (Sum.inr (Sum.inl l))) := by
      ext i l; have h := congrFun (congrFun hQ_eq.symm i) (e (Sum.inr (Sum.inl l)))
      have hL : (Qhat * M) i (e (Sum.inr (Sum.inl l))) = (Qhat_r * Rbreve) i l := by
        rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [M, submatrix_apply, Qhat_r]; rfl
      rw [← hL, h]; rfl
    have hAV : A * (Qhat_r * Rbreve) = (Qhat_r * Rbreve) * diagonal μ := by
      rw [hQhatr_mul, hA]; ext i l; rw [Matrix.mul_assoc _ Qᵀ, Matrix.mul_apply]
      have hmid x : (Qᵀ * Matrix.of fun s l' ↦ Q s (e (Sum.inr (Sum.inl l')))) x l =
          if x = e (Sum.inr (Sum.inl l)) then 1 else 0 := by
        simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
          congrFun (congrFun (t_mul_orth hQ) x) (e (Sum.inr (Sum.inl l)))
      simp_rw [hmid]; rw [Finset.sum_eq_single (e (Sum.inr (Sum.inl l)))
        (fun x _ hx ↦ by simp [hx]) (by simp)]
      simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, diagonal_apply]
    calc Qhat_rᵀ * A * Qhat_r
        = Qhat_rᵀ * A * (Qhat_r * (Rbreve * Rbreveᵀ)) := by rw [mul_t_orth hRb_orth, Matrix.mul_one]
      _ = Qhat_rᵀ * ((A * (Qhat_r * Rbreve)) * Rbreveᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Qhat_rᵀ * Qhat_r) * (Rbreve * diagonal μ * Rbreveᵀ) := by
          rw [hAV]; simp only [Matrix.mul_assoc]
      _ = Rbreve * diagonal μ * Rbreveᵀ := by rw [hQhatr_orth, Matrix.one_mul]
  refine ⟨hM_orth, hC_orth, hRb_orth, hQ_eq, hQhatr_evd, ?_⟩
  conv_lhs => rw [hA, hQ_eq]
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

private def fiberDiagBlock {p : ℕ} (σ : Fin p → ℝ)
    (B : ∀ s : ℝ, Matrix {j : Fin p // σ j = s} {j : Fin p // σ j = s} ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if h : σ i = σ j then B (σ i) ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0

private lemma fiber_entry_eq {p : ℕ} {σ : Fin p → ℝ}
    (B : ∀ s : ℝ, Matrix {j : Fin p // σ j = s} {j : Fin p // σ j = s} ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ = s₂) {i₁ j₁ : {j : Fin p // σ j = s₁}}
    {i₂ j₂ : {j : Fin p // σ j = s₂}} (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    B s₁ i₁ j₁ = B s₂ i₂ j₂ := by subst hs; cases Subtype.ext hi; cases Subtype.ext hj; rfl

private lemma fiberDiagBlock_t {p : ℕ} (σ : Fin p → ℝ)
    (B : ∀ s : ℝ, Matrix {j : Fin p // σ j = s} {j : Fin p // σ j = s} ℝ) :
    (fiberDiagBlock σ B)ᵀ = fiberDiagBlock σ (fun s ↦ (B s)ᵀ) := by
  ext i j; simp only [transpose_apply, fiberDiagBlock, Matrix.of_apply]
  by_cases h : σ j = σ i
  · rw [dite_eq_left h, dite_eq_left h.symm]; exact fiber_entry_eq B h rfl rfl
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]

private lemma fiberDiagBlock_add {p : ℕ} (σ : Fin p → ℝ)
    (B₁ B₂ : ∀ s : ℝ, Matrix {j : Fin p // σ j = s} {j : Fin p // σ j = s} ℝ) :
    fiberDiagBlock σ B₁ + fiberDiagBlock σ B₂ = fiberDiagBlock σ (fun s ↦ B₁ s + B₂ s) := by
  ext i j; simp only [Matrix.add_apply, fiberDiagBlock, Matrix.of_apply]; split_ifs <;> simp

private lemma sum_fiber_eq {p : ℕ} {σ : Fin p → ℝ} (s₀ : ℝ) (f : {k : Fin p // σ k = s₀} → ℝ) :
    (∑ k : Fin p, if h : s₀ = σ k then f ⟨k, h.symm⟩ else 0) =
      ∑ k : {k : Fin p // σ k = s₀}, f k := by
  let g : Fin p → ℝ := fun k ↦ if h : s₀ = σ k then f ⟨k, h.symm⟩ else 0
  have h1 : ∑ k : Fin p, g k = ∑ k ∈ Finset.univ.filter (fun k ↦ σ k = s₀), g k := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : s₀ = σ k <;> simp [g, h, eq_comm]
  rw [h1, Finset.sum_subtype (p := fun k ↦ σ k = s₀) (Finset.univ.filter _) (by simp) g]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.2.symm]

private lemma fiberDiagBlock_mul {p : ℕ} (σ : Fin p → ℝ)
    (B₁ B₂ : ∀ s : ℝ, Matrix {j : Fin p // σ j = s} {j : Fin p // σ j = s} ℝ) :
    fiberDiagBlock σ B₁ * fiberDiagBlock σ B₂ = fiberDiagBlock σ (fun s ↦ B₁ s * B₂ s) := by
  ext i j; simp only [Matrix.mul_apply, fiberDiagBlock, Matrix.of_apply]
  split_ifs with hij
  · trans ∑ k : Fin p, if hk : σ i = σ k then
        B₁ (σ i) ⟨i, rfl⟩ ⟨k, hk.symm⟩ * B₂ (σ i) ⟨k, hk.symm⟩ ⟨j, hij.symm⟩ else 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with hk₁ hk₂ <;>
        first | exact congrArg _ (fiber_entry_eq B₂ hk₁.symm rfl rfl) |
          exact absurd (hk₁.symm.trans hij) hk₂ | simp
    · exact sum_fiber_eq (σ i) fun k ↦ B₁ (σ i) ⟨i, rfl⟩ k * B₂ (σ i) k ⟨j, hij.symm⟩
  · refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hk₁ hk₂ <;>
      first | exact absurd (hk₁.trans hk₂) hij | simp

private lemma fiberDiagBlock_one {p : ℕ} (σ : Fin p → ℝ) :
    fiberDiagBlock σ (fun _ ↦ (1 : Matrix _ _ ℝ)) = 1 := by
  ext i j; simp only [fiberDiagBlock, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · split_ifs with h h' <;> first | exact absurd (congrArg Subtype.val h') hij | rfl

private lemma fiberDiagBlock_zero {p : ℕ} (σ : Fin p → ℝ) :
    fiberDiagBlock σ (fun _ ↦ (0 : Matrix _ _ ℝ)) = 0 := by ext i j; simp [fiberDiagBlock]

private lemma fiberDiagBlock_diagonal {p : ℕ} (σ : Fin p → ℝ)
    (d_s : ∀ s : ℝ, {j : Fin p // σ j = s} → ℝ) :
    fiberDiagBlock σ (fun s ↦ diagonal (d_s s)) = diagonal (fun j ↦ d_s (σ j) ⟨j, rfl⟩) := by
  ext i j; simp only [fiberDiagBlock, Matrix.of_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · split_ifs with h h' <;> first | exact absurd (congrArg Subtype.val h') hij | rfl

private lemma eq_fiberDiagBlock {p : ℕ} {σ : Fin p → ℝ} (M : Matrix (Fin p) (Fin p) ℝ)
    (hzero : ∀ i j, σ i ≠ σ j → M i j = 0) :
    M = fiberDiagBlock σ (fun _ ↦ Matrix.of fun i j ↦ M i.1 j.1) := by
  ext i j; by_cases h : σ i = σ j <;> simp [fiberDiagBlock, h, hzero]

private lemma fiber_symmSkewHamiltonian_evd {p : ℕ} {H11 H21 : Matrix (Fin p) (Fin p) ℝ}
    {σ : Fin p → ℝ} (hH11 : H11.IsSymm) (hH21 : H21ᵀ = -H21) (s : ℝ) :
    ∃ (R_s : Matrix ({j : Fin p // σ j = s} ⊕ {j : Fin p // σ j = s})
        ({j : Fin p // σ j = s} ⊕ {j : Fin p // σ j = s}) ℝ)
      (d_s : {j : Fin p // σ j = s} → ℝ),
      R_s ∈ orthogonalGroup _ ℝ ∧ R_s.toBlocks₁₁ = R_s.toBlocks₂₂ ∧
      R_s.toBlocks₂₁ = -R_s.toBlocks₁₂ ∧ (Fintype.card {j : Fin p // σ j = s} ≤ 1 → R_s = 1) ∧
      fromBlocks (Matrix.of fun i j : {j : Fin p // σ j = s} ↦ H11 i.1 j.1)
          (-(Matrix.of fun i j : {j : Fin p // σ j = s} ↦ H21 i.1 j.1))
          (Matrix.of fun i j : {j : Fin p // σ j = s} ↦ H21 i.1 j.1)
          (Matrix.of fun i j : {j : Fin p // σ j = s} ↦ H11 i.1 j.1) =
        R_s * fromBlocks (diagonal d_s) 0 0 (diagonal d_s) * R_sᵀ := by
  let ι := {j : Fin p // σ j = s}
  let Hs : Matrix ι ι ℝ := Matrix.of fun i j ↦ H11 i.1 j.1
  let Ωs : Matrix ι ι ℝ := Matrix.of fun i j ↦ H21 i.1 j.1
  have hHs_symm : Hs.IsSymm := by rw [IsSymm]; ext i j; exact congrFun (congrFun hH11.eq i.1) j.1
  have hΩs_skew : Ωsᵀ = -Ωs := by ext i j; exact congrFun (congrFun hH21 i.1) j.1
  by_cases hcard : Fintype.card ι ≤ 1
  · refine ⟨1, fun i ↦ H11 i.1 i.1, one_mem _, by ext i j; simp [toBlocks₁₁, toBlocks₂₂,
      Matrix.one_apply], by ext i j; simp [toBlocks₂₁, toBlocks₁₂], fun _ ↦ rfl, ?_⟩
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    ext (i | i) (j | j) <;> (have hij : i = j := Subsingleton.elim i j; subst hij) <;> simp
    all_goals have h0 := congrFun (congrFun hΩs_skew i) i
    all_goals simp only [transpose_apply, Matrix.neg_apply, Ωs, Matrix.of_apply] at h0; linarith
  · obtain ⟨R_s, hR_orth, hR_symp, d_s, hEVD⟩ :=
      isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mp
        (isSymmSkewHamiltonian_fromBlocks hHs_symm hΩs_skew)
    rcases (mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup hR_orth).mp
      hR_symp with ⟨h11, h21⟩
    exact ⟨R_s, d_s, hR_orth, h11, h21, fun hle ↦ absurd hle hcard, hEVD⟩

private lemma off_fiber_zero_of_mul_diag {p : ℕ} {σ : Fin p → ℝ} (hσ : ∀ j, 0 < σ j)
    {X Y : Matrix (Fin p) (Fin p) ℝ} (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (h1 : X * diagonal σ = s₁ • (diagonal σ * Y)) (h2 : Y * diagonal σ = s₂ • (diagonal σ * X))
    (hs : s₁ * s₂ = 1) :
    (∀ i j, σ i ≠ σ j → X i j = 0) ∧ (∀ i j, σ i ≠ σ j → Y i j = 0) := by
  have hX : ∀ i j, σ i ≠ σ j → X i j = 0 := fun i j hne ↦ by
    have e1 := congrFun (congrFun h1 i) j; have e2 := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul] at e1 e2
    have hsq : σ i ^ 2 - σ j ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (by linarith [hσ i, hσ j]) (sub_ne_zero.mpr hne)
    have h0 : (σ i ^ 2 - σ j ^ 2) * X i j = 0 := by
      have hss : s₁ * s₂ * (σ i ^ 2 * X i j) = σ j ^ 2 * X i j := by
        calc s₁ * s₂ * (σ i ^ 2 * X i j) = s₁ * σ i * (s₂ * (σ i * X i j)) := by ring
          _ = s₁ * (σ i * Y i j) * σ j := by rw [← e2]; ring
          _ = σ j ^ 2 * X i j := by rw [← e1]; ring
      rw [hs, one_mul] at hss; linarith
    exact (mul_eq_zero.mp h0).resolve_left hsq
  refine ⟨hX, fun i j hne ↦ ?_⟩
  have e1 := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul, hX i j hne, zero_mul]
    at e1
  rcases hs₁ with rfl | rfl
  · exact mul_left_cancel₀ (hσ i).ne' (by simpa using e1.symm)
  · exact mul_left_cancel₀ (hσ i).ne' (by linarith)

private lemma rsd_skew_comm_symm_blocks {p r : ℕ}
    {H_all : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ} {σ : Fin p → ℝ}
    (hσ : ∀ j, 0 < σ j) (hSymm : H_all.IsSymm)
    (hComm : H_all * realNormalSchurBlock 0 σ (0 : Fin r → ℝ) =
      realNormalSchurBlock 0 σ (0 : Fin r → ℝ) * H_all) :
    let H11 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inl i) (Sum.inl j)
    let H12 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inl i) (Sum.inr (Sum.inr j))
    let H21 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inr (Sum.inr i)) (Sum.inl j)
    let H22 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
    let H_r := Matrix.of fun k l : Fin r ↦ H_all (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l))
    H_all = threeBlockOrthoTransform H11 H12 H21 H22 H_r ∧ H11.IsSymm ∧ H21ᵀ = -H21 ∧
    (∀ i j, σ i ≠ σ j → H11 i j = 0) ∧ (∀ i j, σ i ≠ σ j → H22 i j = 0) ∧
    (∀ i j, σ i ≠ σ j → H21 i j = 0) ∧ (∀ i j, σ i ≠ σ j → H12 i j = 0) ∧
    (∀ i j, σ i = σ j → H11 i j = H22 i j) ∧ (∀ i j, σ i = σ j → H21 i j = -H12 i j) := by
  intro H11 H12 H21 H22 H_r
  let S0 := realNormalSchurBlock 0 σ (0 : Fin r → ℝ)
  have hmR1 x (j : Fin p) : (H_all * S0) x (Sum.inl j) =
      H_all x (Sum.inr (Sum.inr j)) * σ j := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [S0, diagonal_apply]
  have hmR2 x (j : Fin p) : (H_all * S0) x (Sum.inr (Sum.inr j)) =
      -(H_all x (Sum.inl j) * σ j) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [S0, diagonal_apply]
  have hmL1 (i : Fin p) y : (S0 * H_all) (Sum.inl i) y =
      -(σ i * H_all (Sum.inr (Sum.inr i)) y) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [S0, diagonal_apply]
  have hmL2 (i : Fin p) y : (S0 * H_all) (Sum.inr (Sum.inr i)) y =
      σ i * H_all (Sum.inl i) y := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [S0, diagonal_apply]
  have hm_rk x (k : Fin r) : (H_all * S0) x (Sum.inr (Sum.inl k)) = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [S0]
  have h_inl_r i k : H_all (Sum.inl i) (Sum.inr (Sum.inl k)) = 0 := by
    have h := congrFun (congrFun hComm (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl k))
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hm_rk, hmL2] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hσ i).ne'
  have h_inr_r i k : H_all (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)) = 0 := by
    have h := congrFun (congrFun hComm (Sum.inl i)) (Sum.inr (Sum.inl k))
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hm_rk, hmL1] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left (hσ i).ne'
  have h_r_inl k j : H_all (Sum.inr (Sum.inl k)) (Sum.inl j) = 0 := by
    simpa [transpose_apply, h_inl_r j k] using
      (congrFun (congrFun hSymm.eq (Sum.inr (Sum.inl k))) (Sum.inl j)).symm
  have h_r_inr k j : H_all (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0 := by
    simpa [transpose_apply, h_inr_r j k] using
      (congrFun (congrFun hSymm.eq (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inr j))).symm
  have h11_22 : H11 * diagonal σ = (1 : ℝ) • (diagonal σ * H22) := by
    ext i j; have h := congrFun (congrFun hComm (Sum.inl i)) (Sum.inr (Sum.inr j))
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hmR2, hmL1] at h
    simpa [H11, H22, mul_diagonal, diagonal_mul] using neg_inj.mp h
  have h22_11 : H22 * diagonal σ = (1 : ℝ) • (diagonal σ * H11) := by
    ext i j; have h := congrFun (congrFun hComm (Sum.inr (Sum.inr i))) (Sum.inl j)
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hmR1, hmL2] at h
    simpa [H11, H22, mul_diagonal, diagonal_mul] using h
  have h21_12 : H21 * diagonal σ = (-1 : ℝ) • (diagonal σ * H12) := by
    ext i j; have h := congrFun (congrFun hComm (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hmR2, hmL2] at h
    simpa [H21, H12, mul_diagonal, diagonal_mul] using eq_neg_iff_add_eq_zero.mpr (by linarith)
  have h12_21 : H12 * diagonal σ = (-1 : ℝ) • (diagonal σ * H21) := by
    ext i j; have h := congrFun (congrFun hComm (Sum.inl i)) (Sum.inl j)
    change (H_all * S0) _ _ = (S0 * H_all) _ _ at h; rw [hmR1, hmL1] at h
    simpa [H12, H21, mul_diagonal, diagonal_mul] using h
  obtain ⟨h11_z, h22_z⟩ :=
    off_fiber_zero_of_mul_diag hσ 1 1 (Or.inl rfl) h11_22 h22_11 (by norm_num)
  obtain ⟨h21_z, h12_z⟩ :=
    off_fiber_zero_of_mul_diag hσ (-1) (-1) (Or.inr rfl) h21_12 h12_21 (by norm_num)
  have h11_22_eq i j (heq : σ i = σ j) : H11 i j = H22 i j := by
    have e1 := congrFun (congrFun h11_22 i) j
    simp only [one_smul, mul_diagonal, diagonal_mul, heq] at e1
    exact mul_right_cancel₀ (hσ j).ne' (by linarith)
  have h21_12_eq i j (heq : σ i = σ j) : H21 i j = -H12 i j := by
    have e1 := congrFun (congrFun h21_12 i) j
    simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul, mul_diagonal, diagonal_mul, heq]
      at e1
    exact mul_right_cancel₀ (hσ j).ne' (by linarith)
  have hH11_symm : H11.IsSymm := by
    rw [IsSymm]; ext i j; exact congrFun (congrFun hSymm.eq (Sum.inl i)) (Sum.inl j)
  have hH21_skew : H21ᵀ = -H21 := by
    ext i j; have hsym := congrFun (congrFun hSymm.eq (Sum.inl i)) (Sum.inr (Sum.inr j))
    simp only [transpose_apply, Matrix.neg_apply] at hsym ⊢
    by_cases heq : σ i = σ j
    · have h21 := h21_12_eq i j heq; simp only [H21, H12, Matrix.of_apply] at hsym h21 ⊢; linarith
    · rw [h21_z j i (Ne.symm heq), h21_z i j heq, neg_zero]
  refine ⟨?_, hH11_symm, hH21_skew, h11_z, h22_z, h21_z, h12_z, h11_22_eq, h21_12_eq⟩
  ext (i | k | i) (j | l | j) <;>
    simp [H11, H12, H21, H22, H_r, h_inl_r, h_inr_r, h_r_inl, h_r_inr]

/-- **Exact-arithmetic algorithm `alg:schur_decomposition` (`§3.6`)**: for any normal matrix
`A : Matrix (Fin n) (Fin n) ℝ`, Steps 1–4 reduce `skewPart A` via Householder tridiagonalization,
even-odd permutation, and bidiagonal SVD (`Btilde = U * Σ_rect * V_svdᵀ`) to `Qhat`; Step 5 solves
the symmetric skew-Hamiltonian EVD on each repeated singular value `σ` (`m > 1`) while fixing
Set-1 indices; Step 6 reads the Set-1 real parts from `(Qhatᵀ * A * Qhat).submatrix e e`; and
Step 7 diagonalizes `H := Qhat_rᵀ * A * Qhat_r = Rbreve * diagonal μ * Rbreveᵀ` (`Rbreve = 1` if
`r = 1`), assembling `Q ∈ O(n)` with `A = Q * S * Qᵀ`. -/
theorem alg_schur_decomposition {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarNormal A) :
    ∃ (p r : ℕ) (hpr : 2 * p + r = n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n)
      (Qtilde Qhat Q : Matrix (Fin n) (Fin n) ℝ)
      (Btilde : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
      (U : Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ)
      (V_svd : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
      (σ : Fin p → ℝ) (s : Fin (n / 2) → ℝ)
      (Ra Rb Rc Rd : Matrix (Fin p) (Fin p) ℝ) (Rbreve : Matrix (Fin r) (Fin r) ℝ)
      (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
      let Mblk := threeBlockOrthoTransform Ra Rb Rc Rd Rbreve
      let Qhat_r : Matrix (Fin n) (Fin r) ℝ := fun i k ↦ Qhat i (e (Sum.inr (Sum.inl k)))
      Qtilde ∈ orthogonalGroup (Fin n) ℝ ∧ (Qtildeᵀ * skewPart A * Qtilde).IsTridiagonal ∧
      Btilde.IsUpperBidiagonal ∧
      (evenOddPerm n)ᵀ * (Qtildeᵀ * skewPart A * Qtilde) * evenOddPerm n =
        fromBlocks 0 (-Btildeᵀ) Btilde 0 ∧
      U ∈ orthogonalGroup (Fin (n / 2)) ℝ ∧ V_svd ∈ orthogonalGroup (Fin ((n + 1) / 2)) ℝ ∧
      Btilde = U * Matrix.of (fun i j ↦ if i.1 = j.1 then s i else 0) * V_svdᵀ ∧
      Qhat ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ j : Fin p, 0 < σ j) ∧ Antitone σ ∧
      (∀ j : Fin p, σ j = s ⟨j.1, by omega⟩) ∧
      skewPart A = Qhat * (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm * Qhatᵀ ∧
      fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (Fin p ⊕ Fin p) ℝ ∧
      fromBlocks Ra Rb Rc Rd ∈ invarianceGroup (skewDiagBlock σ) ∧
      Rbreve ∈ orthogonalGroup (Fin r) ℝ ∧ (r = 1 → Rbreve = 1) ∧
      (Qhat_rᵀ * A * Qhat_r).IsSymm ∧ Qhat_rᵀ * A * Qhat_r = Rbreve * diagonal μ * Rbreveᵀ ∧
      Q = Qhat * Mblk.submatrix e.symm e.symm ∧ Q ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin p, 0 < lam j) ∧ (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      (∀ j : Fin p, lam j * Real.sin (θ j) = σ j) ∧
      (∀ j : Fin p, (∀ i : Fin p, σ i = σ j → i = j) →
        (∀ i : Fin p, Ra i j = (if i = j then 1 else 0) ∧
          Rb i j = 0 ∧ Rc i j = 0 ∧ Rd i j = (if i = j then 1 else 0)) ∧
        lam j * Real.cos (θ j) = ((Qhatᵀ * A * Qhat).submatrix e e) (Sum.inl j) (Sum.inl j)) ∧
      A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ := by
  classical
  obtain ⟨p, r, hpr, e, Qtilde, Qhat, Btilde, U, V_svd, σ, s, hQtilde, -, hT_tri, hBtilde_bi,
    hT_eo, hU, hV_svd, -, -, hBtilde_svd, hQhat_orth, hσ_pos, hσ_anti, hσ_s, hΩ_eq⟩ :=
    exists_skew_schur_via_tridiagonal_and_bidiagonal (skewPart_t_eq A)
  let B_n := Qhatᵀ * A * Qhat
  let B_blk := B_n.submatrix e e
  have hQhatTQ := t_mul_orth hQhat_orth
  have hB_blk_skew : skewPart B_blk = realNormalSchurBlock 0 σ 0 := by
    have hBn_skew : skewPart B_n = (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm := by
      rw [show B_n = Qhatᵀ * A * (Qhatᵀ)ᵀ by rw [transpose_transpose], skewPart_conj_left, hΩ_eq,
        transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQhatTQ, Matrix.one_mul,
        Matrix.mul_assoc, hQhatTQ, Matrix.mul_one]
    rw [skewPart_submatrix, hBn_skew]; ext x y; simp
  let H_all := symPart B_blk
  have hH_all_symm := isSymm_symPart B_blk
  have hH_comm : H_all * realNormalSchurBlock 0 σ 0 = realNormalSchurBlock 0 σ 0 * H_all := by
    rw [← hB_blk_skew]
    exact symPart_comm_skewPart_of_isStarNormal
      (isStarNormal_submatrix e (isStarNormal_conj_orth hQhat_orth hA))
  let H11 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inl i) (Sum.inl j)
  let H12 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inl i) (Sum.inr (Sum.inr j))
  let H21 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inr (Sum.inr i)) (Sum.inl j)
  let H22 := Matrix.of fun i j : Fin p ↦ H_all (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
  let H_r := Matrix.of fun k l : Fin r ↦ H_all (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l))
  rcases rsd_skew_comm_symm_blocks hσ_pos hH_all_symm hH_comm with
    ⟨hHall_blk, hH11_symm, hH21_skew, h11_z, h22_z, h21_z, h12_z, h11_22, h21_12⟩
  choose R_s d_s hR_s_orth hR_s_11 hR_s_21 hR_s_card hR_s_evd using
    fun s₀ : ℝ ↦ fiber_symmSkewHamiltonian_evd hH11_symm hH21_skew s₀
  let Ra := fiberDiagBlock σ fun s₀ ↦ (R_s s₀).toBlocks₁₁
  let Rb := fiberDiagBlock σ fun s₀ ↦ (R_s s₀).toBlocks₁₂
  let Rc := fiberDiagBlock σ fun s₀ ↦ (R_s s₀).toBlocks₂₁
  let Rd := fiberDiagBlock σ fun s₀ ↦ (R_s s₀).toBlocks₂₂
  let a : Fin p → ℝ := fun j ↦ d_s (σ j) ⟨j, rfl⟩
  have hRd_eq_Ra : Rd = Ra := by
    ext i j; simp only [Rd, Ra, fiberDiagBlock, Matrix.of_apply]; split_ifs with h <;>
      first | exact congrFun (congrFun (hR_s_11 (σ i)).symm ⟨i, rfl⟩) ⟨j, h.symm⟩ | rfl
  have hRc_eq_neg_Rb : Rc = -Rb := by
    ext i j; simp only [Rc, Rb, Matrix.neg_apply, fiberDiagBlock, Matrix.of_apply]
    split_ifs with h <;>
      first | exact congrFun (congrFun (hR_s_21 (σ i)) ⟨i, rfl⟩) ⟨j, h.symm⟩ | simp
  have hC_orth : fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (Fin p ⊕ Fin p) ℝ := by
    rw [mem_orthogonalGroup_iff', fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one,
      fromBlocks_inj]
    have hRT_blk s₀ := by
      have h := t_mul_orth (hR_s_orth s₀)
      conv_lhs at h => rw [← (R_s s₀).fromBlocks_toBlocks]
      rwa [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Ra, Rb, Rc, Rd, fiberDiagBlock_t, fiberDiagBlock_mul,
      fiberDiagBlock_add, (hRT_blk _).1, (hRT_blk _).2.1, (hRT_blk _).2.2.1, (hRT_blk _).2.2.2,
      fiberDiagBlock_one, fiberDiagBlock_zero]
  have hC_ig : fromBlocks Ra Rb Rc Rd ∈ invarianceGroup (skewDiagBlock σ) := by
    refine mem_invarianceGroup_iff_commute.mpr ⟨hC_orth, ?_⟩
    rw [Commute, SemiconjBy, skewDiagBlock_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    congr 1 <;> ext i j <;> simp only [mul_diagonal, diagonal_mul, Ra, Rb, Rc, Rd,
      hRc_eq_neg_Rb, hRd_eq_Ra, Matrix.neg_apply, fiberDiagBlock, Matrix.of_apply] <;>
      split_ifs with h <;> simp [h] <;> ring
  have hH_c_conj : (fromBlocks Ra Rb Rc Rd)ᵀ * fromBlocks H11 H12 H21 H22 *
      fromBlocks Ra Rb Rc Rd = fromBlocks (diagonal a) 0 0 (diagonal a) := by
    have hCT := t_mul_orth hC_orth
    suffices h : fromBlocks H11 H12 H21 H22 = fromBlocks Ra Rb Rc Rd *
        fromBlocks (diagonal a) 0 0 (diagonal a) * (fromBlocks Ra Rb Rc Rd)ᵀ by
      rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCT, Matrix.one_mul, Matrix.mul_assoc, hCT,
        Matrix.mul_one]
    have h12_fib : H12 = fiberDiagBlock σ fun _ ↦ Matrix.of fun i j ↦ -(H21 i.1 j.1) := by
      rw [eq_fiberDiagBlock H12 h12_z]; ext i j; simp only [fiberDiagBlock, Matrix.of_apply]
      split_ifs with hij <;> first | linarith [h21_12 i j hij] | rfl
    have h22_fib : H22 = fiberDiagBlock σ fun _ ↦ Matrix.of fun i j ↦ H11 i.1 j.1 := by
      rw [eq_fiberDiagBlock H22 h22_z]; ext i j; simp only [fiberDiagBlock, Matrix.of_apply]
      split_ifs with hij <;> first | exact (h11_22 i j hij).symm | rfl
    have hblk s₀ := by
      have h := hR_s_evd s₀
      conv_rhs at h => rw [← (R_s s₀).fromBlocks_toBlocks, fromBlocks_transpose,
        fromBlocks_multiply, fromBlocks_multiply]
      exact fromBlocks_inj.mp h
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      eq_fiberDiagBlock H11 h11_z, eq_fiberDiagBlock H21 h21_z, h12_fib, h22_fib,
      ← fiberDiagBlock_diagonal σ d_s]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    congr 1 <;> simp only [Ra, Rb, Rc, Rd, fiberDiagBlock_t, fiberDiagBlock_mul,
        fiberDiagBlock_add] <;> refine congrArg (fiberDiagBlock σ) (funext fun s₀ ↦ ?_)
    · simpa [H11, H_all] using (hblk s₀).1
    · rw [show (Matrix.of fun i j : {j : Fin p // σ j = s₀} ↦ -(H21 i.1 j.1)) =
        -(Matrix.of fun i j ↦ H21 i.1 j.1) from by ext; simp]
      simpa [H21, H_all] using (hblk s₀).2.1
    · simpa [H21, H_all] using (hblk s₀).2.2.1
    · simpa [H11, H_all] using (hblk s₀).2.2.2
  let Qhat_r : Matrix (Fin n) (Fin r) ℝ := fun i k ↦ Qhat i (e (Sum.inr (Sum.inl k)))
  have hHr_eq : Qhat_rᵀ * A * Qhat_r = H_r := by
    ext k l
    have hskew0 : skewPart B_blk (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) = 0 := by
      rw [hB_blk_skew]; simp
    have h := congrFun (congrFun (symPart_add_skewPart B_blk) (Sum.inr (Sum.inl k)))
      (Sum.inr (Sum.inl l))
    rw [Matrix.add_apply, hskew0, add_zero] at h
    rw [show H_r k l = B_blk (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) from h]
    simp only [B_blk, B_n, submatrix_apply, Qhat_r, Matrix.mul_apply, transpose_apply]; rfl
  have hHr_symm : H_r.IsSymm := by
    rw [IsSymm]; ext k l
    exact congrFun (congrFun hH_all_symm.eq (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl l))
  have hHr_herm : H_r.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let Rbreve : Matrix (Fin r) (Fin r) ℝ := if _ : r = 1 then 1 else hHr_herm.eigenvectorUnitary
  let μ : Fin r → ℝ := if _ : r = 1 then fun k ↦ H_r k k else hHr_herm.eigenvalues
  have hRbreve_orth : Rbreve ∈ orthogonalGroup (Fin r) ℝ := by
    dsimp [Rbreve]; split_ifs
    · exact one_mem _
    · rw [mem_orthogonalGroup_iff]
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hHr_herm.eigenvectorUnitary
  have hHr_evd : H_r = Rbreve * diagonal μ * Rbreveᵀ := by
    dsimp [Rbreve, μ]; split_ifs with hr1
    · rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
      ext k l; obtain rfl : k = l := Fin.ext (by omega); simp
    · simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hHr_herm.spectral_theorem
  let Mblk := threeBlockOrthoTransform Ra Rb Rc Rd Rbreve
  let M : Matrix (Fin n) (Fin n) ℝ := Mblk.submatrix e.symm e.symm
  let Q : Matrix (Fin n) (Fin n) ℝ := Qhat * M
  have hQ_orth : Q ∈ orthogonalGroup (Fin n) ℝ := mul_mem hQhat_orth
    (reindex_mem_orth e (threeBlockOrthoTransform_mem_orthogonal hC_orth hRbreve_orth))
  have hMblk_H : Mblkᵀ * H_all * Mblk = realNormalSchurBlock a 0 μ := by
    have hC_evd := hH_c_conj; simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj]
      at hC_evd
    have hHr_diag : Rbreveᵀ * H_r * Rbreve = diagonal μ := by
      have hRT := t_mul_orth hRbreve_orth
      rw [hHr_evd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRT, Matrix.one_mul,
        Matrix.mul_assoc, hRT, Matrix.mul_one]
    have hHall_blk' : H_all = threeBlockOrthoTransform H11 H12 H21 H22 H_r := hHall_blk
    rw [hHall_blk', threeBlockOrthoTransform_transpose, threeBlockOrthoTransform_mul,
      threeBlockOrthoTransform_mul, realNormalSchurBlock_eq_threeBlock,
      show diagonal (0 : Fin p → ℝ) = 0 by ext; simp, neg_zero,
      hC_evd.1, hC_evd.2.1, hC_evd.2.2.1, hC_evd.2.2.2, hHr_diag]
  have hMblk_skew : Mblkᵀ * realNormalSchurBlock 0 σ 0 * Mblk = realNormalSchurBlock 0 σ 0 := by
    have hC_inv : (fromBlocks Ra Rb Rc Rd)ᵀ * skewDiagBlock σ * fromBlocks Ra Rb Rc Rd =
        skewDiagBlock σ := by
      rw [Matrix.mul_assoc, ← (mem_invarianceGroup_iff_commute.mp hC_ig).2.eq, ← Matrix.mul_assoc,
        t_mul_orth hC_orth, Matrix.one_mul]
    rw [skewDiagBlock_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      at hC_inv
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, fromBlocks_inj] at hC_inv
    rw [realNormalSchurBlock_eq_threeBlock, show diagonal (0 : Fin p → ℝ) = 0 by ext; simp,
      show diagonal (0 : Fin r → ℝ) = 0 by ext; simp]
    simp only [Mblk, threeBlockOrthoTransform_transpose, threeBlockOrthoTransform_mul,
      Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul]
    congr 1 <;> first | exact hC_inv.1 | exact hC_inv.2.1 | exact hC_inv.2.2.1 | exact hC_inv.2.2.2
  have hMblk_B : Mblkᵀ * B_blk * Mblk = realNormalSchurBlock a σ μ := by
    rw [show B_blk = H_all + realNormalSchurBlock 0 σ 0 by
        rw [← hB_blk_skew]; exact (symPart_add_skewPart B_blk).symm,
      Matrix.mul_add, Matrix.add_mul, hMblk_H, hMblk_skew, realNormalSchurBlock_eq_threeBlock,
      realNormalSchurBlock_eq_threeBlock, realNormalSchurBlock_eq_threeBlock,
      threeBlockOrthoTransform_add]
    congr 1 <;> simp
  have hA_eq : A = Q * (realNormalSchurBlock a σ μ).submatrix e.symm e.symm * Qᵀ := by
    have hQ_conj : Qᵀ * A * Q = (realNormalSchurBlock a σ μ).submatrix e.symm e.symm := by
      rw [show Qᵀ * A * Q = Mᵀ * B_n * M by simp only [Q, B_n, transpose_mul, Matrix.mul_assoc],
        show B_n = B_blk.submatrix e.symm e.symm from by ext; simp [B_blk],
        show Mᵀ = Mblkᵀ.submatrix e.symm e.symm from by ext; simp [M],
        submatrix_mul_equiv Mblkᵀ B_blk e.symm e.symm e.symm,
        submatrix_mul_equiv (Mblkᵀ * B_blk) Mblk e.symm e.symm e.symm, hMblk_B]
    calc A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [mul_t_orth hQ_orth, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (realNormalSchurBlock a σ μ).submatrix e.symm e.symm * Qᵀ := by rw [hQ_conj]
  let lam : Fin p → ℝ := fun j ↦ Real.sqrt (a j ^ 2 + σ j ^ 2)
  let θ : Fin p → ℝ := fun j ↦ Real.arccos (a j / lam j)
  have hlam_pos j : 0 < lam j :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hσ_pos j).ne'))
  have hlam_sq j : lam j ^ 2 = a j ^ 2 + σ j ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_pos_of_ne_zero (hσ_pos j).ne').le)
  have hdiv_lt j : |a j / lam j| < 1 := by
    rw [abs_div, abs_of_pos (hlam_pos j), div_lt_one (hlam_pos j)]
    exact (sq_lt_sq₀ (abs_nonneg _) (hlam_pos j).le).mp
      (by rw [sq_abs, hlam_sq j]; linarith [sq_pos_of_ne_zero (hσ_pos j).ne'])
  have hθ_mem j : θ j ∈ Set.Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr (abs_lt.mp (hdiv_lt j)).2,
    Real.arccos_lt_pi.mpr (abs_lt.mp (hdiv_lt j)).1⟩
  have hlam_cos j : lam j * Real.cos (θ j) = a j := by
    have hle := abs_le.mp (hdiv_lt j).le
    rw [Real.cos_arccos hle.1 hle.2, mul_div_cancel₀ _ (hlam_pos j).ne']
  have hlam_sin j : lam j * Real.sin (θ j) = σ j := by
    rw [Real.sin_arccos]; have hne := (hlam_pos j).ne'
    rw [show 1 - (a j / lam j) ^ 2 = (σ j / lam j) ^ 2 by field_simp [hne]; linarith [hlam_sq j],
      Real.sqrt_sq (div_pos (hσ_pos j) (hlam_pos j)).le, mul_div_cancel₀ _ hne]
  have hSet1 j (hj_uniq : ∀ i : Fin p, σ i = σ j → i = j) :
      (∀ i : Fin p, Ra i j = (if i = j then 1 else 0) ∧ Rb i j = 0 ∧ Rc i j = 0 ∧
        Rd i j = (if i = j then 1 else 0)) ∧
      lam j * Real.cos (θ j) = ((Qhatᵀ * A * Qhat).submatrix e e) (Sum.inl j) (Sum.inl j) := by
    have hR1 := hR_s_card (σ j) (Fintype.card_le_one_iff.mpr fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦
      Subtype.ext ((hj_uniq i₁ hi₁).trans (hj_uniq i₂ hi₂).symm))
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [Ra, Rb, Rc, Rd, fiberDiagBlock, hR1, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
          toBlocks₂₂]
      · simp [Ra, Rb, Rc, Rd, fiberDiagBlock, hij, show σ i ≠ σ j from fun eq ↦ hij (hj_uniq i eq)]
    · have hEVD_j := hR_s_evd (σ j)
      rw [hR1, transpose_one, Matrix.one_mul, Matrix.mul_one] at hEVD_j
      have h11 := congrFun (congrFun hEVD_j (Sum.inl ⟨j, rfl⟩)) (Sum.inl ⟨j, rfl⟩)
      simp only [fromBlocks_apply₁₁, diagonal_apply_eq] at h11
      have hB_jj := congrFun (congrFun (symPart_add_skewPart B_blk) (Sum.inl j)) (Sum.inl j)
      rw [Matrix.add_apply, show skewPart B_blk (Sum.inl j) (Sum.inl j) = 0 by
        rw [hB_blk_skew]; simp, add_zero] at hB_jj
      rw [hlam_cos j]; exact h11.symm.trans hB_jj
  refine ⟨p, r, hpr, e, Qtilde, Qhat, Q, Btilde, U, V_svd, σ, s, Ra, Rb, Rc, Rd, Rbreve, lam,
    θ, μ, hQtilde, hT_tri, hBtilde_bi, hT_eo, hU, hV_svd, hBtilde_svd, hQhat_orth, hσ_pos,
    hσ_anti, hσ_s, hΩ_eq, hC_orth, hC_ig, hRbreve_orth, fun hr1 ↦ by simp [Rbreve, hr1],
    hHr_eq ▸ hHr_symm, hHr_eq ▸ hHr_evd, rfl, hQ_orth, hlam_pos, hθ_mem, hlam_sin, hSet1, ?_⟩
  rw [show (fun j ↦ lam j * Real.cos (θ j)) = a from funext hlam_cos,
    show (fun j ↦ lam j * Real.sin (θ j)) = σ from funext hlam_sin]; exact hA_eq

end SchurAssemblyAlgorithm

end Papers.arxiv_2410_12421
