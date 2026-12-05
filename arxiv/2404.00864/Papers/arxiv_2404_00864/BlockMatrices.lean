module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.IdentificationPolar

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Archakov–Hansen Block Matrices and Trivariate Trace-Maximization Example

This module formalizes the Archakov–Hansen block matrix structure, invariance under spectral
fractional powers, preservation under canonical symmetric-diagonal-block identification, and the
exact trivariate trace-maximization example from Hansen and Tong (`arXiv:2404.00864v1`,
Sections 2.1.1 and 3.1) under standard Lean axioms.

## Main declarations

* `IsBlockMatrix`, `isBlockMatrix_iff_reindex`, `isBlockMatrix_posSemidefRpow`: Archakov–Hansen
  block structure, within-cluster permutation characterization, and closure under
  `Matrix.posSemidefRpow`.
* `exists_isBlockMatrix_mul_transpose_eq_sum`, `isBlockMatrix_of_colBlock_isBlockMatrix`:
  existence of a block-structured factor `Ξ` for sums of block matrices and inheritance of
  `IsBlockMatrix` by the canonical positive-definite-diagonal-block factor.
* `triEquicorr`, `triAsym`, `triAasym`, `triXi`, `triXiCheck`, `trace_triXi_gt_trace_triXiCheck`:
  exact trivariate equicorrelation and convolution-$t$ example proving
  $\mathrm{tr}\,\Xi > \mathrm{tr}\,\check{\Xi}$ for all $\nu_1, \nu_2 > 2$.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2404_00864

/-! ### 1. Archakov–Hansen Block Matrices -/

section BlockMatrices

/-- Archakov–Hansen block matrix: a square matrix `B` indexed by `(k : κ) × ι k` whose `(k, k)`
diagonal blocks have constant diagonal `d k` and constant off-diagonal `b k k`, and whose `(k, l)`
(`k ≠ l`) off-diagonal blocks have constant entries `b k l`. -/
def IsBlockMatrix {κ : Type*} (ι : κ → Type*)
    (B : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) : Prop :=
  ∃ (d : κ → ℝ) (b : κ → κ → ℝ),
    ∀ (k l : κ) (i : ι k) (j : ι l),
      B ⟨k, i⟩ ⟨l, j⟩ = by
        classical
        exact if h : k = l then if i = h ▸ j then d k else b k k else b k l

theorem isBlockMatrix_def {κ : Type*} (ι : κ → Type*)
    (B : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    IsBlockMatrix ι B ↔
      ∃ (d : κ → ℝ) (b : κ → κ → ℝ),
        ∀ (k l : κ) (i : ι k) (j : ι l),
          B ⟨k, i⟩ ⟨l, j⟩ = by
            classical
            exact if h : k = l then if i = h ▸ j then d k else b k k else b k l := Iff.rfl

/-- Characterization of `IsBlockMatrix` by equivariance under all within-cluster coordinate
permutations (`Equiv.sigmaCongrRight σ`). -/
theorem isBlockMatrix_iff_reindex {κ : Type*} (ι : κ → Type*)
    (B : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    IsBlockMatrix ι B ↔
      ∀ σ : (k : κ) → Equiv.Perm (ι k),
        B.reindex (Equiv.sigmaCongrRight σ) (Equiv.sigmaCongrRight σ) = B := by
  classical
  constructor
  · rintro ⟨d, b, hB⟩ σ
    ext ⟨k, i⟩ ⟨l, j⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaCongrRight_symm,
      Equiv.sigmaCongrRight_apply]
    rw [hB k l ((σ k).symm i) ((σ l).symm j), hB k l i j]
    split_ifs with hkl hi1 hi2 hi3
    · rfl
    · subst hkl; exact False.elim (hi2 ((σ k).symm.injective hi1))
    · subst hkl; exact False.elim (hi1 (congrArg (σ k).symm hi3))
    · rfl
    · rfl
  · intro hperm
    let d : κ → ℝ := fun k ↦
      if h : Nonempty (ι k) then B ⟨k, h.some⟩ ⟨k, h.some⟩ else 0
    let b : κ → κ → ℝ := fun k l ↦
      if h : k = l then
        if h2 : ∃ p : ι k × ι k, p.1 ≠ p.2 then B ⟨k, h2.choose.1⟩ ⟨k, h2.choose.2⟩ else 0
      else if h1 : Nonempty (ι k) then if h2 : Nonempty (ι l) then
        B ⟨k, h1.some⟩ ⟨l, h2.some⟩ else 0 else 0
    refine ⟨d, b, fun k l i j ↦ ?_⟩
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        have hne_k : Nonempty (ι k) := ⟨i⟩
        simp only [↓reduceIte, d, hne_k, ↓reduceDIte]
        let σ : (m : κ) → Equiv.Perm (ι m) :=
          fun m ↦ if hm : m = k then hm ▸ Equiv.swap hne_k.some i else 1
        have hre := congrFun (congrFun (hperm σ) ⟨k, i⟩) ⟨k, i⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaCongrRight_symm,
          Equiv.sigmaCongrRight_apply, σ, ↓reduceDIte, Equiv.symm_swap,
          Equiv.swap_apply_right] at hre
        exact hre.symm
      · have hex : ∃ p : ι k × ι k, p.1 ≠ p.2 := ⟨(i, j), hij⟩
        simp only [hij, ↓reduceIte, b, hex, ↓reduceDIte]
        let i₀ := hex.choose.1; let j₀ := hex.choose.2
        let τ₁ := Equiv.swap i i₀; let τ := Equiv.swap (τ₁ j) j₀ * τ₁
        have hτ_i : τ i = i₀ := by
          dsimp only [τ, τ₁]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun heq ↦ hij (τ₁.injective ((Equiv.swap_apply_left i i₀).trans heq)))
            hex.choose_spec
        have hτ_j : τ j = j₀ := by
          dsimp only [τ]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        let σ : (m : κ) → Equiv.Perm (ι m) := fun m ↦ if hm : m = k then hm ▸ τ.symm else 1
        have hre := congrFun (congrFun (hperm σ) ⟨k, i⟩) ⟨k, j⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaCongrRight_symm,
          Equiv.sigmaCongrRight_apply, σ, ↓reduceDIte, Equiv.symm_symm, hτ_i, hτ_j] at hre
        exact hre.symm
    · have hne_k : Nonempty (ι k) := ⟨i⟩
      have hne_l : Nonempty (ι l) := ⟨j⟩
      simp only [hkl, ↓reduceDIte, b, hne_k, hne_l]
      let σ : (m : κ) → Equiv.Perm (ι m) :=
        fun m ↦ if hk : m = k then hk ▸ Equiv.swap hne_k.some i
          else if hl : m = l then hl ▸ Equiv.swap hne_l.some j else 1
      have hre := congrFun (congrFun (hperm σ) ⟨k, i⟩) ⟨l, j⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaCongrRight_symm,
        Equiv.sigmaCongrRight_apply, σ, ↓reduceDIte, Ne.symm hkl, Equiv.symm_swap,
        Equiv.swap_apply_right] at hre
      exact hre.symm

/-- Spectral fractional powers `Matrix.posSemidefRpow s B` preserve the Archakov–Hansen block
structure for symmetric matrices `B`. -/
theorem isBlockMatrix_posSemidefRpow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {B : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ}
    (hB_symm : B.IsSymm) (hB_block : IsBlockMatrix ι B) (s : ℝ) :
    IsBlockMatrix ι (Matrix.posSemidefRpow s B) := by
  rw [isBlockMatrix_iff_reindex] at hB_block ⊢
  intro σ
  let e : Equiv.Perm ((k : κ) × ι k) := Equiv.sigmaCongrRight σ
  let P : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    Matrix.of fun p q ↦ if p = e q then 1 else 0
  have hPM : ∀ M : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ, ∀ p q,
      (P * M) p q = M (e.symm p) q := fun M p q ↦ by
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm p)]
    · simp
    · intro r _ hr
      exact ite_eq_right_iff.mpr fun hpe ↦ False.elim (hr (e.symm_apply_eq.mpr hpe).symm)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hMP : ∀ M : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ, ∀ p q,
      (M * P) p q = M p (e q) := fun M p q ↦ by
    simp only [Matrix.mul_apply, P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e q)]
    · simp
    · intro r _ hr; exact ite_eq_right_iff.mpr fun hre ↦ False.elim (hr hre)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hBP : B * P = P * B := by
    ext p q
    rw [hMP, hPM]
    have hre := congrFun (congrFun (hB_block σ) p) (e q)
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_apply_apply]
      using hre.symm
  have hH : B.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB_symm.eq
  have hcomm : Matrix.posSemidefRpow s B * P = P * Matrix.posSemidefRpow s B := by
    rw [Matrix.posSemidefRpow_def]
    exact hH.cfc_mul_eq_mul_cfc hH hBP (fun x : ℝ ↦ if x = 0 then 0 else x ^ s)
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change (Matrix.posSemidefRpow s B) (e.symm p) (e.symm q) = Matrix.posSemidefRpow s B p q
  rw [← hPM (Matrix.posSemidefRpow s B) p (e.symm q), ← hcomm,
    hMP (Matrix.posSemidefRpow s B) p (e.symm q), Equiv.apply_symm_apply]

/-- Block-matrix square-root corollary: if `B = ∑ k, Ω k` is a symmetric positive semidefinite
block matrix, then there exists a block matrix `Ξ` (explicitly `posSemidefRpow (1/2) B`) such that
`Ξ * Ξᵀ = ∑ k, Ω k`. -/
theorem exists_isBlockMatrix_mul_transpose_eq_sum {κ : Type*} [Fintype κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)]
    (Ω : κ → Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    (hB_psd : (∑ k : κ, Ω k).PosSemidef) (hB_block : IsBlockMatrix ι (∑ k : κ, Ω k)) :
    ∃ Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ,
      IsBlockMatrix ι Ξ ∧ Ξ * Ξᵀ = ∑ k : κ, Ω k := by
  classical
  let B := ∑ k : κ, Ω k; let Ξ := Matrix.posSemidefRpow (1 / 2) B
  refine ⟨Ξ, isBlockMatrix_posSemidefRpow hB_psd.isHermitian.isSymm hB_block (1 / 2), ?_⟩
  rw [(Matrix.isSymm_posSemidefRpow (1 / 2) B).eq]
  calc Ξ * Ξ = Matrix.posSemidefRpow (1 / 2 + 1 / 2) B :=
        Matrix.posSemidefRpow_mul_posSemidefRpow hB_psd (1 / 2) (1 / 2)
    _ = B := by rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
        Matrix.posSemidefRpow_one hB_psd.isHermitian]

/-- Inheritance of Archakov–Hansen block structure by the canonical identified factor: if every
`Ω k` is a block matrix and `Ξ` satisfies `colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k` and
`(subBlock Ξ k k).PosDef`, then `IsBlockMatrix ι Ξ`. -/
theorem isBlockMatrix_of_colBlock_isBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ω : κ → Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ}
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ}
    (hΩ_block : ∀ k, IsBlockMatrix ι (Ω k))
    (hgram : ∀ k, colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) : IsBlockMatrix ι Ξ := by
  rw [isBlockMatrix_iff_reindex]
  intro σ
  let e := Equiv.sigmaCongrRight σ
  refine eq_of_colBlock_mul_transpose_eq_of_posDef_subBlock ι (Ξ := Ξ.reindex e e) (Ξ' := Ξ)
    (fun k ↦ ?_) (fun k ↦ ?_) hpd
  · have hcol : colBlock (Ξ.reindex e e) k * (colBlock (Ξ.reindex e e) k)ᵀ =
        (colBlock Ξ k * (colBlock Ξ k)ᵀ).reindex e e := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.sigmaCongrRight_symm,
        Equiv.sigmaCongrRight_apply]
      exact Equiv.sum_comp (σ k).symm fun i ↦
        Ξ (Equiv.sigmaCongrRight (fun m ↦ (σ m).symm) p) ⟨k, i⟩ *
        Ξ (Equiv.sigmaCongrRight (fun m ↦ (σ m).symm) q) ⟨k, i⟩
    rw [hcol, hgram k]; exact (isBlockMatrix_iff_reindex ι (Ω k)).mp (hΩ_block k) σ
  · have hsub : subBlock (Ξ.reindex e e) k k = (subBlock Ξ k k).reindex (σ k) (σ k) := by
      ext i j; simp [subBlock_apply, e]
    rw [hsub]; exact (hpd k).submatrix (σ k).symm.injective

end BlockMatrices

/-! ### 2. Exact Trivariate Example -/

section TrivariateExample

private lemma forall_fin_three {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma matrix_ext_fin_three {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i ∈ ({0, 1, 2} : Finset (Fin 3)), ∀ j ∈ ({0, 1, 2} : Finset (Fin 3)), A i j = B i j) :
    A = B := by
  refine Matrix.ext (forall_fin_three ?_ ?_ ?_)
  · exact forall_fin_three (h 0 (by simp) 0 (by simp)) (h 0 (by simp) 1 (by simp))
      (h 0 (by simp) 2 (by simp))
  · exact forall_fin_three (h 1 (by simp) 0 (by simp)) (h 1 (by simp) 1 (by simp))
      (h 1 (by simp) 2 (by simp))
  · exact forall_fin_three (h 2 (by simp) 0 (by simp)) (h 2 (by simp) 1 (by simp))
      (h 2 (by simp) 2 (by simp))

/-- Exact $3 \times 3$ equicorrelation matrix with off-diagonal correlation `ρ`. -/
def triEquicorr (ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, ρ, ρ; ρ, 1, ρ; ρ, ρ, 1]

/-- Symmetric positive definite square root $A_{\mathrm{sym}}$ of `triEquicorr (1 / 2)` with
diagonal $2\sqrt{2}/3$ and off-diagonal $1/(3\sqrt{2})$. -/
def triAsym : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * √2 / 3, 1 / (3 * √2), 1 / (3 * √2);
     1 / (3 * √2), 2 * √2 / 3, 1 / (3 * √2);
     1 / (3 * √2), 1 / (3 * √2), 2 * √2 / 3]

/-- Asymmetric factor $A_{\mathrm{asym}}$ of `triEquicorr (1 / 2)` with a symmetric $2 \times 2$
lower-right block. -/
def triAasym : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * √2 / 3, -(1 / (3 * √2)), -(1 / (3 * √2)); 1 / √2, 1 / √2, 0; 1 / √2, 0, 1 / √2]

theorem triAsym_isSymm : triAsym.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [triAsym]

theorem triAsym_posDef : triAsym.PosDef := by
  have hH : triAsym.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      triAsym_isSymm.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  simp only [star_trivial]
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hinv : (√2)⁻¹ = √2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hs2.ne' two_ne_zero]
    ring_nf; rw [Real.sq_sqrt zero_le_two]
  have hquad : x ⬝ᵥ triAsym *ᵥ x =
      (1 / (3 * √2)) * (x 0 + x 1 + x 2) ^ 2 + (1 / √2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, triAsym, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_div, mul_inv_rev, hinv]
    ring
  rw [hquad]
  have hnorm : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
    exact hx (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])
  have h1 : 0 ≤ (1 / (3 * √2)) * (x 0 + x 1 + x 2) ^ 2 := by positivity
  have h2 : 0 < (1 / √2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity
  linarith

theorem triAsym_mul_transpose : triAsym * triAsymᵀ = triEquicorr (1 / 2) := by
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hinv : (√2)⁻¹ = √2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hs2 two_ne_zero]
    ring_nf; rw [Real.sq_sqrt zero_le_two]
  refine matrix_ext_fin_three fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, triAsym, triEquicorr,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_div, mul_inv_rev, hinv]
      ring_nf; simp only [Real.sq_sqrt zero_le_two]; norm_num

theorem triAasym_mul_transpose : triAasym * triAasymᵀ = triEquicorr (1 / 2) := by
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hinv : (√2)⁻¹ = √2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hs2 two_ne_zero]
    ring_nf; rw [Real.sq_sqrt zero_le_two]
  refine matrix_ext_fin_three fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, triAasym, triEquicorr,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_div, mul_inv_rev, hinv]
      ring_nf; simp only [Real.sq_sqrt zero_le_two]; norm_num

/-- Cluster-ordered trivariate loading matrix $\Xi$ with $c_k = (\nu_k - 2)/\nu_k$. -/
def triXi (ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s₁ := √(((ν₁ - 2) / ν₁) / 2); let s₂ := √(((ν₂ - 2) / ν₂) / 2)
  !![(4 / 3) * s₁, -(1 / 3) * s₂, -(1 / 3) * s₂; s₁, s₂, 0; s₁, 0, s₂]

/-- First cluster Gram matrix $\Omega_1 = \Xi_1 \Xi_1'$ in the trivariate example. -/
def triOmega1 (ν₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((ν₁ - 2) / ν₁) • !![8 / 9, 2 / 3, 2 / 3; 2 / 3, 1 / 2, 1 / 2; 2 / 3, 1 / 2, 1 / 2]

/-- Second cluster Gram matrix $\Omega_2 = \Xi_2 \Xi_2'$ in the trivariate example. -/
def triOmega2 (ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((ν₂ - 2) / ν₂) • !![1 / 9, -(1 / 6), -(1 / 6); -(1 / 6), 1 / 2, 0; -(1 / 6), 0, 1 / 2]

theorem triXi_mul_transpose {ν₁ ν₂ : ℝ} (hν₁ : 2 < ν₁) (hν₂ : 2 < ν₂) :
    triXi ν₁ ν₂ * (triXi ν₁ ν₂)ᵀ = triOmega1 ν₁ + triOmega2 ν₂ := by
  have hs₁ : √(((ν₁ - 2) / ν₁) / 2) ^ 2 = ((ν₁ - 2) / ν₁) / 2 := Real.sq_sqrt (by positivity)
  have hs₂ : √(((ν₂ - 2) / ν₂) / 2) ^ 2 = ((ν₂ - 2) / ν₂) / 2 := Real.sq_sqrt (by positivity)
  dsimp only [triXi]
  generalize √(((ν₁ - 2) / ν₁) / 2) = s₁ at hs₁ ⊢
  generalize √(((ν₂ - 2) / ν₂) / 2) = s₂ at hs₂ ⊢
  refine matrix_ext_fin_three fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, triOmega1, triOmega2, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring_nf; simp only [hs₁, hs₂]; ring

/-- Upper $2 \times 2$ submatrix $M_0 = \begin{pmatrix}-1/3 & -1/3 \\ 1 & 0\end{pmatrix}$ of
$\Xi_2 / \sqrt{c_2 / 2}$. -/
def triSubMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 3), -(1 / 3); 1, 0]

/-- Full $3 \times 2$ unscaled second-cluster factor $\Xi_2 / \sqrt{c_2 / 2}$. -/
def triM0 : Matrix (Fin 3) (Fin 2) ℝ := !![-(1 / 3), -(1 / 3); 1, 0; 0, 1]

/-- Gram matrix $S_0 = M_0 M_0' = \begin{pmatrix}2/9 & -1/3 \\ -1/3 & 1\end{pmatrix}$ of
`triSubMat2`. -/
def triS0 : Matrix (Fin 2) (Fin 2) ℝ := triSubMat2 * triSubMat2ᵀ

theorem triS0_eq : triS0 = !![2 / 9, -(1 / 3); -(1 / 3), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [triS0, triSubMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero',
        Matrix.cons_val_succ']
      norm_num

theorem triS0_posDef : triS0.PosDef := by
  have hsymm : triS0.IsHermitian := by
    rw [triS0_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  simp only [star_trivial]
  have hquad : x ⬝ᵥ triS0 *ᵥ x = (1 / 9) * x 0 ^ 2 + (x 0 / 3 - x 1) ^ 2 := by
    rw [triS0_eq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  by_contra hle
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0), sq_nonneg (x 0 / 3 - x 1)])
  have hx1 : x 1 = 0 := by
    have hd : x 0 / 3 - x 1 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (x 0), sq_nonneg (x 0 / 3 - x 1)])
    linarith
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])

/-- Orthogonalizer $\check{P}_{11} = M_0' S_0^{-1/2}$ of `triSubMat2`. -/
def triPcheck11 : Matrix (Fin 2) (Fin 2) ℝ := triSubMat2ᵀ * Matrix.posSemidefRpow (-1 / 2) triS0

/-- Unscaled rotated $3 \times 2$ second-cluster block $M_0 \check{P}_{11}$. -/
def triMrot : Matrix (Fin 3) (Fin 2) ℝ := triM0 * triPcheck11

theorem triPcheck11_orthogonal : triPcheck11ᵀ * triPcheck11 = 1 :=
  (orthogonalizer_posDef_of_det_ne_zero (by simp [triSubMat2, Matrix.det_fin_two])).1

theorem trace_sqrt_triS0 : (Matrix.posSemidefRpow (1 / 2) triS0).trace = √17 / 3 := by
  let R := Matrix.posSemidefRpow (1 / 2) triS0
  have hR_pd : R.PosDef := Matrix.posSemidefRpow_posDef triS0_posDef (1 / 2)
  have hR_symm : R 0 1 = R 1 0 := (congrFun (congrFun hR_pd.isHermitian.eq 0) 1).symm
  have hRR : R * R = triS0 := by
    calc R * R = Matrix.posSemidefRpow (1 / 2 + 1 / 2) triS0 :=
          Matrix.posSemidefRpow_mul_posSemidefRpow triS0_posDef.posSemidef _ _
      _ = triS0 := by rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
          Matrix.posSemidefRpow_one triS0_posDef.isHermitian]
  have hS0_det : triS0.det = 1 / 9 := by rw [triS0_eq, Matrix.det_fin_two]; norm_num
  have hS0_tr : triS0.trace = 11 / 9 := by rw [triS0_eq, Matrix.trace_fin_two]; norm_num
  have hR_det_sq : R.det ^ 2 = 1 / 9 := by rw [sq, ← Matrix.det_mul, hRR, hS0_det]
  have hR_det : R.det = 1 / 3 := by nlinarith [hR_pd.det_pos]
  have htr_id : (R * R).trace = R.trace ^ 2 - 2 * R.det := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      hR_symm]
    ring
  have hR_tr_sq : R.trace ^ 2 = 17 / 9 := by rw [hRR, hS0_tr, hR_det] at htr_id; linarith
  have hR_tr_pos : 0 < R.trace := by
    rw [Matrix.trace_fin_two]; linarith [hR_pd.diag_pos (i := 0), hR_pd.diag_pos (i := 1)]
  have hsq17 : (√17 / 3) ^ 2 = 17 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]; norm_num
  exact (sq_eq_sq₀ hR_tr_pos.le (by positivity)).mp (hR_tr_sq.trans hsq17.symm)

/-- Reordered and rotated parameter matrix $\check{\Xi} = [\Xi_2 \check{P}_{11}, \Xi_1]$ with
symmetric positive definite diagonal blocks. -/
def triXiCheck (ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s₁ := √(((ν₁ - 2) / ν₁) / 2); let s₂ := √(((ν₂ - 2) / ν₂) / 2)
  !![s₂ * triMrot 0 0, s₂ * triMrot 0 1, (4 / 3) * s₁;
     s₂ * triMrot 1 0, s₂ * triMrot 1 1, s₁;
     s₂ * triMrot 2 0, s₂ * triMrot 2 1, s₁]

theorem triXiCheck_mul_transpose {ν₁ ν₂ : ℝ} (hν₁ : 2 < ν₁) (hν₂ : 2 < ν₂) :
    triXiCheck ν₁ ν₂ * (triXiCheck ν₁ ν₂)ᵀ = triOmega1 ν₁ + triOmega2 ν₂ := by
  have hP' : triPcheck11 * triPcheck11ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2))).mp triPcheck11_orthogonal
  have hMrot : triMrot * triMrotᵀ = triM0 * triM0ᵀ := by
    calc triMrot * triMrotᵀ = triM0 * (triPcheck11 * triPcheck11ᵀ) * triM0ᵀ := by
          simp only [triMrot, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = triM0 * triM0ᵀ := by rw [hP', Matrix.mul_one]
  let f : Fin 3 → Fin 2 → ℝ := fun a b ↦ triMrot a b
  have hM_entry (i j : Fin 3) :
      f i 0 * f j 0 + f i 1 * f j 1 = (triM0 * triM0ᵀ) i j := by
    have h := congrFun (congrFun hMrot i) j
    simpa [f, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h
  let s₁ := √(((ν₁ - 2) / ν₁) / 2)
  let s₂ := √(((ν₂ - 2) / ν₂) / 2)
  have hs₁ : s₁ ^ 2 = ((ν₁ - 2) / ν₁) / 2 := Real.sq_sqrt (by positivity)
  have hs₂ : s₂ ^ 2 = ((ν₂ - 2) / ν₂) / 2 := Real.sq_sqrt (by positivity)
  have hXi : triXiCheck ν₁ ν₂ =
      !![s₂ * f 0 0, s₂ * f 0 1, (4 / 3) * s₁;
         s₂ * f 1 0, s₂ * f 1 1, s₁;
         s₂ * f 2 0, s₂ * f 2 1, s₁] := rfl
  rw [hXi]
  generalize (f : Fin 3 → Fin 2 → ℝ) = g at hM_entry ⊢
  generalize (s₁ : ℝ) = t₁ at hs₁ ⊢
  generalize (s₂ : ℝ) = t₂ at hs₂ ⊢
  refine matrix_ext_fin_three fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, triOmega1, triOmega2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hfac (a b c d : ℝ) :
          t₂ * a * (t₂ * b) + t₂ * c * (t₂ * d) = t₂ ^ 2 * (a * b + c * d) := by ring
      rw [hfac, hs₂, hM_entry]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, triM0, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring_nf; simp only [hs₁]; ring

/-- Trace comparison in the trivariate example: for all `ν₁, ν₂ > 2`, the cluster-ordered
parameter matrix `triXi ν₁ ν₂` has strictly larger trace than the reordered rotated factor
`triXiCheck ν₁ ν₂` (`(4/3)√(c₁/2) + 2√(c₂/2)` vs `√(c₁/2) + (√17/3)√(c₂/2)`). -/
theorem trace_triXi_gt_trace_triXiCheck {ν₁ ν₂ : ℝ} (hν₁ : 2 < ν₁) (hν₂ : 2 < ν₂) :
    (triXiCheck ν₁ ν₂).trace < (triXi ν₁ ν₂).trace := by
  have hrot : triSubMat2 * triPcheck11 = Matrix.posSemidefRpow (1 / 2) triS0 :=
    (orthogonalizer_posDef_of_det_ne_zero (by simp [triSubMat2, Matrix.det_fin_two])).2.1
  have h00 : triMrot 0 0 = Matrix.posSemidefRpow (1 / 2) triS0 0 0 := by
    rw [← hrot]; simp [triMrot, Matrix.mul_apply, triM0, triSubMat2, Fin.sum_univ_two]
  have h11 : triMrot 1 1 = Matrix.posSemidefRpow (1 / 2) triS0 1 1 := by
    rw [← hrot]; simp [triMrot, Matrix.mul_apply, triM0, triSubMat2, Fin.sum_univ_two]
  have htr_check : (triXiCheck ν₁ ν₂).trace =
      √(((ν₂ - 2) / ν₂) / 2) * (√17 / 3) + √(((ν₁ - 2) / ν₁) / 2) := by
    let f : Fin 3 → Fin 2 → ℝ := fun a b ↦ triMrot a b
    change (!![√(((ν₂ - 2) / ν₂) / 2) * f 0 0, √(((ν₂ - 2) / ν₂) / 2) * f 0 1,
        (4 / 3) * √(((ν₁ - 2) / ν₁) / 2);
      √(((ν₂ - 2) / ν₂) / 2) * f 1 0, √(((ν₂ - 2) / ν₂) / 2) * f 1 1,
        √(((ν₁ - 2) / ν₁) / 2);
      √(((ν₂ - 2) / ν₂) / 2) * f 2 0, √(((ν₂ - 2) / ν₂) / 2) * f 2 1,
        √(((ν₁ - 2) / ν₁) / 2)] : Matrix (Fin 3) (Fin 3) ℝ).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, f]
    rw [h00, h11, ← mul_add, show Matrix.posSemidefRpow (1 / 2) triS0 0 0 +
      Matrix.posSemidefRpow (1 / 2) triS0 1 1 = √17 / 3 by
        simpa only [Matrix.trace_fin_two] using trace_sqrt_triS0]
  have htr_xi : (triXi ν₁ ν₂).trace =
      (4 / 3) * √(((ν₁ - 2) / ν₁) / 2) + 2 * √(((ν₂ - 2) / ν₂) / 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, triXi, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hc₁_pos : 0 < √(((ν₁ - 2) / ν₁) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hc₂_pos : 0 < √(((ν₂ - 2) / ν₂) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt17 : √17 / 3 < 2 := by
    have hsq : (√17 / 3) ^ 2 < 2 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]; norm_num
    nlinarith [Real.sqrt_nonneg 17]
  rw [htr_check, htr_xi]; nlinarith

end TrivariateExample

end Papers.arxiv_2404_00864
