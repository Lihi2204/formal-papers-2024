module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_03964.Defs
public import Papers.arxiv_2402_03964.DesignBounds

/-!
# Hadamard-on-Blocks Basis Construction, Parameter Asymptotics, and General RBD Construction

Formalizes the Hadamard-on-blocks orthonormal basis construction from parallel classes and uniform
RBDs, the algebraic and asymptotic analysis of $\beta = \mu \sqrt{(q + f) / (q - e)}$, complex and
real $\beta$-AMUB / APMUB / APRMUB / MUB families from RBDs, and the swapped $k = q + 1, s = q,
\mu = 2$ comparison (`arXiv:2402.03964v1`, Section 4.2) under standard Lean axioms.

## Main declarations

- `basisOfParallelClass`, `realBasisOfParallelClass`, `basisFamilyOfRBD`, `realBasisFamilyOfRBD`,
  `isComplexWeighingMatrix_basisOfParallelClass`, `areMutuallyUnbiasedBases_basisOfParallelClass`.
- `amubBeta`, `amubBeta_div_sqrt_eq`, `d_cast_eq_sq_add`, `amubBeta_eq_hyp`, `amubBeta_sandwich`,
  `amubBeta_le_iff_add_le_sqrt`, `amubBeta_le_iff_linear_q`, `amubBeta_sub_isBigO_inv_sqrt_d`.
- `exists_betaAMUBFamily_of_rbd`, `exists_apmubFamily_of_rbd`, `exists_realBetaAMUBFamily_of_rbd`,
  `exists_aprmubFamily_of_rbd`, `swapped_mu_two_beta_bounds`, `swapped_mu_two_beta_sub_isBigO`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v1`), Section 4.2:
  - Hadamard-on-blocks bases (lines 491–498, 519–524, 748–754): `basisOfParallelClass`,
    `realBasisOfParallelClass`, `basisFamilyOfRBD`, `realBasisFamilyOfRBD`.
  - Equations ,  (lines 504–518): `amubBeta`, `amubBeta_eq_hyp`,
    `amubBeta_le_iff_add_le_sqrt`, `amubBeta_sandwich`, `amubBeta_sub_isBigO_inv_sqrt_d`.
  - Theorem 1 (, lines 499–524) & $\mu = 2$ remark (lines 530–531):
    `exists_betaAMUBFamily_of_rbd`, `exists_apmubFamily_of_rbd`, `exists_aprmubFamily_of_rbd`,
    `two_le_mu_of_swapped_rbd`, `swapped_mu_two_beta_bounds`, `swapped_mu_two_beta_sub_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix BlockDesign
open scoped Matrix Asymptotics

/-! ### 1. Explicit Hadamard-on-Blocks Orthonormal Basis Construction -/

private lemma isHadamard_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) : (H.map Complex.ofReal).IsHadamard := by
  have hconj : (H.map Complex.ofReal)ᴴ = Hᴴ.map Complex.ofReal := by ext i j; simp
  have hmul (A B : Matrix n n ℝ) :
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · have hmem := Unitary.mem_iff.mp (hH.apply_mem i j)
    rw [Unitary.mem_iff]
    exact ⟨by simpa [← Complex.ofReal_mul] using congrArg Complex.ofReal hmem.1,
      by simpa [← Complex.ofReal_mul] using congrArg Complex.ofReal hmem.2⟩
  · rw [hconj, hmul, hH.mul_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]
  · rw [hconj, hmul, hH.conjTranspose_mul]; ext i j; by_cases hij : i = j <;> simp [hij]
private lemma conjTranspose_mul_map_ofReal {n : Type*} [Fintype n] (R : Matrix n n ℝ) :
    (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal = (Rᵀ * R).map Complex.ofReal := by
  ext a b; simp [Matrix.mul_apply]
private noncomputable def blockFinEquiv {X : Type*} {k : ℕ} {C : Finset (Finset X)}
    (hk : ∀ b ∈ C, #b = k) (b : C) : b.1 ≃ Fin k :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe b.1).trans (hk b.1 b.2))
private noncomputable def parallelClassEquiv {X : Type*} {k : ℕ} {C : Finset (Finset X)}
    (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k) : C × Fin k ≃ X :=
  Equiv.ofBijective (fun p ↦ ((blockFinEquiv hk p.1).symm p.2).1)
    ⟨fun ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hEq ↦ by
      dsimp only at hEq
      have hmem₁ : ((blockFinEquiv hk b₂).symm u₂).1 ∈ b₁.1 := by
        rw [← hEq]; exact ((blockFinEquiv hk b₁).symm u₁).2
      have hb : b₁ = b₂ := Subtype.ext (hC.eq_of_mem b₁.2 b₂.2 hmem₁
        ((blockFinEquiv hk b₂).symm u₂).2)
      subst hb; exact Prod.ext rfl ((blockFinEquiv hk b₁).symm.injective (Subtype.ext hEq)),
     fun x ↦ let ⟨b, hb, hx⟩ := hC.2.2 x; ⟨(⟨b, hb⟩, blockFinEquiv hk ⟨b, hb⟩ ⟨x, hx⟩), by simp⟩⟩
private lemma fst_parallelClassEquiv_symm_eq_iff {X : Type*} {k : ℕ} {C : Finset (Finset X)}
    (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k) (b : C) (x : X) :
    ((parallelClassEquiv hC hk).symm x).1 = b ↔ x ∈ b.1 := by
  have hmem : parallelClassEquiv hC hk ((parallelClassEquiv hC hk).symm x) ∈
      ((parallelClassEquiv hC hk).symm x).1.1 := ((blockFinEquiv hk _).symm _).2
  rw [Equiv.apply_symm_apply] at hmem
  exact ⟨fun hEq ↦ hEq ▸ hmem,
    fun hx ↦ Subtype.ext (hC.eq_of_mem ((parallelClassEquiv hC hk).symm x).1.2 b.2 hmem hx)⟩

section ParallelClassDefs
variable {ι X : Type*} [DecidableEq X] {k s μ : ℕ} {C : Finset (Finset X)}
  {P : ι → Finset (Finset X)}

/-- Complex `X × X` matrix placing `((Real.sqrt k : ℂ)⁻¹) • H` on each `k`-block `b ∈ C`. -/
noncomputable def basisOfParallelClass (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k)
    (H : Matrix (Fin k) (Fin k) ℂ) : Matrix X X ℂ :=
  (Matrix.of fun p q : C × Fin k ↦
    if p.1 = q.1 then ((Real.sqrt k : ℂ)⁻¹) * H p.2 q.2 else 0).reindex
    (parallelClassEquiv hC hk) (parallelClassEquiv hC hk)

/-- Real `X × X` matrix placing `(Real.sqrt k)⁻¹ • H` on each `k`-block `b ∈ C`. -/
noncomputable def realBasisOfParallelClass (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k)
    (H : Matrix (Fin k) (Fin k) ℝ) : Matrix X X ℝ :=
  (Matrix.of fun p q : C × Fin k ↦
    if p.1 = q.1 then (Real.sqrt k)⁻¹ * H p.2 q.2 else 0).reindex
    (parallelClassEquiv hC hk) (parallelClassEquiv hC hk)

@[simp] lemma map_ofReal_realBasisOfParallelClass (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k)
    (H : Matrix (Fin k) (Fin k) ℝ) : (realBasisOfParallelClass hC hk H).map Complex.ofReal =
      basisOfParallelClass hC hk (H.map Complex.ofReal) := by
  ext i j; simp only [realBasisOfParallelClass, basisOfParallelClass, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]; split_ifs <;> simp
private lemma basisOfParallelClass_eq_zero_of_notMem (hC : IsParallelClass C)
    (hk : ∀ b ∈ C, #b = k) (H : Matrix (Fin k) (Fin k) ℂ) (i x : X)
    (hx : x ∉ ((parallelClassEquiv hC hk).symm i).1.1) :
    basisOfParallelClass hC hk H i x = 0 := by
  rw [basisOfParallelClass, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have hne : ((parallelClassEquiv hC hk).symm i).1 ≠ ((parallelClassEquiv hC hk).symm x).1 :=
    fun hEq ↦ hx ((fst_parallelClassEquiv_symm_eq_iff hC hk _ x).mp hEq.symm)
  simp [hne]
private lemma norm_basisOfParallelClass_of_mem (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k)
    {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHadamard) (i x : X)
    (hx : x ∈ ((parallelClassEquiv hC hk).symm i).1.1) :
    ‖basisOfParallelClass hC hk H i x‖ = 1 / Real.sqrt k := by
  rw [basisOfParallelClass, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  simp only [((fst_parallelClassEquiv_symm_eq_iff hC hk _ x).mpr hx).symm, ↓reduceIte]
  let u := ((parallelClassEquiv hC hk).symm i).2; let v := ((parallelClassEquiv hC hk).symm x).2
  have h1 : ‖star (H u v) * H u v‖ = ‖(1 : ℂ)‖ :=
    congrArg norm (Unitary.mem_iff.mp (hH.apply_mem u v)).1
  rw [norm_mul, norm_star, norm_one] at h1
  have hnorm1 : ‖H u v‖ = 1 := by nlinarith [norm_nonneg (H u v)]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg k), hnorm1,
    mul_one, one_div]

/-- Indexed family of complex `X × X` matrices constructed from `IsUniformRBD k s μ P` and `H`. -/
noncomputable def basisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℂ) : ι → Matrix X X ℂ :=
  fun l ↦ basisOfParallelClass (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb) (H l)
@[simp, grind =] lemma basisFamilyOfRBD_apply (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℂ) (l : ι) : basisFamilyOfRBD hP H l =
      basisOfParallelClass (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb) (H l) := by rfl

/-- Indexed family of real `X × X` matrices constructed from `IsUniformRBD k s μ P` and `H`. -/
noncomputable def realBasisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℝ) : ι → Matrix X X ℝ :=
  fun l ↦ realBasisOfParallelClass (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb) (H l)
@[simp, grind =] lemma realBasisFamilyOfRBD_apply (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℝ) (l : ι) : realBasisFamilyOfRBD hP H l =
      realBasisOfParallelClass (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb) (H l) := by rfl
lemma map_ofReal_realBasisFamilyOfRBD_apply (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℝ) (l : ι) : (realBasisFamilyOfRBD hP H l).map Complex.ofReal =
      basisFamilyOfRBD hP (fun m ↦ (H m).map Complex.ofReal) l := by simp
end ParallelClassDefs

section ParallelClassProps
variable {ι X : Type*} [Fintype X] [DecidableEq X] {k k₁ k₂ s μ : ℕ}
  {C C₁ C₂ : Finset (Finset X)} {P : ι → Finset (Finset X)}

/-- For `H.IsHadamard` (`0 < k`), `basisOfParallelClass hC hk H` is a weighing matrix of weight `k`.
-/
theorem isComplexWeighingMatrix_basisOfParallelClass (hC : IsParallelClass C)
    (hk : ∀ b ∈ C, #b = k) {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHadamard) (hk_pos : 0 < k) :
    IsComplexWeighingMatrix (k : ℝ) (basisOfParallelClass hC hk H) := by
  let W : Matrix (Fin k) (Fin k) ℂ := ((Real.sqrt k : ℂ)⁻¹) • H
  have hW : IsComplexWeighingMatrix (k : ℝ) W := by
    simpa [W, Fintype.card_fin] using
      isComplexWeighingMatrix_of_isHadamard hH (by simpa [Fintype.card_fin] using hk_pos)
  rw [isComplexWeighingMatrix_iff_norm]; refine ⟨hW.pos, ?_, fun i x ↦ ?_⟩
  · let B : Matrix (C × Fin k) (C × Fin k) ℂ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then W p.2 q.2 else 0
    have hBB : Bᴴ * B = 1 := by
      ext ⟨b₁, u₁⟩ ⟨b₂, u₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hs (b : C) : (∑ u : Fin k, Bᴴ (b₁, u₁) (b, u) * B (b, u) (b₂, u₂)) =
          if b = b₁ ∧ b₁ = b₂ then (Wᴴ * W) u₁ u₂ else 0 := by
        by_cases hb₁ : b = b₁
        · subst hb₁; by_cases hb₂ : b = b₂
          · subst hb₂; simp [B, Matrix.mul_apply]
          · simp [B, hb₂]
        · simp [B, hb₁]
      rw [Finset.sum_congr rfl fun b _ ↦ hs b]
      by_cases hb : b₁ = b₂ <;> simp [hb, hW.conjTranspose_mul, Matrix.one_apply]
    ext i j; let e := parallelClassEquiv hC hk
    have hmul : ((basisOfParallelClass hC hk H)ᴴ * basisOfParallelClass hC hk H) i j =
        (Bᴴ * B) (e.symm i) (e.symm j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e.symm fun p ↦ star (B p (e.symm i)) * B p (e.symm j)
    rw [hmul, hBB]; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  · by_cases hx : x ∈ ((parallelClassEquiv hC hk).symm i).1.1
    · exact Or.inr (norm_basisOfParallelClass_of_mem hC hk hH i x hx)
    · exact Or.inl (basisOfParallelClass_eq_zero_of_notMem hC hk H i x hx)

/-- Every `basisOfParallelClass hC hk H` (`0 < k`) is a complex orthonormal basis matrix. -/
theorem isComplexOrthonormalBasis_basisOfParallelClass (hC : IsParallelClass C)
    (hk : ∀ b ∈ C, #b = k) {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHadamard) (hk_pos : 0 < k) :
    IsComplexOrthonormalBasis (basisOfParallelClass hC hk H) :=
  (isComplexWeighingMatrix_basisOfParallelClass hC hk hH hk_pos).isComplexOrthonormalBasis

/-- Real counterpart of `isComplexWeighingMatrix_basisOfParallelClass`. -/
theorem isRealWeighingMatrix_realBasisOfParallelClass (hC : IsParallelClass C)
    (hk : ∀ b ∈ C, #b = k) {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHadamard) (hk_pos : 0 < k) :
    IsRealWeighingMatrix (k : ℝ) (realBasisOfParallelClass hC hk H) := by
  have hCw : IsComplexWeighingMatrix (k : ℝ)
      ((realBasisOfParallelClass hC hk H).map Complex.ofReal) := by
    rw [map_ofReal_realBasisOfParallelClass]
    exact isComplexWeighingMatrix_basisOfParallelClass hC hk (isHadamard_map_ofReal hH) hk_pos
  rw [isRealWeighingMatrix_iff_abs]; refine ⟨hCw.pos, ?_, fun i j ↦ ?_⟩
  · ext a b; have h1 := Matrix.ext_iff.mpr hCw.conjTranspose_mul a b
    rw [conjTranspose_mul_map_ofReal, Matrix.map_apply] at h1
    by_cases hab : a = b
    · subst hab; exact Complex.ofReal_injective (by simpa using h1)
    · exact Complex.ofReal_injective (by simpa [Matrix.one_apply_ne hab] using h1)
  · exact (hCw.entry_eq_zero_or_norm_eq i j).imp
      (fun h0 ↦ Complex.ofReal_eq_zero.mp (by simpa [Matrix.map_apply] using h0))
      (fun hn ↦ by simpa [Matrix.map_apply, Complex.norm_real] using hn)

/-- Row sparsity `1 - (k : ℝ) / (Fintype.card X : ℝ)` of `basisOfParallelClass hC hk H`. -/
theorem vectorSparsity_basisOfParallelClass (hC : IsParallelClass C) (hk : ∀ b ∈ C, #b = k)
    {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHadamard) (hk_pos : 0 < k) (hX : 0 < Fintype.card X)
    (i : X) :
    vectorSparsity (basisOfParallelClass hC hk H i) = 1 - (k : ℝ) / (Fintype.card X : ℝ) :=
  vectorSparsity_eq_one_sub_div (by exact_mod_cast
    (isComplexWeighingMatrix_basisOfParallelClass hC hk hH hk_pos).card_row_support_eq i) hX

private lemma rowInner_parallelClass_props (hC₁ : IsParallelClass C₁) (hk₁ : ∀ b ∈ C₁, #b = k₁)
    (hC₂ : IsParallelClass C₂) (hk₂ : ∀ b ∈ C₂, #b = k₂)
    {H₁ : Matrix (Fin k₁) (Fin k₁) ℂ} (hH₁ : H₁.IsHadamard)
    {H₂ : Matrix (Fin k₂) (Fin k₂) ℂ} (hH₂ : H₂.IsHadamard) (i j : X) :
    let b₁ := ((parallelClassEquiv hC₁ hk₁).symm i).1.1
    let b₂ := ((parallelClassEquiv hC₂ hk₂).symm j).1.1
    ‖complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i) (basisOfParallelClass hC₂ hk₂ H₂ j)‖ ≤
      (#(b₁ ∩ b₂) : ℝ) / (Real.sqrt k₁ * Real.sqrt k₂) ∧
    (#(b₁ ∩ b₂) = 0 → complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i)
      (basisOfParallelClass hC₂ hk₂ H₂ j) = 0) ∧
    (#(b₁ ∩ b₂) = 1 → ‖complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i)
      (basisOfParallelClass hC₂ hk₂ H₂ j)‖ = 1 / (Real.sqrt k₁ * Real.sqrt k₂)) := by
  intro b₁ b₂
  have hsum : complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i)
      (basisOfParallelClass hC₂ hk₂ H₂ j) = ∑ x ∈ b₁ ∩ b₂,
        star (basisOfParallelClass hC₁ hk₁ H₁ i x) * basisOfParallelClass hC₂ hk₂ H₂ j x := by
    rw [complexRowInner_apply]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rcases not_and_or.mp (Finset.mem_inter.not.mp hx) with hx₁ | hx₂
    · rw [basisOfParallelClass_eq_zero_of_notMem hC₁ hk₁ H₁ i x hx₁, star_zero, zero_mul]
    · rw [basisOfParallelClass_eq_zero_of_notMem hC₂ hk₂ H₂ j x hx₂, mul_zero]
  have hterm (x : X) (hx : x ∈ b₁ ∩ b₂) :
      ‖star (basisOfParallelClass hC₁ hk₁ H₁ i x) * basisOfParallelClass hC₂ hk₂ H₂ j x‖ =
        1 / (Real.sqrt k₁ * Real.sqrt k₂) := by
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rw [norm_mul, norm_star, norm_basisOfParallelClass_of_mem hC₁ hk₁ hH₁ i x hx₁,
      norm_basisOfParallelClass_of_mem hC₂ hk₂ hH₂ j x hx₂, one_div_mul_one_div]
  refine ⟨?_, fun h0 ↦ by rw [hsum, Finset.card_eq_zero.mp h0, Finset.sum_empty], fun h1 ↦ ?_⟩
  · rw [hsum]; refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    rw [hsum, hx₀, Finset.sum_singleton]; exact hterm x₀ (hx₀ ▸ Finset.mem_singleton_self x₀)

/-- Cross-class row inner product bound and `#(b₁ ∩ b₂) ∈ {0, 1}` exactness on parallel classes. -/
theorem exists_blocks_complexRowInner_basisOfParallelClass (hC₁ : IsParallelClass C₁)
    (hk₁ : ∀ b ∈ C₁, #b = k₁) (hC₂ : IsParallelClass C₂) (hk₂ : ∀ b ∈ C₂, #b = k₂)
    {H₁ : Matrix (Fin k₁) (Fin k₁) ℂ} (hH₁ : H₁.IsHadamard)
    {H₂ : Matrix (Fin k₂) (Fin k₂) ℂ} (hH₂ : H₂.IsHadamard) (i j : X) :
    ∃ b₁ ∈ C₁, ∃ b₂ ∈ C₂,
      ‖complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i) (basisOfParallelClass hC₂ hk₂ H₂ j)‖ ≤
        (#(b₁ ∩ b₂) : ℝ) / (Real.sqrt k₁ * Real.sqrt k₂) ∧
      (#(b₁ ∩ b₂) = 0 → complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i)
        (basisOfParallelClass hC₂ hk₂ H₂ j) = 0) ∧
      (#(b₁ ∩ b₂) = 1 → ‖complexRowInner (basisOfParallelClass hC₁ hk₁ H₁ i)
        (basisOfParallelClass hC₂ hk₂ H₂ j)‖ = 1 / (Real.sqrt k₁ * Real.sqrt k₂)) :=
  ⟨_, ((parallelClassEquiv hC₁ hk₁).symm i).1.2, _, ((parallelClassEquiv hC₂ hk₂).symm j).1.2,
    rowInner_parallelClass_props hC₁ hk₁ hC₂ hk₂ hH₁ hH₂ i j⟩

/-- Two Hadamard-on-blocks bases on `X` (`Fintype.card X = k₁ * k₂`) are mutually unbiased when
every block of `C₁` meets every block of `C₂` in `1` point. -/
theorem areMutuallyUnbiasedBases_basisOfParallelClass (hC₁ : IsParallelClass C₁)
    (hk₁ : ∀ b ∈ C₁, #b = k₁) (hC₂ : IsParallelClass C₂) (hk₂ : ∀ b ∈ C₂, #b = k₂)
    {H₁ : Matrix (Fin k₁) (Fin k₁) ℂ} (hH₁ : H₁.IsHadamard) (hk₁_pos : 0 < k₁)
    {H₂ : Matrix (Fin k₂) (Fin k₂) ℂ} (hH₂ : H₂.IsHadamard) (hk₂_pos : 0 < k₂)
    (hcard : Fintype.card X = k₁ * k₂) (hinter : ∀ b₁ ∈ C₁, ∀ b₂ ∈ C₂, #(b₁ ∩ b₂) = 1) :
    AreMutuallyUnbiasedBases (basisOfParallelClass hC₁ hk₁ H₁)
      (basisOfParallelClass hC₂ hk₂ H₂) := by
  refine areMutuallyUnbiasedBases_iff.mpr
    ⟨isComplexOrthonormalBasis_basisOfParallelClass hC₁ hk₁ hH₁ hk₁_pos,
     isComplexOrthonormalBasis_basisOfParallelClass hC₂ hk₂ hH₂ hk₂_pos, fun i j ↦ ?_⟩
  have h1 := (rowInner_parallelClass_props hC₁ hk₁ hC₂ hk₂ hH₁ hH₂ i j).2.2
    (hinter _ ((parallelClassEquiv hC₁ hk₁).symm i).1.2 _ ((parallelClassEquiv hC₂ hk₂).symm j).1.2)
  rw [h1, hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg k₁)]

/-- Real counterpart of `areMutuallyUnbiasedBases_basisOfParallelClass`. -/
theorem areRealMutuallyUnbiasedBases_realBasisOfParallelClass (hC₁ : IsParallelClass C₁)
    (hk₁ : ∀ b ∈ C₁, #b = k₁) (hC₂ : IsParallelClass C₂) (hk₂ : ∀ b ∈ C₂, #b = k₂)
    {H₁ : Matrix (Fin k₁) (Fin k₁) ℝ} (hH₁ : H₁.IsHadamard) (hk₁_pos : 0 < k₁)
    {H₂ : Matrix (Fin k₂) (Fin k₂) ℝ} (hH₂ : H₂.IsHadamard) (hk₂_pos : 0 < k₂)
    (hcard : Fintype.card X = k₁ * k₂) (hinter : ∀ b₁ ∈ C₁, ∀ b₂ ∈ C₂, #(b₁ ∩ b₂) = 1) :
    AreRealMutuallyUnbiasedBases (realBasisOfParallelClass hC₁ hk₁ H₁)
      (realBasisOfParallelClass hC₂ hk₂ H₂) := by
  have hC := (areMutuallyUnbiasedBases_iff.mp (areMutuallyUnbiasedBases_basisOfParallelClass
    hC₁ hk₁ hC₂ hk₂ (isHadamard_map_ofReal hH₁) hk₁_pos (isHadamard_map_ofReal hH₂) hk₂_pos
    hcard hinter)).2.2
  refine areRealMutuallyUnbiasedBases_iff.mpr
    ⟨(isRealWeighingMatrix_realBasisOfParallelClass hC₁ hk₁ hH₁ hk₁_pos).isRealOrthonormalBasis,
     (isRealWeighingMatrix_realBasisOfParallelClass hC₂ hk₂ hH₂ hk₂_pos).isRealOrthonormalBasis,
     fun i j ↦ ?_⟩
  rw [← norm_complexRowInner_map_ofReal, map_ofReal_realBasisOfParallelClass,
    map_ofReal_realBasisOfParallelClass]; exact hC i j

lemma isComplexWeighingMatrix_basisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    {H : ι → Matrix (Fin k) (Fin k) ℂ} (hH : ∀ l, (H l).IsHadamard) (hk_pos : 0 < k) (l : ι) :
    IsComplexWeighingMatrix (k : ℝ) (basisFamilyOfRBD hP H l) :=
  isComplexWeighingMatrix_basisOfParallelClass (hP.isParallelClass l)
    (fun _ hb ↦ hP.card_block hb) (hH l) hk_pos

lemma isRealWeighingMatrix_realBasisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    {H : ι → Matrix (Fin k) (Fin k) ℝ} (hH : ∀ l, (H l).IsHadamard) (hk_pos : 0 < k) (l : ι) :
    IsRealWeighingMatrix (k : ℝ) (realBasisFamilyOfRBD hP H l) :=
  isRealWeighingMatrix_realBasisOfParallelClass (hP.isParallelClass l)
    (fun _ hb ↦ hP.card_block hb) (hH l) hk_pos

/-- For `0 < k` and `0 < s`, `basisFamilyOfRBD hP H` has uniform sparsity `1 - 1 / (s : ℝ)`. -/
theorem hasBasisSparsity_basisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    {H : ι → Matrix (Fin k) (Fin k) ℂ} (hH : ∀ l, (H l).IsHadamard) (hk_pos : 0 < k)
    (hs_pos : 0 < s) : HasBasisSparsity (1 - 1 / (s : ℝ)) (basisFamilyOfRBD hP H) := by
  rw [hasBasisSparsity_iff]; intro l i; have hcard := hP.card_ground_eq l
  rw [basisFamilyOfRBD_apply, vectorSparsity_basisOfParallelClass _ _ (hH l) hk_pos
    (hcard ▸ Nat.mul_pos hk_pos hs_pos) i, hcard, Nat.cast_mul, ← mul_one (k : ℝ), mul_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk_pos.ne'), one_mul]

/-- Real counterpart of `hasBasisSparsity_basisFamilyOfRBD`. -/
theorem hasBasisSparsity_realBasisFamilyOfRBD (hP : IsUniformRBD k s μ P)
    {H : ι → Matrix (Fin k) (Fin k) ℝ} (hH : ∀ l, (H l).IsHadamard) (hk_pos : 0 < k)
    (hs_pos : 0 < s) : HasBasisSparsity (1 - 1 / (s : ℝ)) (realBasisFamilyOfRBD hP H) := by
  have hC := hasBasisSparsity_iff.mp
    (hasBasisSparsity_basisFamilyOfRBD hP (fun m ↦ isHadamard_map_ofReal (hH m)) hk_pos hs_pos)
  rw [hasBasisSparsity_iff]; intro l i; rw [← vectorSparsity_ofReal]
  change vectorSparsity (((realBasisFamilyOfRBD hP H l).map Complex.ofReal) i) = _
  rw [map_ofReal_realBasisFamilyOfRBD_apply]; exact hC l i
end ParallelClassProps

/-! ### 2. Parameter Identities and Asymptotics for $\beta = \mu \sqrt{(q + f) / (q - e)}$ -/

/-- Approximate mutual unbiasedness parameter $\beta = \mu \sqrt{(q + f) / (q - e)}$. -/
noncomputable def amubBeta (μ q e f : ℕ) : ℝ :=
  (μ : ℝ) * Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ))

lemma amubBeta_def (μ q e f : ℕ) :
    amubBeta μ q e f = (μ : ℝ) * Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ)) := by rfl

@[simp] lemma amubBeta_zero_zero {q : ℕ} (hq : 0 < q) (μ : ℕ) : amubBeta μ q 0 0 = (μ : ℝ) := by
  simp [amubBeta_def, div_self (Nat.cast_ne_zero (R := ℝ).mpr hq.ne')]

/-- Normalized cross-inner-product identity `amubBeta μ q e f / Real.sqrt d = μ / (q - e)`. -/
theorem amubBeta_div_sqrt_eq {μ q e f d : ℕ} (heq : e < q) (hd : d = (q - e) * (q + f)) :
    amubBeta μ q e f / Real.sqrt d = (μ : ℝ) / ((q - e : ℕ) : ℝ) := by
  have hqe : (0 : ℝ) < ((q - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqf : (0 : ℝ) < ((q + f : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [amubBeta_def, hd, Nat.cast_mul, Real.sqrt_mul hqe.le, Real.sqrt_div hqf.le]
  field_simp [(Real.sqrt_pos.mpr hqe).ne', (Real.sqrt_pos.mpr hqf).ne', hqe.ne']
  rw [Real.sq_sqrt hqe.le]

/-- Quadratic expansion `(d : ℝ) = q^2 + (f - e) * q - e * f` for `d = (q - e) * (q + f)`. -/
theorem d_cast_eq_sq_add {q e f d : ℕ} (heq : e ≤ q) (hd : d = (q - e) * (q + f)) :
    (d : ℝ) = (q : ℝ) ^ 2 + ((f : ℝ) - (e : ℝ)) * (q : ℝ) - (e : ℝ) * (f : ℝ) := by
  rw [hd, Nat.cast_mul, Nat.cast_sub heq, Nat.cast_add]; ring

/-- Exact identity `amubBeta μ q e f = μ * (Real.sqrt (1 + x^2) + x)` (`x = (e + f) / (2 * √d)`). -/
theorem amubBeta_eq_hyp {μ q e f d : ℕ} (heq : e < q) (hd : d = (q - e) * (q + f)) :
    let x : ℝ := ((e + f : ℕ) : ℝ) / (2 * Real.sqrt d)
    amubBeta μ q e f = (μ : ℝ) * (Real.sqrt (1 + x ^ 2) + x) := by
  intro x; have hqe : (0 : ℝ) < ((q - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqf : (0 : ℝ) < ((q + f : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by rw [hd, Nat.cast_mul]; exact mul_pos hqe hqf
  have hx_sq : 1 + x ^ 2 = ((2 * (q : ℝ) + (f : ℝ) - (e : ℝ)) / (2 * Real.sqrt d)) ^ 2 := by
    dsimp [x]; rw [Nat.cast_add, div_pow, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [(by positivity : (2 : ℝ) ^ 2 * (d : ℝ) ≠ 0)]
    rw [hd, Nat.cast_mul, Nat.cast_sub heq.le, Nat.cast_add]; ring
  have hnum_nn : 0 ≤ (2 * (q : ℝ) + (f : ℝ) - (e : ℝ)) / (2 * Real.sqrt d) :=
    div_nonneg (by linarith [Nat.cast_lt (α := ℝ).mpr heq, Nat.cast_nonneg (α := ℝ) f])
      (by positivity)
  have hsum : Real.sqrt (1 + x ^ 2) + x = ((q + f : ℕ) : ℝ) / Real.sqrt d := by
    rw [hx_sq, Real.sqrt_sq hnum_nn]; dsimp [x]; rw [Nat.cast_add, Nat.cast_add]
    field_simp [(by positivity : 2 * Real.sqrt d ≠ 0)]; ring
  rw [hsum, amubBeta_def]; congr 1
  rw [hd, Nat.cast_mul, Real.sqrt_mul hqe.le, Real.sqrt_div hqf.le]
  field_simp [(Real.sqrt_pos.mpr hqe).ne', (Real.sqrt_pos.mpr hqf).ne']; exact Real.sq_sqrt hqf.le

/-- Equivalence between `amubBeta μ q e f ≤ c` and `(e + f) ≤ ((c^2 - μ^2) / (μ * c)) * √d`. -/
theorem amubBeta_le_iff_add_le_sqrt {μ q e f d : ℕ} {c : ℝ} (hμ : 0 < μ) (hc_pos : 0 < c)
    (heq : e < q) (hd : d = (q - e) * (q + f)) :
    amubBeta μ q e f ≤ c ↔
      ((e + f : ℕ) : ℝ) ≤ ((c ^ 2 - (μ : ℝ) ^ 2) / ((μ : ℝ) * c)) * Real.sqrt d := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hqe : (0 : ℝ) < ((q - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqf : (0 : ℝ) < ((q + f : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by rw [hd, Nat.cast_mul]; positivity)
  let x : ℝ := ((e + f : ℕ) : ℝ) / (2 * Real.sqrt d); have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  rw [show amubBeta μ q e f = (μ : ℝ) * (Real.sqrt (1 + x ^ 2) + x) from amubBeta_eq_hyp heq hd]
  let r : ℝ := c / (μ : ℝ); have hr_pos : 0 < r := div_pos hc_pos hμ_pos
  have hc_eq : c = (μ : ℝ) * r := by dsimp [r]; field_simp [hμ_pos.ne']
  have hx_iff : ((e + f : ℕ) : ℝ) ≤ ((c ^ 2 - (μ : ℝ) ^ 2) / ((μ : ℝ) * c)) * Real.sqrt d ↔
      2 * r * x ≤ r ^ 2 - 1 := by
    have hcoeff : (c ^ 2 - (μ : ℝ) ^ 2) / ((μ : ℝ) * c) = (r ^ 2 - 1) / r := by
      rw [hc_eq]; field_simp [hμ_pos.ne', hr_pos.ne']
    rw [hcoeff, ← div_le_iff₀ hsqrt_d, le_div_iff₀ hr_pos,
      show ((e + f : ℕ) : ℝ) / Real.sqrt d * r = 2 * r * x by dsimp [x]; field_simp [hsqrt_d.ne']]
  rw [hx_iff, hc_eq, mul_le_mul_iff_right₀ hμ_pos]; constructor <;> intro hle
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : Real.sqrt (1 + x ^ 2) ≤ r - x) 2
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  · have : Real.sqrt (1 + x ^ 2) ≤ r - x := by
      rw [← Real.sqrt_sq (by nlinarith : 0 ≤ r - x)]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- Linear reformulation `amubBeta μ q e f ≤ c ↔ c^2 * e + μ^2 * f ≤ (c^2 - μ^2) * q`. -/
theorem amubBeta_le_iff_linear_q {μ q e f : ℕ} {c : ℝ} (hc : 0 ≤ c) (heq : e < q) :
    amubBeta μ q e f ≤ c ↔
      c ^ 2 * (e : ℝ) + (μ : ℝ) ^ 2 * (f : ℝ) ≤ (c ^ 2 - (μ : ℝ) ^ 2) * (q : ℝ) := by
  have hqe : (0 : ℝ) < ((q - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sq_le_sq₀ (by rw [amubBeta_def]; positivity) hc, amubBeta_def, mul_pow,
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hqe.le), mul_div_assoc', div_le_iff₀ hqe,
    Nat.cast_add, Nat.cast_sub heq.le]
  constructor <;> intro h <;> linarith

/-- Sandwich `μ * (1 + x) ≤ amubBeta μ q e f ≤ μ * (1 + x + x^2 / 2)` (`x = (e + f) / (2 * √d)`). -/
theorem amubBeta_sandwich {μ q e f d : ℕ} (heq : e < q) (hd : d = (q - e) * (q + f)) :
    let x : ℝ := ((e + f : ℕ) : ℝ) / (2 * Real.sqrt d)
    (μ : ℝ) * (1 + x) ≤ amubBeta μ q e f ∧
      amubBeta μ q e f ≤ (μ : ℝ) * (1 + x + x ^ 2 / 2) := by
  intro x; rw [amubBeta_eq_hyp heq hd]; have hμ : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
  have hlow : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have hhigh : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + x ^ 2 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x ^ 2)])
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hμ, mul_le_mul_of_nonneg_left (by linarith) hμ⟩

/-- Asymptotic expansion `amubBeta μ q e f - μ = O(1 / Real.sqrt ((q - e) * (q + f)))` as `q → ∞`.
-/
theorem amubBeta_sub_isBigO_inv_sqrt_d (μ e f : ℕ) :
    (fun q : ℕ ↦ amubBeta μ q e f - (μ : ℝ)) =O[Filter.atTop]
      (fun q : ℕ ↦ 1 / Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((μ : ℝ) * ((e + f : ℕ) : ℝ))
    (Filter.eventually_atTop.mpr ⟨e + (e + f) ^ 2 + 1, fun q hq ↦ ?_⟩)
  have heq : e < q := by omega
  let d : ℕ := (q - e) * (q + f)
  have hd_ge : (e + f) ^ 2 + 1 ≤ d :=
    (Nat.mul_one ((e + f) ^ 2 + 1)).symm.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsand := amubBeta_sandwich (μ := μ) heq (rfl : d = (q - e) * (q + f))
  let x : ℝ := ((e + f : ℕ) : ℝ) / (2 * Real.sqrt d); have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  rw [Real.norm_of_nonneg (by nlinarith [hsand.1, Nat.cast_nonneg (α := ℝ) μ]),
    Real.norm_of_nonneg (by positivity)]
  have hx_le : x ≤ 1 := by
    dsimp [x]; rw [div_le_one (by positivity)]
    have : ((e + f : ℕ) : ℝ) ≤ Real.sqrt d := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (e + f))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (e + f) ^ 2 ≤ d))
    linarith
  have h2x : 2 * x = ((e + f : ℕ) : ℝ) * (1 / Real.sqrt d) := by
    dsimp [x]; field_simp [hsqrt_pos.ne']
  calc amubBeta μ q e f - (μ : ℝ) ≤ (μ : ℝ) * (x + x ^ 2 / 2) := by linarith [hsand.2]
    _ ≤ (μ : ℝ) * (2 * x) := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg μ)
    _ = (μ : ℝ) * ((e + f : ℕ) : ℝ) * (1 / Real.sqrt d) := by rw [h2x]; ring

/-- Asymptotic expansion `amubBeta μ q e f - μ = O(1 / q)` as `q → ∞` for fixed `μ, e, f`. -/
theorem amubBeta_sub_isBigO_inv_q (μ e f : ℕ) :
    (fun q : ℕ ↦ amubBeta μ q e f - (μ : ℝ)) =O[Filter.atTop] (fun q : ℕ ↦ 1 / (q : ℝ)) := by
  refine (amubBeta_sub_isBigO_inv_sqrt_d μ e f).trans
    (Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨2 * e + 1, fun q hq ↦ ?_⟩))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (((q - e) * (q + f) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_one_div,
    div_le_div_iff₀ (Real.sqrt_pos.mpr hd_pos) hq_pos, one_mul]
  have hq2 : (q : ℝ) / 2 ≤ ((q - e : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : e ≤ q)]; linarith [show 2 * (e : ℝ) + 1 ≤ q by exact_mod_cast hq]
  have hqf : (q : ℝ) / 2 ≤ ((q + f : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) f]
  have : (q : ℝ) / 2 ≤ Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q : ℝ) / 2)]
    exact Real.sqrt_le_sqrt (by rw [Nat.cast_mul]; nlinarith)
  linarith

/-! ### 3. General RBD-to-AMUB / APMUB / APRMUB Construction and $\mu = 2$ Comparison -/

private lemma sum_card_inter_parallelClass {X : Type*} [DecidableEq X] {C : Finset (Finset X)}
    (hC : IsParallelClass C) (b₁ : Finset X) : ∑ b₂ ∈ C, #(b₁ ∩ b₂) = #b₁ := by
  have hPm := isParallelClass_iff.mp hC
  have hunion : C.biUnion (fun b₂ ↦ b₁ ∩ b₂) = b₁ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hx₁, _⟩ ↦ hx₁, fun hx₁ ↦ let ⟨b₂, hb₂, hx₂⟩ := hPm.2.2 x; ⟨b₂, hb₂, hx₁, hx₂⟩⟩
  have hdisj : (C : Set (Finset X)).PairwiseDisjoint (fun b₂ ↦ b₁ ∩ b₂) := fun b₂ hb₂ b₃ hb₃ hne ↦
    (hPm.2.1 hb₂ hb₃ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj, hunion]

section RBDToBases
variable {ι X : Type*} [Fintype X] [DecidableEq X] {d q e f μ : ℕ} {P : ι → Finset (Finset X)}
private lemma abs_realRowInner_rbd {k s : ℕ} (hP : IsUniformRBD k s μ P)
    (H : ι → Matrix (Fin k) (Fin k) ℝ) (l m : ι) (i j : X) :
    |realRowInner (realBasisFamilyOfRBD hP H l i) (realBasisFamilyOfRBD hP H m j)| =
      ‖complexRowInner (basisFamilyOfRBD hP (fun r ↦ (H r).map Complex.ofReal) l i)
        (basisFamilyOfRBD hP (fun r ↦ (H r).map Complex.ofReal) m j)‖ := by
  rw [← norm_complexRowInner_map_ofReal, map_ofReal_realBasisFamilyOfRBD_apply,
    map_ofReal_realBasisFamilyOfRBD_apply]

/-- `basisFamilyOfRBD hP H` on `IsUniformRBD (q - e) (q + f) μ P` is an `amubBeta μ q e f`-AMUB. -/
theorem isBetaAMUBFamily_basisFamilyOfRBD (hP : IsUniformRBD (q - e) (q + f) μ P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    IsBetaAMUBFamily (amubBeta μ q e f) (basisFamilyOfRBD hP H) := by
  refine isBetaAMUBFamily_iff.mpr ⟨fun l ↦
    (isComplexWeighingMatrix_basisFamilyOfRBD hP hH (by omega) l).isComplexOrthonormalBasis,
    fun l m hlm i j ↦ ?_⟩
  rw [hd, amubBeta_div_sqrt_eq heq hd_eq, basisFamilyOfRBD_apply, basisFamilyOfRBD_apply]
  obtain ⟨b₁, hb₁, b₂, hb₂, hle, -, -⟩ := exists_blocks_complexRowInner_basisOfParallelClass
    (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb)
    (hP.isParallelClass m) (fun _ hb ↦ hP.card_block hb) (hH l) (hH m) i j
  rw [Real.mul_self_sqrt (Nat.cast_nonneg (q - e))] at hle
  exact hle.trans (div_le_div_of_nonneg_right (by exact_mod_cast hP.card_inter_le hlm hb₁ hb₂)
    (Nat.cast_nonneg (q - e)))

/-- Real counterpart of `isBetaAMUBFamily_basisFamilyOfRBD`. -/
theorem isRealBetaAMUBFamily_realBasisFamilyOfRBD (hP : IsUniformRBD (q - e) (q + f) μ P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    IsRealBetaAMUBFamily (amubBeta μ q e f) (realBasisFamilyOfRBD hP H) :=
  let hC := isBetaAMUBFamily_iff.mp (isBetaAMUBFamily_basisFamilyOfRBD hP hd hd_eq heq
    fun l ↦ isHadamard_map_ofReal (hH l))
  isRealBetaAMUBFamily_iff.mpr ⟨fun l ↦
    (isRealWeighingMatrix_realBasisFamilyOfRBD hP hH (by omega) l).isRealOrthonormalBasis,
    fun l m hlm i j ↦ (abs_realRowInner_rbd hP H l m i j).trans_le (hC.2 l m hlm i j)⟩
private lemma norm_rowInner_eq_zero_or_inv (hP : IsUniformRBD (q - e) (q + f) 1 P)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℂ} (hH : ∀ l, (H l).IsHadamard)
    {l m : ι} (hlm : l ≠ m) (i j : X) :
    ‖complexRowInner (basisFamilyOfRBD hP H l i) (basisFamilyOfRBD hP H m j)‖ = 0 ∨
      ‖complexRowInner (basisFamilyOfRBD hP H l i) (basisFamilyOfRBD hP H m j)‖ =
        1 / ((q - e : ℕ) : ℝ) := by
  rw [basisFamilyOfRBD_apply, basisFamilyOfRBD_apply]
  obtain ⟨b₁, hb₁, b₂, hb₂, -, h0, h1⟩ := exists_blocks_complexRowInner_basisOfParallelClass
    (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb)
    (hP.isParallelClass m) (fun _ hb ↦ hP.card_block hb) (hH l) (hH m) i j
  have : #(b₁ ∩ b₂) ≤ 1 := hP.card_inter_le hlm hb₁ hb₂
  rcases (by omega : #(b₁ ∩ b₂) = 0 ∨ #(b₁ ∩ b₂) = 1) with hc0 | hc1
  · exact Or.inl (by rw [h0 hc0, norm_zero])
  · rw [h1 hc1, Real.mul_self_sqrt (Nat.cast_nonneg (q - e))]; exact Or.inr rfl

/-- When `μ = 1` and `(e + f) ≤ (3 / 2) * √d`, `basisFamilyOfRBD hP H` is an APMUB family. -/
theorem isAPMUBFamily_basisFamilyOfRBD (hP : IsUniformRBD (q - e) (q + f) 1 P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt d)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    IsAPMUBFamily (amubBeta 1 q e f) (basisFamilyOfRBD hP H) := by
  have hle2 : amubBeta 1 q e f ≤ 2 := by
    rw [amubBeta_le_iff_add_le_sqrt Nat.one_pos two_pos heq hd_eq]; linarith
  have hpos : 0 < amubBeta 1 q e f := by
    have hs := (amubBeta_sandwich (μ := 1) heq hd_eq).1
    linarith [show (0 : ℝ) ≤ ((e + f : ℕ) : ℝ) / (2 * Real.sqrt d) by positivity]
  refine isAPMUBFamily_iff.mpr ⟨hpos, hle2, fun l ↦
    (isComplexWeighingMatrix_basisFamilyOfRBD hP hH (by omega) l).isComplexOrthonormalBasis,
    fun l m hlm i j ↦ ?_⟩
  rw [hd, amubBeta_div_sqrt_eq heq hd_eq, Nat.cast_one]
  exact norm_rowInner_eq_zero_or_inv hP hH hlm i j

/-- Real counterpart of `isAPMUBFamily_basisFamilyOfRBD`. -/
theorem isAPRMUBFamily_realBasisFamilyOfRBD (hP : IsUniformRBD (q - e) (q + f) 1 P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt d)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    IsAPRMUBFamily (amubBeta 1 q e f) (realBasisFamilyOfRBD hP H) :=
  let hC := isAPMUBFamily_iff.mp (isAPMUBFamily_basisFamilyOfRBD hP hd hd_eq heq hef_le
    fun l ↦ isHadamard_map_ofReal (hH l))
  isAPRMUBFamily_iff.mpr ⟨hC.1, hC.2.1, fun l ↦
    (isRealWeighingMatrix_realBasisFamilyOfRBD hP hH (by omega) l).isRealOrthonormalBasis,
    fun l m hlm i j ↦ abs_realRowInner_rbd hP H l m i j ▸ hC.2.2.2 l m hlm i j⟩

/-- Exact set `crossInnerMagnitudes (basisFamilyOfRBD hP H) = {0, 1 / (q - e)}` when `μ = 1`,
`e < q`, `1 < Fintype.card ι`, and `0 < e + f`. -/
theorem crossInnerMagnitudes_basisFamilyOfRBD_eq [Fintype ι] (hP : IsUniformRBD (q - e) (q + f) 1 P)
    (heq : e < q) (hι : 1 < Fintype.card ι) (hef : 0 < e + f)
    {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    crossInnerMagnitudes (basisFamilyOfRBD hP H) = {0, 1 / ((q - e : ℕ) : ℝ)} := by
  have hk_pos : 0 < q - e := by omega
  let hkP : ∀ l, ∀ b ∈ P l, #b = q - e := fun _ _ hb ↦ hP.card_block hb
  apply Set.Subset.antisymm
  · intro x hx; rcases mem_crossInnerMagnitudes_iff.mp hx with ⟨l, m, hlm, i, j, rfl⟩
    exact norm_rowInner_eq_zero_or_inv hP hH hlm i j
  · obtain ⟨l, m, hlm⟩ := Fintype.one_lt_card_iff.mp hι
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (hP.card_class l ▸ (by omega : 0 < q + f))
    let i := parallelClassEquiv (hP.isParallelClass l) (hkP l) (⟨b₁, hb₁⟩, ⟨0, hk_pos⟩)
    let jOf (b : Finset X) (hb : b ∈ P m) :=
      parallelClassEquiv (hP.isParallelClass m) (hkP m) (⟨b, hb⟩, ⟨0, hk_pos⟩)
    intro x hx; rw [mem_crossInnerMagnitudes_iff]
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · have hex0 : ∃ b₂ ∈ P m, #(b₁ ∩ b₂) = 0 := by
        by_contra hall; push Not at hall
        have hge : ∑ b₂ ∈ P m, 1 ≤ ∑ b₂ ∈ P m, #(b₁ ∩ b₂) :=
          Finset.sum_le_sum fun b₂ hb₂ ↦ Nat.pos_of_ne_zero (hall b₂ hb₂)
        rw [Finset.sum_const, smul_eq_mul, mul_one, hP.card_class m,
          sum_card_inter_parallelClass (hP.isParallelClass m) b₁, hP.card_block hb₁] at hge; omega
      obtain ⟨b₂, hb₂, h0⟩ := hex0
      have hp := rowInner_parallelClass_props (hP.isParallelClass l) (hkP l)
        (hP.isParallelClass m) (hkP m) (hH l) (hH m) i (jOf b₂ hb₂)
      exact ⟨l, m, hlm, i, jOf b₂ hb₂, by rw [basisFamilyOfRBD_apply, basisFamilyOfRBD_apply,
        hp.2.1 (by simpa [i, jOf] using h0), norm_zero]⟩
    · rw [Set.mem_singleton_iff.mp hx1]
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hP.card_block hb₁ ▸ hk_pos)
      obtain ⟨b₃, hb₃, hx₀_m⟩ := (isParallelClass_iff.mp (hP.isParallelClass m)).2.2 x₀
      have h1 : #(b₁ ∩ b₃) = 1 := by
        have := hP.card_inter_le hlm hb₁ hb₃
        have := Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr ⟨hx₀, hx₀_m⟩⟩; omega
      have hp := rowInner_parallelClass_props (hP.isParallelClass l) (hkP l)
        (hP.isParallelClass m) (hkP m) (hH l) (hH m) i (jOf b₃ hb₃)
      exact ⟨l, m, hlm, i, jOf b₃ hb₃, by rw [basisFamilyOfRBD_apply, basisFamilyOfRBD_apply,
        hp.2.2 (by simpa [i, jOf] using h1), Real.mul_self_sqrt (Nat.cast_nonneg (q - e))]⟩

/-- Real counterpart of `crossInnerMagnitudes_basisFamilyOfRBD_eq`. -/
theorem realCrossInnerMagnitudes_realBasisFamilyOfRBD_eq [Fintype ι]
    (hP : IsUniformRBD (q - e) (q + f) 1 P) (heq : e < q) (hι : 1 < Fintype.card ι)
    (hef : 0 < e + f) {H : ι → Matrix (Fin (q - e)) (Fin (q - e)) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    realCrossInnerMagnitudes (realBasisFamilyOfRBD hP H) = {0, 1 / ((q - e : ℕ) : ℝ)} := by
  rw [← crossInnerMagnitudes_ofReal, funext (map_ofReal_realBasisFamilyOfRBD_apply hP H)]
  exact crossInnerMagnitudes_basisFamilyOfRBD_eq hP heq hι hef
    (fun l ↦ isHadamard_map_ofReal (hH l))

/-- When `e = f = 0` (`IsUniformRBD q q 1 P`, `0 < q`), `basisFamilyOfRBD hP H` is an exact MUB. -/
theorem isMUBFamily_basisFamilyOfRBD (hP : IsUniformRBD q q 1 P) (hq : 0 < q)
    {H : ι → Matrix (Fin q) (Fin q) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    IsMUBFamily (basisFamilyOfRBD hP H) := by
  refine isMUBFamily_iff.mpr
    ⟨fun l ↦ (isComplexWeighingMatrix_basisFamilyOfRBD hP hH hq l).isComplexOrthonormalBasis,
     fun l m hlm i j ↦ ?_⟩
  have hinter_one : ∀ b₁ ∈ P l, ∀ b₂ ∈ P m, #(b₁ ∩ b₂) = 1 := fun b₁ hb₁ b₂ hb₂ ↦ by
    by_contra hne1; have h0 : #(b₁ ∩ b₂) = 0 := by have := hP.card_inter_le hlm hb₁ hb₂; omega
    have hsum := sum_card_inter_parallelClass (hP.isParallelClass m) b₁
    rw [← Finset.add_sum_erase _ _ hb₂, h0, zero_add, hP.card_block hb₁] at hsum
    have herase_le : ∑ b' ∈ (P m).erase b₂, #(b₁ ∩ b') ≤ #((P m).erase b₂) := by
      simpa using Finset.sum_le_sum fun b' hb' ↦
        hP.card_inter_le hlm hb₁ (Finset.mem_erase.mp hb').2
    rw [Finset.card_erase_of_mem hb₂, hP.card_class m] at herase_le; omega
  exact (areMutuallyUnbiasedBases_iff.mp (areMutuallyUnbiasedBases_basisOfParallelClass
    (hP.isParallelClass l) (fun _ hb ↦ hP.card_block hb)
    (hP.isParallelClass m) (fun _ hb ↦ hP.card_block hb)
    (hH l) hq (hH m) hq (hP.card_ground_eq l) hinter_one)).2.2 i j

/-- Real counterpart of `isMUBFamily_basisFamilyOfRBD`. -/
theorem isRealMUBFamily_realBasisFamilyOfRBD (hP : IsUniformRBD q q 1 P) (hq : 0 < q)
    {H : ι → Matrix (Fin q) (Fin q) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    IsRealMUBFamily (realBasisFamilyOfRBD hP H) :=
  let hC := isMUBFamily_iff.mp
    (isMUBFamily_basisFamilyOfRBD hP hq fun l ↦ isHadamard_map_ofReal (hH l))
  isRealMUBFamily_iff.mpr
    ⟨fun l ↦ (isRealWeighingMatrix_realBasisFamilyOfRBD hP hH hq l).isRealOrthonormalBasis,
     fun l m hlm i j ↦ (abs_realRowInner_rbd hP H l m i j).trans (hC.2 l m hlm i j)⟩
private lemma one_lt_amubBeta_one (hd_eq : d = (q - e) * (q + f)) (heq : e < q) (hef : 0 < e + f) :
    1 < amubBeta 1 q e f := by
  have hs := (amubBeta_sandwich (μ := 1) heq hd_eq).1
  have hd_pos : 0 < d := hd_eq ▸ Nat.mul_pos (by omega) (by omega)
  linarith [div_pos (Nat.cast_pos (α := ℝ).mpr hef)
    (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)))]

/-- General RBD-to-$\beta$-AMUB construction on `d = (q - e) * (q + f)` points. -/
theorem exists_betaAMUBFamily_of_rbd {c : ℝ} (hP : IsUniformRBD (q - e) (q + f) μ P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q) (hμ : 0 < μ)
    (hc_pos : 0 < c)
    (hc : ((e + f : ℕ) : ℝ) ≤ ((c ^ 2 - (μ : ℝ) ^ 2) / ((μ : ℝ) * c)) * Real.sqrt d) :
    ∃ M : ι → Matrix X X ℂ, IsBetaAMUBFamily (amubBeta μ q e f) M ∧ amubBeta μ q e f ≤ c ∧
      HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
      ∀ l, IsComplexWeighingMatrix ((q - e : ℕ) : ℝ) (M l) :=
  let hH : ∀ _ : ι, (complexFourierHadamard (q - e)).IsHadamard :=
    fun _ ↦ isHadamard_complexFourierHadamard (q - e)
  ⟨basisFamilyOfRBD hP fun _ ↦ complexFourierHadamard (q - e),
    isBetaAMUBFamily_basisFamilyOfRBD hP hd hd_eq heq hH,
    (amubBeta_le_iff_add_le_sqrt hμ hc_pos heq hd_eq).mpr hc,
    hasBasisSparsity_basisFamilyOfRBD hP hH (by omega) (by omega),
    isComplexWeighingMatrix_basisFamilyOfRBD hP hH (by omega)⟩

/-- General RBD-to-APMUB construction (`μ = 1, c = 2`). -/
theorem exists_apmubFamily_of_rbd [Fintype ι] (hP : IsUniformRBD (q - e) (q + f) 1 P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt d) :
    ∃ M : ι → Matrix X X ℂ, IsAPMUBFamily (amubBeta 1 q e f) M ∧
      HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
      crossInnerMagnitudes M ⊆ {0, 1 / ((q - e : ℕ) : ℝ)} ∧
      (1 < Fintype.card ι → 0 < e + f →
        1 < amubBeta 1 q e f ∧ crossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
      (e = 0 → f = 0 → amubBeta 1 q e f = 1 ∧ IsMUBFamily M) ∧
      ∀ l, IsComplexWeighingMatrix ((q - e : ℕ) : ℝ) (M l) := by
  have hH : ∀ _ : ι, (complexFourierHadamard (q - e)).IsHadamard :=
    fun _ ↦ isHadamard_complexFourierHadamard (q - e)
  have hapmub := isAPMUBFamily_basisFamilyOfRBD hP hd hd_eq heq hef_le hH
  have hsub := hapmub.crossInnerMagnitudes_subset
  rw [hd, amubBeta_div_sqrt_eq heq hd_eq, Nat.cast_one] at hsub
  exact ⟨basisFamilyOfRBD hP fun _ ↦ complexFourierHadamard (q - e), hapmub,
    hasBasisSparsity_basisFamilyOfRBD hP hH (by omega) (by omega), hsub,
    fun hι hef ↦ ⟨one_lt_amubBeta_one hd_eq heq hef,
      crossInnerMagnitudes_basisFamilyOfRBD_eq hP heq hι hef hH⟩,
    by rintro rfl rfl; exact ⟨by simp [amubBeta_zero_zero heq],
      isMUBFamily_basisFamilyOfRBD hP heq hH⟩,
    isComplexWeighingMatrix_basisFamilyOfRBD hP hH (by omega)⟩

/-- Real RBD-to-$\beta$-AMUB construction under `Matrix.ExistsHadamard (q - e)`. -/
theorem exists_realBetaAMUBFamily_of_rbd {c : ℝ} (hP : IsUniformRBD (q - e) (q + f) μ P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q) (hμ : 0 < μ)
    (hc_pos : 0 < c)
    (hc : ((e + f : ℕ) : ℝ) ≤ ((c ^ 2 - (μ : ℝ) ^ 2) / ((μ : ℝ) * c)) * Real.sqrt d)
    (hHad : Matrix.ExistsHadamard (q - e)) :
    ∃ M : ι → Matrix X X ℝ, IsRealBetaAMUBFamily (amubBeta μ q e f) M ∧ amubBeta μ q e f ≤ c ∧
      HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
      ∀ l, IsRealWeighingMatrix ((q - e : ℕ) : ℝ) (M l) := by
  obtain ⟨H₀, hH₀⟩ := (Matrix.existsHadamard_iff (q - e)).mp hHad
  exact ⟨realBasisFamilyOfRBD hP fun _ ↦ H₀,
    isRealBetaAMUBFamily_realBasisFamilyOfRBD hP hd hd_eq heq fun _ ↦ hH₀,
    (amubBeta_le_iff_add_le_sqrt hμ hc_pos heq hd_eq).mpr hc,
    hasBasisSparsity_realBasisFamilyOfRBD hP (fun _ ↦ hH₀) (by omega) (by omega),
    isRealWeighingMatrix_realBasisFamilyOfRBD hP (fun _ ↦ hH₀) (by omega)⟩

/-- Real RBD-to-APRMUB construction (`μ = 1, c = 2`) under `Matrix.ExistsHadamard (q - e)`. -/
theorem exists_aprmubFamily_of_rbd [Fintype ι] (hP : IsUniformRBD (q - e) (q + f) 1 P)
    (hd : Fintype.card X = d) (hd_eq : d = (q - e) * (q + f)) (heq : e < q)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt d)
    (hHad : Matrix.ExistsHadamard (q - e)) :
    ∃ M : ι → Matrix X X ℝ, IsAPRMUBFamily (amubBeta 1 q e f) M ∧
      HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
      realCrossInnerMagnitudes M ⊆ {0, 1 / ((q - e : ℕ) : ℝ)} ∧
      (1 < Fintype.card ι → 0 < e + f →
        1 < amubBeta 1 q e f ∧ realCrossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
      (e = 0 → f = 0 → amubBeta 1 q e f = 1 ∧ IsRealMUBFamily M) ∧
      ∀ l, IsRealWeighingMatrix ((q - e : ℕ) : ℝ) (M l) := by
  obtain ⟨H₀, hH₀⟩ := (Matrix.existsHadamard_iff (q - e)).mp hHad
  have hH : ∀ _ : ι, H₀.IsHadamard := fun _ ↦ hH₀
  have haprmub := isAPRMUBFamily_realBasisFamilyOfRBD hP hd hd_eq heq hef_le hH
  have hsub := haprmub.realCrossInnerMagnitudes_subset
  rw [hd, amubBeta_div_sqrt_eq heq hd_eq, Nat.cast_one] at hsub
  exact ⟨realBasisFamilyOfRBD hP fun _ ↦ H₀, haprmub,
    hasBasisSparsity_realBasisFamilyOfRBD hP hH (by omega) (by omega), hsub,
    fun hι hef ↦ ⟨one_lt_amubBeta_one hd_eq heq hef,
      realCrossInnerMagnitudes_realBasisFamilyOfRBD_eq hP heq hι hef hH⟩,
    by rintro rfl rfl; exact ⟨by simp [amubBeta_zero_zero heq],
      isRealMUBFamily_realBasisFamilyOfRBD hP heq hH⟩,
    isRealWeighingMatrix_realBasisFamilyOfRBD hP hH (by omega)⟩
end RBDToBases

/-- In the swapped block-size regime `k = q + f > q - e = s` (`e < q`, `0 < e + f`, `1 < card ι`),
the cross-class intersection bound satisfies `2 ≤ μ`, ruling out `μ = 1`. -/
theorem two_le_mu_of_swapped_rbd {ι X : Type*} [Fintype ι] {q e f μ : ℕ}
    {P : ι → Finset (Finset X)} (hP : IsUniformRBD (q + f) (q - e) μ P)
    (hι : 1 < Fintype.card ι) (heq : e < q) (hef : 0 < e + f) : 2 ≤ μ := by
  have hle := (hP.card_block_le_mul hι (by omega)).1
  by_contra hlt; rcases (by omega : μ = 0 ∨ μ = 1) with rfl | rfl <;> omega

/-- Sharp bounds on the swapped `μ = 2, e = 0, f = 1` parameter `2 * Real.sqrt (q / (q + 1))`. -/
theorem swapped_mu_two_beta_bounds (q : ℕ) :
    2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1)) < 2 ∧
      1 / ((q : ℝ) + 1) < 2 - 2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1)) ∧
      2 - 2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1)) ≤ 2 / ((q : ℝ) + 1) := by
  set t : ℝ := (q : ℝ) / ((q : ℝ) + 1); have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have ht_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg q) hq1.le
  have hsqrt_lt : Real.sqrt t < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht_nn ((div_lt_one hq1).mpr (by linarith))
  have hprod : (1 - Real.sqrt t) * (1 + Real.sqrt t) = 1 / ((q : ℝ) + 1) := by
    have h1 : 1 - t = 1 / ((q : ℝ) + 1) := by dsimp [t]; field_simp [hq1.ne']; ring
    rw [← h1]; nlinarith [Real.sq_sqrt ht_nn]
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left (by linarith : 1 + Real.sqrt t < 2)
      (by linarith : 0 < 1 - Real.sqrt t)]
  · linarith [mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg t] : 1 ≤ 1 + Real.sqrt t)
      (by linarith : 0 ≤ 1 - Real.sqrt t),
      show (2 : ℝ) / ((q : ℝ) + 1) = 2 * (1 / ((q : ℝ) + 1)) by ring]

/-- Asymptotics of `2 - 2 * Real.sqrt (q / (q + 1))` (`O(1 / q)` and `O(1 / √(q * (q + 1)))`). -/
theorem swapped_mu_two_beta_sub_isBigO :
    ((fun q : ℕ ↦ 2 - 2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1))) =O[Filter.atTop]
      (fun q : ℕ ↦ 1 / (q : ℝ))) ∧
    ((fun q : ℕ ↦ 2 - 2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1))) =O[Filter.atTop]
      (fun q : ℕ ↦ 1 / Real.sqrt ((q * (q + 1) : ℕ) : ℝ))) := by
  have hq : (fun q : ℕ ↦ 2 - 2 * Real.sqrt ((q : ℝ) / ((q : ℝ) + 1))) =O[Filter.atTop]
      (fun q : ℕ ↦ 1 / (q : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun q hq1 ↦ ?_⟩)
    have hb := swapped_mu_two_beta_bounds q
    rw [Real.norm_of_nonneg (by linarith [hb.1]), Real.norm_of_nonneg (by positivity)]
    linarith [hb.2.2, show 2 / ((q : ℝ) + 1) ≤ 2 * (1 / (q : ℝ)) by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hq1)
        (by linarith)]
  refine ⟨hq, hq.trans (Asymptotics.IsBigO.of_bound 2
    (Filter.eventually_atTop.mpr ⟨1, fun q hq1 ↦ ?_⟩))⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hsqrt_pos : 0 < Real.sqrt ((q * (q + 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hq1 (by omega)))
  have hsqrt_le : Real.sqrt ((q * (q + 1) : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    exact Real.sqrt_le_sqrt (by rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_one_div,
    div_le_div_iff₀ hq_pos hsqrt_pos]; linarith

end Papers.arxiv_2402_03964
