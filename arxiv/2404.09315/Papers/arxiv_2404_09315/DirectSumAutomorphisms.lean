module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_09315.DirectSumFoundations

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Direct Sums of Binary Alternating Algebras

This module characterizes the algebra automorphism groups of finite direct sums
$\bigoplus_{i=1}^h R_i$ of nondegenerate binary alternating algebras (and matrix-sequence algebras
over fields), formalizing block-monomial sufficiency, the complete characterization in the
uni-dimensional square case $\dim_{\mathbb{F}_2}(R_i^2) = 1$, the homogeneous specialization,
diagonal-block invertibility when $R^2 = \mathrm{Ann}(R)$, the repaired general dichotomy theorem,
three counterexamples delineating the scope of block-monomiality and block invertibility, and
cryptographic diffusion countermeasures.

## Main declarations

- **Block-monomial sufficiency**: `isMulHom_directSum_of_blockMonomial`,
  `isMulHom_directSum_of_blockAut`.
- **Uni-dimensional characterizations**: `isNondegenerateBilinMap_of_unidim_symplectic`,
  `directSumAut_unidim_iff`, `exists_gl_of_directSum_unidim_blocks`,
  `directSumAut_homogeneous_unidim_iff`.
- **Maximal-socle block invertibility and repaired dichotomy**:
  `isUnit_dsBlock_of_square_eq_annihilator`, `squareSubmodule_eq_annihilator_of_fin_one`,
  `directSumAut_blockMonomial_iff_of_endoDichotomy`.
- **Counterexamples and cryptographic countermeasures**:
  `involutionPermGL`, `thm58RowTypoB₀`, `thm58RowTypob`, `thm58RowTypoB`, `thm58RowTypo_hypotheses`,
  `thm58RowTypo_not_forall_i_j`, `decompB`, `decompSwapAut`, `decomposableDirectSumCounterexample`,
  `annSwapB`, `annSwapAut`, `annihilatorSwapDirectSumCounterexample`,
  `not_directSumAut_of_all_blocks_nonzero`, `not_directSumAut_of_all_dsBlockA_isUnit`,
  `not_directSumAut_of_all_dsBlock_isUnit`.

## Source correspondence

- `arXiv:2404.09315v1`, Section 5.4 (lines 967--1044) and Section 6 (lines 1056--1067).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2404_09315

/-! ### 1. Block-Monomial Matrices and Sufficiency for Direct-Sum Automorphisms -/

section BlockMonomialHelpers

private lemma isUnit_of_mul_congr {R : Type*} [CommRing R] {m : ℕ}
    {A B₀ B₁ : Matrix (Fin m) (Fin m) R} (hCong : A * B₀ * Aᵀ = B₁) (hUB₁ : IsUnit B₁) :
    IsUnit A := by
  have hdet : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hUB₁
  rw [← hCong, Matrix.det_mul, Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hdet).1).1

private lemma isUnit_blockMonomial {R : Type*} [CommRing R] {h m : ℕ}
    {A : Fin h → Fin h → Matrix (Fin m) (Fin m) R} (π : Equiv.Perm (Fin h))
    (hDiag : ∀ j : Fin h, IsUnit (A (π j) j)) (hOff : ∀ i j : Fin h, i ≠ j → A (π i) j = 0) :
    IsUnit (Matrix.of fun (p q : Fin h × Fin m) ↦ A p.1 q.1 p.2 q.2) := by
  let U : ∀ j : Fin h, GL (Fin m) R := fun j ↦ (hDiag j).unit
  let M : Matrix (Fin h × Fin m) (Fin h × Fin m) R := Matrix.of fun p q ↦ A p.1 q.1 p.2 q.2
  let N : Matrix (Fin h × Fin m) (Fin h × Fin m) R :=
    Matrix.of fun p q ↦ if q.1 = π p.1 then (U p.1).inv p.2 q.2 else 0
  have hNM : N * M = 1 := Matrix.ext fun ⟨j, p⟩ ⟨k, q⟩ ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_eq_single (π j)]
    · simp only [N, M, Matrix.of_apply, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        have hinv := congrFun (congrFun (U j).inv_val p) q
        have hUval : (U j).val = A (π j) j := rfl
        rw [hUval] at hinv
        simpa only [Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq, true_and] using hinv
      · simp [hOff j k hjk, Prod.mk.injEq, hjk]
    · intro r _ hr; simp [N, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : N.det * M.det = 1 := by rw [← Matrix.det_mul, hNM, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr ⟨⟨M.det, N.det, mul_comm N.det M.det ▸ hd, hd⟩, rfl⟩

private lemma exists_perm_of_col_dichotomy {R : Type*} [CommRing R] [Nontrivial R] {h m : ℕ}
    (hm : 0 < m) {A : Fin h → Fin h → Matrix (Fin m) (Fin m) R}
    (hGlob : IsUnit (Matrix.of fun (p q : Fin h × Fin m) ↦ A p.1 q.1 p.2 q.2))
    (hCol : ∀ j : Fin h, ∃ i : Fin h, IsUnit (A i j) ∧ ∀ l : Fin h, l ≠ i → A l j = 0) :
    ∃ π : Equiv.Perm (Fin h),
      (∀ j : Fin h, IsUnit (A (π j) j)) ∧ (∀ i j : Fin h, i ≠ j → A (π i) j = 0) := by
  classical
  let f : Fin h → Fin h := fun j ↦ Classical.choose (hCol j)
  have hf : ∀ j : Fin h, IsUnit (A (f j) j) ∧ ∀ l : Fin h, l ≠ f j → A l j = 0 :=
    fun j ↦ Classical.choose_spec (hCol j)
  let U := hGlob.unit; let p₀ : Fin m := ⟨0, hm⟩
  have hsurj : Function.Surjective f := fun r ↦ by
    by_contra hno; push Not at hno
    have hrow : ∀ j : Fin h, A r j = 0 := fun j ↦ (hf j).2 r (Ne.symm (hno j))
    have h1 := congrFun (congrFun U.val_inv (r, p₀)) (r, p₀)
    have h0 : (U.val * U.inv) (r, p₀) (r, p₀) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      change A r j p₀ q * U.inv (j, q) (r, p₀) = 0; simp [hrow j]
    rw [h0, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
  let π : Equiv.Perm (Fin h) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  exact ⟨π, fun j ↦ (hf j).1, fun i j hij ↦ (hf j).2 (π i) (π.injective.ne hij)⟩

/-- Sufficiency of block-monomiality: any block-upper family `(A, C, D)` over a field `F` whose
`A`-blocks form a $\pi$-monomial family of $\varphi_B$-equivariant invertible blocks with
invertible global $D$-matrix defines an invertible matrix in `GL` inducing an algebra automorphism
of `Fin h → MatrixSeqAlg B`. -/
theorem isMulHom_directSum_of_blockMonomial {F : Type*} [Field F] {h m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) F) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) F)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) F) (π : Equiv.Perm (Fin h))
    (hDiag : ∀ j : Fin h, IsUnit (A (π j) j) ∧ ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D (π j) j =
        matrixSeqBilin B (x₁ ᵥ* A (π j) j) (x₂ ᵥ* A (π j) j))
    (hOff : ∀ i j : Fin h, j ≠ i → A (π j) i = 0 ∧ ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D (π j) i = 0)
    (hUD : IsUnit (Matrix.of fun (p q : Fin h × Fin d) ↦ D p.1 q.1 p.2 q.2)) :
    ∃ G : GL (Fin h × (Fin m ⊕ Fin d)) F, G.val = dsAssembleUpper A C D ∧
      ∀ x y : Fin h → MatrixSeqAlg B, directSumRowEquiv (fun _ ↦ B) G (x * y) =
        directSumRowEquiv (fun _ ↦ B) G x * directSumRowEquiv (fun _ ↦ B) G y := by
  have hUA := isUnit_blockMonomial π (fun j ↦ (hDiag j).1) (fun i j hij ↦ (hOff j i hij).1)
  let G : GL (Fin h × (Fin m ⊕ Fin d)) F := ((isUnit_dsAssembleUpper_iff A C D).mpr ⟨hUA, hUD⟩).unit
  have hGval : G.val = dsAssembleUpper A C D := rfl
  have hGA : ∀ i j, dsBlockA G i j = A i j := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  have hGB21 : ∀ i j, dsBlockB21 G i j = 0 := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  have hGD : ∀ i j, dsBlockD G i j = D i j := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  refine ⟨G, hGval, (isMulHom_directSumRowEquiv_iff (fun _ ↦ hB) G).mpr ⟨hGB21, ?_, ?_⟩⟩
  · intro i j x₁ x₂; rw [hGA, hGD]; obtain ⟨k, rfl⟩ := π.surjective i
    by_cases hkj : k = j
    · subst hkj; exact (hDiag k).2 x₁ x₂
    · rw [(hOff j k hkj).2 x₁ x₂, (hOff j k hkj).1, Matrix.vecMul_zero, map_zero,
        LinearMap.zero_apply]
  · intro i l j hil x₁ x₂; rw [hGA, hGA]
    by_cases hij : i = π j
    · have hlj : π.symm l ≠ j := fun h ↦ hil (by rw [hij, ← h, π.apply_symm_apply])
      have hAl : A l j = 0 := by simpa [π.apply_symm_apply] using (hOff j (π.symm l) hlj).1
      rw [hAl, Matrix.vecMul_zero, map_zero]
    · have hji : π.symm i ≠ j := fun h ↦ hij (by rw [← h, π.apply_symm_apply])
      have hAi : A i j = 0 := by simpa [π.apply_symm_apply] using (hOff j (π.symm i) hji).1
      rw [hAi, Matrix.vecMul_zero, map_zero, LinearMap.zero_apply]

/-- Corollary of `isMulHom_directSum_of_blockMonomial`: when every active block $(A_{\pi(j), j},
C_{\pi(j), j}, D_{\pi(j), j})$ induces an algebra automorphism of `MatrixSeqAlg B`, off-diagonal
blocks satisfy item (2), and the global $D$-matrix is invertible, the assembled matrix induces an
automorphism of `Fin h → MatrixSeqAlg B`. -/
theorem isMulHom_directSum_of_blockAut {F : Type*} [Field F] {h m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) F) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) F)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) F) (π : Equiv.Perm (Fin h))
    (hAut : ∀ j : Fin h, ∃ (A₀ : GL (Fin m) F) (D₀ : GL (Fin d) F),
      A₀.val = A (π j) j ∧ D₀.val = D (π j) j ∧
      ∀ u v : MatrixSeqAlg B, blockUpperLinearEquiv B B A₀ (C (π j) j) D₀ (u * v) =
        blockUpperLinearEquiv B B A₀ (C (π j) j) D₀ u *
          blockUpperLinearEquiv B B A₀ (C (π j) j) D₀ v)
    (hOff : ∀ i j : Fin h, j ≠ i → A (π j) i = 0 ∧ ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D (π j) i = 0)
    (hUD : IsUnit (Matrix.of fun (p q : Fin h × Fin d) ↦ D p.1 q.1 p.2 q.2)) :
    ∃ G : GL (Fin h × (Fin m ⊕ Fin d)) F, G.val = dsAssembleUpper A C D ∧
      ∀ x y : Fin h → MatrixSeqAlg B, directSumRowEquiv (fun _ ↦ B) G (x * y) =
        directSumRowEquiv (fun _ ↦ B) G x * directSumRowEquiv (fun _ ↦ B) G y := by
  refine isMulHom_directSum_of_blockMonomial hB A C D π (fun j ↦ ?_) hOff hUD
  obtain ⟨A₀, D₀, hA₀, hD₀, hmul⟩ := hAut j
  refine ⟨hA₀ ▸ A₀.isUnit, ?_⟩
  rw [← hA₀, ← hD₀]; exact (isMulHom_blockUpperLinearEquiv_iff B B A₀ (C (π j) j) D₀).mp hmul

end BlockMonomialHelpers

/-! ### 2. Heterogeneous and Homogeneous Uni-Dimensional Direct-Sum Automorphisms -/

section UniDimDirectSum

private lemma zmod2_eq_zero_of_ne_one {z : ZMod 2} (hz : z ≠ 1) : z = 0 := by
  fin_cases z
  · rfl
  · exact absurd rfl hz

private lemma matrixSeqBilin_eq_smul {F : Type*} [Field F] {m d : ℕ}
    {B₀ : Matrix (Fin m) (Fin m) F} {b : Fin d → F} {B : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : ∀ k : Fin d, B k = b k • B₀) (x₁ x₂ : Fin m → F) :
    matrixSeqBilin B x₁ x₂ = (x₁ ⬝ᵥ (B₀ *ᵥ x₂)) • b := by
  ext k; simp [matrixSeqBilin_apply, hB k, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_comm]

private lemma dotProduct_vecMul_mulVec_vecMul {F : Type*} [CommRing F] {m : ℕ}
    (A B₀ C : Matrix (Fin m) (Fin m) F) (x₁ x₂ : Fin m → F) :
    (x₁ ᵥ* A) ⬝ᵥ (B₀ *ᵥ (x₂ ᵥ* C)) = x₁ ⬝ᵥ ((A * B₀ * Cᵀ) *ᵥ x₂) := by
  rw [← Matrix.mulVec_transpose C x₂, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

/-- Any defining sequence $B_k = b_k B_0$ with $B_0$ symplectic and $b \neq 0$ induces a
two-sided nondegenerate bilinear map `matrixSeqBilin B`. -/
theorem isNondegenerateBilinMap_of_unidim_symplectic {m d : ℕ}
    {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin d → ZMod 2}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hSymp : IsSymplecticBin B₀) (hb : b ≠ 0) (hB : ∀ k : Fin d, B k = b k • B₀) :
    IsNondegenerateBilinMap (matrixSeqBilin B) := fun x hx ↦ by
  let U := (rank_eq_iff_isUnit.mp hSymp.2).unit
  have hdot : ∀ y : Fin m → ZMod 2, x ⬝ᵥ (B₀ *ᵥ y) = 0 := fun y ↦ by
    have h0 : (x ⬝ᵥ (B₀ *ᵥ y)) • b = 0 := by rw [← matrixSeqBilin_eq_smul hB]; exact (hx y).1
    exact (smul_eq_zero.mp h0).resolve_right hb
  ext p; have hp := hdot (U.inv *ᵥ Pi.single p 1)
  have hmul : B₀ *ᵥ (U.inv *ᵥ Pi.single p 1) = Pi.single p 1 := by
    change U.val *ᵥ (U.inv *ᵥ Pi.single p 1) = _
    rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
  rw [hmul, dotProduct_single, mul_one] at hp; exact hp

/-- Complete characterization of algebra automorphisms of the heterogeneous direct sum
$\bigoplus_{i=1}^h R_i$ of nondegenerate binary alternating algebras with uni-dimensional square
spaces $R_i^2 = \langle (0, b_i) \rangle$ ($B_{i, k} = b_{i, k} B_{0, i}$). -/
theorem directSumAut_unidim_iff {h m d : ℕ}
    {B₀ : Fin h → Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin h → Fin d → ZMod 2}
    {B : Fin h → Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hSymp : ∀ i : Fin h, IsSymplecticBin (B₀ i)) (hm : 0 < m) (hb : ∀ i : Fin h, b i ≠ 0)
    (hB : ∀ (i : Fin h) (k : Fin d), B i k = b i k • B₀ i)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) (ZMod 2)) :
    (∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y) ↔
      (∀ i j : Fin h, dsBlockB21 G i j = 0) ∧ IsUnit (dsGlobalD G) ∧
      ∃ π : Equiv.Perm (Fin h),
        (∀ j : Fin h, dsBlockA G (π j) j * B₀ j * (dsBlockA G (π j) j)ᵀ = B₀ (π j) ∧
          b (π j) ᵥ* dsBlockD G (π j) j = b j) ∧
        (∀ i j : Fin h, i ≠ j →
          dsBlockA G (π i) j = 0 ∧ b (π i) ᵥ* dsBlockD G (π i) j = 0) := by
  have hNondeg : ∀ i : Fin h, IsNondegenerateBilinMap (matrixSeqBilin (B i)) :=
    fun i ↦ isNondegenerateBilinMap_of_unidim_symplectic (hSymp i) (hb i) (hB i)
  have hUB : ∀ i : Fin h, IsUnit (B₀ i) := fun i ↦ rank_eq_iff_isUnit.mp (hSymp i).2
  constructor
  · intro hmul
    obtain ⟨hB21, hhom, horth⟩ := (isMulHom_directSumRowEquiv_iff hNondeg G).mp hmul
    obtain ⟨hUA, hUD⟩ := isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero hB21
    let p₀ : Fin m := ⟨0, hm⟩; let x₀ : Fin m → ZMod 2 := Pi.single p₀ 1
    let UB : ∀ i : Fin h, GL (Fin m) (ZMod 2) := fun i ↦ (hUB i).unit
    let y₀ : Fin h → (Fin m → ZMod 2) := fun i ↦ (UB i).inv *ᵥ x₀
    have hxy₀ : ∀ i : Fin h, x₀ ⬝ᵥ (B₀ i *ᵥ y₀ i) = 1 := fun i ↦ by
      have hm1 : B₀ i *ᵥ y₀ i = x₀ := by
        change (UB i).val *ᵥ ((UB i).inv *ᵥ x₀) = x₀
        rw [Matrix.mulVec_mulVec, (UB i).val_inv, Matrix.one_mulVec]
      rw [hm1]; simp [x₀]
    let c : Fin h → Fin h → ZMod 2 := fun i j ↦
      x₀ ⬝ᵥ ((dsBlockA G i j * B₀ j * (dsBlockA G i j)ᵀ) *ᵥ y₀ i)
    have hbD : ∀ i j : Fin h, b i ᵥ* dsBlockD G i j = c i j • b j := fun i j ↦ by
      have h1 := hhom i j x₀ (y₀ i)
      rw [matrixSeqBilin_eq_smul (hB i), matrixSeqBilin_eq_smul (hB j), hxy₀ i, one_smul,
        dotProduct_vecMul_mulVec_vecMul] at h1
      exact h1
    have hAB : ∀ i j : Fin h, dsBlockA G i j * B₀ j * (dsBlockA G i j)ᵀ = c i j • B₀ i :=
      fun i j ↦ Matrix.ext fun p q ↦ by
        have h1 := hhom i j (Pi.single p 1) (Pi.single q 1)
        rw [matrixSeqBilin_eq_smul (hB i), matrixSeqBilin_eq_smul (hB j), Matrix.smul_vecMul,
          hbD i j, smul_smul, dotProduct_vecMul_mulVec_vecMul] at h1
        have hsc := smul_left_injective (ZMod 2) (hb j) h1.symm
        simpa [Matrix.mulVec_single, single_dotProduct, mul_comm] using hsc
    have hOrthM : ∀ i l j : Fin h, i ≠ l → dsBlockA G i j * B₀ j * (dsBlockA G l j)ᵀ = 0 :=
      fun i l j hil ↦ Matrix.ext fun p q ↦ by
        have h1 := horth i l j hil (Pi.single p 1) (Pi.single q 1)
        rw [matrixSeqBilin_eq_smul (hB j), dotProduct_vecMul_mulVec_vecMul] at h1
        have hsc := (smul_eq_zero.mp h1).resolve_right (hb j)
        simpa [Matrix.mulVec_single, single_dotProduct] using hsc
    have hex_col : ∀ j : Fin h, ∃ i : Fin h, c i j = 1 := fun j ↦ by
      by_contra hall; push Not at hall
      have hAllZero : ∀ i l : Fin h, dsBlockA G i j * B₀ j * (dsBlockA G l j)ᵀ = 0 := fun i l ↦ by
        by_cases hil : i = l
        · subst hil; simp [hAB i j, zmod2_eq_zero_of_ne_one (hall i)]
        · exact hOrthM i l j hil
      let UA := hUA.unit
      let liftJ : (Fin m → ZMod 2) → (Fin h × Fin m → ZMod 2) :=
        fun u r ↦ if r.1 = j then u r.2 else 0
      have hLift : ∀ u : Fin m → ZMod 2,
          (∑ i : Fin h, (fun p ↦ (liftJ u ᵥ* UA.inv) (i, p)) ᵥ* dsBlockA G i j) = u := fun u ↦ by
        ext q
        have hq := congrFun (show (liftJ u ᵥ* UA.inv) ᵥ* UA.val = liftJ u by
          rw [Matrix.vecMul_vecMul, UA.inv_val, Matrix.vecMul_one]) (j, q)
        have hUAv : UA.val = dsGlobalA G := rfl
        rw [hUAv] at hq
        simpa only [liftJ, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
          dsGlobalA_apply, ↓reduceIte] using hq
      have hbad : x₀ ⬝ᵥ (B₀ j *ᵥ y₀ j) = 0 := by
        rw [← hLift x₀, ← hLift (y₀ j), Matrix.mulVec_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [dotProduct_vecMul_mulVec_vecMul, hAllZero i l, Matrix.zero_mulVec, dotProduct_zero]
      exact (@one_ne_zero (ZMod 2) _ _) ((hxy₀ j).symm.trans hbad)
    have hCol : ∀ j : Fin h, ∃ i : Fin h,
        IsUnit (dsBlockA G i j) ∧ ∀ l : Fin h, l ≠ i → dsBlockA G l j = 0 := fun j ↦ by
      obtain ⟨i, hcij⟩ := hex_col j
      have hUAij := isUnit_of_mul_congr (by simpa [hcij] using hAB i j) (hUB i)
      let UAij := hUAij.unit
      refine ⟨i, hUAij, fun l hli ↦ ?_⟩
      have h0 := hOrthM i l j hli.symm
      have hAt0 : (dsBlockA G l j)ᵀ = 0 := by
        calc (dsBlockA G l j)ᵀ
            = (UB j).inv * ((UAij.inv * UAij.val) * ((UB j).val * (dsBlockA G l j)ᵀ)) := by
              rw [UAij.inv_val, Matrix.one_mul, ← Matrix.mul_assoc, (UB j).inv_val, Matrix.one_mul]
          _ = (UB j).inv * (UAij.inv * (dsBlockA G i j * B₀ j * (dsBlockA G l j)ᵀ)) := by
              change _ = (UB j).inv * (UAij.inv * (UAij.val * (UB j).val * (dsBlockA G l j)ᵀ))
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.mul_zero]
      exact Matrix.transpose_inj.mp (by simpa using hAt0)
    obtain ⟨π, hπU, hπ0⟩ := exists_perm_of_col_dichotomy hm hUA hCol
    refine ⟨hB21, hUD, π, fun j ↦ ?_, fun i j hij ↦ ⟨hπ0 i j hij, ?_⟩⟩
    · have hcij : c (π j) j = 1 := by
        by_contra hne1
        have hM0 : dsBlockA G (π j) j * B₀ j * (dsBlockA G (π j) j)ᵀ = 0 := by
          simpa [zmod2_eq_zero_of_ne_one hne1] using hAB (π j) j
        have hAtU : IsUnit (dsBlockA G (π j) j)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
          (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (hπU j))
        have hUM : IsUnit (dsBlockA G (π j) j * B₀ j * (dsBlockA G (π j) j)ᵀ) :=
          ((hπU j).mul (hUB j)).mul hAtU
        rw [hM0] at hUM
        have h10 := congrFun (congrFun hUM.unit.val_inv p₀) p₀
        have hU0 : hUM.unit.val = 0 := rfl
        rw [hU0, Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h10
        exact zero_ne_one h10
      exact ⟨by simpa [hcij] using hAB (π j) j, by simpa [hcij] using hbD (π j) j⟩
    · have hc0 : c (π i) j = 0 := by simp [c, hπ0 i j hij]
      simpa [hc0] using hbD (π i) j
  · rintro ⟨hB21, _, π, hDiag, hOff⟩
    refine (isMulHom_directSumRowEquiv_iff hNondeg G).mpr ⟨hB21, ?_, ?_⟩
    · intro r j x₁ x₂; obtain ⟨i, rfl⟩ := π.surjective r
      rw [matrixSeqBilin_eq_smul (hB (π i)), matrixSeqBilin_eq_smul (hB j), Matrix.smul_vecMul,
        dotProduct_vecMul_mulVec_vecMul]
      by_cases hij : i = j
      · subst hij; rw [(hDiag i).1, (hDiag i).2]
      · rw [(hOff i j hij).1, (hOff i j hij).2, smul_zero, Matrix.zero_mul, Matrix.zero_mul,
          Matrix.zero_mulVec, dotProduct_zero, zero_smul]
    · intro r l j hrl x₁ x₂
      rw [matrixSeqBilin_eq_smul (hB j), dotProduct_vecMul_mulVec_vecMul]
      by_cases hr : π.symm r = j
      · have hl : π.symm l ≠ j := fun h ↦ hrl (π.symm.injective (hr.trans h.symm))
        have hAl : dsBlockA G l j = 0 := by simpa [π.apply_symm_apply] using (hOff _ j hl).1
        simp [hAl]
      · have hAr : dsBlockA G r j = 0 := by simpa [π.apply_symm_apply] using (hOff _ j hr).1
        simp [hAr]

/-- Matrix-constructor converse for heterogeneous uni-dimensional direct sums: any block-upper
family `(A, C, D)` and permutation $\pi$ satisfying the repaired congruence, off-diagonal
vanishing, and global-$D$ invertibility conditions assemble to an invertible matrix in `GL`
inducing an algebra automorphism of $\bigoplus_{i=1}^h \mathrm{MatrixSeqAlg}(B_i)$. -/
theorem exists_gl_of_directSum_unidim_blocks {h m d : ℕ}
    {B₀ : Fin h → Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin h → Fin d → ZMod 2}
    {B : Fin h → Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hSymp : ∀ i : Fin h, IsSymplecticBin (B₀ i)) (hm : 0 < m) (hb : ∀ i : Fin h, b i ≠ 0)
    (hB : ∀ (i : Fin h) (k : Fin d), B i k = b i k • B₀ i)
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) (ZMod 2))
    (C : Fin h → Fin h → Matrix (Fin m) (Fin d) (ZMod 2))
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) (ZMod 2)) (π : Equiv.Perm (Fin h))
    (hDiag : ∀ j : Fin h, A (π j) j * B₀ j * (A (π j) j)ᵀ = B₀ (π j) ∧ b (π j) ᵥ* D (π j) j = b j)
    (hOff : ∀ i j : Fin h, i ≠ j → A (π i) j = 0 ∧ b (π i) ᵥ* D (π i) j = 0)
    (hUD : IsUnit (Matrix.of fun (p q : Fin h × Fin d) ↦ D p.1 q.1 p.2 q.2)) :
    ∃ G : GL (Fin h × (Fin m ⊕ Fin d)) (ZMod 2), G.val = dsAssembleUpper A C D ∧
      ∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
        directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y := by
  have hUA := isUnit_blockMonomial π
    (fun j ↦ isUnit_of_mul_congr (hDiag j).1 (rank_eq_iff_isUnit.mp (hSymp (π j)).2))
    (fun i j hij ↦ (hOff i j hij).1)
  let G : GL (Fin h × (Fin m ⊕ Fin d)) (ZMod 2) :=
    ((isUnit_dsAssembleUpper_iff A C D).mpr ⟨hUA, hUD⟩).unit
  have hGval : G.val = dsAssembleUpper A C D := rfl
  have hGA : ∀ i j, dsBlockA G i j = A i j := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  have hGB21 : ∀ i j, dsBlockB21 G i j = 0 := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  have hGD : ∀ i j, dsBlockD G i j = D i j := fun i j ↦ Matrix.ext fun p q ↦ by simp [hGval]
  have hGUD : IsUnit (dsGlobalD G) := by convert hUD using 1; ext p q; simp [hGval]
  refine ⟨G, hGval, (directSumAut_unidim_iff hSymp hm hb hB G).mpr ⟨hGB21, hGUD, π, ?_, ?_⟩⟩
  · intro j; rw [hGA, hGD]; exact hDiag j
  · intro i j hij; rw [hGA, hGD]; exact hOff i j hij

/-- Homogeneous uni-dimensional specialization: for $S = \bigoplus_{i=1}^h R$ with $R^2 =
\langle (0, b) \rangle$ and symplectic matrix $B_0$, automorphisms correspond to block-upper
matrices with $A_{\pi(j), j} \in \mathrm{Sp}(B_0)$, $b D_{\pi(j), j} = b$, off-diagonal blocks
satisfying $A_{\pi(i), j} = 0$ and $b D_{\pi(i), j} = 0$, and global $D$ invertible. -/
theorem directSumAut_homogeneous_unidim_iff {h m d : ℕ}
    {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin d → ZMod 2}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0) (hB : ∀ k : Fin d, B k = b k • B₀)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) (ZMod 2)) :
    (∀ x y : Fin h → MatrixSeqAlg B,
      directSumRowEquiv (fun _ ↦ B) G (x * y) =
        directSumRowEquiv (fun _ ↦ B) G x * directSumRowEquiv (fun _ ↦ B) G y) ↔
      (∀ i j : Fin h, dsBlockB21 G i j = 0) ∧ IsUnit (dsGlobalD G) ∧
      ∃ π : Equiv.Perm (Fin h),
        (∀ j : Fin h, ∃ A₀ : GL (Fin m) (ZMod 2),
          A₀.val = dsBlockA G (π j) j ∧ A₀ ∈ sympGroup B₀ ∧ b ᵥ* dsBlockD G (π j) j = b) ∧
        (∀ i j : Fin h, i ≠ j →
          dsBlockA G (π i) j = 0 ∧ b ᵥ* dsBlockD G (π i) j = 0) := by
  rw [directSumAut_unidim_iff (fun _ ↦ hSymp) hm (fun _ ↦ hb) (fun _ ↦ hB) G]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun π ↦
    and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  exact ⟨fun ⟨hCong, hbD⟩ ↦
    ⟨(isUnit_of_mul_congr hCong (rank_eq_iff_isUnit.mp hSymp.2)).unit, rfl, hCong, hbD⟩,
    fun ⟨_, hA₀, hmem, hbD⟩ ↦ ⟨hA₀ ▸ hmem, hbD⟩⟩

end UniDimDirectSum

/-! ### 3. Diagonal-Block Invertibility when $R^2 = \mathrm{Ann}(R)$ and Repaired Dichotomy -/

section SquareEqAnnihilatorAndDichotomy

/-- Whenever $R^2 = \mathrm{Ann}(R)$ in `MatrixSeqAlg B`, off-diagonal annihilation of
`matrixSeqBilin B` forces $D_{\pi(j), i} = 0$ for $j \neq i$, and global invertibility of $D$
forces every active block $D_{\pi(j), j}$ and $g_{\pi(j), j}$ to be invertible. -/
theorem isUnit_dsBlock_of_square_eq_annihilator {F : Type*} [Field F] {h m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hSq : NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B) =
      NonAssocAlgebra.annihilator F (MatrixSeqAlg B))
    {G : GL (Fin h × (Fin m ⊕ Fin d)) F} {π : Equiv.Perm (Fin h)}
    (hB21 : ∀ i j : Fin h, dsBlockB21 G i j = 0) (hUA : ∀ j : Fin h, IsUnit (dsBlockA G (π j) j))
    (hOffD : ∀ i j : Fin h, j ≠ i → ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* dsBlockD G (π j) i = 0) :
    (∀ i j : Fin h, j ≠ i → dsBlockD G (π j) i = 0) ∧
    (∀ j : Fin h, IsUnit (dsBlockD G (π j) j) ∧ IsUnit (dsBlock G (π j) j)) := by
  have hDzero : ∀ i j : Fin h, j ≠ i → dsBlockD G (π j) i = 0 := fun i j hji ↦ by
    let S : Submodule F (MatrixSeqAlg B) :=
      { carrier := {a | a.snd ᵥ* dsBlockD G (π j) i = 0}
        zero_mem' := Matrix.zero_vecMul _
        add_mem' := fun ha hb ↦ by change (_ + _) ᵥ* _ = 0; rw [Matrix.add_vecMul, ha, hb, add_zero]
        smul_mem' := fun c _ ha ↦ by
          change (c • _) ᵥ* _ = 0; rw [Matrix.smul_vecMul, ha, smul_zero] }
    have hle : NonAssocAlgebra.annihilator F (MatrixSeqAlg B) ≤ S := by
      rw [← hSq, NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u _ v _; exact hOffD i j hji u.fst v.fst
    ext p q
    have hp := hle ((mem_annihilator_bilinProdAlg_iff hB ⟨0, Pi.single p 1⟩).mpr rfl)
    simpa [S, Matrix.single_vecMul] using congrFun hp q
  let UD := (isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero hB21).2.unit
  have hUDval : UD.val = dsGlobalD G := rfl
  refine ⟨hDzero, fun j ↦ ?_⟩
  let E : Matrix (Fin d) (Fin d) F := Matrix.of fun p q ↦ UD.inv (j, p) (π j, q)
  have hDE : dsBlockD G (π j) j * E = 1 := Matrix.ext fun p q ↦ by
    have h1 := congrFun (congrFun UD.val_inv (π j, p)) (π j, q)
    rw [hUDval, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j] at h1
    · simpa only [Matrix.mul_apply, E, Matrix.of_apply, dsGlobalD_apply, Matrix.one_apply,
        Prod.mk.injEq, true_and] using h1
    · intro r _ hrj; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [dsGlobalD_apply, hDzero r j hrj.symm, Matrix.zero_apply, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : (dsBlockD G (π j) j).det * E.det = 1 := by rw [← Matrix.det_mul, hDE, Matrix.det_one]
  have hUDj : IsUnit (dsBlockD G (π j) j) := (Matrix.isUnit_iff_isUnit_det _).mpr
    ⟨⟨_, E.det, hd, mul_comm _ E.det ▸ hd⟩, rfl⟩
  exact ⟨hUDj, (isUnit_dsBlock_iff_of_dsBlockB21_eq_zero (hB21 (π j) j)).mpr ⟨hUA j, hUDj⟩⟩

/-- When $d = 1$ and $m > 0$, any nondegenerate `MatrixSeqAlg B` satisfies
$R^2 = \mathrm{Ann}(R)$ (maximal socle). -/
theorem squareSubmodule_eq_annihilator_of_fin_one {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {B : Fin 1 → Matrix (Fin m) (Fin m) F} (hB : IsNondegenerateBilinMap (matrixSeqBilin B)) :
    NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B) =
      NonAssocAlgebra.annihilator F (MatrixSeqAlg B) := by
  refine le_antisymm ?_ fun a ha ↦ ?_
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u _ v _; exact (mem_annihilator_bilinProdAlg_iff hB (u * v)).mpr rfl
  · have hne : ∃ x₁ x₂ : Fin m → F, matrixSeqBilin B x₁ x₂ 0 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : Pi.single (⟨0, hm⟩ : Fin m) (1 : F) = 0 := hB _ fun y ↦
        ⟨funext fun k ↦ by rw [Fin.eq_zero k]; exact hall _ y,
         funext fun k ↦ by rw [Fin.eq_zero k]; exact hall y _⟩
      exact (@one_ne_zero F _ _) (by simpa using congrFun h0 ⟨0, hm⟩)
    obtain ⟨x₁, x₂, hc⟩ := hne
    have hafst : a.fst = 0 := (mem_annihilator_bilinProdAlg_iff hB a).mp ha
    have ha_eq : a = (a.snd 0 * (matrixSeqBilin B x₁ x₂ 0)⁻¹) •
        ((⟨x₁, 0⟩ : MatrixSeqAlg B) * ⟨x₂, 0⟩) := BilinProdAlg.ext (by simp [hafst])
      (funext fun k ↦ by
        rw [Fin.eq_zero k, BilinProdAlg.snd_smul, BilinProdAlg.snd_mul, Pi.smul_apply, smul_eq_mul,
          mul_assoc, inv_mul_cancel₀ hc, mul_one])
    rw [ha_eq]; exact Submodule.smul_mem _ _ (NonAssocAlgebra.mul_mem_squareSubmodule _ _)

/-- Repaired general block-monomial characterization: over any field $F$, if $B$ is nondegenerate
($m > 0$) and every bilinear-endomorphism pair $(A_0, D_0)$ of `matrixSeqBilin B` satisfies the
rank dichotomy $A_0 = 0 \vee \mathrm{IsUnit}(A_0)$, then `directSumRowEquiv (fun _ ↦ B) G`
preserves multiplication on `Fin h → MatrixSeqAlg B` if and only if $G$ is block-upper with
invertible global $D$ and $\pi$-monomial equivariant $A$-blocks. -/
theorem directSumAut_blockMonomial_iff_of_endoDichotomy {F : Type*} [Field F] {h m d : ℕ}
    (hm : 0 < m) {B : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hDich : ∀ (A₀ : Matrix (Fin m) (Fin m) F) (D₀ : Matrix (Fin d) (Fin d) F),
      (∀ x₁ x₂ : Fin m → F,
        matrixSeqBilin B x₁ x₂ ᵥ* D₀ = matrixSeqBilin B (x₁ ᵥ* A₀) (x₂ ᵥ* A₀)) →
      A₀ = 0 ∨ IsUnit A₀)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) F) :
    (∀ x y : Fin h → MatrixSeqAlg B,
      directSumRowEquiv (fun _ ↦ B) G (x * y) =
        directSumRowEquiv (fun _ ↦ B) G x * directSumRowEquiv (fun _ ↦ B) G y) ↔
      (∀ i j : Fin h, dsBlockB21 G i j = 0) ∧ IsUnit (dsGlobalD G) ∧
      ∃ π : Equiv.Perm (Fin h),
        (∀ j : Fin h, IsUnit (dsBlockA G (π j) j) ∧ ∀ x₁ x₂ : Fin m → F,
          matrixSeqBilin B x₁ x₂ ᵥ* dsBlockD G (π j) j =
            matrixSeqBilin B (x₁ ᵥ* dsBlockA G (π j) j) (x₂ ᵥ* dsBlockA G (π j) j)) ∧
        (∀ i j : Fin h, j ≠ i → dsBlockA G (π j) i = 0 ∧ ∀ x₁ x₂ : Fin m → F,
          matrixSeqBilin B x₁ x₂ ᵥ* dsBlockD G (π j) i = 0) := by
  constructor
  · intro hmul
    obtain ⟨hB21, hhom, horth⟩ := (isMulHom_directSumRowEquiv_iff (fun _ ↦ hB) G).mp hmul
    obtain ⟨hUA, hUD⟩ := isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero hB21
    let UA := hUA.unit; have hUAval : UA.val = dsGlobalA G := rfl; let p₀ : Fin m := ⟨0, hm⟩
    have hCol : ∀ j : Fin h, ∃ i : Fin h,
        IsUnit (dsBlockA G i j) ∧ ∀ l : Fin h, l ≠ i → dsBlockA G l j = 0 := fun j ↦ by
      have hex : ∃ i : Fin h, dsBlockA G i j ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := congrFun (congrFun UA.inv_val (j, p₀)) (j, p₀)
        have h0 : (UA.inv * UA.val) (j, p₀) (j, p₀) = 0 := by
          rw [hUAval, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
          rw [dsGlobalA_apply, hall i, Matrix.zero_apply, mul_zero]
        rw [h0, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
      obtain ⟨i, hi_ne⟩ := hex
      have hiU := (hDich (dsBlockA G i j) (dsBlockD G i j) (hhom i j)).resolve_left hi_ne
      refine ⟨i, hiU, fun l hli ↦ ?_⟩
      let Uij := hiU.unit
      have hvec0 : ∀ x : Fin m → F, x ᵥ* dsBlockA G l j = 0 := fun x ↦ hB _ fun y ↦ by
        have hsurj : (y ᵥ* Uij.inv) ᵥ* dsBlockA G i j = y := by
          change (y ᵥ* Uij.inv) ᵥ* Uij.val = y
          rw [Matrix.vecMul_vecMul, Uij.inv_val, Matrix.vecMul_one]
        have hL := horth l i j hli x (y ᵥ* Uij.inv)
        have hR := horth i l j hli.symm (y ᵥ* Uij.inv) x
        rw [hsurj] at hL hR; exact ⟨hL, hR⟩
      ext p q; simpa [Matrix.single_vecMul] using congrFun (hvec0 (Pi.single p 1)) q
    obtain ⟨π, hπU, hπ0⟩ := exists_perm_of_col_dichotomy hm hUA hCol
    refine ⟨hB21, hUD, π, fun j ↦ ⟨hπU j, hhom (π j) j⟩, fun i j hji ↦ ⟨hπ0 j i hji, ?_⟩⟩
    intro x₁ x₂
    rw [hhom (π j) i, hπ0 j i hji, Matrix.vecMul_zero, map_zero, LinearMap.zero_apply]
  · rintro ⟨hB21, hUD, π, hDiag, hOff⟩
    obtain ⟨G', hG'val, hG'mul⟩ := isMulHom_directSum_of_blockMonomial hB
      (dsBlockA G) (dsBlockC G) (dsBlockD G) π hDiag hOff hUD
    have hGG' : G = G' := Units.ext <| Matrix.ext fun ⟨i, p⟩ ⟨j, q⟩ ↦ by
      rw [hG'val]; cases p <;> cases q
      · rfl
      · rfl
      · simpa using (congrFun (congrFun (hB21 i j) _) _)
      · rfl
    rwa [hGG']

end SquareEqAnnihilatorAndDichotomy

/-! ### 4. Explicit Counterexamples and Cryptographic MDS Countermeasures -/

section CounterexamplesAndCountermeasures

private lemma fin2_ind {P : Fin 2 → Prop} (k : Fin 2) (h0 : P 0) (h1 : P 1) : P k :=
  match k with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Permutation matrix in $\mathrm{GL}_\alpha(R)$ associated to an involution $\sigma$. -/
def involutionPermGL {α : Type*} [Fintype α] [DecidableEq α] (R : Type*) [Semiring R]
    (σ : α → α) (hσ : ∀ x, σ (σ x) = x) : GL α R :=
  have hmul : (Matrix.of fun i j : α ↦ if σ i = j then (1 : R) else 0) *
      (Matrix.of fun i j : α ↦ if σ i = j then (1 : R) else 0) = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
    · simp [hσ i]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  ⟨Matrix.of fun i j ↦ if σ i = j then 1 else 0,
   Matrix.of fun i j ↦ if σ i = j then 1 else 0, hmul, hmul⟩

@[simp, grind =] theorem involutionPermGL_val_apply {α : Type*} [Fintype α] [DecidableEq α]
    (R : Type*) [Semiring R] (σ : α → α) (hσ : ∀ x, σ (σ x) = x) (i j : α) :
    (involutionPermGL R σ hσ).val i j = if σ i = j then 1 else 0 := rfl

/-! #### Counterexample to the literal universal row-index formula in heterogeneous item (1) -/

/-- Symplectic matrix family $B_{0, i} = J_2$ on $h = 2, m = 2$. -/
def thm58RowTypoB₀ : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ ↦ stdAltMatrix 1

/-- Distinct nonzero square-space generators $b_0 = (1, 0)$ and $b_1 = (0, 1)$ in $\mathbb{F}_2^2$.
-/
def thm58RowTypob : Fin 2 → Fin 2 → ZMod 2
  | 0 => ![1, 0]
  | 1 => ![0, 1]

/-- Defining matrix sequences $B_{i, k} = b_{i, k} J_2$ for the heterogeneous index-typo witness. -/
def thm58RowTypoB : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun i k ↦ thm58RowTypob i k • thm58RowTypoB₀ i

@[simp, grind =] theorem thm58RowTypoB₀_apply (i : Fin 2) : thm58RowTypoB₀ i = stdAltMatrix 1 :=
  rfl
@[simp, grind =] theorem thm58RowTypob_zero : thm58RowTypob 0 = ![1, 0] := rfl
@[simp, grind =] theorem thm58RowTypob_one : thm58RowTypob 1 = ![0, 1] := rfl
@[simp, grind =] theorem thm58RowTypoB_apply (i k : Fin 2) :
    thm58RowTypoB i k = thm58RowTypob i k • thm58RowTypoB₀ i := rfl

/-- `thm58RowTypoB` satisfies every standing hypothesis for heterogeneous uni-dimensional direct
sums, and $G = 1$ induces the identity algebra automorphism. -/
theorem thm58RowTypo_hypotheses :
    (∀ i : Fin 2, IsSymplecticBin (thm58RowTypoB₀ i)) ∧
    (∀ i : Fin 2, thm58RowTypob i ≠ 0) ∧
    (∀ i : Fin 2, IsNondegenerateBilinMap (matrixSeqBilin (thm58RowTypoB i))) ∧
    (∀ i : Fin 2, Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg (thm58RowTypoB i))) = 1) ∧
    (∀ x y : ∀ i : Fin 2, MatrixSeqAlg (thm58RowTypoB i),
      directSumRowEquiv thm58RowTypoB 1 (x * y) =
        directSumRowEquiv thm58RowTypoB 1 x * directSumRowEquiv thm58RowTypoB 1 y) := by
  have hSymp : ∀ i : Fin 2, IsSymplecticBin (thm58RowTypoB₀ i) :=
    fun _ ↦ isSymplecticBin_stdAltMatrix 1
  have hb : ∀ i : Fin 2, thm58RowTypob i ≠ 0 := by
    intro i; fin_cases i
    · exact fun h ↦ (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h 0)
    · exact fun h ↦ (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h 1)
  refine ⟨hSymp, hb,
    fun i ↦ isNondegenerateBilinMap_of_unidim_symplectic (hSymp i) (hb i) (thm58RowTypoB_apply i),
    fun i ↦ ?_, fun x y ↦ by simp⟩
  rw [finrank_squareSubmodule_matrixSeqAlg]
  have hrange : Set.range (thm58RowTypoB i) = {0, stdAltMatrix 1} := by
    fin_cases i
    · ext M
      simp only [Fin.zero_eta, Set.mem_range, Fin.exists_fin_two, thm58RowTypoB_apply,
        thm58RowTypob_zero, thm58RowTypoB₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, zero_smul, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]; exact or_comm
    · ext M
      simp only [Fin.mk_one, Set.mem_range, Fin.exists_fin_two, thm58RowTypoB_apply,
        thm58RowTypob_one, thm58RowTypoB₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, zero_smul, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hJne : stdAltMatrix 1 ≠ 0 := fun h ↦
    (@one_ne_zero (ZMod 2) _ _) (by simpa [stdAltMatrix_apply] using congrFun (congrFun h 0) 1)
  rw [hrange, Submodule.span_insert_zero, finrank_span_singleton hJne]

/-- At the identity automorphism $G = 1$, no permutation $\pi \in S_2$ satisfies the literally
printed universal formula $\forall i, j,\ b_i D_{\pi(j), j} = b_j$. -/
theorem thm58RowTypo_not_forall_i_j :
    ¬ ∃ π : Equiv.Perm (Fin 2), ∀ i j : Fin 2,
      thm58RowTypob i ᵥ* dsBlockD (1 : GL (Fin 2 × (Fin 2 ⊕ Fin 2)) (ZMod 2)) (π j) j =
        thm58RowTypob j := by
  rintro ⟨π, hπ⟩
  have h0 := hπ 0 0; have h1 := hπ 1 0
  rcases fin2_ind (P := fun z ↦ z = 0 ∨ z = 1) (π 0) (Or.inl rfl) (Or.inr rfl) with hp | hp
  · rw [hp, dsBlockD_one_self, Matrix.vecMul_one] at h1
    exact (@one_ne_zero (ZMod 2) _ _) (by simpa using (congrFun h1 0).symm)
  · rw [hp, dsBlockD_one_of_ne (by decide), Matrix.vecMul_zero] at h0
    exact (@one_ne_zero (ZMod 2) _ _) (by simpa using (congrFun h0 0).symm)

/-! #### Counterexample 1: Decomposable $\dim R^2 = 2$ algebra refuting block-monomiality -/

/-- Orthogonal alternating matrices $B_0 = \mathrm{diag}(J_2, 0_2)$ and
$B_1 = \mathrm{diag}(0_2, J_2)$ on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^2$. -/
def decompB : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 2)
  | 0 => Matrix.of fun p q ↦ if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then 1 else 0
  | 1 => Matrix.of fun p q ↦ if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then 1 else 0

@[simp, grind =] theorem decompB_zero_apply (p q : Fin 4) :
    decompB 0 p q = if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then 1 else 0 := rfl
@[simp, grind =] theorem decompB_one_apply (p q : Fin 4) :
    decompB 1 p q = if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then 1 else 0 := rfl

private lemma decompBilin_zero (x y : Fin 4 → ZMod 2) :
    x ⬝ᵥ (decompB 0 *ᵥ y) = x 0 * y 1 + x 1 * y 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma decompBilin_one (x y : Fin 4 → ZMod 2) :
    x ⬝ᵥ (decompB 1 *ᵥ y) = x 2 * y 3 + x 3 * y 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Coordinate-swapping involution in $\mathrm{GL}_{12}(\mathbb{F}_2)$ exchanging the second
symplectic plane and second annihilator coordinate between bricks $0$ and $1$. -/
def decompSwapAut : GL (Fin 2 × (Fin 4 ⊕ Fin 2)) (ZMod 2) :=
  involutionPermGL (ZMod 2)
    (fun r ↦ match r with
      | (i, Sum.inl p) => if (p : ℕ) < 2 then (i, Sum.inl p) else (1 - i, Sum.inl p)
      | (i, Sum.inr q) => if q = 0 then (i, Sum.inr 0) else (1 - i, Sum.inr q))
    fun ⟨i, s⟩ ↦ by
      have hi : 1 - (1 - i) = i := by fin_cases i <;> decide
      rcases s with p | q
      · by_cases hp : (p : ℕ) < 2 <;> simp [hp, hi]
      · by_cases hq : q = 0 <;> simp [hq, hi]

@[simp, grind =] theorem decompSwapAut_inl_inl (i j : Fin 2) (p q : Fin 4) :
    decompSwapAut.val (i, Sum.inl p) (j, Sum.inl q) =
      if (if (p : ℕ) < 2 then i = j else 1 - i = j) ∧ p = q then 1 else 0 := by
  simp only [decompSwapAut, involutionPermGL_val_apply]
  by_cases hp : (p : ℕ) < 2 <;> simp [hp]

@[simp, grind =] theorem decompSwapAut_inr_inl (i j : Fin 2) (p : Fin 2) (q : Fin 4) :
    decompSwapAut.val (i, Sum.inr p) (j, Sum.inl q) = 0 := by
  simp only [decompSwapAut, involutionPermGL_val_apply]
  by_cases hp : p = 0 <;> simp [hp]

@[simp, grind =] theorem decompSwapAut_inr_inr (i j : Fin 2) (p q : Fin 2) :
    decompSwapAut.val (i, Sum.inr p) (j, Sum.inr q) =
      if (if p = 0 then i = j ∧ q = 0 else 1 - i = j ∧ p = q) then 1 else 0 := by
  simp only [decompSwapAut, involutionPermGL_val_apply]
  by_cases hp : p = 0 <;> simp [hp, eq_comm (a := (0 : Fin 2))]

/-- On $R = \mathrm{MatrixSeqAlg}(\mathrm{decompB})$ ($m = 4, d = 2, h = 2$), all standing
hypotheses hold (including $R^2 = \mathrm{Ann}(R)$ of dimension $2$), and `decompSwapAut` induces
an algebra automorphism of $R \oplus R$, yet all four blocks $A_{i,j}$ are nonzero and all four
blocks $g_{i,j}$ are singular. -/
theorem decomposableDirectSumCounterexample :
    (∀ k : Fin 2, decompB k ∈ altBinSubmodule 4) ∧
    IsNondegenerateBilinMap (matrixSeqBilin decompB) ∧
    IsNilpotentClassTwo (MatrixSeqAlg decompB) ∧
    NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg decompB) =
      NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg decompB) ∧
    Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg decompB)) = 2 ∧
    (∀ x y : Fin 2 → MatrixSeqAlg decompB,
      directSumRowEquiv (fun _ ↦ decompB) decompSwapAut (x * y) =
        directSumRowEquiv (fun _ ↦ decompB) decompSwapAut x *
          directSumRowEquiv (fun _ ↦ decompB) decompSwapAut y) ∧
    (∀ i j : Fin 2, dsBlockA decompSwapAut i j ≠ 0) ∧
    (∀ i j : Fin 2, ¬ IsUnit (dsBlock decompSwapAut i j)) := by
  have hAlt : ∀ k : Fin 2, decompB k ∈ altBinSubmodule 4 := fun k ↦
    mem_altBinSubmodule_iff.mpr
      ⟨by ext p q; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide,
       fun p ↦ by fin_cases k <;> fin_cases p <;> decide⟩
  have hNondeg : IsNondegenerateBilinMap (matrixSeqBilin decompB) := fun x hx ↦ by
    have hx0 : x 0 = 0 := by
      have h := congrFun (hx ![0, 1, 0, 0]).1 0
      rw [matrixSeqBilin_apply, decompBilin_zero] at h; simpa using h
    have hx1 : x 1 = 0 := by
      have h := congrFun (hx ![1, 0, 0, 0]).1 0
      rw [matrixSeqBilin_apply, decompBilin_zero] at h; simpa using h
    have hx2 : x 2 = 0 := by
      have h := congrFun (hx ![0, 0, 0, 1]).1 1
      rw [matrixSeqBilin_apply, decompBilin_one] at h; simpa using h
    have hx3 : x 3 = 0 := by
      have h := congrFun (hx ![0, 0, 1, 0]).1 1
      rw [matrixSeqBilin_apply, decompBilin_one] at h; simpa using h
    ext p; fin_cases p <;> assumption
  have hSq : NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg decompB) =
      NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg decompB) := by
    refine le_antisymm ?_ fun a ha ↦ ?_
    · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u _ v _; exact (mem_annihilator_bilinProdAlg_iff hNondeg (u * v)).mpr rfl
    · have hafst : a.fst = 0 := (mem_annihilator_bilinProdAlg_iff hNondeg a).mp ha
      have ha_eq : a =
          a.snd 0 • ((⟨![1, 0, 0, 0], 0⟩ : MatrixSeqAlg decompB) * ⟨![0, 1, 0, 0], 0⟩) +
            a.snd 1 • ((⟨![0, 0, 1, 0], 0⟩ : MatrixSeqAlg decompB) * ⟨![0, 0, 0, 1], 0⟩) :=
        BilinProdAlg.ext (by simp [hafst]) (by
          ext k; fin_cases k
          · simp only [Fin.zero_eta, BilinProdAlg.snd_add, BilinProdAlg.snd_smul,
              BilinProdAlg.snd_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, matrixSeqBilin_apply]
            rw [decompBilin_zero, decompBilin_zero]; simp
          · simp only [Fin.mk_one, BilinProdAlg.snd_add, BilinProdAlg.snd_smul,
              BilinProdAlg.snd_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, matrixSeqBilin_apply]
            rw [decompBilin_one, decompBilin_one]; simp)
      rw [ha_eq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (NonAssocAlgebra.mul_mem_squareSubmodule _ _))
        (Submodule.smul_mem _ _ (NonAssocAlgebra.mul_mem_squareSubmodule _ _))
  have hFinrank : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg decompB)) = 2 := by
    rw [hSq, annihilator_bilinProdAlg hNondeg]
    let f := (BilinProdAlg.equivProd (matrixSeqBilin decompB)).symm.toLinearMap.comp
      (LinearMap.inr (ZMod 2) (Fin 4 → ZMod 2) (Fin 2 → ZMod 2))
    have hfinj : Function.Injective f := fun _ _ h ↦ by simpa [f] using congrArg BilinProdAlg.snd h
    rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fin_fun]
  have hB21 : ∀ i j : Fin 2, dsBlockB21 decompSwapAut i j = 0 := fun i j ↦
    Matrix.ext fun p q ↦ by simp
  have hsub_ne : ∀ i : Fin 2, 1 - i ≠ i := fun i ↦ by fin_cases i <;> decide
  have hsub_eq : ∀ {i j : Fin 2}, i ≠ j → 1 - i = j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hA_self : ∀ (i : Fin 2) (x : Fin 4 → ZMod 2),
      x ᵥ* dsBlockA decompSwapAut i i = ![x 0, x 1, 0, 0] := fun i x ↦ by
    ext p; fin_cases p <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hsub_ne i]
  have hA_ne : ∀ {i j : Fin 2}, i ≠ j → ∀ x : Fin 4 → ZMod 2,
      x ᵥ* dsBlockA decompSwapAut i j = ![0, 0, x 2, x 3] := fun hij x ↦ by
    ext p; fin_cases p <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hij, hsub_eq hij]
  have hD_self : ∀ (i : Fin 2) (w : Fin 2 → ZMod 2),
      w ᵥ* dsBlockD decompSwapAut i i = ![w 0, 0] := fun i w ↦ by
    ext q; fin_cases q <;> simp [Matrix.vecMul, dotProduct, hsub_ne i]
  have hD_ne : ∀ {i j : Fin 2}, i ≠ j → ∀ w : Fin 2 → ZMod 2,
      w ᵥ* dsBlockD decompSwapAut i j = ![0, w 1] := fun hij w ↦ by
    ext q; fin_cases q <;> simp [Matrix.vecMul, dotProduct, hij, hsub_eq hij]
  have hmul : ∀ x y : Fin 2 → MatrixSeqAlg decompB,
      directSumRowEquiv (fun _ ↦ decompB) decompSwapAut (x * y) =
        directSumRowEquiv (fun _ ↦ decompB) decompSwapAut x *
          directSumRowEquiv (fun _ ↦ decompB) decompSwapAut y := by
    refine (isMulHom_directSumRowEquiv_iff (fun _ ↦ hNondeg) decompSwapAut).mpr ⟨hB21, ?_, ?_⟩
    · intro i j x₁ x₂
      by_cases hij : i = j
      · subst hij; rw [hD_self, hA_self, hA_self]
        ext k; fin_cases k
        · change matrixSeqBilin decompB x₁ x₂ 0 = matrixSeqBilin decompB _ _ 0
          rw [matrixSeqBilin_apply, matrixSeqBilin_apply, decompBilin_zero, decompBilin_zero]; simp
        · change (0 : ZMod 2) = matrixSeqBilin decompB _ _ 1
          rw [matrixSeqBilin_apply, decompBilin_one]; simp
      · rw [hD_ne hij, hA_ne hij, hA_ne hij]
        ext k; fin_cases k
        · change (0 : ZMod 2) = matrixSeqBilin decompB _ _ 0
          rw [matrixSeqBilin_apply, decompBilin_zero]; simp
        · change matrixSeqBilin decompB x₁ x₂ 1 = matrixSeqBilin decompB _ _ 1
          rw [matrixSeqBilin_apply, matrixSeqBilin_apply, decompBilin_one, decompBilin_one]; simp
    · intro i l j hil x₁ x₂
      by_cases hij : i = j
      · subst hij; rw [hA_self, hA_ne hil.symm]
        ext k; fin_cases k
        · change matrixSeqBilin decompB _ _ 0 = 0
          rw [matrixSeqBilin_apply, decompBilin_zero]; simp
        · change matrixSeqBilin decompB _ _ 1 = 0
          rw [matrixSeqBilin_apply, decompBilin_one]; simp
      · have hlj : l = j := by
          fin_cases i <;> fin_cases l <;> fin_cases j <;> first | rfl | exact absurd rfl hil |
            exact absurd rfl hij
        subst hlj; rw [hA_ne hij, hA_self]
        ext k; fin_cases k
        · change matrixSeqBilin decompB _ _ 0 = 0
          rw [matrixSeqBilin_apply, decompBilin_zero]; simp
        · change matrixSeqBilin decompB _ _ 1 = 0
          rw [matrixSeqBilin_apply, decompBilin_one]; simp
  refine ⟨hAlt, hNondeg, isNilpotentClassTwo_bilinProdAlg hNondeg, hSq, hFinrank, hmul,
    fun i j h0 ↦ ?_, fun i j hU ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; have := congrFun (hA_self i ![1, 0, 0, 0]) 0
      rw [h0, Matrix.vecMul_zero] at this; exact (@one_ne_zero (ZMod 2) _ _) this.symm
    · have := congrFun (hA_ne hij ![0, 0, 1, 0]) 2
      rw [h0, Matrix.vecMul_zero] at this; exact (@one_ne_zero (ZMod 2) _ _) this.symm
  · let U := (((isUnit_dsBlock_iff_of_dsBlockB21_eq_zero (hB21 i j)).mp hU).1).unit
    have hUval : U.val = dsBlockA decompSwapAut i j := rfl
    by_cases hij : i = j
    · subst hij
      have h0 : (![0, 0, 1, 0] : Fin 4 → ZMod 2) = 0 := by
        calc (![0, 0, 1, 0] : Fin 4 → ZMod 2)
            = (![0, 0, 1, 0] ᵥ* U.val) ᵥ* U.inv := by
              rw [Matrix.vecMul_vecMul, U.val_inv, Matrix.vecMul_one]
          _ = 0 := by rw [hUval, hA_self]; ext p; fin_cases p <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      exact (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h0 2)
    · have h0 : (![1, 0, 0, 0] : Fin 4 → ZMod 2) = 0 := by
        calc (![1, 0, 0, 0] : Fin 4 → ZMod 2)
            = (![1, 0, 0, 0] ᵥ* U.val) ᵥ* U.inv := by
              rw [Matrix.vecMul_vecMul, U.val_inv, Matrix.vecMul_one]
          _ = 0 := by rw [hUval, hA_ne hij]; ext p; fin_cases p <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      exact (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h0 0)

/-! #### Counterexample 2: Uni-dimensional $R^2 \subsetneq \mathrm{Ann}(R)$, singular $g_{i,j}$ -/

/-- Defining matrices $B_0 = J_2$ and $B_1 = 0$ on $\mathbb{F}_2^2 \oplus \mathbb{F}_2^2$ with
uni-dimensional $R^2 = \langle (0, (1, 0)) \rangle \subsetneq \mathrm{Ann}(R)$. -/
def annSwapB : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => stdAltMatrix 1
  | 1 => 0

@[simp, grind =] theorem annSwapB_zero : annSwapB 0 = stdAltMatrix 1 := rfl
@[simp, grind =] theorem annSwapB_one : annSwapB 1 = 0 := rfl

/-- Coordinate involution in $\mathrm{GL}_8(\mathbb{F}_2)$ swapping the second annihilator
coordinate between bricks $0$ and $1$ while fixing $V$ and $R^2$. -/
def annSwapAut : GL (Fin 2 × (Fin 2 ⊕ Fin 2)) (ZMod 2) :=
  involutionPermGL (ZMod 2)
    (fun r ↦ match r with
      | (i, Sum.inl p) => (i, Sum.inl p)
      | (i, Sum.inr q) => if q = 0 then (i, Sum.inr 0) else (1 - i, Sum.inr q))
    fun ⟨i, s⟩ ↦ by
      have hi : 1 - (1 - i) = i := by fin_cases i <;> decide
      rcases s with p | q
      · rfl
      · by_cases hq : q = 0 <;> simp [hq, hi]

@[simp, grind =] theorem annSwapAut_inl_inl (i j : Fin 2) (p q : Fin 2) :
    annSwapAut.val (i, Sum.inl p) (j, Sum.inl q) = if i = j ∧ p = q then 1 else 0 := by
  simp [annSwapAut]

@[simp, grind =] theorem annSwapAut_inr_inl (i j : Fin 2) (p q : Fin 2) :
    annSwapAut.val (i, Sum.inr p) (j, Sum.inl q) = 0 := by
  simp only [annSwapAut, involutionPermGL_val_apply]
  by_cases hp : p = 0 <;> simp [hp]

@[simp, grind =] theorem annSwapAut_inr_inr (i j : Fin 2) (p q : Fin 2) :
    annSwapAut.val (i, Sum.inr p) (j, Sum.inr q) =
      if (if p = 0 then i = j ∧ q = 0 else 1 - i = j ∧ p = q) then 1 else 0 := by
  simp only [annSwapAut, involutionPermGL_val_apply]
  by_cases hp : p = 0 <;> simp [hp, eq_comm (a := (0 : Fin 2))]

/-- On $R = \mathrm{MatrixSeqAlg}(\mathrm{annSwapB})$ ($m = 2, d = 2, h = 2, \dim R^2 = 1$),
`annSwapAut` induces an algebra automorphism of $R \oplus R$, yet every $(4 \times 4)$ block
$g_{i,j}$ is singular. -/
theorem annihilatorSwapDirectSumCounterexample :
    (∀ k : Fin 2, annSwapB k ∈ altBinSubmodule 2) ∧
    IsNondegenerateBilinMap (matrixSeqBilin annSwapB) ∧
    IsNilpotentClassTwo (MatrixSeqAlg annSwapB) ∧
    Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg annSwapB)) = 1 ∧
    (∀ x y : Fin 2 → MatrixSeqAlg annSwapB,
      directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut (x * y) =
        directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut x *
          directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut y) ∧
    (∀ i j : Fin 2, ¬ IsUnit (dsBlock annSwapAut i j)) := by
  have hB_smul : ∀ k : Fin 2, annSwapB k = (![1, 0] : Fin 2 → ZMod 2) k • stdAltMatrix 1 := by
    intro k; fin_cases k <;> simp
  have hb_ne : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦
    (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h 0)
  have hNondeg :=
    isNondegenerateBilinMap_of_unidim_symplectic (isSymplecticBin_stdAltMatrix 1) hb_ne hB_smul
  have hAlt : ∀ k : Fin 2, annSwapB k ∈ altBinSubmodule 2 := by
    intro k; fin_cases k
    · exact (isSymplecticBin_stdAltMatrix 1).1
    · exact Submodule.zero_mem _
  have hFinrank : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg annSwapB)) = 1 := by
    rw [finrank_squareSubmodule_matrixSeqAlg]
    have hrange : Set.range annSwapB = {0, stdAltMatrix 1} := by
      ext M; simp only [Set.mem_range, Fin.exists_fin_two, annSwapB_zero, annSwapB_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]; exact or_comm
    have hJne : stdAltMatrix 1 ≠ 0 := fun h ↦
      (@one_ne_zero (ZMod 2) _ _) (by simpa [stdAltMatrix_apply] using congrFun (congrFun h 0) 1)
    rw [hrange, Submodule.span_insert_zero, finrank_span_singleton hJne]
  have hB21 : ∀ i j : Fin 2, dsBlockB21 annSwapAut i j = 0 := fun i j ↦
    Matrix.ext fun p q ↦ by simp
  have hUD : IsUnit (dsGlobalD annSwapAut) :=
    (isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero hB21).2
  have hsub_ne : ∀ i : Fin 2, 1 - i ≠ i := fun i ↦ by fin_cases i <;> decide
  have hsub_eq : ∀ {i j : Fin 2}, i ≠ j → 1 - i = j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hmul : ∀ x y : Fin 2 → MatrixSeqAlg annSwapB,
      directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut (x * y) =
        directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut x *
          directSumRowEquiv (fun _ ↦ annSwapB) annSwapAut y := by
    refine (directSumAut_homogeneous_unidim_iff (isSymplecticBin_stdAltMatrix 1) (by omega)
      hb_ne hB_smul annSwapAut).mpr ⟨hB21, hUD, 1, ?_, ?_⟩
    · intro j; refine ⟨1, ?_, Subgroup.one_mem _, ?_⟩
      · ext p q; simp [Matrix.one_apply]
      · ext q; fin_cases q <;> simp [Matrix.vecMul, dotProduct, hsub_ne j]
    · intro i j hij
      refine ⟨Matrix.ext fun p q ↦ by simp [hij], funext fun q ↦ ?_⟩
      fin_cases q <;> simp [Matrix.vecMul, dotProduct, hij, hsub_eq hij]
  refine ⟨hAlt, hNondeg, isNilpotentClassTwo_bilinProdAlg hNondeg, hFinrank, hmul,
    fun i j hU ↦ ?_⟩
  let U := (((isUnit_dsBlock_iff_of_dsBlockB21_eq_zero (hB21 i j)).mp hU).2).unit
  have hUval : U.val = dsBlockD annSwapAut i j := rfl
  by_cases hij : i = j
  · subst hij
    have hv0 : (![0, 1] : Fin 2 → ZMod 2) ᵥ* dsBlockD annSwapAut i i = 0 := by
      ext q; fin_cases q <;> simp [Matrix.vecMul, dotProduct, hsub_ne i]
    have h0 : (![0, 1] : Fin 2 → ZMod 2) = 0 := by
      calc (![0, 1] : Fin 2 → ZMod 2)
          = (![0, 1] ᵥ* U.val) ᵥ* U.inv := by
            rw [Matrix.vecMul_vecMul, U.val_inv, Matrix.vecMul_one]
        _ = 0 := by rw [hUval, hv0, Matrix.zero_vecMul]
    exact (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h0 1)
  · have hv0 : (![1, 0] : Fin 2 → ZMod 2) ᵥ* dsBlockD annSwapAut i j = 0 := by
      ext q; fin_cases q <;> simp [Matrix.vecMul, dotProduct, hij, hsub_eq hij]
    have h0 : (![1, 0] : Fin 2 → ZMod 2) = 0 := by
      calc (![1, 0] : Fin 2 → ZMod 2)
          = (![1, 0] ᵥ* U.val) ᵥ* U.inv := by
            rw [Matrix.vecMul_vecMul, U.val_inv, Matrix.vecMul_one]
        _ = 0 := by rw [hUval, hv0, Matrix.zero_vecMul]
    exact (@one_ne_zero (ZMod 2) _ _) (by simpa using congrFun h0 0)

/-! #### Cryptographic Countermeasures against Parallel Alternative Operations -/

/-- For $h \ge 2$ bricks with uni-dimensional square spaces, no linear map whose $(m \times m)$
blocks $A_{i,j}$ are all nonzero can be an automorphism of $\bigoplus_{i=1}^h R_i$. -/
theorem not_directSumAut_of_all_blocks_nonzero {h m d : ℕ} (hh : 2 ≤ h) (hm : 0 < m)
    {B₀ : Fin h → Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin h → Fin d → ZMod 2}
    {B : Fin h → Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hSymp : ∀ i : Fin h, IsSymplecticBin (B₀ i)) (hb : ∀ i : Fin h, b i ≠ 0)
    (hB : ∀ (i : Fin h) (k : Fin d), B i k = b i k • B₀ i)
    {G : GL (Fin h × (Fin m ⊕ Fin d)) (ZMod 2)} (hAnz : ∀ i j : Fin h, dsBlockA G i j ≠ 0) :
    ¬ ∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y := by
  intro hmul
  obtain ⟨_, _, π, _, hOff⟩ := (directSumAut_unidim_iff hSymp hm hb hB G).mp hmul
  let i₀ : Fin h := ⟨0, by omega⟩; let i₁ : Fin h := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁, Fin.ext_iff] at h
  exact hAnz (π i₀) i₁ (hOff i₀ i₁ hne).1

/-- Over any field $F$ and for any nondegenerate defining sequences $B_i$ (of arbitrary square
dimension) with $h \ge 2$ and $m > 0$, no $G \in \mathrm{GL}$ whose top-left blocks $A_{i,j}$ are
all invertible can be an automorphism of $\bigoplus_{i=1}^h \mathrm{MatrixSeqAlg}(B_i)$. -/
theorem not_directSumAut_of_all_dsBlockA_isUnit {F : Type*} [Field F] {h m d : ℕ}
    (hh : 2 ≤ h) (hm : 0 < m) {B : Fin h → Fin d → Matrix (Fin m) (Fin m) F}
    (hB : ∀ i : Fin h, IsNondegenerateBilinMap (matrixSeqBilin (B i)))
    {G : GL (Fin h × (Fin m ⊕ Fin d)) F} (hAU : ∀ i j : Fin h, IsUnit (dsBlockA G i j)) :
    ¬ ∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y := by
  intro hmul
  obtain ⟨_, _, horth⟩ := (isMulHom_directSumRowEquiv_iff hB G).mp hmul
  let i₀ : Fin h := ⟨0, by omega⟩; let i₁ : Fin h := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁, Fin.ext_iff] at h
  let U₀ := (hAU i₀ i₀).unit; let U₁ := (hAU i₁ i₀).unit
  let e₀ : Fin m → F := Pi.single ⟨0, hm⟩ 1
  have hv0 : e₀ = 0 := hB i₀ _ fun y ↦ by
    have hs0 : (e₀ ᵥ* U₀.inv) ᵥ* dsBlockA G i₀ i₀ = e₀ := by
      change (e₀ ᵥ* U₀.inv) ᵥ* U₀.val = e₀; rw [Matrix.vecMul_vecMul, U₀.inv_val, Matrix.vecMul_one]
    have hs1 : (y ᵥ* U₁.inv) ᵥ* dsBlockA G i₁ i₀ = y := by
      change (y ᵥ* U₁.inv) ᵥ* U₁.val = y; rw [Matrix.vecMul_vecMul, U₁.inv_val, Matrix.vecMul_one]
    have hL := horth i₀ i₁ i₀ hne (e₀ ᵥ* U₀.inv) (y ᵥ* U₁.inv)
    have hR := horth i₁ i₀ i₀ hne.symm (y ᵥ* U₁.inv) (e₀ ᵥ* U₀.inv)
    rw [hs0, hs1] at hL hR; exact ⟨hL, hR⟩
  exact (@one_ne_zero F _ _) (by simpa [e₀] using congrFun hv0 ⟨0, hm⟩)

/-- Block-MDS diffusion countermeasure: for $h \ge 2$, $m > 0$, and arbitrary nondegenerate $B_i$,
no $G \in \mathrm{GL}$ whose $(m + d) \times (m + d)$ blocks `dsBlock G i j` are all invertible
can induce an automorphism of $\bigoplus_{i=1}^h \mathrm{MatrixSeqAlg}(B_i)$. -/
theorem not_directSumAut_of_all_dsBlock_isUnit {F : Type*} [Field F] {h m d : ℕ}
    (hh : 2 ≤ h) (hm : 0 < m) {B : Fin h → Fin d → Matrix (Fin m) (Fin m) F}
    (hB : ∀ i : Fin h, IsNondegenerateBilinMap (matrixSeqBilin (B i)))
    {G : GL (Fin h × (Fin m ⊕ Fin d)) F} (hBU : ∀ i j : Fin h, IsUnit (dsBlock G i j)) :
    ¬ ∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y := by
  intro hmul
  have hB21 := ((isMulHom_directSumRowEquiv_iff hB G).mp hmul).1
  exact not_directSumAut_of_all_dsBlockA_isUnit hh hm hB
    (fun i j ↦ ((isUnit_dsBlock_iff_of_dsBlockB21_eq_zero (hB21 i j)).mp (hBU i j)).1) hmul

end CounterexamplesAndCountermeasures

end Papers.arxiv_2404_09315
