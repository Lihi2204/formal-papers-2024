module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2412_11604.HeisenbergExtension
import Mathlib.Data.Matrix.Basis

/-!
# Symplectic Lie Algebra Generators, Heisenberg Extensions, and Ore Localizations

This file formalizes the algebraic Lie-algebra structures of Section 5 of
Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`):

1. Block characterization of `LieAlgebra.Symplectic.sp (Fin n) R`, standard generators
   `spA`, `spB`, `spC` satisfying all commutation relations `(1352)`–`(1359)`, the injective
   embedding `glToSpLieHom : 𝔤𝔩_n →ₗ⁅R⁆ 𝔰𝔭_{2n}`, and generator basis expansion.
2. Symplectic derivation actions `spLeftDerivation`, `spRightDerivation`, and the Howe-dual
   `(𝔰𝔭_{2n}, 𝔰𝔬_n)` action `spLeftSoRightDerivation` on `MatrixHeisenberg R n`, forming the
   semidirect sums `HspLeftLieAlgebra`, `HspRightLieAlgebra`, and `HspSoLieAlgebra`, verifying
   relations `(1370)`–`(1382)` and embeddings from `𝔥𝔤𝔩_n` (`(1392)`–`(1406)`).
3. Central Ore localizations `LocalizedHspLeftUEA` and `LocalizedHspRightUEA` at the powers of
   the central Heisenberg generator `C`.

Lemma `SPLEM` and the unitary spherical subalgebra isomorphisms are formalized in
`Papers/arxiv_2412_11604/SymplecticSpherical.lean`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`):
- Section 5: `mem_sp_iff_blocks`, `spA`, `spB`, `spC`, `sp_lie_*`,
  `glToSpLieHom`, `spLeftDerivation`, `spRightDerivation`, `HspLeftLieAlgebra`,
  `HspRightLieAlgebra`, `hspL_lie_*`, `hspR_lie_*`, `hglLeftToHspLeft`, `hglRightToHspRight`.
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix OreLocalization

/-! ### 1. Symplectic Lie algebra `𝔰𝔭_{2n}` generators and relations -/

section SymplecticGenerators

variable {R : Type*} [CommRing R] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma fromBlocks_sub {l m n o : Type*}
    (A₁ A₂ : Matrix n l R) (B₁ B₂ : Matrix n m R)
    (C₁ C₂ : Matrix o l R) (D₁ D₂ : Matrix o m R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Block characterization of `LieAlgebra.Symplectic.sp (Fin n) R` (`main.tex` eq. `(1336)`):
`fromBlocks A B C D ∈ 𝔰𝔭_{2n}` iff `D = -Aᵀ`, `Bᵀ = B`, and `Cᵀ = C`. -/
theorem mem_sp_iff_blocks (A B C D : Matrix (Fin n) (Fin n) R) :
    Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) R ↔
      D = -Aᵀ ∧ Bᵀ = B ∧ Cᵀ = C := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin n) R =
      Matrix.J (Fin n) R * -(Matrix.fromBlocks A B C D) ↔ _
  rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, zero_add, add_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    exact ⟨hD.symm, neg_injective hB, hC⟩
  · rintro ⟨rfl, hB, hC⟩
    exact ⟨hC, rfl, by simp, congrArg Neg.neg hB⟩

theorem sp_toBlocks₂₂ (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    M.1.toBlocks₂₂ = -M.1.toBlocks₁₁ᵀ := by
  have h := (mem_sp_iff_blocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂).mp
    (by rw [Matrix.fromBlocks_toBlocks]; exact M.2)
  exact h.1

theorem sp_toBlocks₁₂_transpose (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    M.1.toBlocks₁₂ᵀ = M.1.toBlocks₁₂ := by
  have h := (mem_sp_iff_blocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂).mp
    (by rw [Matrix.fromBlocks_toBlocks]; exact M.2)
  exact h.2.1

theorem sp_toBlocks₂₁_transpose (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    M.1.toBlocks₂₁ᵀ = M.1.toBlocks₂₁ := by
  have h := (mem_sp_iff_blocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂).mp
    (by rw [Matrix.fromBlocks_toBlocks]; exact M.2)
  exact h.2.2

theorem sp_eq_fromBlocks (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    M.1 = Matrix.fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ (-M.1.toBlocks₁₁ᵀ) := by
  rw [← sp_toBlocks₂₂ M, Matrix.fromBlocks_toBlocks]

/-- Standard generator `a_{ij} = diag(E_{ij}, -E_{ji}) ∈ 𝔰𝔭_{2n}` (`main.tex` eq. `(1343)`). -/
def spA (i j : Fin n) : LieAlgebra.Symplectic.sp (Fin n) R :=
  ⟨Matrix.fromBlocks (Matrix.single i j 1) 0 0 (-Matrix.single j i 1), by
    rw [mem_sp_iff_blocks, Matrix.transpose_single]
    exact ⟨rfl, Matrix.transpose_zero, Matrix.transpose_zero⟩⟩

/-- Standard generator `b_{ij} = [[0, E_{ij} + E_{ji}], [0, 0]] ∈ 𝔰𝔭_{2n}`
(`main.tex` eq. `(1344)`). -/
def spB (i j : Fin n) : LieAlgebra.Symplectic.sp (Fin n) R :=
  ⟨Matrix.fromBlocks 0 (Matrix.single i j 1 + Matrix.single j i 1) 0 0, by
    rw [mem_sp_iff_blocks, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
      add_comm]
    simp⟩

/-- Standard generator `c_{ij} = [[0, 0], [E_{ij} + E_{ji}, 0]] ∈ 𝔰𝔭_{2n}`
(`main.tex` eq. `(1344)`). -/
def spC (i j : Fin n) : LieAlgebra.Symplectic.sp (Fin n) R :=
  ⟨Matrix.fromBlocks 0 0 (Matrix.single i j 1 + Matrix.single j i 1) 0, by
    rw [mem_sp_iff_blocks, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
      add_comm]
    simp⟩

@[simp]
theorem spA_val (i j : Fin n) :
    (spA i j : LieAlgebra.Symplectic.sp (Fin n) R).1 =
      Matrix.fromBlocks (Matrix.single i j 1) 0 0 (-Matrix.single j i 1) := by rfl

@[simp]
theorem spB_val (i j : Fin n) :
    (spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1 =
      Matrix.fromBlocks 0 (Matrix.single i j 1 + Matrix.single j i 1) 0 0 := by rfl

@[simp]
theorem spC_val (i j : Fin n) :
    (spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1 =
      Matrix.fromBlocks 0 0 (Matrix.single i j 1 + Matrix.single j i 1) 0 := by rfl

theorem spB_symm (i j : Fin n) :
    (spB j i : LieAlgebra.Symplectic.sp (Fin n) R) = spB i j := by
  ext : 1
  simp [add_comm]

theorem spC_symm (i j : Fin n) :
    (spC j i : LieAlgebra.Symplectic.sp (Fin n) R) = spC i j := by
  ext : 1
  simp [add_comm]

private lemma sp_bracket_val (M₁ M₂ : LieAlgebra.Symplectic.sp (Fin n) R) :
    ⁅M₁, M₂⁆.1 = M₁.1 * M₂.1 - M₂.1 * M₁.1 := rfl

private lemma single_mul_single_ite (i j k l : Fin n) :
    Matrix.single i j (1 : R) * Matrix.single k l (1 : R) =
      if j = k then Matrix.single i l 1 else 0 := by
  by_cases h : j = k
  · subst h; simp [Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne (h := h)]; simp [h]

private lemma ite_spA_val (p : Prop) [Decidable p] (i j : Fin n) :
    (if p then (spA i j : LieAlgebra.Symplectic.sp (Fin n) R) else 0).1 =
      Matrix.fromBlocks (if p then Matrix.single i j 1 else 0) 0 0
        (-(if p then Matrix.single j i 1 else 0)) := by
  split_ifs <;> simp

private lemma ite_spB_val (p : Prop) [Decidable p] (i j : Fin n) :
    (if p then (spB i j : LieAlgebra.Symplectic.sp (Fin n) R) else 0).1 =
      Matrix.fromBlocks 0 (if p then Matrix.single i j 1 + Matrix.single j i 1 else 0) 0 0 := by
  split_ifs <;> simp

private lemma ite_spC_val (p : Prop) [Decidable p] (i j : Fin n) :
    (if p then (spC i j : LieAlgebra.Symplectic.sp (Fin n) R) else 0).1 =
      Matrix.fromBlocks 0 0 (if p then Matrix.single i j 1 + Matrix.single j i 1 else 0) 0 := by
  split_ifs <;> simp

/-- `[b_{ij}, b_{kl}] = 0` in `𝔰𝔭_{2n}` (`main.tex` eq. `(1353)`). -/
@[simp]
theorem sp_lie_B_B (i j k l : Fin n) :
    ⁅(spB i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spB k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ = 0 := by
  apply Subtype.ext
  rw [sp_bracket_val, spB_val, spB_val, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- `[c_{ij}, c_{kl}] = 0` in `𝔰𝔭_{2n}` (`main.tex` eq. `(1353)`). -/
@[simp]
theorem sp_lie_C_C (i j k l : Fin n) :
    ⁅(spC i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spC k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ = 0 := by
  apply Subtype.ext
  rw [sp_bracket_val, spC_val, spC_val, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- `[a_{ij}, a_{kl}] = δ_{jk} a_{il} - δ_{il} a_{kj}` (`main.tex` eq. `(1354)`). -/
private lemma sp_val_add (x y : LieAlgebra.Symplectic.sp (Fin n) R) :
    (x + y).1 = x.1 + y.1 := by rfl

private lemma sp_val_neg (x : LieAlgebra.Symplectic.sp (Fin n) R) :
    (-x).1 = -x.1 := by rfl

private lemma sp_val_sub (x y : LieAlgebra.Symplectic.sp (Fin n) R) :
    (x - y).1 = x.1 - y.1 := by rfl

theorem sp_lie_A_A (i j k l : Fin n) :
    ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spA k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ =
      (if j = k then (spA i l : LieAlgebra.Symplectic.sp (Fin n) R) else 0) -
        (if i = l then (spA k j : LieAlgebra.Symplectic.sp (Fin n) R) else 0) := by
  apply Subtype.ext
  rw [sp_bracket_val, sp_val_sub, spA_val, spA_val, ite_spA_val, ite_spA_val,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub, fromBlocks_sub]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    add_zero, zero_add, sub_zero, single_mul_single_ite, Matrix.fromBlocks_inj, true_and]
  constructor
  · by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]
  · by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]; abel

/-- `[b_{ij}, c_{kl}] = δ_{ik} a_{jl} + δ_{jl} a_{ik} + δ_{jk} a_{il} + δ_{il} a_{jk}`
(`main.tex` eqs. `(1355)`–`(1356)`). -/
theorem sp_lie_B_C (i j k l : Fin n) :
    ⁅(spB i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spC k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ =
      (if i = k then (spA j l : LieAlgebra.Symplectic.sp (Fin n) R) else 0) +
        (if j = l then (spA i k : LieAlgebra.Symplectic.sp (Fin n) R) else 0) +
        (if j = k then (spA i l : LieAlgebra.Symplectic.sp (Fin n) R) else 0) +
        (if i = l then (spA j k : LieAlgebra.Symplectic.sp (Fin n) R) else 0) := by
  apply Subtype.ext
  rw [sp_bracket_val, sp_val_add, sp_val_add, sp_val_add, spB_val, spC_val, ite_spA_val,
    ite_spA_val, ite_spA_val, ite_spA_val, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    fromBlocks_sub, Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, zero_sub,
    add_mul, mul_add, single_mul_single_ite, Matrix.fromBlocks_inj, true_and]
  constructor
  · by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : j = k <;> by_cases h4 : i = l <;>
      simp [h1, h2, h3, h4] <;> abel
  · by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : j = k <;> by_cases h4 : i = l <;>
      simp [h1, h2, h3, h4, eq_comm] <;> abel

/-- `[a_{ij}, b_{kl}] = δ_{jk} b_{il} + δ_{jl} b_{ik}` (`main.tex` eq. `(1357)`). -/
theorem sp_lie_A_B (i j k l : Fin n) :
    ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spB k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ =
      (if j = k then (spB i l : LieAlgebra.Symplectic.sp (Fin n) R) else 0) +
        (if j = l then (spB i k : LieAlgebra.Symplectic.sp (Fin n) R) else 0) := by
  apply Subtype.ext
  rw [sp_bracket_val, sp_val_add, spA_val, spB_val, ite_spB_val, ite_spB_val,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, add_zero, zero_add, sub_zero,
    sub_neg_eq_add, add_mul, mul_add, single_mul_single_ite, Matrix.fromBlocks_inj, true_and,
    and_true]
  by_cases h1 : j = k <;> by_cases h2 : j = l <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, eq_comm] <;> abel

/-- `[a_{ij}, c_{kl}] = -δ_{ik} c_{jl} - δ_{il} c_{jk}` (`main.tex` eq. `(1358)`). -/
theorem sp_lie_A_C (i j k l : Fin n) :
    ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R),
      (spC k l : LieAlgebra.Symplectic.sp (Fin n) R)⁆ =
      -(if i = k then (spC j l : LieAlgebra.Symplectic.sp (Fin n) R) else 0) -
        (if i = l then (spC j k : LieAlgebra.Symplectic.sp (Fin n) R) else 0) := by
  apply Subtype.ext
  rw [sp_bracket_val, sp_val_sub, sp_val_neg, spA_val, spC_val,
    ite_spC_val, ite_spC_val, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    fromBlocks_sub, Matrix.fromBlocks_neg, fromBlocks_sub]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, add_zero, zero_add, sub_zero,
    neg_zero, add_mul, mul_add, single_mul_single_ite, Matrix.fromBlocks_inj, true_and, and_true]
  by_cases h1 : i = k <;> by_cases h2 : i = l <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, eq_comm] <;> abel

variable (R) (n) in
/-- Canonical block-diagonal embedding `𝔤𝔩_n(R) →ₗ⁅R⁆ 𝔰𝔭_{2n}(R)` sending
`A ↦ diag(A, -Aᵀ)` (`main.tex` eqs. `(1343)`, `(1392)`–`(1398)`). -/
def glToSpLieHom :
    Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ LieAlgebra.Symplectic.sp (Fin n) R where
  toFun A := ⟨Matrix.fromBlocks A 0 0 (-Aᵀ), by
    rw [mem_sp_iff_blocks]; exact ⟨rfl, Matrix.transpose_zero, Matrix.transpose_zero⟩⟩
  map_add' A B := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_add, Matrix.transpose_add, add_comm]
  map_smul' r A := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_smul, Matrix.transpose_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    rw [sp_bracket_val]
    change Matrix.fromBlocks (A * B - B * A) 0 0 (-(A * B - B * A)ᵀ) =
      Matrix.fromBlocks A 0 0 (-Aᵀ) * Matrix.fromBlocks B 0 0 (-Bᵀ) -
        Matrix.fromBlocks B 0 0 (-Bᵀ) * Matrix.fromBlocks A 0 0 (-Aᵀ)
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub]
    simp [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

@[simp]
theorem glToSpLieHom_val (A : Matrix (Fin n) (Fin n) R) :
    (glToSpLieHom R n A).1 = Matrix.fromBlocks A 0 0 (-Aᵀ) := by rfl

theorem glToSpLieHom_single (i j : Fin n) :
    glToSpLieHom R n (Matrix.single i j (1 : R)) = spA i j := by
  apply Subtype.ext
  simp [Matrix.transpose_single]

theorem glToSpLieHom_injective : Function.Injective (glToSpLieHom R n) := by
  intro A B h
  have hv : (glToSpLieHom R n A).1 = (glToSpLieHom R n B).1 := congrArg Subtype.val h
  simp only [glToSpLieHom_val, Matrix.fromBlocks_inj] at hv
  exact hv.1

variable (R) (n) in
/-- Product embedding `𝔤𝔩_n ⊕ 𝔤𝔩_n →ₗ⁅R⁆ 𝔰𝔭_{2n} ⊕ 𝔰𝔭_{2n}` (`main.tex` eq. `(1392)`). -/
def glProdToSpProdLieHom :
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆
      (LieAlgebra.Symplectic.sp (Fin n) R × LieAlgebra.Symplectic.sp (Fin n) R) :=
  (glToSpLieHom R n).prodMap (glToSpLieHom R n)

theorem glProdToSpProdLieHom_apply (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    glProdToSpProdLieHom R n p = (glToSpLieHom R n p.1, glToSpLieHom R n p.2) := by rfl

theorem glProdToSpProdLieHom_injective : Function.Injective (glProdToSpProdLieHom R n) :=
  glToSpLieHom_injective.prodMap glToSpLieHom_injective

private lemma matrix_eq_sum_single (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : R) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hj; simp [hj]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma symm_matrix_eq_sum_single_add {B : Matrix (Fin n) (Fin n) R} (hB : Bᵀ = B) :
    (2 : R) • B =
      ∑ i : Fin n, ∑ j : Fin n,
        B i j • (Matrix.single i j (1 : R) + Matrix.single j i (1 : R)) := by
  have h1 : B = ∑ i : Fin n, ∑ j : Fin n, B i j • Matrix.single i j (1 : R) :=
    matrix_eq_sum_single B
  have h2 : B = ∑ i : Fin n, ∑ j : Fin n, B i j • Matrix.single j i (1 : R) := by
    conv_lhs => rw [← hB, matrix_eq_sum_single Bᵀ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  calc
    (2 : R) • B = B + B := by rw [two_smul]
    _ = (∑ i, ∑ j, B i j • Matrix.single i j (1 : R)) +
        (∑ i, ∑ j, B i j • Matrix.single j i (1 : R)) := congrArg₂ (· + ·) h1 h2
    _ = ∑ i, ∑ j, B i j • (Matrix.single i j (1 : R) + Matrix.single j i (1 : R)) := by
      simp only [smul_add, Finset.sum_add_distrib]

private lemma sp_val_sum {ι : Type*} (s : Finset ι) (f : ι → LieAlgebra.Symplectic.sp (Fin n) R) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma fromBlocks_sum {ι : Type*} (s : Finset ι)
    (A B C D : ι → Matrix (Fin n) (Fin n) R) :
    ∑ x ∈ s, Matrix.fromBlocks (A x) (B x) (C x) (D x) =
      Matrix.fromBlocks (∑ x ∈ s, A x) (∑ x ∈ s, B x) (∑ x ∈ s, C x) (∑ x ∈ s, D x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih, Matrix.fromBlocks_add]

/-- Generator expansion of any element of `LieAlgebra.Symplectic.sp (Fin n) R` when `2` is
invertible in `R`. -/
theorem sp_eq_sum_generators [Invertible (2 : R)] (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    M = (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₁₁ i j • spA i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₁₂ i j • spB i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₂₁ i j • spC i j) := by
  apply Subtype.ext
  conv_lhs => rw [sp_eq_fromBlocks M]
  simp only [sp_val_add, SetLike.val_smul, sp_val_sum, spA_val, spB_val, spC_val,
    Matrix.fromBlocks_smul, smul_zero, fromBlocks_sum, Finset.sum_const_zero,
    Matrix.fromBlocks_add, add_zero, zero_add]
  congr 1
  · exact matrix_eq_sum_single M.1.toBlocks₁₁
  · rw [← symm_matrix_eq_sum_single_add (sp_toBlocks₁₂_transpose M), smul_smul,
      invOf_mul_self, one_smul]
  · rw [← symm_matrix_eq_sum_single_add (sp_toBlocks₂₁_transpose M), smul_smul,
      invOf_mul_self, one_smul]
  · have hA : M.1.toBlocks₁₁ᵀ = ∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₁₁ i j •
        Matrix.single j i (1 : R) := by
      conv_lhs => rw [matrix_eq_sum_single M.1.toBlocks₁₁]
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_single]
    rw [hA, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ (smul_neg _ _).symm

end SymplecticGenerators

/-! ### 2. Symplectic derivation actions and semidirect sums on `MatrixHeisenberg` -/

section SymplecticSemidirect

variable {R : Type*} [CommRing R] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R) (n) in
/-- The Lie automorphism `M ↦ -Mᵀ` of `LieAlgebra.Symplectic.sp (Fin n) R`. -/
def spNegTranspose :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ LieAlgebra.Symplectic.sp (Fin n) R where
  toFun M := ⟨-M.1ᵀ, by
    rw [sp_eq_fromBlocks M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
      sp_toBlocks₁₂_transpose M, sp_toBlocks₂₁_transpose M, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_neg, mem_sp_iff_blocks]
    exact ⟨by simp, by simp [sp_toBlocks₂₁_transpose M], by simp [sp_toBlocks₁₂_transpose M]⟩⟩
  map_add' M₁ M₂ := by
    apply Subtype.ext
    change -(M₁.1 + M₂.1)ᵀ = -M₁.1ᵀ + -M₂.1ᵀ
    rw [Matrix.transpose_add, neg_add]
  map_smul' r M := by
    apply Subtype.ext
    change -(r • M.1)ᵀ = r • (-M.1ᵀ)
    rw [Matrix.transpose_smul, smul_neg]
  map_lie' {M₁ M₂} := by
    apply Subtype.ext
    change -(M₁.1 * M₂.1 - M₂.1 * M₁.1)ᵀ = (-M₁.1ᵀ) * (-M₂.1ᵀ) - (-M₂.1ᵀ) * (-M₁.1ᵀ)
    simp [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

@[simp]
theorem spNegTranspose_val (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    (spNegTranspose R n M).1 = -M.1ᵀ := by rfl

private lemma trace_symm_mul_comm {S : Matrix (Fin n) (Fin n) R} (hS : Sᵀ = S)
    (U V : Matrix (Fin n) (Fin n) R) :
    (S * (U * Vᵀ)).trace = (S * (V * Uᵀ)).trace := by
  calc
    (S * (U * Vᵀ)).trace = ((S * (U * Vᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((V * Uᵀ) * S).trace := by
      simp [Matrix.transpose_mul, hS, Matrix.mul_assoc]
    _ = (S * (V * Uᵀ)).trace := Matrix.trace_mul_comm (V * Uᵀ) S

private lemma spLeft_mul_blocks (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    M.1 * Matrix.fromBlocks Y (0 : Matrix (Fin n) (Fin n) R) X 0 =
      Matrix.fromBlocks (M.1.toBlocks₁₁ * Y + M.1.toBlocks₁₂ * X)
        (0 : Matrix (Fin n) (Fin n) R)
        (M.1.toBlocks₂₁ * Y + M.1.toBlocks₂₂ * X) 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.1]
  rw [Matrix.fromBlocks_multiply]
  simp

private lemma toBlocks₁₁_add (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ := by rfl

private lemma toBlocks₁₂_add (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ := by rfl

private lemma toBlocks₂₁_add (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (A + B).toBlocks₂₁ = A.toBlocks₂₁ + B.toBlocks₂₁ := by rfl

private lemma toBlocks₂₂_add (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (A + B).toBlocks₂₂ = A.toBlocks₂₂ + B.toBlocks₂₂ := by rfl

private lemma toBlocks₁₁_smul (r : R) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (r • A).toBlocks₁₁ = r • A.toBlocks₁₁ := by rfl

private lemma toBlocks₁₂_smul (r : R) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (r • A).toBlocks₁₂ = r • A.toBlocks₁₂ := by rfl

private lemma toBlocks₂₁_smul (r : R) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (r • A).toBlocks₂₁ = r • A.toBlocks₂₁ := by rfl

private lemma toBlocks₂₂_smul (r : R) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (r • A).toBlocks₂₂ = r • A.toBlocks₂₂ := by rfl

variable (R) (n) in
/-- Left derivation action of `𝔰𝔭_{2n}(R)` on `MatrixHeisenberg R n`, sending
`(X, Y, C) ↦ (-Aᵀ X + C Y, B X + A Y, 0)` for `M = fromBlocks A B C (-Aᵀ)`
(`main.tex` eqs. `(1006)`–`(1007)`, `(1370)`–`(1375)`). -/
def spLeftDerivation :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  toFun M :=
    { toFun := fun u ↦
        ⟨M.1.toBlocks₂₂ * u.X + M.1.toBlocks₂₁ * u.Y,
          M.1.toBlocks₁₂ * u.X + M.1.toBlocks₁₁ * u.Y, 0⟩
      map_add' := fun u v ↦ by
        ext a b
        · simp only [MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y, mul_add, Matrix.add_apply]
          abel
        · simp only [MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y, mul_add, Matrix.add_apply]
          abel
        · simp
      map_smul' := fun r u ↦ by
        ext <;> simp [mul_add]
      leibniz' := fun u v ↦ by
        ext a b
        · change (M.1.toBlocks₂₂ * (0 : Matrix (Fin n) (Fin n) R) +
              M.1.toBlocks₂₁ * (0 : Matrix (Fin n) (Fin n) R)) a b = 0 - 0
          simp
        · change (M.1.toBlocks₁₂ * (0 : Matrix (Fin n) (Fin n) R) +
              M.1.toBlocks₁₁ * (0 : Matrix (Fin n) (Fin n) R)) a b = 0 - 0
          simp
        · simp only [MatrixHeisenberg.sub_C, MatrixHeisenberg.lie_C]
          change (0 : R) =
            (u.X * (M.1.toBlocks₁₂ * v.X + M.1.toBlocks₁₁ * v.Y)ᵀ -
              (M.1.toBlocks₂₂ * v.X + M.1.toBlocks₂₁ * v.Y) * u.Yᵀ).trace -
            (v.X * (M.1.toBlocks₁₂ * u.X + M.1.toBlocks₁₁ * u.Y)ᵀ -
              (M.1.toBlocks₂₂ * u.X + M.1.toBlocks₂₁ * u.Y) * v.Yᵀ).trace
          have hD := sp_toBlocks₂₂ M
          have hB := sp_toBlocks₁₂_transpose M
          have hC := sp_toBlocks₂₁_transpose M
          have h1 : (M.1.toBlocks₁₁ᵀ * (u.X * v.Yᵀ)).trace =
              (u.X * (v.Yᵀ * M.1.toBlocks₁₁ᵀ)).trace := by
            rw [Matrix.trace_mul_comm M.1.toBlocks₁₁ᵀ (u.X * v.Yᵀ), Matrix.mul_assoc]
          have h2 : (M.1.toBlocks₁₁ᵀ * (v.X * u.Yᵀ)).trace =
              (v.X * (u.Yᵀ * M.1.toBlocks₁₁ᵀ)).trace := by
            rw [Matrix.trace_mul_comm M.1.toBlocks₁₁ᵀ (v.X * u.Yᵀ), Matrix.mul_assoc]
          have h3 : (M.1.toBlocks₂₁ * (u.Y * v.Yᵀ)).trace =
              (M.1.toBlocks₂₁ * (v.Y * u.Yᵀ)).trace := trace_symm_mul_comm hC u.Y v.Y
          have h4 : (u.X * (v.Xᵀ * M.1.toBlocks₁₂)).trace =
              (v.X * (u.Xᵀ * M.1.toBlocks₁₂)).trace := by
            calc
              (u.X * (v.Xᵀ * M.1.toBlocks₁₂)).trace
                  = (M.1.toBlocks₁₂ * (u.X * v.Xᵀ)).trace := by
                    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
              _ = (M.1.toBlocks₁₂ * (v.X * u.Xᵀ)).trace := trace_symm_mul_comm hB u.X v.X
              _ = (v.X * (u.Xᵀ * M.1.toBlocks₁₂)).trace := by
                    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          rw [hD]
          simp only [Matrix.transpose_add, Matrix.transpose_mul, hB, add_mul, mul_add, neg_mul,
            Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.mul_assoc] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h3, h4]
          ring }
  map_add' M₁ M₂ := by
    ext u : 1
    ext a b
    · change ((M₁.1 + M₂.1).toBlocks₂₂ * u.X + (M₁.1 + M₂.1).toBlocks₂₁ * u.Y) a b =
        ((M₁.1.toBlocks₂₂ * u.X + M₁.1.toBlocks₂₁ * u.Y) +
          (M₂.1.toBlocks₂₂ * u.X + M₂.1.toBlocks₂₁ * u.Y)) a b
      simp only [toBlocks₂₂_add, toBlocks₂₁_add, add_mul, Matrix.add_apply]
      abel
    · change ((M₁.1 + M₂.1).toBlocks₁₂ * u.X + (M₁.1 + M₂.1).toBlocks₁₁ * u.Y) a b =
        ((M₁.1.toBlocks₁₂ * u.X + M₁.1.toBlocks₁₁ * u.Y) +
          (M₂.1.toBlocks₁₂ * u.X + M₂.1.toBlocks₁₁ * u.Y)) a b
      simp only [toBlocks₁₂_add, toBlocks₁₁_add, add_mul, Matrix.add_apply]
      abel
    · simp
  map_smul' r M := by
    ext u : 1
    ext a b
    · change ((r • M.1).toBlocks₂₂ * u.X + (r • M.1).toBlocks₂₁ * u.Y) a b = _
      simp [toBlocks₂₂_smul, toBlocks₂₁_smul, mul_add]
    · change ((r • M.1).toBlocks₁₂ * u.X + (r • M.1).toBlocks₁₁ * u.Y) a b = _
      simp [toBlocks₁₂_smul, toBlocks₁₁_smul, mul_add]
    · simp
  map_lie' {M₁ M₂} := by
    ext u : 1
    have hblk : ⁅M₁, M₂⁆.1 * Matrix.fromBlocks u.Y (0 : Matrix (Fin n) (Fin n) R) u.X 0 =
        M₁.1 * (M₂.1 * Matrix.fromBlocks u.Y (0 : Matrix (Fin n) (Fin n) R) u.X 0) -
          M₂.1 * (M₁.1 * Matrix.fromBlocks u.Y (0 : Matrix (Fin n) (Fin n) R) u.X 0) := by
      rw [sp_bracket_val, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [spLeft_mul_blocks, spLeft_mul_blocks M₂, spLeft_mul_blocks M₁, spLeft_mul_blocks M₁,
      spLeft_mul_blocks M₂, fromBlocks_sub, Matrix.fromBlocks_inj] at hblk
    rcases hblk with ⟨hY, _, hX, _⟩
    ext a b
    · change (⁅M₁, M₂⁆.1.toBlocks₂₂ * u.X + ⁅M₁, M₂⁆.1.toBlocks₂₁ * u.Y) a b =
        ((M₁.1.toBlocks₂₂ * (M₂.1.toBlocks₂₂ * u.X + M₂.1.toBlocks₂₁ * u.Y) +
            M₁.1.toBlocks₂₁ * (M₂.1.toBlocks₁₂ * u.X + M₂.1.toBlocks₁₁ * u.Y)) -
          (M₂.1.toBlocks₂₂ * (M₁.1.toBlocks₂₂ * u.X + M₁.1.toBlocks₂₁ * u.Y) +
            M₂.1.toBlocks₂₁ * (M₁.1.toBlocks₁₂ * u.X + M₁.1.toBlocks₁₁ * u.Y))) a b
      have hX' : ⁅M₁, M₂⁆.1.toBlocks₂₂ * u.X + ⁅M₁, M₂⁆.1.toBlocks₂₁ * u.Y =
          (M₁.1.toBlocks₂₂ * (M₂.1.toBlocks₂₂ * u.X + M₂.1.toBlocks₂₁ * u.Y) +
            M₁.1.toBlocks₂₁ * (M₂.1.toBlocks₁₂ * u.X + M₂.1.toBlocks₁₁ * u.Y)) -
          (M₂.1.toBlocks₂₂ * (M₁.1.toBlocks₂₂ * u.X + M₁.1.toBlocks₂₁ * u.Y) +
            M₂.1.toBlocks₂₁ * (M₁.1.toBlocks₁₂ * u.X + M₁.1.toBlocks₁₁ * u.Y)) := by
        simpa only [add_comm] using hX
      exact congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A a b) hX'
    · change (⁅M₁, M₂⁆.1.toBlocks₁₂ * u.X + ⁅M₁, M₂⁆.1.toBlocks₁₁ * u.Y) a b =
        ((M₁.1.toBlocks₁₂ * (M₂.1.toBlocks₂₂ * u.X + M₂.1.toBlocks₂₁ * u.Y) +
            M₁.1.toBlocks₁₁ * (M₂.1.toBlocks₁₂ * u.X + M₂.1.toBlocks₁₁ * u.Y)) -
          (M₂.1.toBlocks₁₂ * (M₁.1.toBlocks₂₂ * u.X + M₁.1.toBlocks₂₁ * u.Y) +
            M₂.1.toBlocks₁₁ * (M₁.1.toBlocks₁₂ * u.X + M₁.1.toBlocks₁₁ * u.Y))) a b
      have hY' : ⁅M₁, M₂⁆.1.toBlocks₁₂ * u.X + ⁅M₁, M₂⁆.1.toBlocks₁₁ * u.Y =
          (M₁.1.toBlocks₁₂ * (M₂.1.toBlocks₂₂ * u.X + M₂.1.toBlocks₂₁ * u.Y) +
            M₁.1.toBlocks₁₁ * (M₂.1.toBlocks₁₂ * u.X + M₂.1.toBlocks₁₁ * u.Y)) -
          (M₂.1.toBlocks₁₂ * (M₁.1.toBlocks₂₂ * u.X + M₁.1.toBlocks₂₁ * u.Y) +
            M₂.1.toBlocks₁₁ * (M₁.1.toBlocks₁₂ * u.X + M₁.1.toBlocks₁₁ * u.Y)) := by
        simpa only [add_comm] using hY
      exact congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A a b) hY'
    · change (0 : R) = 0 - 0; simp

@[simp]
theorem spLeftDerivation_apply_X (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spLeftDerivation R n M u).X = -(M.1.toBlocks₁₁ᵀ * u.X) + M.1.toBlocks₂₁ * u.Y := by
  change M.1.toBlocks₂₂ * u.X + M.1.toBlocks₂₁ * u.Y = _
  rw [sp_toBlocks₂₂ M, neg_mul]

@[simp]
theorem spLeftDerivation_apply_Y (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spLeftDerivation R n M u).Y = M.1.toBlocks₁₂ * u.X + M.1.toBlocks₁₁ * u.Y := by rfl

@[simp]
theorem spLeftDerivation_apply_C (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spLeftDerivation R n M u).C = 0 := by rfl

variable (R) (n) in
/-- The involutive transpose automorphism `⟨X, Y, C⟩ ↦ ⟨Xᵀ, Yᵀ, C⟩` of `MatrixHeisenberg R n`. -/
private def heisTransposeEquiv :
    MatrixHeisenberg R n ≃ₗ⁅R⁆ MatrixHeisenberg R n where
  toFun u := ⟨u.Xᵀ, u.Yᵀ, u.C⟩
  invFun u := ⟨u.Xᵀ, u.Yᵀ, u.C⟩
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  map_lie' {u v} := by
    ext
    · simp
    · simp
    · simp only [MatrixHeisenberg.lie_C, Matrix.transpose_transpose]
      rw [← Matrix.trace_transpose (u.X * v.Yᵀ - v.X * u.Yᵀ)]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_sub]
      rw [Matrix.trace_mul_comm v.Y u.Xᵀ, Matrix.trace_mul_comm u.Y v.Xᵀ]

variable (R) (n) in
private def spRightDerivAux
    (M : LieAlgebra.Symplectic.sp (Fin n) R) :
    LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  toFun u :=
    heisTransposeEquiv R n (spLeftDerivation R n (spNegTranspose R n M)
      (heisTransposeEquiv R n u))
  map_add' u v := by simp [map_add]
  map_smul' r u := by simp [map_smul]
  leibniz' u v := by
    have hinv : ∀ w : MatrixHeisenberg R n,
        heisTransposeEquiv R n (heisTransposeEquiv R n w) = w :=
      (heisTransposeEquiv R n).left_inv
    have hleib :
        (spLeftDerivation R n (spNegTranspose R n M))
          ⁅heisTransposeEquiv R n u, heisTransposeEquiv R n v⁆ =
        ⁅heisTransposeEquiv R n u,
          (spLeftDerivation R n (spNegTranspose R n M)) (heisTransposeEquiv R n v)⁆ -
        ⁅heisTransposeEquiv R n v,
          (spLeftDerivation R n (spNegTranspose R n M)) (heisTransposeEquiv R n u)⁆ :=
      (spLeftDerivation R n (spNegTranspose R n M)).leibniz'
        (heisTransposeEquiv R n u) (heisTransposeEquiv R n v)
    change heisTransposeEquiv R n (spLeftDerivation R n (spNegTranspose R n M)
      (heisTransposeEquiv R n ⁅u, v⁆)) = _
    rw [LieEquiv.map_lie, hleib, map_sub, LieEquiv.map_lie, LieEquiv.map_lie, hinv, hinv]
    rfl

variable (R) (n) in
/-- Right derivation action of `𝔰𝔭_{2n}(R)` on `MatrixHeisenberg R n`, sending
`(X, Y, C) ↦ (X Aᵀ - Y B, -X C - Y A, 0)` for `M = fromBlocks A B C (-Aᵀ)`
(`main.tex` eqs. `(1010)`–`(1011)`, `(1377)`–`(1382)`). -/
def spRightDerivation :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  toFun M := spRightDerivAux R n M
  map_add' M₁ M₂ := by
    ext u : 1; simp [spRightDerivAux, map_add]
  map_smul' r M := by
    ext u : 1; simp [spRightDerivAux, map_smul]
  map_lie' {M₁ M₂} := by
    ext u : 1
    have hinv : ∀ w : MatrixHeisenberg R n,
        heisTransposeEquiv R n (heisTransposeEquiv R n w) = w :=
      (heisTransposeEquiv R n).left_inv
    change heisTransposeEquiv R n (spLeftDerivation R n (spNegTranspose R n ⁅M₁, M₂⁆)
      (heisTransposeEquiv R n u)) = _
    rw [LieHom.map_lie, LieHom.map_lie]
    simp only [LieDerivation.commutator_apply, map_sub]
    change _ = heisTransposeEquiv R n (spLeftDerivation R n (spNegTranspose R n M₁)
        (heisTransposeEquiv R n (heisTransposeEquiv R n
          (spLeftDerivation R n (spNegTranspose R n M₂) (heisTransposeEquiv R n u))))) -
      heisTransposeEquiv R n (spLeftDerivation R n (spNegTranspose R n M₂)
        (heisTransposeEquiv R n (heisTransposeEquiv R n
          (spLeftDerivation R n (spNegTranspose R n M₁) (heisTransposeEquiv R n u)))))
    rw [hinv, hinv]

@[simp]
theorem spRightDerivation_apply_X (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spRightDerivation R n M u).X = u.X * M.1.toBlocks₁₁ᵀ - u.Y * M.1.toBlocks₁₂ := by
  change (spLeftDerivation R n (spNegTranspose R n M) ⟨u.Xᵀ, u.Yᵀ, u.C⟩).Xᵀ = _
  rw [spLeftDerivation_apply_X]
  have h11 : (spNegTranspose R n M).1.toBlocks₁₁ = -M.1.toBlocks₁₁ᵀ := by
    ext i j; simp [spNegTranspose_val, Matrix.toBlocks₁₁]
  have h21 : (spNegTranspose R n M).1.toBlocks₂₁ = -M.1.toBlocks₁₂ := by
    ext i j
    have hB := sp_toBlocks₁₂_transpose M
    have := congrFun (congrFun hB i) j
    simpa [spNegTranspose_val, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using congrArg Neg.neg this
  rw [h11, h21]
  simp [Matrix.transpose_add, Matrix.transpose_mul, sp_toBlocks₁₂_transpose M, sub_eq_add_neg]

@[simp]
theorem spRightDerivation_apply_Y (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spRightDerivation R n M u).Y = -(u.X * M.1.toBlocks₂₁) - u.Y * M.1.toBlocks₁₁ := by
  change (spLeftDerivation R n (spNegTranspose R n M) ⟨u.Xᵀ, u.Yᵀ, u.C⟩).Yᵀ = _
  rw [spLeftDerivation_apply_Y]
  have h11 : (spNegTranspose R n M).1.toBlocks₁₁ = -M.1.toBlocks₁₁ᵀ := by
    ext i j; simp [spNegTranspose_val, Matrix.toBlocks₁₁]
  have h12 : (spNegTranspose R n M).1.toBlocks₁₂ = -M.1.toBlocks₂₁ := by
    ext i j
    have hC := sp_toBlocks₂₁_transpose M
    have := congrFun (congrFun hC i) j
    simpa [spNegTranspose_val, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using congrArg Neg.neg this
  rw [h11, h12]
  simp [Matrix.transpose_add, Matrix.transpose_mul, sp_toBlocks₂₁_transpose M, sub_eq_add_neg]

@[simp]
theorem spRightDerivation_apply_C (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (spRightDerivation R n M u).C = 0 := by rfl

variable (R) (n) in
/-- Right derivation action of `𝔰𝔬_n(R)` on `MatrixHeisenberg R n` via `glProdDerivation`,
sending `(X, Y, C) ↦ (-X K, -Y K, 0)`. -/
def soRightDerivation :
    LieAlgebra.Orthogonal.so (Fin n) R →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) :=
  (glProdDerivation R n).comp
    ((LieHom.inr R (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)).comp
      (LieAlgebra.Orthogonal.so (Fin n) R).incl)

@[simp]
theorem soRightDerivation_apply_X (K : LieAlgebra.Orthogonal.so (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (soRightDerivation R n K u).X = -(u.X * K.1) := by
  have hK : K.1ᵀ = -K.1 := by
    have h : K.1 ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) R) := K.2
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] using h
  simp [soRightDerivation, glProdDerivation_apply_X, hK]

@[simp]
theorem soRightDerivation_apply_Y (K : LieAlgebra.Orthogonal.so (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (soRightDerivation R n K u).Y = -(u.Y * K.1) := by
  simp [soRightDerivation, glProdDerivation_apply_Y]

@[simp]
theorem soRightDerivation_apply_C (K : LieAlgebra.Orthogonal.so (Fin n) R)
    (u : MatrixHeisenberg R n) :
    (soRightDerivation R n K u).C = 0 := by
  simp [soRightDerivation, glProdDerivation_apply_C]

/-- Howe-dual commutativity: the left `𝔰𝔭_{2n}` derivations and right `𝔰𝔬_n` derivations on
`MatrixHeisenberg R n` commute. -/
theorem spLeftDerivation_comm_soRightDerivation (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (K : LieAlgebra.Orthogonal.so (Fin n) R) :
    ⁅spLeftDerivation R n M, soRightDerivation R n K⁆ = 0 := by
  ext u : 1
  ext a b
  · simp only [LieDerivation.commutator_apply, LieDerivation.zero_apply, MatrixHeisenberg.sub_X,
      MatrixHeisenberg.zero_X]
    have hX : (spLeftDerivation R n M (soRightDerivation R n K u)).X -
        (soRightDerivation R n K (spLeftDerivation R n M u)).X = 0 := by
      simp only [spLeftDerivation_apply_X, soRightDerivation_apply_X, soRightDerivation_apply_Y,
        mul_neg, neg_mul, neg_neg, add_mul, Matrix.mul_assoc]
      abel
    exact congrFun (congrFun hX a) b
  · simp only [LieDerivation.commutator_apply, LieDerivation.zero_apply, MatrixHeisenberg.sub_Y,
      MatrixHeisenberg.zero_Y]
    have hY : (spLeftDerivation R n M (soRightDerivation R n K u)).Y -
        (soRightDerivation R n K (spLeftDerivation R n M u)).Y = 0 := by
      simp only [spLeftDerivation_apply_Y, soRightDerivation_apply_X, soRightDerivation_apply_Y,
        mul_neg, add_mul, Matrix.mul_assoc]
      abel
    exact congrFun (congrFun hY a) b
  · simp

variable (R) (n) in
/-- Combined Howe-dual derivation action of `𝔰𝔭_{2n}(R) × 𝔰𝔬_n(R)` on `MatrixHeisenberg R n`. -/
def spLeftSoRightDerivation :
    (LieAlgebra.Symplectic.sp (Fin n) R × LieAlgebra.Orthogonal.so (Fin n) R) →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  toFun p := spLeftDerivation R n p.1 + soRightDerivation R n p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
  map_lie' {p q} := by
    have h1 : ⁅spLeftDerivation R n p.1, soRightDerivation R n q.2⁆ = 0 :=
      spLeftDerivation_comm_soRightDerivation p.1 q.2
    have h2 : ⁅soRightDerivation R n p.2, spLeftDerivation R n q.1⁆ = 0 := by
      rw [← lie_skew, spLeftDerivation_comm_soRightDerivation, neg_zero]
    change spLeftDerivation R n ⁅p.1, q.1⁆ + soRightDerivation R n ⁅p.2, q.2⁆ =
      ⁅spLeftDerivation R n p.1 + soRightDerivation R n p.2,
        spLeftDerivation R n q.1 + soRightDerivation R n q.2⁆
    simp only [LieHom.map_lie, add_lie, lie_add, h1, h2, add_zero, zero_add]

variable (R) (n) in
/-- Single-sided left symplectic Heisenberg extension `𝔥𝔰𝔭^L_{2n} = 𝔰𝔭_{2n} ⋊ ℋ^{(n)}`. -/
abbrev HspLeftLieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) (LieAlgebra.Symplectic.sp (Fin n) R)
    (spLeftDerivation R n)

variable (R) (n) in
/-- Single-sided right symplectic Heisenberg extension `𝔥𝔰𝔭^R_{2n} = 𝔰𝔭_{2n} ⋊ ℋ^{(n)}`. -/
abbrev HspRightLieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) (LieAlgebra.Symplectic.sp (Fin n) R)
    (spRightDerivation R n)

variable (R) (n) in
/-- Howe-dual symplectic-orthogonal Heisenberg extension `(𝔰𝔭_{2n} ⊕ 𝔰𝔬_n) ⋊ ℋ^{(n)}`. -/
abbrev HspSoLieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n)
    (LieAlgebra.Symplectic.sp (Fin n) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (spLeftSoRightDerivation R n)

/-! #### Named generators and commutation relations `(1370)`–`(1382)` -/

/-- Position generator `X_{ij}` in `HspLeftLieAlgebra R n`. -/
def hspLX (i j : Fin n) : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) (heisX i j)

/-- Momentum generator `Y_{ij}` in `HspLeftLieAlgebra R n`. -/
def hspLY (i j : Fin n) : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) (heisY i j)

/-- Central generator `C` in `HspLeftLieAlgebra R n`. -/
def hspLC : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) heisC

/-- Symplectic generator `a^L_{ij}` in `HspLeftLieAlgebra R n`. -/
def hspLA (i j : Fin n) : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spA i j)

/-- Symplectic generator `b^L_{ij}` in `HspLeftLieAlgebra R n`. -/
def hspLB (i j : Fin n) : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spB i j)

/-- Symplectic generator `c^L_{ij}` in `HspLeftLieAlgebra R n`. -/
def hspLCGen (i j : Fin n) : HspLeftLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spC i j)

/-- Orthogonal generator `K^L_{ij} = a^L_{ij} - a^L_{ji}` in `HspLeftLieAlgebra R n`. -/
def hspLKL (i j : Fin n) : HspLeftLieAlgebra R n :=
  hspLA i j - hspLA j i

theorem hspLX_def (i j : Fin n) :
    (hspLX i j : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) (heisX i j) := by rfl

theorem hspLY_def (i j : Fin n) :
    (hspLY i j : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) (heisY i j) := by rfl

theorem hspLC_def :
    (hspLC : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) heisC := by rfl

theorem hspLA_def (i j : Fin n) :
    (hspLA i j : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spA i j) := by rfl

theorem hspLB_def (i j : Fin n) :
    (hspLB i j : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spB i j) := by rfl

theorem hspLCGen_def (i j : Fin n) :
    (hspLCGen i j : HspLeftLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spC i j) := by rfl

theorem hspLKL_def (i j : Fin n) :
    (hspLKL i j : HspLeftLieAlgebra R n) = hspLA i j - hspLA j i := by rfl

/-- Position generator `X_{ij}` in `HspRightLieAlgebra R n`. -/
def hspRX (i j : Fin n) : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) (heisX i j)

/-- Momentum generator `Y_{ij}` in `HspRightLieAlgebra R n`. -/
def hspRY (i j : Fin n) : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) (heisY i j)

/-- Central generator `C` in `HspRightLieAlgebra R n`. -/
def hspRC : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) heisC

/-- Symplectic generator `a^R_{ij}` in `HspRightLieAlgebra R n`. -/
def hspRA (i j : Fin n) : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spA i j)

/-- Symplectic generator `b^R_{ij}` in `HspRightLieAlgebra R n`. -/
def hspRB (i j : Fin n) : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spB i j)

/-- Symplectic generator `c^R_{ij}` in `HspRightLieAlgebra R n`. -/
def hspRCGen (i j : Fin n) : HspRightLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spC i j)

/-- Orthogonal generator `K^R_{ij} = a^R_{ij} - a^R_{ji}` in `HspRightLieAlgebra R n`. -/
def hspRKR (i j : Fin n) : HspRightLieAlgebra R n :=
  hspRA i j - hspRA j i

theorem hspRX_def (i j : Fin n) :
    (hspRX i j : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) (heisX i j) := by rfl

theorem hspRY_def (i j : Fin n) :
    (hspRY i j : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) (heisY i j) := by rfl

theorem hspRC_def :
    (hspRC : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) heisC := by rfl

theorem hspRA_def (i j : Fin n) :
    (hspRA i j : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spA i j) := by rfl

theorem hspRB_def (i j : Fin n) :
    (hspRB i j : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spB i j) := by rfl

theorem hspRCGen_def (i j : Fin n) :
    (hspRCGen i j : HspRightLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spC i j) := by rfl

theorem hspRKR_def (i j : Fin n) :
    (hspRKR i j : HspRightLieAlgebra R n) = hspRA i j - hspRA j i := by rfl

private lemma semidirect_inr_inl_lie {L : Type*} [LieRing L] [LieAlgebra R L]
    (ψ : L →ₗ⁅R⁆ LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n))
    (M : L) (u : MatrixHeisenberg R n) :
    ⁅LieAlgebra.SemiDirectSum.inr ψ M, LieAlgebra.SemiDirectSum.inl ψ u⁆ =
      LieAlgebra.SemiDirectSum.inl ψ (ψ M u) := by
  simp [LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk]

theorem hspL_lie_C_right (z : HspLeftLieAlgebra R n) :
    ⁅z, (hspLC : HspLeftLieAlgebra R n)⁆ = 0 := by
  rcases z with ⟨u, M⟩
  simp only [hspLC, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk,
    heis_lie_C_right, map_zero, LieDerivation.zero_apply, sub_zero, lie_zero]
  ext
  · simp [spLeftDerivation_apply_X]
  · simp [spLeftDerivation_apply_Y]
  · simp [spLeftDerivation_apply_C]
  · rfl

theorem hspL_lie_C_left (z : HspLeftLieAlgebra R n) :
    ⁅(hspLC : HspLeftLieAlgebra R n), z⁆ = 0 := by
  rw [← lie_skew, hspL_lie_C_right, neg_zero]

theorem hspR_lie_C_right (z : HspRightLieAlgebra R n) :
    ⁅z, (hspRC : HspRightLieAlgebra R n)⁆ = 0 := by
  rcases z with ⟨u, M⟩
  simp only [hspRC, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk,
    heis_lie_C_right, map_zero, LieDerivation.zero_apply, sub_zero, lie_zero]
  ext
  · simp [spRightDerivation_apply_X]
  · simp [spRightDerivation_apply_Y]
  · simp [spRightDerivation_apply_C]
  · rfl

theorem hspR_lie_C_left (z : HspRightLieAlgebra R n) :
    ⁅(hspRC : HspRightLieAlgebra R n), z⁆ = 0 := by
  rw [← lie_skew, hspR_lie_C_right, neg_zero]

omit [CommRing R] in
private lemma toBlocks₁₁_fromBlocks (A B C D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B C D).toBlocks₁₁ = A := by rfl

omit [CommRing R] in
private lemma toBlocks₁₂_fromBlocks (A B C D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B C D).toBlocks₁₂ = B := by rfl

omit [CommRing R] in
private lemma toBlocks₂₁_fromBlocks (A B C D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B C D).toBlocks₂₁ = C := by rfl

/-- `[a^L_{ij}, X_{kl}] = -δ_{ik} X_{jl}` (`main.tex` eq. `(1006)`). -/
theorem hspL_lie_A_X (i j k l : Fin n) :
    ⁅(hspLA i j : HspLeftLieAlgebra R n), (hspLX k l : HspLeftLieAlgebra R n)⁆ =
      -(if i = k then (1 : R) else 0) • (hspLX j l : HspLeftLieAlgebra R n) := by
  rw [hspLA, hspLX, hspLX, semidirect_inr_inl_lie, ← map_smul]
  congr 1; ext a b
  · simp only [spLeftDerivation_apply_X, spA_val, toBlocks₁₁_fromBlocks,
      toBlocks₂₁_fromBlocks, heisX_X, heisX_Y, Matrix.mul_zero, add_zero,
      Matrix.transpose_single, single_mul_single_eq_ite, MatrixHeisenberg.smul_X]
    by_cases h : i = k <;> simp [h]
  · by_cases h : i = k <;> simp [spLeftDerivation_apply_Y, h]
  · by_cases h : i = k <;> simp [h]

/-- `[a^L_{ij}, Y_{kl}] = δ_{jk} Y_{il}` (`main.tex` eq. `(1007)`). -/
theorem hspL_lie_A_Y (i j k l : Fin n) :
    ⁅(hspLA i j : HspLeftLieAlgebra R n), (hspLY k l : HspLeftLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hspLY i l : HspLeftLieAlgebra R n) := by
  rw [hspLA, hspLY, hspLY, semidirect_inr_inl_lie, ← map_smul]
  congr 1; ext a b
  · by_cases h : j = k <;> simp [spLeftDerivation_apply_X, h]
  · simp only [spLeftDerivation_apply_Y, spA_val, toBlocks₁₂_fromBlocks,
      toBlocks₁₁_fromBlocks, heisY_X, heisY_Y, Matrix.mul_zero, zero_add,
      single_mul_single_eq_ite, MatrixHeisenberg.smul_Y]
  · by_cases h : j = k <;> simp [h]

/-- `[b^L_{ij}, Y_{kl}] = 0` (`main.tex` eq. `(1371)`). -/
theorem hspL_lie_B_Y (i j k l : Fin n) :
    ⁅(hspLB i j : HspLeftLieAlgebra R n), (hspLY k l : HspLeftLieAlgebra R n)⁆ = 0 := by
  simp only [hspLB, hspLY, semidirect_inr_inl_lie]
  have h0 : spLeftDerivation R n (spB i j) (heisY k l) = 0 := by
    ext <;> simp [spLeftDerivation_apply_X, spLeftDerivation_apply_Y, spB_val]
  rw [h0, map_zero]

/-- `[b^L_{ij}, X_{kl}] = δ_{jk} Y_{il} + δ_{ik} Y_{jl}` (`main.tex` eq. `(1372)`). -/
theorem hspL_lie_B_X (i j k l : Fin n) :
    ⁅(hspLB i j : HspLeftLieAlgebra R n), (hspLX k l : HspLeftLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hspLY i l : HspLeftLieAlgebra R n) +
        (if i = k then (1 : R) else 0) • (hspLY j l : HspLeftLieAlgebra R n) := by
  rw [hspLB, hspLX, hspLY, hspLY, semidirect_inr_inl_lie, ← map_smul, ← map_smul, ← map_add]
  congr 1; ext a b
  · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [spLeftDerivation_apply_X, h1, h2]
  · simp only [spLeftDerivation_apply_Y, spB_val, toBlocks₁₂_fromBlocks,
      toBlocks₁₁_fromBlocks, heisX_X, heisX_Y, Matrix.mul_zero, add_zero, add_mul,
      single_mul_single_eq_ite, MatrixHeisenberg.add_Y, MatrixHeisenberg.smul_Y, heisY_Y]
  · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]

/-- `[c^L_{ij}, X_{kl}] = 0` (`main.tex` eq. `(1373)`). -/
theorem hspL_lie_CGen_X (i j k l : Fin n) :
    ⁅(hspLCGen i j : HspLeftLieAlgebra R n), (hspLX k l : HspLeftLieAlgebra R n)⁆ = 0 := by
  simp only [hspLCGen, hspLX, semidirect_inr_inl_lie]
  have h0 : spLeftDerivation R n (spC i j) (heisX k l) = 0 := by
    ext <;> simp [spLeftDerivation_apply_X, spLeftDerivation_apply_Y, spC_val]
  rw [h0, map_zero]

/-- `[c^L_{ij}, Y_{kl}] = δ_{jk} X_{il} + δ_{ik} X_{jl}` (`main.tex` eq. `(1374)`). -/
theorem hspL_lie_CGen_Y (i j k l : Fin n) :
    ⁅(hspLCGen i j : HspLeftLieAlgebra R n), (hspLY k l : HspLeftLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hspLX i l : HspLeftLieAlgebra R n) +
        (if i = k then (1 : R) else 0) • (hspLX j l : HspLeftLieAlgebra R n) := by
  rw [hspLCGen, hspLY, hspLX, hspLX, semidirect_inr_inl_lie, ← map_smul, ← map_smul, ← map_add]
  congr 1; ext a b
  · simp only [spLeftDerivation_apply_X, spC_val, toBlocks₁₁_fromBlocks,
      toBlocks₂₁_fromBlocks, heisY_X, heisY_Y, Matrix.mul_zero, neg_zero, zero_add,
      add_mul, single_mul_single_eq_ite, MatrixHeisenberg.add_X, MatrixHeisenberg.smul_X, heisX_X]
  · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [spLeftDerivation_apply_Y, h1, h2]
  · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]

/-- `[a^R_{ij}, X_{kl}] = δ_{jl} X_{ki}` (`main.tex` eq. `(1010)`). -/
theorem hspR_lie_A_X (i j k l : Fin n) :
    ⁅(hspRA i j : HspRightLieAlgebra R n), (hspRX k l : HspRightLieAlgebra R n)⁆ =
      (if j = l then (1 : R) else 0) • (hspRX k i : HspRightLieAlgebra R n) := by
  rw [hspRA, hspRX, hspRX, semidirect_inr_inl_lie, ← map_smul]
  congr 1; ext a b
  · simp only [spRightDerivation_apply_X, spA_val, toBlocks₁₁_fromBlocks,
      toBlocks₁₂_fromBlocks, heisX_X, heisX_Y, Matrix.zero_mul, sub_zero,
      Matrix.transpose_single, single_mul_single_eq_ite, MatrixHeisenberg.smul_X]
    by_cases h : j = l <;> simp [h, eq_comm]
  · by_cases h : j = l <;> simp [spRightDerivation_apply_Y, h]
  · by_cases h : j = l <;> simp [h]

/-- `[a^R_{ij}, Y_{kl}] = -δ_{il} Y_{kj}` (`main.tex` eq. `(1011)`). -/
theorem hspR_lie_A_Y (i j k l : Fin n) :
    ⁅(hspRA i j : HspRightLieAlgebra R n), (hspRY k l : HspRightLieAlgebra R n)⁆ =
      -(if i = l then (1 : R) else 0) • (hspRY k j : HspRightLieAlgebra R n) := by
  rw [hspRA, hspRY, hspRY, semidirect_inr_inl_lie, ← map_smul]
  congr 1; ext a b
  · by_cases h : i = l <;> simp [spRightDerivation_apply_X, h]
  · simp only [spRightDerivation_apply_Y, spA_val, toBlocks₂₁_fromBlocks,
      toBlocks₁₁_fromBlocks, heisY_X, heisY_Y, Matrix.zero_mul, neg_zero, zero_sub,
      single_mul_single_eq_ite, MatrixHeisenberg.smul_Y]
    by_cases h : i = l <;> simp [h, eq_comm]
  · by_cases h : i = l <;> simp [h]

/-- `[b^R_{ij}, X_{kl}] = 0` (`main.tex` eq. `(1378)`). -/
theorem hspR_lie_B_X (i j k l : Fin n) :
    ⁅(hspRB i j : HspRightLieAlgebra R n), (hspRX k l : HspRightLieAlgebra R n)⁆ = 0 := by
  simp only [hspRB, hspRX, semidirect_inr_inl_lie]
  have h0 : spRightDerivation R n (spB i j) (heisX k l) = 0 := by
    ext <;> simp [spRightDerivation_apply_X, spRightDerivation_apply_Y, spB_val]
  rw [h0, map_zero]

/-- `[b^R_{ij}, Y_{kl}] = -δ_{il} X_{kj} - δ_{jl} X_{ki}` (`main.tex` eq. `(1379)`). -/
theorem hspR_lie_B_Y (i j k l : Fin n) :
    ⁅(hspRB i j : HspRightLieAlgebra R n), (hspRY k l : HspRightLieAlgebra R n)⁆ =
      -(if i = l then (1 : R) else 0) • (hspRX k j : HspRightLieAlgebra R n) -
        (if j = l then (1 : R) else 0) • (hspRX k i : HspRightLieAlgebra R n) := by
  rw [hspRB, hspRY, hspRX, hspRX, semidirect_inr_inl_lie, ← map_smul, ← map_smul, ← map_sub]
  congr 1; ext a b
  · simp only [spRightDerivation_apply_X, spB_val, toBlocks₁₁_fromBlocks,
      toBlocks₁₂_fromBlocks, heisY_X, heisY_Y, Matrix.zero_mul, zero_sub, mul_add,
      single_mul_single_eq_ite, MatrixHeisenberg.sub_X, MatrixHeisenberg.smul_X, heisX_X]
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm, sub_eq_add_neg]
  · by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [spRightDerivation_apply_Y, h1, h2]
  · by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- `[c^R_{ij}, Y_{kl}] = 0` (`main.tex` eq. `(1380)`). -/
theorem hspR_lie_CGen_Y (i j k l : Fin n) :
    ⁅(hspRCGen i j : HspRightLieAlgebra R n), (hspRY k l : HspRightLieAlgebra R n)⁆ = 0 := by
  simp only [hspRCGen, hspRY, semidirect_inr_inl_lie]
  have h0 : spRightDerivation R n (spC i j) (heisY k l) = 0 := by
    ext <;> simp [spRightDerivation_apply_X, spRightDerivation_apply_Y, spC_val]
  rw [h0, map_zero]

/-- `[c^R_{ij}, X_{kl}] = -δ_{il} Y_{kj} - δ_{jl} Y_{ki}` (`main.tex` eq. `(1381)`). -/
theorem hspR_lie_CGen_X (i j k l : Fin n) :
    ⁅(hspRCGen i j : HspRightLieAlgebra R n), (hspRX k l : HspRightLieAlgebra R n)⁆ =
      -(if i = l then (1 : R) else 0) • (hspRY k j : HspRightLieAlgebra R n) -
        (if j = l then (1 : R) else 0) • (hspRY k i : HspRightLieAlgebra R n) := by
  rw [hspRCGen, hspRX, hspRY, hspRY, semidirect_inr_inl_lie, ← map_smul, ← map_smul, ← map_sub]
  congr 1; ext a b
  · by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [spRightDerivation_apply_X, h1, h2]
  · simp only [spRightDerivation_apply_Y, spC_val, toBlocks₂₁_fromBlocks,
      toBlocks₁₁_fromBlocks, heisX_X, heisX_Y, Matrix.zero_mul, sub_zero, mul_add,
      single_mul_single_eq_ite, MatrixHeisenberg.sub_Y, MatrixHeisenberg.smul_Y, heisY_Y]
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm, sub_eq_add_neg]
  · by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2]

/-! #### Embeddings from `𝔥𝔤𝔩_n` into `𝔥𝔰𝔭^L_{2n}` and `𝔥𝔰𝔭^R_{2n}` (`(1392)`–`(1406)`) -/

variable (R) (n) in
/-- Left `𝔤𝔩_n` derivation action on `MatrixHeisenberg R n`. -/
def glLeftDerivation :
    Matrix (Fin n) (Fin n) R →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) :=
  (glProdDerivation R n).comp (LieHom.inl R (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R))

variable (R) (n) in
/-- Right `𝔤𝔩_n` derivation action on `MatrixHeisenberg R n`. -/
def glRightDerivation :
    Matrix (Fin n) (Fin n) R →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) :=
  (glProdDerivation R n).comp (LieHom.inr R (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R))

variable (R) (n) in
/-- Left `𝔤𝔩_n ⋊ ℋ^{(n)}` semidirect sum. -/
abbrev HglLeftLieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) (Matrix (Fin n) (Fin n) R)
    (glLeftDerivation R n)

variable (R) (n) in
/-- Right `𝔤𝔩_n ⋊ ℋ^{(n)}` semidirect sum. -/
abbrev HglRightLieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) (Matrix (Fin n) (Fin n) R)
    (glRightDerivation R n)

theorem spLeftDerivation_glToSpLieHom (A : Matrix (Fin n) (Fin n) R) :
    spLeftDerivation R n (glToSpLieHom R n A) = glLeftDerivation R n A := by
  ext u : 1; ext
  · simp [spLeftDerivation_apply_X, glLeftDerivation]
  · simp [spLeftDerivation_apply_Y, glLeftDerivation]
  · simp [spLeftDerivation_apply_C, glLeftDerivation]

theorem spRightDerivation_glToSpLieHom (B : Matrix (Fin n) (Fin n) R) :
    spRightDerivation R n (glToSpLieHom R n B) = glRightDerivation R n B := by
  ext u : 1; ext
  · simp [spRightDerivation_apply_X, glRightDerivation]
  · simp [spRightDerivation_apply_Y, glRightDerivation]
  · simp [spRightDerivation_apply_C, glRightDerivation]

variable (R) (n) in
/-- Injective Lie embedding `𝔤𝔩_n ⋊ ℋ^{(n)} →ₗ⁅R⁆ 𝔥𝔰𝔭^L_{2n}` (`main.tex` eq. `(1401)`). -/
def hglLeftToHspLeft :
    HglLeftLieAlgebra R n →ₗ⁅R⁆ HspLeftLieAlgebra R n where
  toFun z := ⟨z.left, glToSpLieHom R n z.right⟩
  map_add' x y := by ext <;> simp [map_add]
  map_smul' r x := by ext <;> simp [map_smul]
  map_lie' {x y} := by
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieHom.map_lie, spLeftDerivation_glToSpLieHom]

theorem hglLeftToHspLeft_injective : Function.Injective (hglLeftToHspLeft R n) := by
  intro x y h
  rcases x with ⟨u₁, A₁⟩; rcases y with ⟨u₂, A₂⟩
  have hL : u₁ = u₂ := congrArg LieAlgebra.SemiDirectSum.left h
  have hR : glToSpLieHom R n A₁ = glToSpLieHom R n A₂ := congrArg LieAlgebra.SemiDirectSum.right h
  exact congrArg₂ LieAlgebra.SemiDirectSum.mk hL (glToSpLieHom_injective hR)

variable (R) (n) in
/-- Injective Lie embedding `𝔤𝔩_n ⋊ ℋ^{(n)} →ₗ⁅R⁆ 𝔥𝔰𝔭^R_{2n}` (`main.tex` eq. `(1401)`). -/
def hglRightToHspRight :
    HglRightLieAlgebra R n →ₗ⁅R⁆ HspRightLieAlgebra R n where
  toFun z := ⟨z.left, glToSpLieHom R n z.right⟩
  map_add' x y := by ext <;> simp [map_add]
  map_smul' r x := by ext <;> simp [map_smul]
  map_lie' {x y} := by
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieHom.map_lie, spRightDerivation_glToSpLieHom]

theorem hglRightToHspRight_injective : Function.Injective (hglRightToHspRight R n) := by
  intro x y h
  rcases x with ⟨u₁, B₁⟩; rcases y with ⟨u₂, B₂⟩
  have hL : u₁ = u₂ := congrArg LieAlgebra.SemiDirectSum.left h
  have hR : glToSpLieHom R n B₁ = glToSpLieHom R n B₂ := congrArg LieAlgebra.SemiDirectSum.right h
  exact congrArg₂ LieAlgebra.SemiDirectSum.mk hL (glToSpLieHom_injective hR)

variable (R) (n) in
/-- Injective embedding of `HglLeftLieAlgebra R n` into `HglLieAlgebra R n`. -/
def hglLeftToHgl :
    HglLeftLieAlgebra R n →ₗ⁅R⁆ HglLieAlgebra R n where
  toFun z := ⟨z.left, (z.right, 0)⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  map_lie' {x y} := by
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, glLeftDerivation, LieHom.comp_apply,
      LieHom.inl_apply]
    congr 1
    exact Prod.ext rfl (lie_zero 0).symm

theorem hglLeftToHgl_injective : Function.Injective (hglLeftToHgl R n) := by
  intro x y h
  rcases x with ⟨u₁, A₁⟩; rcases y with ⟨u₂, A₂⟩
  have hL : u₁ = u₂ := congrArg LieAlgebra.SemiDirectSum.left h
  have hR : A₁ = A₂ := congrArg (fun z ↦ z.right.1) h
  exact congrArg₂ LieAlgebra.SemiDirectSum.mk hL hR

variable (R) (n) in
/-- Injective embedding of `HglRightLieAlgebra R n` into `HglLieAlgebra R n`. -/
def hglRightToHgl :
    HglRightLieAlgebra R n →ₗ⁅R⁆ HglLieAlgebra R n where
  toFun z := ⟨z.left, (0, z.right)⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  map_lie' {x y} := by
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, glRightDerivation, LieHom.comp_apply,
      LieHom.inr_apply]
    congr 1
    exact Prod.ext (lie_zero 0).symm rfl

theorem hglRightToHgl_injective : Function.Injective (hglRightToHgl R n) := by
  intro x y h
  rcases x with ⟨u₁, B₁⟩; rcases y with ⟨u₂, B₂⟩
  have hL : u₁ = u₂ := congrArg LieAlgebra.SemiDirectSum.left h
  have hR : B₁ = B₂ := congrArg (fun z ↦ z.right.2) h
  exact congrArg₂ LieAlgebra.SemiDirectSum.mk hL hR

/-- Generator basis expansion for `HspLeftLieAlgebra R n` when `2` is invertible. -/
theorem HspLeftLieAlgebra.eq_sum_generators [Invertible (2 : R)] (z : HspLeftLieAlgebra R n) :
    z = (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • hspLX i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • hspLY i j) +
        z.left.C • hspLC +
        (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₁ i j • hspLA i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₂ i j • hspLB i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₂₁ i j • hspLCGen i j) := by
  have hz : z = LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) z.left +
      LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) z.right := by ext <;> simp
  conv_lhs =>
    rw [hz, MatrixHeisenberg.eq_sum_generators z.left, sp_eq_sum_generators z.right]
  simp only [map_add, map_sum, map_smul, hspLX, hspLY, hspLC, hspLA, hspLB, hspLCGen]
  abel

/-- Generator basis expansion for `HspRightLieAlgebra R n` when `2` is invertible. -/
theorem HspRightLieAlgebra.eq_sum_generators [Invertible (2 : R)] (z : HspRightLieAlgebra R n) :
    z = (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • hspRX i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • hspRY i j) +
        z.left.C • hspRC +
        (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₁ i j • hspRA i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₂ i j • hspRB i j) +
        ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₂₁ i j • hspRCGen i j) := by
  have hz : z = LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) z.left +
      LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) z.right := by ext <;> simp
  conv_lhs =>
    rw [hz, MatrixHeisenberg.eq_sum_generators z.left, sp_eq_sum_generators z.right]
  simp only [map_add, map_sum, map_smul, hspRX, hspRY, hspRC, hspRA, hspRB, hspRCGen]
  abel

end SymplecticSemidirect

/-! ### 3. Central Ore localization of `U(𝔥𝔰𝔭^L_{2n})` and `U(𝔥𝔰𝔭^R_{2n})` -/

section SymplecticOreUEA

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) (n : ℕ) [CommRing R]

/-- Central element `ι(C) ∈ U(𝔥𝔰𝔭^L_{2n})`. -/
def hspLeftUEACentral : UniversalEnvelopingAlgebra R (HspLeftLieAlgebra R n) :=
  UniversalEnvelopingAlgebra.ι R hspLC

/-- Central element `ι(C) ∈ U(𝔥𝔰𝔭^R_{2n})`. -/
def hspRightUEACentral : UniversalEnvelopingAlgebra R (HspRightLieAlgebra R n) :=
  UniversalEnvelopingAlgebra.ι R hspRC

theorem hspLeftUEACentral_def :
    hspLeftUEACentral R n = UniversalEnvelopingAlgebra.ι R hspLC := by rfl

theorem hspRightUEACentral_def :
    hspRightUEACentral R n = UniversalEnvelopingAlgebra.ι R hspRC := by rfl

theorem hspLeftUEACentral_mem_center :
    hspLeftUEACentral R n ∈
      Submonoid.center (UniversalEnvelopingAlgebra R (HspLeftLieAlgebra R n)) := by
  have hcent : hspLeftUEACentral R n ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (HspLeftLieAlgebra R n)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro z
    rw [hspLeftUEACentral, ← LieHom.map_lie, hspL_lie_C_left, map_zero]
  exact hcent

theorem hspRightUEACentral_mem_center :
    hspRightUEACentral R n ∈
      Submonoid.center (UniversalEnvelopingAlgebra R (HspRightLieAlgebra R n)) := by
  have hcent : hspRightUEACentral R n ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (HspRightLieAlgebra R n)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro z
    rw [hspRightUEACentral, ← LieHom.map_lie, hspR_lie_C_left, map_zero]
  exact hcent

/-- Multiplicative submonoid generated by `C` in `U(𝔥𝔰𝔭^L_{2n})`. -/
abbrev hspLeftCentralPowers : Submonoid (UniversalEnvelopingAlgebra R (HspLeftLieAlgebra R n)) :=
  Submonoid.powers (hspLeftUEACentral R n)

/-- Multiplicative submonoid generated by `C` in `U(𝔥𝔰𝔭^R_{2n})`. -/
abbrev hspRightCentralPowers : Submonoid (UniversalEnvelopingAlgebra R (HspRightLieAlgebra R n)) :=
  Submonoid.powers (hspRightUEACentral R n)

instance instOreSetHspLeftCentralPowers : OreSet (hspLeftCentralPowers R n) :=
  OreLocalization.oreSetOfLeCenter
    (Submonoid.powers_le_center_of_mem_center (hspLeftUEACentral_mem_center R n))

instance instOreSetHspRightCentralPowers : OreSet (hspRightCentralPowers R n) :=
  OreLocalization.oreSetOfLeCenter
    (Submonoid.powers_le_center_of_mem_center (hspRightUEACentral_mem_center R n))

/-- Localized left symplectic UEA `U(𝔥𝔰𝔭^L_{2n})[C⁻¹]`. -/
abbrev LocalizedHspLeftUEA :=
  OreLocalization (hspLeftCentralPowers R n) (UniversalEnvelopingAlgebra R (HspLeftLieAlgebra R n))

/-- Localized right symplectic UEA `U(𝔥𝔰𝔭^R_{2n})[C⁻¹]`. -/
abbrev LocalizedHspRightUEA :=
  OreLocalization (hspRightCentralPowers R n)
    (UniversalEnvelopingAlgebra R (HspRightLieAlgebra R n))

/-- Unit `C` in `(LocalizedHspLeftUEA R n)ˣ`. -/
def locHspLCUnit : (LocalizedHspLeftUEA R n)ˣ :=
  OreLocalization.numeratorUnit
    (⟨hspLeftUEACentral R n, Submonoid.mem_powers _⟩ : hspLeftCentralPowers R n)

/-- Unit `C` in `(LocalizedHspRightUEA R n)ˣ`. -/
def locHspRCUnit : (LocalizedHspRightUEA R n)ˣ :=
  OreLocalization.numeratorUnit
    (⟨hspRightUEACentral R n, Submonoid.mem_powers _⟩ : hspRightCentralPowers R n)

/-- Inverse `C⁻¹` in `LocalizedHspLeftUEA R n`. -/
def hspLCInv : LocalizedHspLeftUEA R n :=
  ((locHspLCUnit R n)⁻¹ : (LocalizedHspLeftUEA R n)ˣ)

/-- Inverse `C⁻¹` in `LocalizedHspRightUEA R n`. -/
def hspRCInv : LocalizedHspRightUEA R n :=
  ((locHspRCUnit R n)⁻¹ : (LocalizedHspRightUEA R n)ˣ)

/-- Image of `X_{ij}` in `LocalizedHspLeftUEA R n`. -/
def locHspLX (i j : Fin n) : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) (hspLX i j)

/-- Image of `Y_{ij}` in `LocalizedHspLeftUEA R n`. -/
def locHspLY (i j : Fin n) : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) (hspLY i j)

/-- Image of `C` in `LocalizedHspLeftUEA R n`. -/
def locHspLC : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) hspLC

/-- Image of `a^L_{ij}` in `LocalizedHspLeftUEA R n`. -/
def locHspLA (i j : Fin n) : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) (hspLA i j)

/-- Image of `b^L_{ij}` in `LocalizedHspLeftUEA R n`. -/
def locHspLB (i j : Fin n) : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) (hspLB i j)

/-- Image of `c^L_{ij}` in `LocalizedHspLeftUEA R n`. -/
def locHspLCGen (i j : Fin n) : LocalizedHspLeftUEA R n :=
  localizedUEAIota R (hspLeftCentralPowers R n) (hspLCGen i j)

/-- Image of `X_{ij}` in `LocalizedHspRightUEA R n`. -/
def locHspRX (i j : Fin n) : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) (hspRX i j)

/-- Image of `Y_{ij}` in `LocalizedHspRightUEA R n`. -/
def locHspRY (i j : Fin n) : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) (hspRY i j)

/-- Image of `C` in `LocalizedHspRightUEA R n`. -/
def locHspRC : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) hspRC

/-- Image of `a^R_{ij}` in `LocalizedHspRightUEA R n`. -/
def locHspRA (i j : Fin n) : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) (hspRA i j)

/-- Image of `b^R_{ij}` in `LocalizedHspRightUEA R n`. -/
def locHspRB (i j : Fin n) : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) (hspRB i j)

/-- Image of `c^R_{ij}` in `LocalizedHspRightUEA R n`. -/
def locHspRCGen (i j : Fin n) : LocalizedHspRightUEA R n :=
  localizedUEAIota R (hspRightCentralPowers R n) (hspRCGen i j)

theorem locHspLCUnit_val :
    ((locHspLCUnit R n : (LocalizedHspLeftUEA R n)ˣ) : LocalizedHspLeftUEA R n) =
      locHspLC R n := by
  simp only [locHspLCUnit, locHspLC, localizedUEAIota_apply, hspLeftUEACentral]
  rfl

theorem locHspRCUnit_val :
    ((locHspRCUnit R n : (LocalizedHspRightUEA R n)ˣ) : LocalizedHspRightUEA R n) =
      locHspRC R n := by
  simp only [locHspRCUnit, locHspRC, localizedUEAIota_apply, hspRightUEACentral]
  rfl

theorem locHspLC_mul_hspLCInv : locHspLC R n * hspLCInv R n = 1 := by
  rw [← locHspLCUnit_val, hspLCInv]
  exact Units.mul_inv (locHspLCUnit R n)

theorem hspLCInv_mul_locHspLC : hspLCInv R n * locHspLC R n = 1 := by
  rw [← locHspLCUnit_val, hspLCInv]
  exact Units.inv_mul (locHspLCUnit R n)

theorem locHspRC_mul_hspRCInv : locHspRC R n * hspRCInv R n = 1 := by
  rw [← locHspRCUnit_val, hspRCInv]
  exact Units.mul_inv (locHspRCUnit R n)

theorem hspRCInv_mul_locHspRC : hspRCInv R n * locHspRC R n = 1 := by
  rw [← locHspRCUnit_val, hspRCInv]
  exact Units.inv_mul (locHspRCUnit R n)

theorem locHspLX_def (i j : Fin n) :
    locHspLX R n i j = localizedUEAIota R (hspLeftCentralPowers R n) (hspLX i j) := by rfl

theorem locHspLY_def (i j : Fin n) :
    locHspLY R n i j = localizedUEAIota R (hspLeftCentralPowers R n) (hspLY i j) := by rfl

theorem locHspLC_def :
    locHspLC R n = localizedUEAIota R (hspLeftCentralPowers R n) hspLC := by rfl

theorem locHspLA_def (i j : Fin n) :
    locHspLA R n i j = localizedUEAIota R (hspLeftCentralPowers R n) (hspLA i j) := by rfl

theorem locHspLB_def (i j : Fin n) :
    locHspLB R n i j = localizedUEAIota R (hspLeftCentralPowers R n) (hspLB i j) := by rfl

theorem locHspLCGen_def (i j : Fin n) :
    locHspLCGen R n i j = localizedUEAIota R (hspLeftCentralPowers R n) (hspLCGen i j) := by rfl

theorem locHspRX_def (i j : Fin n) :
    locHspRX R n i j = localizedUEAIota R (hspRightCentralPowers R n) (hspRX i j) := by rfl

theorem locHspRY_def (i j : Fin n) :
    locHspRY R n i j = localizedUEAIota R (hspRightCentralPowers R n) (hspRY i j) := by rfl

theorem locHspRC_def :
    locHspRC R n = localizedUEAIota R (hspRightCentralPowers R n) hspRC := by rfl

theorem locHspRA_def (i j : Fin n) :
    locHspRA R n i j = localizedUEAIota R (hspRightCentralPowers R n) (hspRA i j) := by rfl

theorem locHspRB_def (i j : Fin n) :
    locHspRB R n i j = localizedUEAIota R (hspRightCentralPowers R n) (hspRB i j) := by rfl

theorem locHspRCGen_def (i j : Fin n) :
    locHspRCGen R n i j = localizedUEAIota R (hspRightCentralPowers R n) (hspRCGen i j) := by rfl

end SymplecticOreUEA

end Papers.arxiv_2412_11604
