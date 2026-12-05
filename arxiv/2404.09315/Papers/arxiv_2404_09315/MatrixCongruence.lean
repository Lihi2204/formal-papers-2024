module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_09315.NilpotentClassTwo
public import Papers.arxiv_2404_09315.SkewSymmMatrices

/-!
# Bilinear Map Equivalence, Matrix-Space Congruence, and Automorphisms

This module formalizes equivalence of vector-valued bilinear maps, congruence of spaces of
defining matrices, the classification of algebra isomorphisms and block upper-triangular
automorphisms of nilpotent matrix-sequence algebras of class two over an arbitrary field $F$, the
specialization to uni-dimensional $R^2$, and concrete $\mathbb{F}_2$ and $\mathbb{F}_3$ examples.

## Main declarations

- **Equivalence, congruence, and automorphisms**: `AreEquivalentBilin`, `AreCongruentMatrixSpaces`,
  `matrixSeqBilin_vecMul_eq_iff`, `blockUpperMatrix`, `rowActionLinearEquiv`,
  `blockUpperLinearEquiv`, `isMulHom_blockUpperLinearEquiv_iff`, `blockUpperAlgEquiv`,
  `matrixSeqAlg_iso_tfae`, `nonempty_matrixSeqAlg_equiv_iff_areEquivalentBilin`,
  `nonempty_matrixSeqAlg_equiv_iff_areCongruentMatrixSpaces`,
  `finrank_squareSubmodule_eq_of_equiv`, `map_squareSubmodule_aut`,
  `isMulHom_rowActionLinearEquiv_iff`, `exists_blockUpper_of_nonUnitalAlgEquiv`.
- **Uni-dimensional $R^2$ case and counterexamples**: `exists_smul_eq_of_mem_span_singleton`,
  `rank_eq_of_unidim_refl`, `isMulHom_blockUpper_unidim_iso_iff`,
  `isMulHom_blockUpper_unidim_iff`, `isMulHom_blockUpper_unidim_iso_zmod2_iff`,
  `isMulHom_blockUpper_unidim_zmod2_iff`, `unidimCharThreeB`, `unidimCharThreeA`,
  `unidimCharThreeD`, `unidimCharThree_isMulHom`, `unidimCharThree_ne_congruence`.
- **Concrete matrix-space examples**: `mkMat4`, `ex43B`, `isNondegenerateBilinMap_ex43B`,
  `ex43BHat`, `ex43PhiHat`, `ex43PhiHat_eq_heisenbergF2Alg_mul`, `ex43PhiHat_restrict`,
  `ex43Equiv`, `ex49B`, `ex49C`, `rank_ex49B_zero`, `isNondegenerateBilinMap_ex49B`,
  `isNondegenerateBilinMap_ex49C`, `finrank_squareSubmodule_ex49B`,
  `squareSubmodule_ex49B_eq_annihilator`, `finrank_squareSubmodule_ex49C`,
  `span_matrixSeqBilin_ex49C`, `squareSubmodule_ex49C_eq_span`, `card_image_matrixSeqBilin_ex49B`,
  `not_areCongruentMatrixSpaces_ex49`, `not_nonempty_ex49_equiv`, `ex413B`, `ex413C`,
  `finrank_squareSubmodule_ex413B`, `finrank_squareSubmodule_ex413C`,
  `not_areCongruentMatrixSpaces_ex413`, `not_nonempty_ex413_equiv`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`, Section 4
  (`\label{sec:algebras}`):
  - `\label{defequiv}`, `\label{congruent}`, `\label{eq2}`: `AreEquivalentBilin`,
    `AreCongruentMatrixSpaces`, `matrixSeqBilin_vecMul_eq_iff`, `blockUpperAlgEquiv`,
    `matrixSeqAlg_iso_tfae`, `nonempty_matrixSeqAlg_equiv_iff_areEquivalentBilin`,
    `nonempty_matrixSeqAlg_equiv_iff_areCongruentMatrixSpaces`.
  - `\label{cor:aut}`: `blockUpperMatrix`, `rowActionLinearEquiv`, `blockUpperLinearEquiv`,
    `isMulHom_blockUpperLinearEquiv_iff`, `finrank_squareSubmodule_eq_of_equiv`,
    `map_squareSubmodule_aut`, `isMulHom_rowActionLinearEquiv_iff`,
    `exists_blockUpper_of_nonUnitalAlgEquiv`.
  - `\label{uni}`: `exists_smul_eq_of_mem_span_singleton`, `rank_eq_of_unidim_refl`,
    `isMulHom_blockUpper_unidim_iso_iff`, `isMulHom_blockUpper_unidim_iff`,
    `isMulHom_blockUpper_unidim_iso_zmod2_iff`, `isMulHom_blockUpper_unidim_zmod2_iff`.
  - `\label{esempio2}`, `\label{example1}` and Examples 4.12--4.13: `ex43B`,
    `isNondegenerateBilinMap_ex43B`, `ex43BHat`, `ex43PhiHat`, `ex43PhiHat_eq_heisenbergF2Alg_mul`,
    `ex43PhiHat_restrict`, `ex43Equiv`, `ex49B`, `ex49C`, `rank_ex49B_zero`,
    `isNondegenerateBilinMap_ex49B`, `isNondegenerateBilinMap_ex49C`,
    `finrank_squareSubmodule_ex49B`, `squareSubmodule_ex49B_eq_annihilator`,
    `finrank_squareSubmodule_ex49C`, `span_matrixSeqBilin_ex49C`, `squareSubmodule_ex49C_eq_span`,
    `card_image_matrixSeqBilin_ex49B`, `not_areCongruentMatrixSpaces_ex49`,
    `not_nonempty_ex49_equiv`, `ex413B`, `ex413C`, `finrank_squareSubmodule_ex413B`,
    `finrank_squareSubmodule_ex413C`, `not_areCongruentMatrixSpaces_ex413`,
    `not_nonempty_ex413_equiv`.
-/

@[expose] public section

open scoped Matrix NonUnitalAlgEquiv

namespace Papers.arxiv_2404_09315

/-! ### 1. Equivalence, Matrix-Space Congruence, Isomorphisms, and Automorphisms -/

section EquivalenceAndCongruence

variable {F : Type*} [Field F] {m d : ℕ}

/-- Two bilinear maps $\varphi, \psi : F^m \times F^m \to F^d$ are **equivalent** if there exist
$A \in \mathrm{GL}_m(F)$ and $D \in \mathrm{GL}_d(F)$ such that
$\varphi(x_1, x_2) D = \psi(x_1 A, x_2 A)$ for all $x_1, x_2 \in F^m$. -/
def AreEquivalentBilin (φ ψ : (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] (Fin d → F)) : Prop :=
  ∃ (A : GL (Fin m) F) (D : GL (Fin d) F),
    ∀ x₁ x₂ : Fin m → F, φ x₁ x₂ ᵥ* D.val = ψ (x₁ ᵥ* A.val) (x₂ ᵥ* A.val)

/-- Definitional equality for `AreEquivalentBilin`. -/
theorem areEquivalentBilin_def (φ ψ : (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] (Fin d → F)) :
    AreEquivalentBilin φ ψ = (∃ (A : GL (Fin m) F) (D : GL (Fin d) F),
      ∀ x₁ x₂ : Fin m → F, φ x₁ x₂ ᵥ* D.val = ψ (x₁ ᵥ* A.val) (x₂ ᵥ* A.val)) := rfl
@[simp, grind =] theorem areEquivalentBilin_iff
    {φ ψ : (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] (Fin d → F)} :
    AreEquivalentBilin φ ψ ↔ ∃ (A : GL (Fin m) F) (D : GL (Fin d) F),
      ∀ x₁ x₂ : Fin m → F, φ x₁ x₂ ᵥ* D.val = ψ (x₁ ᵥ* A.val) (x₂ ᵥ* A.val) := Iff.rfl

/-- Two matrix subspaces $\langle B_0, \dots, B_{d-1} \rangle$ and
$\langle C_0, \dots, C_{d-1} \rangle$ of $M_m(F)$ are **congruent** if
$A \langle C_0, \dots, C_{d-1} \rangle A^t = \langle B_0, \dots, B_{d-1} \rangle$ for some
$A \in \mathrm{GL}_m(F)$. -/
def AreCongruentMatrixSpaces (B C : Fin d → Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ A : GL (Fin m) F,
    (Submodule.span F (Set.range C)).map (congruenceLinearEquiv A).toLinearMap =
      Submodule.span F (Set.range B)

/-- Definitional equality for `AreCongruentMatrixSpaces`. -/
theorem areCongruentMatrixSpaces_def (B C : Fin d → Matrix (Fin m) (Fin m) F) :
    AreCongruentMatrixSpaces B C = (∃ A : GL (Fin m) F,
      (Submodule.span F (Set.range C)).map (congruenceLinearEquiv A).toLinearMap =
        Submodule.span F (Set.range B)) := rfl
@[simp, grind =] theorem areCongruentMatrixSpaces_iff {B C : Fin d → Matrix (Fin m) (Fin m) F} :
    AreCongruentMatrixSpaces B C ↔ ∃ A : GL (Fin m) F,
      (Submodule.span F (Set.range C)).map (congruenceLinearEquiv A).toLinearMap =
        Submodule.span F (Set.range B) := Iff.rfl

/-- Coordinate identity: $\varphi_B(x_1, x_2) D = \varphi_C(x_1 A, x_2 A)$ for all $x_1, x_2$
if and only if $A C_j A^t = \sum_i D_{i,j} B_i$ for every $j$. -/
theorem matrixSeqBilin_vecMul_eq_iff (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : Matrix (Fin m) (Fin m) F) (D : Matrix (Fin d) (Fin d) F) :
    (∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D = matrixSeqBilin C (x₁ ᵥ* A) (x₂ ᵥ* A)) ↔
      ∀ j : Fin d, A * C j * Aᵀ = ∑ i : Fin d, D i j • B i := by
  have hlhs : ∀ x₁ x₂ : Fin m → F, ∀ j : Fin d,
      (matrixSeqBilin B x₁ x₂ ᵥ* D) j = dotProduct x₁ ((∑ i : Fin d, D i j • B i) *ᵥ x₂) := by
    intro x₁ x₂ j; simp only [Matrix.vecMul, dotProduct, matrixSeqBilin_apply, Matrix.mulVec]
    calc ∑ i : Fin d, (∑ p : Fin m, x₁ p * ∑ q : Fin m, B i p q * x₂ q) * D i j
        = ∑ i : Fin d, ∑ p : Fin m, x₁ p * ((∑ q : Fin m, B i p q * x₂ q) * D i j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _
      _ = ∑ p : Fin m, x₁ p * ∑ i : Fin d, (∑ q : Fin m, B i p q * x₂ q) * D i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ p : Fin m, x₁ p * ∑ q : Fin m, (∑ i : Fin d, D i j • B i) p q * x₂ q := by
          refine Finset.sum_congr rfl fun p _ ↦ congrArg (x₁ p * ·) ?_
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hrhs : ∀ x₁ x₂ : Fin m → F, ∀ j : Fin d,
      matrixSeqBilin C (x₁ ᵥ* A) (x₂ ᵥ* A) j = dotProduct x₁ ((A * C j * Aᵀ) *ᵥ x₂) :=
    fun x₁ x₂ j ↦ by
      calc dotProduct (x₁ ᵥ* A) (C j *ᵥ (x₂ ᵥ* A))
          = dotProduct (x₁ ᵥ* A) ((C j * Aᵀ) *ᵥ x₂) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose A x₂]
        _ = dotProduct x₁ ((A * (C j * Aᵀ)) *ᵥ x₂) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
            exact (Matrix.dotProduct_mulVec x₁ (A * (C j * Aᵀ)) x₂).symm
        _ = dotProduct x₁ ((A * C j * Aᵀ) *ᵥ x₂) := by rw [Matrix.mul_assoc]
  refine ⟨fun h j ↦ Matrix.ext fun p q ↦ ?_,
    fun h x₁ x₂ ↦ funext fun j ↦ by rw [hlhs, hrhs, h j]⟩
  have hpq := congrFun (h (Pi.single p 1) (Pi.single q 1)) j; rw [hlhs, hrhs] at hpq
  simpa [Matrix.mulVec_single, dotProduct_single] using hpq.symm

/-- The upper block-triangular matrix $\begin{pmatrix} A & C \\ 0 & D \end{pmatrix}$ in
$M_{m+d}(F)$ acting from the right on row vectors $(x, y) \in F^m \oplus F^d$. -/
def blockUpperMatrix (A : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin m) (Fin d) F)
    (D : Matrix (Fin d) (Fin d) F) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F :=
  Matrix.fromBlocks A C 0 D

@[simp, grind =] theorem blockUpperMatrix_apply_inl_inl (A : Matrix (Fin m) (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) (i j : Fin m) :
    blockUpperMatrix A C D (Sum.inl i) (Sum.inl j) = A i j := rfl
@[simp, grind =] theorem blockUpperMatrix_apply_inl_inr (A : Matrix (Fin m) (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) (i : Fin m) (j : Fin d) :
    blockUpperMatrix A C D (Sum.inl i) (Sum.inr j) = C i j := rfl
@[simp, grind =] theorem blockUpperMatrix_apply_inr_inl (A : Matrix (Fin m) (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) (i : Fin d) (j : Fin m) :
    blockUpperMatrix A C D (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem blockUpperMatrix_apply_inr_inr (A : Matrix (Fin m) (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) (i : Fin d) (j : Fin d) :
    blockUpperMatrix A C D (Sum.inr i) (Sum.inr j) = D i j := rfl

/-- Right-multiplication linear equivalence `MatrixSeqAlg B ≃ₗ[F] MatrixSeqAlg C` induced by an
arbitrary invertible $(m+d) \times (m+d)$ matrix `M : GL (Fin m ⊕ Fin d) F`. -/
def rowActionLinearEquiv (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (M : GL (Fin m ⊕ Fin d) F) : MatrixSeqAlg B ≃ₗ[F] MatrixSeqAlg C where
  toFun a := ⟨a.fst ᵥ* M.val.toBlocks₁₁ + a.snd ᵥ* M.val.toBlocks₂₁,
    a.fst ᵥ* M.val.toBlocks₁₂ + a.snd ᵥ* M.val.toBlocks₂₂⟩
  invFun b := ⟨b.fst ᵥ* M.inv.toBlocks₁₁ + b.snd ᵥ* M.inv.toBlocks₂₁,
    b.fst ᵥ* M.inv.toBlocks₁₂ + b.snd ᵥ* M.inv.toBlocks₂₂⟩
  left_inv a := by
    have hmul : (Sum.elim a.fst a.snd ᵥ* M.val) ᵥ* M.inv = Sum.elim a.fst a.snd := by
      simp [Matrix.vecMul_vecMul]
    refine BilinProdAlg.ext ?_ ?_
    · ext j; simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, add_mul] using
        congrFun hmul (Sum.inl j)
    · ext j; simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, add_mul] using
        congrFun hmul (Sum.inr j)
  right_inv b := by
    have hmul : (Sum.elim b.fst b.snd ᵥ* M.inv) ᵥ* M.val = Sum.elim b.fst b.snd := by
      simp [Matrix.vecMul_vecMul]
    refine BilinProdAlg.ext ?_ ?_
    · ext j; simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, add_mul] using
        congrFun hmul (Sum.inl j)
    · ext j; simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, add_mul] using
        congrFun hmul (Sum.inr j)
  map_add' _ _ := BilinProdAlg.ext
    (by simp only [BilinProdAlg.fst_add, BilinProdAlg.snd_add, Matrix.add_vecMul]; abel)
    (by simp only [BilinProdAlg.fst_add, BilinProdAlg.snd_add, Matrix.add_vecMul]; abel)
  map_smul' _ _ := BilinProdAlg.ext
    (by simp [Matrix.smul_vecMul, smul_add]) (by simp [Matrix.smul_vecMul, smul_add])

@[simp, grind =] theorem rowActionLinearEquiv_apply_fst (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (M : GL (Fin m ⊕ Fin d) F) (a : MatrixSeqAlg B) :
    (rowActionLinearEquiv B C M a).fst =
      a.fst ᵥ* M.val.toBlocks₁₁ + a.snd ᵥ* M.val.toBlocks₂₁ := rfl
@[simp, grind =] theorem rowActionLinearEquiv_apply_snd (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (M : GL (Fin m ⊕ Fin d) F) (a : MatrixSeqAlg B) :
    (rowActionLinearEquiv B C M a).snd =
      a.fst ᵥ* M.val.toBlocks₁₂ + a.snd ᵥ* M.val.toBlocks₂₂ := rfl

/-- Upper block-triangular linear equivalence $(x, y) \mapsto (x A, x K + y D)$ from
`MatrixSeqAlg B` to `MatrixSeqAlg C`. -/
def blockUpperLinearEquiv (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    MatrixSeqAlg B ≃ₗ[F] MatrixSeqAlg C where
  toFun a := ⟨a.fst ᵥ* A.val, a.fst ᵥ* K + a.snd ᵥ* D.val⟩
  invFun b := ⟨b.fst ᵥ* A.inv, (b.snd - (b.fst ᵥ* A.inv) ᵥ* K) ᵥ* D.inv⟩
  left_inv a := BilinProdAlg.ext (by simp [Matrix.vecMul_vecMul]) (by
    change (a.fst ᵥ* K + a.snd ᵥ* D.val - (a.fst ᵥ* A.val ᵥ* A.inv) ᵥ* K) ᵥ* D.inv = a.snd
    have hA : a.fst ᵥ* A.val ᵥ* A.inv = a.fst := by rw [Matrix.vecMul_vecMul]; simp
    have hD : a.snd ᵥ* D.val ᵥ* D.inv = a.snd := by rw [Matrix.vecMul_vecMul]; simp
    rw [hA, add_sub_cancel_left, hD])
  right_inv b := BilinProdAlg.ext (by simp [Matrix.vecMul_vecMul]) (by
    change (b.fst ᵥ* A.inv) ᵥ* K + ((b.snd - (b.fst ᵥ* A.inv) ᵥ* K) ᵥ* D.inv) ᵥ* D.val = b.snd
    have hD : ((b.snd - (b.fst ᵥ* A.inv) ᵥ* K) ᵥ* D.inv) ᵥ* D.val =
        b.snd - (b.fst ᵥ* A.inv) ᵥ* K := by rw [Matrix.vecMul_vecMul]; simp
    rw [hD, add_sub_cancel])
  map_add' _ _ := BilinProdAlg.ext (by simp only [BilinProdAlg.fst_add, Matrix.add_vecMul])
    (by simp only [BilinProdAlg.fst_add, BilinProdAlg.snd_add, Matrix.add_vecMul]; abel)
  map_smul' _ _ := BilinProdAlg.ext
    (by simp only [BilinProdAlg.fst_smul, Matrix.smul_vecMul]; rfl)
    (by simp only [BilinProdAlg.fst_smul, BilinProdAlg.snd_smul, Matrix.smul_vecMul, smul_add]; rfl)

@[simp, grind =] theorem blockUpperLinearEquiv_apply_fst (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) (a : MatrixSeqAlg B) :
    (blockUpperLinearEquiv B C A K D a).fst = a.fst ᵥ* A.val := rfl
@[simp, grind =] theorem blockUpperLinearEquiv_apply_snd (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) (a : MatrixSeqAlg B) :
    (blockUpperLinearEquiv B C A K D a).snd = a.fst ᵥ* K + a.snd ᵥ* D.val := rfl

/-- An upper block-triangular equivalence `blockUpperLinearEquiv B C A K D` is an algebra
isomorphism if and only if $(A, D)$ establishes equivalence of `matrixSeqBilin B` and
`matrixSeqBilin C`. -/
theorem isMulHom_blockUpperLinearEquiv_iff (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    (∀ a b : MatrixSeqAlg B,
      blockUpperLinearEquiv B C A K D (a * b) =
        blockUpperLinearEquiv B C A K D a * blockUpperLinearEquiv B C A K D b) ↔
      ∀ x₁ x₂ : Fin m → F,
        matrixSeqBilin B x₁ x₂ ᵥ* D.val = matrixSeqBilin C (x₁ ᵥ* A.val) (x₂ ᵥ* A.val) := by
  refine ⟨fun h x₁ x₂ ↦ ?_, fun h a b ↦ BilinProdAlg.ext ?_ ?_⟩
  · simpa [blockUpperLinearEquiv_apply_fst, blockUpperLinearEquiv_apply_snd] using
      congrArg BilinProdAlg.snd (h ⟨x₁, 0⟩ ⟨x₂, 0⟩)
  · change (0 : Fin m → F) ᵥ* A.val = 0; exact Matrix.zero_vecMul A.val
  · change 0 ᵥ* K + matrixSeqBilin B a.fst b.fst ᵥ* D.val =
      matrixSeqBilin C (a.fst ᵥ* A.val) (b.fst ᵥ* A.val)
    rw [Matrix.zero_vecMul, zero_add]; exact h a.fst b.fst

/-- Bundle `blockUpperLinearEquiv B C A K D` as a `MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C` when
$(A, D)$ preserves the bilinear maps. -/
def blockUpperAlgEquiv (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F)
    (h : ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D.val = matrixSeqBilin C (x₁ ᵥ* A.val) (x₂ ᵥ* A.val)) :
    MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C where
  toFun := blockUpperLinearEquiv B C A K D; invFun := (blockUpperLinearEquiv B C A K D).symm
  left_inv := (blockUpperLinearEquiv B C A K D).left_inv
  right_inv := (blockUpperLinearEquiv B C A K D).right_inv
  map_add' := (blockUpperLinearEquiv B C A K D).map_add
  map_smul' := (blockUpperLinearEquiv B C A K D).map_smul
  map_mul' := (isMulHom_blockUpperLinearEquiv_iff B C A K D).mpr h

@[simp, grind =]
theorem blockUpperAlgEquiv_apply (B C : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F)
    (h : ∀ x₁ x₂ : Fin m → F,
      matrixSeqBilin B x₁ x₂ ᵥ* D.val = matrixSeqBilin C (x₁ ᵥ* A.val) (x₂ ᵥ* A.val))
    (a : MatrixSeqAlg B) :
    blockUpperAlgEquiv B C A K D h a = ⟨a.fst ᵥ* A.val, a.fst ᵥ* K + a.snd ᵥ* D.val⟩ := rfl

private lemma gl_of_linearEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (e : (n → F) ≃ₗ[F] (n → F)) : ∃ G : GL n F, ∀ v : n → F, e v = v ᵥ* G.val := by
  let mkM : ((n → F) ≃ₗ[F] (n → F)) → Matrix n n F :=
    fun f ↦ Matrix.of fun i j ↦ f (Pi.single i 1) j
  have hact : ∀ (f : (n → F) ≃ₗ[F] (n → F)) (v : n → F), f v = v ᵥ* mkM f := fun f v ↦ by
    have hv : v = ∑ i : n, v i • Pi.single i (1 : F) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    ext j; simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
      dotProduct, mkM, Matrix.of_apply]
  have hmul : ∀ (f g : (n → F) ≃ₗ[F] (n → F)), (∀ v, g (f v) = v) → mkM f * mkM g = 1 :=
    fun f g hfg ↦ Matrix.ext fun i j ↦ by
      have h := congrFun (hfg (Pi.single i 1)) j; rw [hact g, hact f, Matrix.vecMul_vecMul] at h
      simpa [Matrix.single_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  exact ⟨⟨mkM e, mkM e.symm, hmul e e.symm e.symm_apply_apply,
    hmul e.symm e e.apply_symm_apply⟩, hact e⟩

private lemma exists_blockUpper_decomp_of_nonUnitalAlgEquiv
    {B C : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hC : IsNondegenerateBilinMap (matrixSeqBilin C))
    (e : MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C) :
    ∃ (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F),
      (∀ a : MatrixSeqAlg B, e a = ⟨a.fst ᵥ* A.val, a.fst ᵥ* K + a.snd ᵥ* D.val⟩) ∧
      (∀ x₁ x₂ : Fin m → F,
        matrixSeqBilin B x₁ x₂ ᵥ* D.val = matrixSeqBilin C (x₁ ᵥ* A.val) (x₂ ᵥ* A.val)) := by
  classical
  have hsnd_zero : ∀ y : Fin d → F, (e ⟨0, y⟩).fst = 0 := fun y ↦
    (mem_annihilator_bilinProdAlg_iff hC _).mp <| (NonAssocAlgebra.annihilator_map e) ▸
      Submodule.mem_map_of_mem ((mem_annihilator_bilinProdAlg_iff hB ⟨0, y⟩).mpr rfl)
  have hsymm_fst : ∀ y : Fin d → F, (e.symm ⟨0, y⟩).fst = 0 := fun y ↦
    (mem_annihilator_bilinProdAlg_iff hB _).mp <| (NonAssocAlgebra.annihilator_map e.symm) ▸
      Submodule.mem_map_of_mem ((mem_annihilator_bilinProdAlg_iff hC ⟨0, y⟩).mpr rfl)
  let inlB : (Fin m → F) →ₗ[F] MatrixSeqAlg B :=
    { toFun := (⟨·, 0⟩), map_add' := fun _ _ ↦ BilinProdAlg.ext rfl (add_zero 0).symm,
      map_smul' := fun _ _ ↦ BilinProdAlg.ext rfl (smul_zero _).symm }
  let inrB : (Fin d → F) →ₗ[F] MatrixSeqAlg B :=
    { toFun := (⟨0, ·⟩), map_add' := fun _ _ ↦ BilinProdAlg.ext (add_zero 0).symm rfl,
      map_smul' := fun _ _ ↦ BilinProdAlg.ext (smul_zero _).symm rfl }
  let fstC : MatrixSeqAlg C →ₗ[F] (Fin m → F) :=
    { toFun := BilinProdAlg.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sndC : MatrixSeqAlg C →ₗ[F] (Fin d → F) :=
    { toFun := BilinProdAlg.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eFst : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    { toFun := fun x ↦ (e (inlB x)).fst, invFun := fun x ↦ (e.symm ⟨x, 0⟩).fst,
      left_inv := fun x ↦ by
        change (e.symm ⟨(e ⟨x, 0⟩).fst, 0⟩).fst = x
        have h := congrArg (fun z ↦ (e.symm z).fst)
          (BilinProdAlg.ext (by simp) (by simp) :
            (⟨(e ⟨x, 0⟩).fst, 0⟩ : MatrixSeqAlg C) = e ⟨x, 0⟩ - ⟨0, (e ⟨x, 0⟩).snd⟩)
        rw [map_sub, e.symm_apply_apply] at h; simpa [hsymm_fst] using h,
      right_inv := fun x ↦ by
        change (e ⟨(e.symm ⟨x, 0⟩).fst, 0⟩).fst = x
        have h := congrArg (fun z ↦ (e z).fst)
          (BilinProdAlg.ext (by simp) (by simp) :
            (⟨(e.symm ⟨x, 0⟩).fst, 0⟩ : MatrixSeqAlg B) =
              e.symm ⟨x, 0⟩ - ⟨0, (e.symm ⟨x, 0⟩).snd⟩)
        rw [map_sub, e.apply_symm_apply] at h; simpa [hsnd_zero] using h,
      map_add' := (fstC.comp ((NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp inlB)).map_add,
      map_smul' := (fstC.comp ((NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp inlB)).map_smul }
  let eSnd : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    { toFun := fun y ↦ (e (inrB y)).snd, invFun := fun y ↦ (e.symm ⟨0, y⟩).snd,
      left_inv := fun y ↦ by
        change (e.symm ⟨0, (e ⟨0, y⟩).snd⟩).snd = y
        have h : (⟨0, (e ⟨0, y⟩).snd⟩ : MatrixSeqAlg C) = e ⟨0, y⟩ :=
          BilinProdAlg.ext (hsnd_zero y).symm rfl
        exact congrArg BilinProdAlg.snd ((congrArg e.symm h).trans (e.symm_apply_apply ⟨0, y⟩)),
      right_inv := fun y ↦ by
        change (e ⟨0, (e.symm ⟨0, y⟩).snd⟩).snd = y
        have h : (⟨0, (e.symm ⟨0, y⟩).snd⟩ : MatrixSeqAlg B) = e.symm ⟨0, y⟩ :=
          BilinProdAlg.ext (hsymm_fst y).symm rfl
        exact congrArg BilinProdAlg.snd ((congrArg e h).trans (e.apply_symm_apply ⟨0, y⟩)),
      map_add' := (sndC.comp ((NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp inrB)).map_add,
      map_smul' := (sndC.comp ((NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp inrB)).map_smul }
  obtain ⟨A, hA⟩ := gl_of_linearEquiv eFst; obtain ⟨D, hD⟩ := gl_of_linearEquiv eSnd
  let K : Matrix (Fin m) (Fin d) F := Matrix.of fun i j ↦ (e ⟨Pi.single i 1, 0⟩).snd j
  have hK : ∀ x : Fin m → F, (e ⟨x, 0⟩).snd = x ᵥ* K := fun x ↦ by
    let lK := sndC.comp ((NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp inlB)
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : F) := by ext j; simp [Pi.single_apply]
    change lK x = x ᵥ* K; conv_lhs => rw [hx, map_sum]
    ext j; simp [lK, map_smul, Matrix.vecMul, dotProduct, K, inlB, sndC]
  have he_form : ∀ a : MatrixSeqAlg B,
      e a = ⟨a.fst ᵥ* A.val, a.fst ᵥ* K + a.snd ᵥ* D.val⟩ := fun a ↦ by
    have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := BilinProdAlg.ext (add_zero _).symm (zero_add _).symm
    have hsplit : e a = e ⟨a.fst, 0⟩ + e ⟨0, a.snd⟩ := by rw [← map_add, ← ha]
    refine BilinProdAlg.ext ?_ ?_
    · have h1 := congrArg BilinProdAlg.fst hsplit
      rw [BilinProdAlg.fst_add, hsnd_zero, add_zero] at h1; exact h1.trans (hA a.fst)
    · have h2 := congrArg BilinProdAlg.snd hsplit
      rw [BilinProdAlg.snd_add, hK a.fst] at h2; exact h2.trans (congrArg _ (hD a.snd))
  refine ⟨A, K, D, he_form, fun x₁ x₂ ↦ ?_⟩
  have hmul := congrArg BilinProdAlg.snd (map_mul e ⟨x₁, 0⟩ ⟨x₂, 0⟩)
  have hL : (e (⟨x₁, 0⟩ * ⟨x₂, 0⟩)).snd = matrixSeqBilin B x₁ x₂ ᵥ* D.val := by
    change (e ⟨0, matrixSeqBilin B x₁ x₂⟩).snd = _; rw [he_form]; simp [Matrix.zero_vecMul]
  have hR : (e ⟨x₁, 0⟩ * e ⟨x₂, 0⟩).snd = matrixSeqBilin C (x₁ ᵥ* A.val) (x₂ ᵥ* A.val) := by
    rw [he_form ⟨x₁, 0⟩, he_form ⟨x₂, 0⟩]; rfl
  rw [← hL, ← hR, hmul]

private noncomputable def complRestrictEquiv {U : Type*} [AddCommGroup U] [Module F U]
    (T : (Fin d → F) →ₗ[F] U) (hT : Function.Surjective T)
    (W : Submodule F (Fin d → F)) (hW : IsCompl (LinearMap.ker T) W) :
    { e : W ≃ₗ[F] U // ∀ w : W, e w = T w } :=
  ⟨LinearEquiv.ofBijective (T.domRestrict W)
    ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h ↦ Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
        hW.disjoint _ (by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h)
        (W.sub_mem hw₁ hw₂))),
    fun u ↦ by
      obtain ⟨v, rfl⟩ := hT u
      have hv : v ∈ LinearMap.ker T ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hv
      exact ⟨⟨w, hw⟩, by rw [← hkw]; simp [LinearMap.mem_ker.mp hk]⟩⟩, fun _ ↦ rfl⟩

private lemma areEquivalentBilin_of_areCongruentMatrixSpaces
    {B C : Fin d → Matrix (Fin m) (Fin m) F} (h : AreCongruentMatrixSpaces B C) :
    AreEquivalentBilin (matrixSeqBilin B) (matrixSeqBilin C) := by
  classical
  obtain ⟨A, hmap⟩ := h
  let mkT : (M : Fin d → Matrix (Fin m) (Fin m) F) →
      (Fin d → F) →ₗ[F] Submodule.span F (Set.range M) := fun M ↦
    { toFun := fun v ↦ ⟨∑ i : Fin d, v i • M i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩,
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib]),
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hsurj : ∀ M : Fin d → Matrix (Fin m) (Fin m) F, Function.Surjective (mkT M) := by
    intro M ⟨X, hX⟩; induction hX using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨Pi.single i 1, Subtype.ext (by simp [mkT, Pi.single_apply])⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨ux, hux⟩ := hx; obtain ⟨uy, huy⟩ := hy
      exact ⟨ux + uy, by rw [map_add, hux, huy]; rfl⟩
    | smul c _ _ hx => obtain ⟨ux, hux⟩ := hx; exact ⟨c • ux, by rw [map_smul, hux]; rfl⟩
  let T_B := mkT B; let T_C := mkT C
  let conjIso : ↥(Submodule.span F (Set.range C)) ≃ₗ[F] ↥(Submodule.span F (Set.range B)) :=
    { toFun := fun ⟨X, hX⟩ ↦ ⟨congruenceLinearEquiv A X, hmap ▸ Submodule.mem_map_of_mem hX⟩,
      invFun := fun ⟨Y, hY⟩ ↦ ⟨(congruenceLinearEquiv A).symm Y, by
        obtain ⟨X, hX, hXY⟩ := Submodule.mem_map.mp (hmap.symm ▸ hY)
        rw [← hXY, LinearEquiv.coe_coe, (congruenceLinearEquiv A).symm_apply_apply]; exact hX⟩,
      left_inv := fun ⟨X, _⟩ ↦ Subtype.ext ((congruenceLinearEquiv A).symm_apply_apply X),
      right_inv := fun ⟨Y, _⟩ ↦ Subtype.ext ((congruenceLinearEquiv A).apply_symm_apply Y),
      map_add' := fun ⟨X₁, _⟩ ⟨X₂, _⟩ ↦ Subtype.ext ((congruenceLinearEquiv A).map_add X₁ X₂),
      map_smul' := fun c ⟨X, _⟩ ↦ Subtype.ext ((congruenceLinearEquiv A).map_smul c X) }
  have hker_dim : Module.finrank F (LinearMap.ker T_C) = Module.finrank F (LinearMap.ker T_B) := by
    have hrc := LinearMap.finrank_range_add_finrank_ker T_C
    have hrb := LinearMap.finrank_range_add_finrank_ker T_B
    rw [LinearMap.range_eq_top.mpr (hsurj C), finrank_top] at hrc
    rw [LinearMap.range_eq_top.mpr (hsurj B), finrank_top, ← conjIso.finrank_eq] at hrb; omega
  let kerIso := LinearEquiv.ofFinrankEq (LinearMap.ker T_C) (LinearMap.ker T_B) hker_dim
  obtain ⟨W_C, hWC⟩ := Submodule.exists_isCompl (LinearMap.ker T_C)
  obtain ⟨W_B, hWB⟩ := Submodule.exists_isCompl (LinearMap.ker T_B)
  let wCp := complRestrictEquiv T_C (hsurj C) W_C hWC
  let wBp := complRestrictEquiv T_B (hsurj B) W_B hWB
  let wIso : W_C ≃ₗ[F] W_B := (wCp.1.trans conjIso).trans wBp.1.symm
  let eFd : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    (Submodule.prodEquivOfIsCompl (LinearMap.ker T_C) W_C hWC).symm.trans
      ((LinearEquiv.prodCongr kerIso wIso).trans
        (Submodule.prodEquivOfIsCompl (LinearMap.ker T_B) W_B hWB))
  have heFd_comm : ∀ v : Fin d → F, T_B (eFd v) = conjIso (T_C v) := fun v ↦ by
    obtain ⟨⟨k, w⟩, hkw⟩ :=
      (Submodule.prodEquivOfIsCompl (LinearMap.ker T_C) W_C hWC).surjective v
    have hev : eFd v = (kerIso k : Fin d → F) + (wIso w : Fin d → F) := by rw [← hkw]; simp [eFd]
    rw [hev, map_add, LinearMap.mem_ker.mp (kerIso k).2, zero_add]
    have hw_eq : T_B (wIso w : Fin d → F) = conjIso (T_C (w : Fin d → F)) := by
      have h1 := wBp.1.apply_symm_apply (conjIso (wCp.1 w))
      change wBp.1 (wIso w) = conjIso (wCp.1 w) at h1; rwa [wBp.2, wCp.2] at h1
    have hsplit : (k : Fin d → F) + (w : Fin d → F) = v := hkw
    rw [hw_eq, ← hsplit, map_add, LinearMap.mem_ker.mp k.2, zero_add]
  obtain ⟨G, hG⟩ := gl_of_linearEquiv eFd
  let D : GL (Fin d) F := ⟨G.valᵀ, G.invᵀ,
    by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  refine ⟨A, D, (matrixSeqBilin_vecMul_eq_iff B C A.val D.val).mpr fun j ↦ ?_⟩
  have hcomm := congrArg Subtype.val (heFd_comm (Pi.single j (1 : F)))
  have hL : (T_B (eFd (Pi.single j (1 : F))) : Matrix (Fin m) (Fin m) F) =
      ∑ i : Fin d, D.val i j • B i := by
    change ∑ i : Fin d, eFd (Pi.single j (1 : F)) i • B i = _
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • B i) ?_
    rw [hG]; simp [D, Matrix.single_vecMul]
  have hTCj : (T_C (Pi.single j (1 : F)) : Matrix (Fin m) (Fin m) F) = C j := by
    change ∑ i : Fin d, (Pi.single j (1 : F) : Fin d → F) i • C i = C j
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
  have hR : (conjIso (T_C (Pi.single j (1 : F))) : Matrix (Fin m) (Fin m) F) =
      A.val * C j * A.valᵀ := by
    change congruenceLinearEquiv A (T_C (Pi.single j (1 : F)) : Matrix (Fin m) (Fin m) F) = _
    rw [congruenceLinearEquiv_apply, hTCj]
  rw [← hL, ← hR, hcomm]

/-- For nondegenerate defining matrix sequences $B, C$ of size $m \times m$ and length $d$,
algebra isomorphism `MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C`, bilinear equivalence
`AreEquivalentBilin`, and matrix-space congruence `AreCongruentMatrixSpaces` are pairwise
equivalent. -/
theorem matrixSeqAlg_iso_tfae {B C : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hC : IsNondegenerateBilinMap (matrixSeqBilin C)) :
    List.TFAE [Nonempty (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C),
      AreEquivalentBilin (matrixSeqBilin B) (matrixSeqBilin C), AreCongruentMatrixSpaces B C] := by
  tfae_have 1 → 2 := by
    rintro ⟨e⟩
    obtain ⟨A, _, D, -, heq⟩ := exists_blockUpper_decomp_of_nonUnitalAlgEquiv hB hC e
    exact ⟨A, D, heq⟩
  tfae_have 2 → 3 := fun ⟨A, D, h⟩ ↦ by
    rw [matrixSeqBilin_vecMul_eq_iff] at h
    refine ⟨A, le_antisymm ?_ ?_⟩
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      change congruenceLinearEquiv A (C j) ∈ Submodule.span F (Set.range B)
      rw [congruenceLinearEquiv_apply, h j]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      change B i ∈ (Submodule.span F (Set.range C)).map (congruenceLinearEquiv A).toLinearMap
      rw [Submodule.mem_map]
      refine ⟨∑ j : Fin d, D.inv j i • C j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      rw [LinearEquiv.coe_coe, map_sum]; simp_rw [map_smul, congruenceLinearEquiv_apply, h]
      calc ∑ j : Fin d, D.inv j i • ∑ l : Fin d, D.val l j • B l
          = ∑ l : Fin d, (∑ j : Fin d, D.val l j * D.inv j i) • B l := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • B l) (mul_comm _ _)
        _ = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) F) l i • B l := by
            refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • B l) ?_
            change (D.val * D.inv) l i = _; simp
        _ = B i := by simp [Matrix.one_apply]
  tfae_have 3 → 2 := areEquivalentBilin_of_areCongruentMatrixSpaces
  tfae_have 2 → 1 := fun ⟨A, D, h⟩ ↦ ⟨blockUpperAlgEquiv B C A 0 D h⟩
  tfae_finish

/-- Nondegenerate matrix algebras `MatrixSeqAlg B` and `MatrixSeqAlg C` are isomorphic if and
only if their bilinear maps are equivalent. -/
theorem nonempty_matrixSeqAlg_equiv_iff_areEquivalentBilin
    {B C : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hC : IsNondegenerateBilinMap (matrixSeqBilin C)) :
    Nonempty (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C) ↔
      AreEquivalentBilin (matrixSeqBilin B) (matrixSeqBilin C) :=
  (matrixSeqAlg_iso_tfae hB hC).out 1 2

/-- Nondegenerate matrix algebras `MatrixSeqAlg B` and `MatrixSeqAlg C` are isomorphic if and
only if their spaces of defining matrices are congruent. -/
theorem nonempty_matrixSeqAlg_equiv_iff_areCongruentMatrixSpaces
    {B C : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hC : IsNondegenerateBilinMap (matrixSeqBilin C)) :
    Nonempty (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg C) ↔ AreCongruentMatrixSpaces B C :=
  (matrixSeqAlg_iso_tfae hB hC).out 1 3

/-- An invertible block matrix `M` acts via `rowActionLinearEquiv B B M` as an algebra
automorphism of a nondegenerate `MatrixSeqAlg B` if and only if its bottom-left block is zero
($M = \begin{pmatrix} A & C \\ 0 & D \end{pmatrix}$) and the diagonal blocks $(A, D)$ establish
self-equivalence of `matrixSeqBilin B`. -/
theorem isMulHom_rowActionLinearEquiv_iff {B : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B)) (M : GL (Fin m ⊕ Fin d) F) :
    (∀ a b : MatrixSeqAlg B,
      rowActionLinearEquiv B B M (a * b) =
        rowActionLinearEquiv B B M a * rowActionLinearEquiv B B M b) ↔
      M.val.toBlocks₂₁ = 0 ∧
        ∀ x₁ x₂ : Fin m → F,
          matrixSeqBilin B x₁ x₂ ᵥ* M.val.toBlocks₂₂ =
            matrixSeqBilin B (x₁ ᵥ* M.val.toBlocks₁₁) (x₂ ᵥ* M.val.toBlocks₁₁) := by
  constructor
  · intro hmul
    have hy_ann : ∀ y : Fin d → F, (rowActionLinearEquiv B B M ⟨0, y⟩).fst = 0 := fun y ↦
      hB _ fun z ↦ by
        obtain ⟨u, hu⟩ := (rowActionLinearEquiv B B M).surjective ⟨z, 0⟩
        have hL : rowActionLinearEquiv B B M (⟨0, y⟩ * u) = 0 := by
          rw [show (⟨0, y⟩ * u : MatrixSeqAlg B) = 0 from BilinProdAlg.ext rfl (by simp), map_zero]
        have hR : rowActionLinearEquiv B B M (u * ⟨0, y⟩) = 0 := by
          rw [show (u * ⟨0, y⟩ : MatrixSeqAlg B) = 0 from BilinProdAlg.ext rfl (by simp), map_zero]
        rw [hmul, hu] at hL hR
        exact ⟨congrArg (fun p : MatrixSeqAlg B ↦ p.snd) hL,
          congrArg (fun p : MatrixSeqAlg B ↦ p.snd) hR⟩
    have h21 : M.val.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ by
      simpa [rowActionLinearEquiv_apply_fst, Matrix.zero_vecMul, zero_add] using
        congrFun (hy_ann (Pi.single i 1)) j
    refine ⟨h21, fun x₁ x₂ ↦ ?_⟩
    simpa [rowActionLinearEquiv_apply_fst, rowActionLinearEquiv_apply_snd, h21,
      Matrix.zero_vecMul, Matrix.vecMul_zero, add_zero] using
      congrArg BilinProdAlg.snd (hmul ⟨x₁, 0⟩ ⟨x₂, 0⟩)
  · rintro ⟨h21, heq⟩ a b
    refine BilinProdAlg.ext (by
      change (rowActionLinearEquiv B B M (a * b)).fst = 0
      simp [rowActionLinearEquiv_apply_fst, Matrix.zero_vecMul, h21]) ?_
    simp only [rowActionLinearEquiv_apply_fst, rowActionLinearEquiv_apply_snd,
      BilinProdAlg.fst_mul, BilinProdAlg.snd_mul, Matrix.zero_vecMul, zero_add, h21,
      Matrix.vecMul_zero, add_zero]
    exact heq a.fst b.fst

/-- Every automorphism of `MatrixSeqAlg B` (when `matrixSeqBilin B` is nondegenerate) is
given by `blockUpperAlgEquiv B B A K D h` for invertible $A, D$ establishing self-equivalence
(equivalently, self-congruence) of `matrixSeqBilin B`. -/
theorem exists_blockUpper_of_nonUnitalAlgEquiv {B : Fin d → Matrix (Fin m) (Fin m) F}
    (hB : IsNondegenerateBilinMap (matrixSeqBilin B))
    (e : MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B) :
    ∃ (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F)
      (h : ∀ x₁ x₂ : Fin m → F,
        matrixSeqBilin B x₁ x₂ ᵥ* D.val = matrixSeqBilin B (x₁ ᵥ* A.val) (x₂ ᵥ* A.val)),
      e = blockUpperAlgEquiv B B A K D h := by
  obtain ⟨A, K, D, he, hself⟩ := exists_blockUpper_decomp_of_nonUnitalAlgEquiv hB hB e
  exact ⟨A, K, D, hself, NonUnitalAlgEquiv.ext fun a ↦
    (he a).trans (blockUpperAlgEquiv_apply B B A K D hself a).symm⟩

end EquivalenceAndCongruence

section SquareSubmoduleInvariance

/-- Any non-unital algebra equivalence between finite-dimensional algebras over a field $F$
preserves the dimension of the square ideal $R^2$. -/
theorem finrank_squareSubmodule_eq_of_equiv {F R S : Type*} [Field F]
    [NonUnitalNonAssocSemiring R] [Module F R] [Module.Finite F R]
    [NonUnitalNonAssocSemiring S] [Module F S] [Module.Finite F S]
    (e : R ≃ₙₐ[F] S) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F R) =
      Module.finrank F (NonAssocAlgebra.squareSubmodule F S) := by
  have hL := LinearEquiv.lift_rank_eq
    ((NonAssocAlgebra.squareSubmodule F R).equivMapOfInjective
      (NonAssocAlgebra.toLinearEquiv e).toLinearMap (NonAssocAlgebra.toLinearEquiv e).injective)
  rw [NonAssocAlgebra.squareSubmodule_map e,
    ← Submodule.finrank_eq_rank F R (NonAssocAlgebra.squareSubmodule F R),
    ← Submodule.finrank_eq_rank F S (NonAssocAlgebra.squareSubmodule F S),
    Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_inj] at hL
  exact hL

/-- Every algebra automorphism preserves the square ideal $R^2$. -/
theorem map_squareSubmodule_aut {F R : Type*} [CommSemiring F]
    [NonUnitalNonAssocSemiring R] [Module F R] (e : R ≃ₙₐ[F] R) :
    (NonAssocAlgebra.squareSubmodule F R).map (NonAssocAlgebra.toLinearEquiv e).toLinearMap =
      NonAssocAlgebra.squareSubmodule F R :=
  NonAssocAlgebra.squareSubmodule_map e

end SquareSubmoduleInvariance

/-! ### 2. Uni-Dimensional $R^2$ Case and Counterexamples -/

section UniDimensional

variable {F : Type*} [Field F] {m d : ℕ}

/-- If every defining matrix `B k` lies in the $F$-span of a single matrix `B₀`, then there exist
scalars `b : Fin d → F` with `B k = b k • B₀` for all `k`. -/
theorem exists_smul_eq_of_mem_span_singleton {B₀ : Matrix (Fin m) (Fin m) F}
    {B : Fin d → Matrix (Fin m) (Fin m) F}
    (hspan : ∀ k : Fin d, B k ∈ Submodule.span F ({B₀} : Set (Matrix (Fin m) (Fin m) F))) :
    ∃ b : Fin d → F, ∀ k : Fin d, B k = b k • B₀ := by
  choose c hc using fun k ↦ Submodule.mem_span_singleton.mp (hspan k)
  exact ⟨c, fun k ↦ (hc k).symm⟩

/-- If `B k = b k • B₀` and `B₀` is symmetric or skew-symmetric with `matrixSeqBilin B`
nondegenerate, then `B₀` has full rank `m`. -/
theorem rank_eq_of_unidim_refl {B₀ : Matrix (Fin m) (Fin m) F}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (b : Fin d → F) (hB : ∀ k, B k = b k • B₀)
    (hrefl : B₀ᵀ = B₀ ∨ B₀ᵀ = -B₀)
    (hnd : IsNondegenerateBilinMap (matrixSeqBilin B)) :
    B₀.rank = m := by
  have hreflB : ∀ k : Fin d, (B k)ᵀ = B k ∨ (B k)ᵀ = -B k := fun k ↦ by
    rw [hB k, Matrix.transpose_smul, ← smul_neg]
    exact hrefl.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
  have hrank_concat :=
    (isNondegenerateBilinMap_matrixSeqBilin_iff_rank_horizConcat B hreflB).mp hnd
  have hle : (horizConcat B).rank ≤ B₀.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    let mapRow : (Fin m → F) →ₗ[F] (Fin d × Fin m → F) :=
      { toFun := fun v (k, j) ↦ b k * v j,
        map_add' := fun u v ↦ funext fun ⟨k, j⟩ ↦ mul_add (b k) (u j) (v j),
        map_smul' := fun c v ↦ funext fun ⟨k, j⟩ ↦ by
          change b k * (c * v j) = c * (b k * v j); ring }
    have hsub : Submodule.span F (Set.range (horizConcat B).row) ≤
        (Submodule.span F (Set.range B₀.row)).map mapRow := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨B₀.row i, Submodule.subset_span ⟨i, rfl⟩, funext fun ⟨k, j⟩ ↦ ?_⟩
      simp [mapRow, Matrix.row, horizConcat_apply, hB k]
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hle_m : B₀.rank ≤ m := B₀.rank_le_height; omega

/-- Isomorphism characterization for uni-dimensional $R^2$ algebras over any field $F$:
`blockUpperLinearEquiv B₁ B₂ A K D` is an algebra isomorphism
`MatrixSeqAlg B₁ ≃ₙₐ[F] MatrixSeqAlg B₂` if and only if
$A B_{02} A^t = c B_{01}$ and $b_1 D = c b_2$ for some $c \in F^\times$. -/
theorem isMulHom_blockUpper_unidim_iso_iff
    {B₀₁ B₀₂ : Matrix (Fin m) (Fin m) F}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F} (b₁ b₂ : Fin d → F)
    (hB₁ : ∀ k, B₁ k = b₁ k • B₀₁) (hB₂ : ∀ k, B₂ k = b₂ k • B₀₂)
    (hb₂ : b₂ ≠ 0) (hB₀₁ : B₀₁ ≠ 0) (hB₀₂ : B₀₂ ≠ 0)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    (∀ x y : MatrixSeqAlg B₁,
      blockUpperLinearEquiv B₁ B₂ A K D (x * y) =
        blockUpperLinearEquiv B₁ B₂ A K D x * blockUpperLinearEquiv B₁ B₂ A K D y) ↔
      ∃ c : Fˣ, A.val * B₀₂ * A.valᵀ = (c : F) • B₀₁ ∧ b₁ ᵥ* D.val = (c : F) • b₂ := by
  rw [isMulHom_blockUpperLinearEquiv_iff, matrixSeqBilin_vecMul_eq_iff]
  constructor
  · intro h
    have hD_b : ∀ j : Fin d, b₂ j • (A.val * B₀₂ * A.valᵀ) = (b₁ ᵥ* D.val) j • B₀₁ := fun j ↦ by
      have hj := h j; rw [hB₂ j, Matrix.mul_smul, Matrix.smul_mul] at hj; rw [hj]
      simp only [Matrix.vecMul, dotProduct, hB₁, smul_smul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (b₁ i)]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb₂
    let c₀ : F := (b₁ ᵥ* D.val) j₀ * (b₂ j₀)⁻¹
    have hAB : A.val * B₀₂ * A.valᵀ = c₀ • B₀₁ := by
      calc A.val * B₀₂ * A.valᵀ = (b₂ j₀)⁻¹ • (b₂ j₀ • (A.val * B₀₂ * A.valᵀ)) := by
            rw [smul_smul, inv_mul_cancel₀ hj₀, one_smul]
        _ = (b₂ j₀)⁻¹ • ((b₁ ᵥ* D.val) j₀ • B₀₁) := by rw [hD_b j₀]
        _ = c₀ • B₀₁ := by rw [smul_smul, mul_comm]
    have hc₀ : c₀ ≠ 0 := fun h0 ↦ hB₀₂ (by
      rw [h0, zero_smul] at hAB
      have h1 := congrArg (congruenceLinearEquiv A).symm hAB; rw [map_zero] at h1
      change (congruenceLinearEquiv A).symm (congruenceLinearEquiv A B₀₂) = 0 at h1
      rwa [LinearEquiv.symm_apply_apply] at h1)
    refine ⟨Units.mk0 c₀ hc₀, hAB, funext fun j ↦ ?_⟩
    have hj := hD_b j; rw [hAB, smul_smul] at hj
    obtain ⟨p, q, hpq⟩ : ∃ p q, B₀₁ p q ≠ 0 := by
      by_contra hall; push Not at hall; exact hB₀₁ (Matrix.ext hall)
    have hpq_eq := congrFun (congrFun hj p) q
    simp only [Matrix.smul_apply, smul_eq_mul] at hpq_eq
    have hfin : (b₁ ᵥ* D.val) j = b₂ j * c₀ := (mul_left_inj' hpq).mp hpq_eq.symm
    change (b₁ ᵥ* D.val) j = c₀ * b₂ j; rw [hfin, mul_comm]
  · rintro ⟨c, hA, hD⟩ j
    have hj : (b₁ ᵥ* D.val) j = (c : F) * b₂ j := congrFun hD j
    rw [hB₂ j, Matrix.mul_smul, Matrix.smul_mul, hA, smul_smul, mul_comm (b₂ j), ← hj]
    simp only [Matrix.vecMul, dotProduct, hB₁, smul_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (b₁ i)]

/-- Over an arbitrary field $F$, when `B k = b k • B₀` with `b ≠ 0` and `B₀ ≠ 0`, a block
upper-triangular map `blockUpperLinearEquiv B B A K D` is an algebra automorphism of
`MatrixSeqAlg B` if and only if $A B_0 A^t = c B_0$ and $b D = c b$ for some $c \in F^\times$. -/
theorem isMulHom_blockUpper_unidim_iff {B₀ : Matrix (Fin m) (Fin m) F}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (b : Fin d → F) (hB : ∀ k, B k = b k • B₀)
    (hb : b ≠ 0) (hB₀ : B₀ ≠ 0)
    (A : GL (Fin m) F) (K : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    (∀ x y : MatrixSeqAlg B,
      blockUpperLinearEquiv B B A K D (x * y) =
        blockUpperLinearEquiv B B A K D x * blockUpperLinearEquiv B B A K D y) ↔
      ∃ c : Fˣ, A.val * B₀ * A.valᵀ = (c : F) • B₀ ∧ b ᵥ* D.val = (c : F) • b :=
  isMulHom_blockUpper_unidim_iso_iff b b hB hB hb hB₀ hB₀ A K D

/-- Over $\mathbb{F}_2$, the only scalar unit is $1$, so `isMulHom_blockUpper_unidim_iso_iff`
reduces to $A B_{02} A^t = B_{01}$ and $b_1 D = b_2$. -/
theorem isMulHom_blockUpper_unidim_iso_zmod2_iff
    {B₀₁ B₀₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (b₁ b₂ : Fin d → ZMod 2)
    (hB₁ : ∀ k, B₁ k = b₁ k • B₀₁) (hB₂ : ∀ k, B₂ k = b₂ k • B₀₂)
    (hb₂ : b₂ ≠ 0) (hB₀₁ : B₀₁ ≠ 0) (hB₀₂ : B₀₂ ≠ 0)
    (A : GL (Fin m) (ZMod 2)) (K : Matrix (Fin m) (Fin d) (ZMod 2)) (D : GL (Fin d) (ZMod 2)) :
    (∀ x y : MatrixSeqAlg B₁,
      blockUpperLinearEquiv B₁ B₂ A K D (x * y) =
        blockUpperLinearEquiv B₁ B₂ A K D x * blockUpperLinearEquiv B₁ B₂ A K D y) ↔
      A.val * B₀₂ * A.valᵀ = B₀₁ ∧ b₁ ᵥ* D.val = b₂ := by
  rw [isMulHom_blockUpper_unidim_iso_iff b₁ b₂ hB₁ hB₂ hb₂ hB₀₁ hB₀₂ A K D]
  exact ⟨fun ⟨c, hA, hD⟩ ↦ by cases Subsingleton.elim c 1; simpa using And.intro hA hD,
    fun ⟨hA, hD⟩ ↦ ⟨1, by simpa using hA, by simpa using hD⟩⟩

/-- Over $\mathbb{F}_2$, the only scalar unit is $1$, so `isMulHom_blockUpper_unidim_iff`
reduces to $A B_0 A^t = B_0$ and $b D = b$. -/
theorem isMulHom_blockUpper_unidim_zmod2_iff {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (b : Fin d → ZMod 2)
    (hB : ∀ k, B k = b k • B₀) (hb : b ≠ 0) (hB₀ : B₀ ≠ 0)
    (A : GL (Fin m) (ZMod 2)) (K : Matrix (Fin m) (Fin d) (ZMod 2)) (D : GL (Fin d) (ZMod 2)) :
    (∀ x y : MatrixSeqAlg B,
      blockUpperLinearEquiv B B A K D (x * y) =
        blockUpperLinearEquiv B B A K D x * blockUpperLinearEquiv B B A K D y) ↔
      A.val * B₀ * A.valᵀ = B₀ ∧ b ᵥ* D.val = b :=
  isMulHom_blockUpper_unidim_iso_zmod2_iff b b hB hB hb hB₀ hB₀ A K D

/-- Full-rank skew-symmetric defining matrix $B_0 = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}$
over `ZMod 3` witnessing non-trivial unit scaling in the uni-dimensional $R^2$ case. -/
def unidimCharThreeB : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0

/-- The diagonal scaling matrix `diag(1, 2) : GL (Fin 2) (ZMod 3)`. -/
def unidimCharThreeA : GL (Fin 2) (ZMod 3) :=
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 2]
  have hM : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ⟨M, M, hM, hM⟩

/-- The scaling matrix `[[2]] : GL (Fin 1) (ZMod 3)`. -/
def unidimCharThreeD : GL (Fin 1) (ZMod 3) :=
  let M : Matrix (Fin 1) (Fin 1) (ZMod 3) := Matrix.of fun _ _ ↦ 2
  have hM : M * M = 1 := by ext i j; fin_cases i; fin_cases j; decide
  ⟨M, M, hM, hM⟩

/-- `(unidimCharThreeA, 0, unidimCharThreeD)` defines an algebra automorphism of
`MatrixSeqAlg unidimCharThreeB` over `ZMod 3`. -/
theorem unidimCharThree_isMulHom :
    ∀ x y : MatrixSeqAlg unidimCharThreeB,
      blockUpperLinearEquiv unidimCharThreeB unidimCharThreeB
          unidimCharThreeA 0 unidimCharThreeD (x * y) =
        blockUpperLinearEquiv unidimCharThreeB unidimCharThreeB
            unidimCharThreeA 0 unidimCharThreeD x *
          blockUpperLinearEquiv unidimCharThreeB unidimCharThreeB
            unidimCharThreeA 0 unidimCharThreeD y := by
  rw [isMulHom_blockUpper_unidim_iff (B₀ := unidimCharThreeB 0) ![1] (fun k ↦ by fin_cases k; simp)
    (fun h ↦ by simpa using congrFun h 0)
    (fun h ↦ by simpa [unidimCharThreeB] using congrFun (congrFun h 0) 1)]
  refine ⟨Units.mk0 (2 : ZMod 3) (by decide),
    by ext i j; fin_cases i <;> fin_cases j <;> decide, by ext i; fin_cases i; decide⟩

/-- Yet `unidimCharThreeA * B₀ * unidimCharThreeAᵀ ≠ B₀` and `b ᵥ* unidimCharThreeD ≠ b`. -/
theorem unidimCharThree_ne_congruence :
    unidimCharThreeA.val * unidimCharThreeB 0 * unidimCharThreeA.valᵀ ≠ unidimCharThreeB 0 ∧
      (![1] : Fin 1 → ZMod 3) ᵥ* unidimCharThreeD.val ≠ ![1] :=
  ⟨fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide),
   fun h ↦ absurd (congrFun h 0) (by decide)⟩

end UniDimensional

/-! ### 3. Concrete Matrix-Space Examples -/

section ConcreteExamples

/-- Helper constructor for $4 \times 4$ matrices from four $4$-element rows (avoiding nested 2D
matrix literals). -/
def mkMat4 {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j ↦ match i with | 0 => r0 j | 1 => r1 j | 2 => r2 j | 3 => r3 j

@[simp, grind =] theorem mkMat4_zero {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (j : Fin 4) :
    mkMat4 r0 r1 r2 r3 0 j = r0 j := rfl
@[simp, grind =] theorem mkMat4_one {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (j : Fin 4) :
    mkMat4 r0 r1 r2 r3 1 j = r1 j := rfl
@[simp, grind =] theorem mkMat4_two {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (j : Fin 4) :
    mkMat4 r0 r1 r2 r3 2 j = r2 j := rfl
@[simp, grind =] theorem mkMat4_three {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (j : Fin 4) :
    mkMat4 r0 r1 r2 r3 3 j = r3 j := rfl

/-- Single $2 \times 2$ alternating defining matrix
$B_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{F}_2$. -/
def ex43B : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- The bilinear map defined by `ex43B` on $\mathbb{F}_2^2$ is two-sided nondegenerate. -/
theorem isNondegenerateBilinMap_ex43B : IsNondegenerateBilinMap (matrixSeqBilin ex43B) :=
  fun x hx ↦ by
    have h0 : x 0 = 0 := by
      simpa [ex43B, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hx ![0, 1]).1 0
    have h1 : x 1 = 0 := by
      simpa [ex43B, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hx ![1, 0]).1 0
    ext i; fin_cases i <;> assumption

/-- Extended $3 \times 3$ matrix $\widehat{B} = \mathrm{diag}(J_2, 0)$ over $\mathbb{F}_2$
representing the full algebra product on $\mathbb{F}_2^3$. -/
def ex43BHat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Extended bilinear map $\widehat{\varphi} : \mathbb{F}_2^3 \times \mathbb{F}_2^3 \to
\mathbb{F}_2^3$, $(x, y) \mapsto (0, 0, x \widehat{B} y^t)$. -/
def ex43PhiHat : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ ![0, 0, dotProduct x (ex43BHat *ᵥ y)])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp [add_dotProduct])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [smul_dotProduct])
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp [Matrix.mulVec_add, dotProduct_add])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [Matrix.mulVec_smul, dotProduct_smul])

@[simp, grind =] theorem ex43PhiHat_apply (x y : Fin 3 → ZMod 2) :
    ex43PhiHat x y = ![0, 0, dotProduct x (ex43BHat *ᵥ y)] := rfl

/-- Evaluating `ex43PhiHat` reproduces the product of `heisenbergF2Alg` on $\mathbb{F}_2^3$. -/
theorem ex43PhiHat_eq_heisenbergF2Alg_mul (x y : Fin 3 → ZMod 2) :
    ex43PhiHat x y = heisenbergF2Alg.mul x y := by
  ext i; fin_cases i <;>
    simp [ex43PhiHat_apply, ex43BHat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      heisenbergF2Alg_mul_apply]

/-- Restricting `ex43PhiHat` to the complement $\langle e_1, e_2 \rangle = \{(x_1, x_2, 0)\}$ of
$\mathrm{Ann}(R) = \langle e_3 \rangle$ recovers `matrixSeqBilin ex43B`. -/
theorem ex43PhiHat_restrict (x y : Fin 2 → ZMod 2) :
    ex43PhiHat ![x 0, x 1, 0] ![y 0, y 1, 0] = ![0, 0, matrixSeqBilin ex43B x y 0] := by
  ext i; fin_cases i <;>
    simp [ex43PhiHat_apply, ex43BHat, ex43B, matrixSeqBilin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two]

/-- Algebra equivalence identifying `MatrixSeqAlg ex43B` with `heisenbergF2Alg` on
$\mathbb{F}_2^3$. -/
def ex43Equiv : MatrixSeqAlg ex43B ≃ₙₐ[ZMod 2] BinaryAltAlgStr.WithAlg heisenbergF2Alg where
  toFun a := BinaryAltAlgStr.WithAlg.ofR ![a.fst 0, a.fst 1, a.snd 0]
  invFun x := ⟨![x.toR 0, x.toR 1], ![x.toR 2]⟩
  left_inv a := BilinProdAlg.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i; rfl)
  right_inv x := BinaryAltAlgStr.WithAlg.ext (by ext i; fin_cases i <;> rfl)
  map_add' _ _ := BinaryAltAlgStr.WithAlg.ext (by ext i; fin_cases i <;> simp)
  map_smul' _ _ := BinaryAltAlgStr.WithAlg.ext (by ext i; fin_cases i <;> simp)
  map_mul' _ _ := BinaryAltAlgStr.WithAlg.ext (by
    ext i; fin_cases i <;> simp [ex43B, matrixSeqBilin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, heisenbergF2Alg_mul_apply])

private lemma rank_four_of_inv4 (M N : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (h1 : M * N = 1) (h2 : N * M = 1) : M.rank = 4 :=
  rank_eq_iff_isUnit.mpr ⟨⟨M, N, h1, h2⟩, rfl⟩

/-- Four linearly independent $4 \times 4$ alternating matrices $(B_1, B_2, B_3, B_4)$ over
$\mathbb{F}_2$ whose bilinear image omits $(0, 1, 0, 0)$. -/
def ex49B : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![mkMat4 ![0, 0, 1, 1] ![0, 0, 1, 0] ![1, 1, 0, 1] ![1, 0, 1, 0],
    mkMat4 ![0, 0, 0, 0] ![0, 0, 1, 1] ![0, 1, 0, 0] ![0, 1, 0, 0],
    mkMat4 ![0, 0, 0, 1] ![0, 0, 1, 1] ![0, 1, 0, 0] ![1, 1, 0, 0],
    mkMat4 ![0, 1, 1, 1] ![1, 0, 1, 1] ![1, 1, 0, 1] ![1, 1, 1, 0]]

/-- Companion sequence $(B_1, B_2, B_3, B_1 + B_2 + B_3)$ of $4 \times 4$ alternating matrices
over $\mathbb{F}_2$ spanning a $3$-dimensional subspace. -/
def ex49C : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![ex49B 0, ex49B 1, ex49B 2, ex49B 0 + ex49B 1 + ex49B 2]

private def ex49BZeroInv : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  mkMat4 ![0, 1, 0, 1] ![1, 0, 1, 1] ![0, 1, 0, 0] ![1, 1, 0, 0]

private lemma ex49B_zero_mul_inv : ex49B 0 * ex49BZeroInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma ex49BZeroInv_mul_zero : ex49BZeroInv * ex49B 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The first matrix $B_1$ of `ex49B` has full rank $4$ over $\mathbb{F}_2$. -/
theorem rank_ex49B_zero : (ex49B 0).rank = 4 :=
  rank_four_of_inv4 _ _ ex49B_zero_mul_inv ex49BZeroInv_mul_zero

/-- Because `ex49B 0` is invertible, `matrixSeqBilin ex49B` is two-sided nondegenerate. -/
theorem isNondegenerateBilinMap_ex49B : IsNondegenerateBilinMap (matrixSeqBilin ex49B) :=
  fun x hx ↦ by
    have hvec : x ᵥ* ex49B 0 = 0 := funext fun j ↦ by
      have hj := congrFun (hx (Pi.single j 1)).1 0
      change dotProduct x (ex49B 0 *ᵥ Pi.single j 1) = 0 at hj
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hj
    calc x = x ᵥ* 1 := (Matrix.vecMul_one x).symm
      _ = (x ᵥ* ex49B 0) ᵥ* ex49BZeroInv := by rw [← ex49B_zero_mul_inv, Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]

/-- Because `ex49C 0 = ex49B 0` is invertible, `matrixSeqBilin ex49C` is two-sided nondegenerate. -/
theorem isNondegenerateBilinMap_ex49C : IsNondegenerateBilinMap (matrixSeqBilin ex49C) :=
  fun x hx ↦ by
    have hvec : x ᵥ* ex49B 0 = 0 := funext fun j ↦ by
      have hj := congrFun (hx (Pi.single j 1)).1 0
      change dotProduct x (ex49B 0 *ᵥ Pi.single j 1) = 0 at hj
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hj
    calc x = x ᵥ* 1 := (Matrix.vecMul_one x).symm
      _ = (x ᵥ* ex49B 0) ᵥ* ex49BZeroInv := by rw [← ex49B_zero_mul_inv, Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]

private lemma finrank_span_range_of_li {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : Fin n → V} (hli : LinearIndependent (ZMod 2) f) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) = n := by
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hli
  change Fintype.card (Fin n) = _ at hc; rw [Fintype.card_fin] at hc; exact hc.symm

/-- `ex49B` spans a $4$-dimensional subspace, so $\dim R^2 = 4$ in `MatrixSeqAlg ex49B`. -/
theorem finrank_squareSubmodule_ex49B :
    Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B)) =
      4 := by
  rw [finrank_squareSubmodule_matrixSeqAlg]; refine finrank_span_range_of_li ?_
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ i j : Fin 4,
      c 0 * ex49B 0 i j + c 1 * ex49B 1 i j + c 2 * ex49B 2 i j + c 3 * ex49B 3 i j = 0 :=
    fun i j ↦ by simpa [Fin.sum_univ_four, add_assoc] using congrFun (congrFun hc i) j
  have hc3 : c 3 = 0 := by simpa [ex49B, mkMat4] using hsum 0 1
  have hc0 : c 0 = 0 := by simpa [ex49B, mkMat4, hc3] using hsum 2 3
  have hc2 : c 2 = 0 := by simpa [ex49B, mkMat4, hc0, hc3] using hsum 0 3
  have hc1 : c 1 = 0 := by simpa [ex49B, mkMat4, hc2, hc3] using hsum 1 3
  intro i; fin_cases i <;> assumption

/-- In `MatrixSeqAlg ex49B`, the square ideal $R^2$ coincides with the full annihilator
$0 \oplus \mathbb{F}_2^4$. -/
theorem squareSubmodule_ex49B_eq_annihilator :
    NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) =
      NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg ex49B) := by
  refine le_antisymm squareSubmodule_le_annihilator fun a ha ↦ ?_
  have hfst : a.fst = 0 :=
    (mem_annihilator_bilinProdAlg_iff isNondegenerateBilinMap_ex49B a).mp ha
  have he0 : (⟨0, ![1, 0, 0, 0]⟩ : MatrixSeqAlg ex49B) ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) := by
    have h : (⟨![0, 0, 1, 1], 0⟩ : MatrixSeqAlg ex49B) * ⟨![0, 1, 0, 0], 0⟩ =
        ⟨0, ![1, 0, 0, 0]⟩ := BilinProdAlg.ext rfl (by decide)
    rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have he2 : (⟨0, ![0, 0, 1, 0]⟩ : MatrixSeqAlg ex49B) ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) := by
    have h : (⟨![0, 0, 0, 1], 0⟩ : MatrixSeqAlg ex49B) * ⟨![1, 0, 1, 0], 0⟩ =
        ⟨0, ![0, 0, 1, 0]⟩ := BilinProdAlg.ext rfl (by decide)
    rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have he3 : (⟨0, ![0, 0, 0, 1]⟩ : MatrixSeqAlg ex49B) ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) := by
    have h : (⟨![0, 0, 1, 1], 0⟩ : MatrixSeqAlg ex49B) * ⟨![0, 1, 0, 1], 0⟩ =
        ⟨0, ![0, 0, 0, 1]⟩ := BilinProdAlg.ext rfl (by decide)
    rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have he13 : (⟨0, ![0, 1, 0, 1]⟩ : MatrixSeqAlg ex49B) ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) := by
    have h : (⟨![0, 0, 0, 1], 0⟩ : MatrixSeqAlg ex49B) * ⟨![1, 1, 1, 0], 0⟩ =
        ⟨0, ![0, 1, 0, 1]⟩ := BilinProdAlg.ext rfl (by decide)
    rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have he1 : (⟨0, ![0, 1, 0, 0]⟩ : MatrixSeqAlg ex49B) ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49B) := by
    have h : (⟨0, ![0, 1, 0, 1]⟩ : MatrixSeqAlg ex49B) + ⟨0, ![0, 0, 0, 1]⟩ =
        ⟨0, ![0, 1, 0, 0]⟩ := BilinProdAlg.ext rfl (by decide)
    rw [← h]; exact Submodule.add_mem _ he13 he3
  have ha_eq : a = a.snd 0 • ⟨0, ![1, 0, 0, 0]⟩ + a.snd 1 • ⟨0, ![0, 1, 0, 0]⟩ +
      a.snd 2 • ⟨0, ![0, 0, 1, 0]⟩ + a.snd 3 • ⟨0, ![0, 0, 0, 1]⟩ :=
    BilinProdAlg.ext (by simp [hfst]) (by ext k; fin_cases k <;> simp)
  rw [ha_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
    (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)

/-- `ex49C` spans a $3$-dimensional subspace, so $\dim S^2 = 3$ in `MatrixSeqAlg ex49C`. -/
theorem finrank_squareSubmodule_ex49C :
    Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49C)) =
      3 := by
  rw [finrank_squareSubmodule_matrixSeqAlg]
  let B3 : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![ex49B 0, ex49B 1, ex49B 2]
  have hspan :
      Submodule.span (ZMod 2) (Set.range ex49C) = Submodule.span (ZMod 2) (Set.range B3) :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      rw [← hi]; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
        rw [← hi]; exact Submodule.subset_span ⟨i.castLE (by decide), by fin_cases i <;> rfl⟩)
  rw [hspan]; refine finrank_span_range_of_li ?_; rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ i j : Fin 4,
      c 0 * ex49B 0 i j + c 1 * ex49B 1 i j + c 2 * ex49B 2 i j = 0 := fun i j ↦ by
    simpa [Fin.sum_univ_three, B3, add_assoc] using congrFun (congrFun hc i) j
  have hc0 : c 0 = 0 := by simpa [ex49B, mkMat4] using hsum 0 2
  have hc2 : c 2 = 0 := by simpa [ex49B, mkMat4, hc0] using hsum 0 3
  have hc1 : c 1 = 0 := by simpa [ex49B, mkMat4, hc2] using hsum 1 3
  intro i; fin_cases i <;> assumption

/-- The subspace spanned by the values of `matrixSeqBilin ex49C` is generated by
`{(1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1)}`. -/
theorem span_matrixSeqBilin_ex49C :
    Submodule.span (ZMod 2) {w : Fin 4 → ZMod 2 | ∃ x y, matrixSeqBilin ex49C x y = w} =
      Submodule.span (ZMod 2)
        ({![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]} : Set (Fin 4 → ZMod 2)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, y, rfl⟩
    let v := matrixSeqBilin ex49C x y
    have hv3 : v 3 = v 0 + v 1 + v 2 := by
      change x ⬝ᵥ (ex49C 3 *ᵥ y) =
        x ⬝ᵥ (ex49C 0 *ᵥ y) + x ⬝ᵥ (ex49C 1 *ᵥ y) + x ⬝ᵥ (ex49C 2 *ᵥ y)
      have hC3 : ex49C 3 = ex49C 0 + ex49C 1 + ex49C 2 := rfl
      rw [hC3, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    have hv_eq : v = v 0 • ![1, 0, 0, 1] + v 1 • ![0, 1, 0, 1] + v 2 • ![0, 0, 1, 1] := by
      ext k; fin_cases k <;> simp [hv3, add_assoc]
    change v ∈ _; rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro w (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨![0, 0, 1, 1], ![0, 1, 0, 0], by decide⟩
    · exact Submodule.subset_span ⟨![0, 0, 0, 1], ![1, 1, 1, 0], by decide⟩
    · exact Submodule.subset_span ⟨![0, 0, 0, 1], ![1, 0, 1, 0], by decide⟩

/-- The square subspace $S^2$ of `MatrixSeqAlg ex49C` is generated by
$e_5 + e_8 = (0, (1, 0, 0, 1))$, $e_6 + e_8 = (0, (0, 1, 0, 1))$, and
$e_7 + e_8 = (0, (0, 0, 1, 1))$. -/
theorem squareSubmodule_ex49C_eq_span :
    NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex49C) =
      Submodule.span (ZMod 2)
        ({⟨0, ![1, 0, 0, 1]⟩, ⟨0, ![0, 1, 0, 1]⟩, ⟨0, ![0, 0, 1, 1]⟩} :
          Set (MatrixSeqAlg ex49C)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro a _ b _
    let v := matrixSeqBilin ex49C a.fst b.fst
    have hv3 : v 3 = v 0 + v 1 + v 2 := by
      change a.fst ⬝ᵥ (ex49C 3 *ᵥ b.fst) =
        a.fst ⬝ᵥ (ex49C 0 *ᵥ b.fst) + a.fst ⬝ᵥ (ex49C 1 *ᵥ b.fst) +
          a.fst ⬝ᵥ (ex49C 2 *ᵥ b.fst)
      have hC3 : ex49C 3 = ex49C 0 + ex49C 1 + ex49C 2 := rfl
      rw [hC3, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    have hab : a * b = v 0 • (⟨0, ![1, 0, 0, 1]⟩ : MatrixSeqAlg ex49C) +
        v 1 • ⟨0, ![0, 1, 0, 1]⟩ + v 2 • ⟨0, ![0, 0, 1, 1]⟩ :=
      BilinProdAlg.ext rfl (by ext k; fin_cases k <;> simp [v, hv3, add_assoc])
    rw [hab]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro z (rfl | rfl | rfl)
    · have h : (⟨![0, 0, 1, 1], 0⟩ : MatrixSeqAlg ex49C) * ⟨![0, 1, 0, 0], 0⟩ =
          ⟨0, ![1, 0, 0, 1]⟩ := BilinProdAlg.ext rfl (by decide)
      rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
    · have h : (⟨![0, 0, 0, 1], 0⟩ : MatrixSeqAlg ex49C) * ⟨![1, 1, 1, 0], 0⟩ =
          ⟨0, ![0, 1, 0, 1]⟩ := BilinProdAlg.ext rfl (by decide)
      rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
    · have h : (⟨![0, 0, 0, 1], 0⟩ : MatrixSeqAlg ex49C) * ⟨![1, 0, 1, 0], 0⟩ =
          ⟨0, ![0, 0, 1, 1]⟩ := BilinProdAlg.ext rfl (by decide)
      rw [← h]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _

private lemma ex49B_misses_0100 (x y : Fin 4 → ZMod 2) :
    matrixSeqBilin ex49B x y ≠ ![0, 1, 0, 0] := by
  have hx_eq : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
  have hdep : ∀ u₀ u₁ u₂ u₃ : ZMod 2, ∃ c₀ c₂ c₃ : ZMod 2,
      (∑ k : Fin 4, (![c₀, 1, c₂, c₃] : Fin 4 → ZMod 2) k • (![u₀, u₁, u₂, u₃] ᵥ* ex49B k)) = 0 :=
    by decide
  obtain ⟨c₀, c₂, c₃, hc0⟩ := hdep (x 0) (x 1) (x 2) (x 3)
  rw [← hx_eq] at hc0; let c : Fin 4 → ZMod 2 := ![c₀, 1, c₂, c₃]; intro hxy
  have hdot : dotProduct c (matrixSeqBilin ex49B x y) = 1 := by
    rw [hxy]; change c 0 * 0 + (c 1 * 1 + (c 2 * 0 + (c 3 * 0 + 0))) = 1; simp [c]
  have hzero : dotProduct c (matrixSeqBilin ex49B x y) = 0 := by
    have heq : dotProduct c (matrixSeqBilin ex49B x y) =
        dotProduct (∑ k : Fin 4, c k • (x ᵥ* ex49B k)) y := by
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change c k * (x ⬝ᵥ (ex49B k *ᵥ y)) = _
        rw [Matrix.dotProduct_mulVec, smul_dotProduct, smul_eq_mul]
    rw [heq, hc0, zero_dotProduct]
  rw [hzero] at hdot; exact one_ne_zero hdot.symm

/-- For `ex49B`, the set of bilinear values `{φ(x₁, x₂) | x₁, x₂ ∈ 𝔽₂⁴}` has cardinality
`15 < 16`, omitting `(0, 1, 0, 0)` while spanning all of $\mathbb{F}_2^4$. -/
theorem card_image_matrixSeqBilin_ex49B :
    (Finset.univ.image (fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
      matrixSeqBilin ex49B p.1 p.2)).card = 15 := by
  let S := Finset.univ.image (fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
    matrixSeqBilin ex49B p.1 p.2)
  have hmiss : ![0, 1, 0, 0] ∉ S := by
    rw [Finset.mem_image]; rintro ⟨⟨x, y⟩, -, hxy⟩; exact ex49B_misses_0100 x y hxy
  have hsub : Finset.univ.erase ![0, 1, 0, 0] ⊆ S := fun v hv ↦ by
    rcases Finset.mem_erase.mp hv with ⟨hne, -⟩
    have hv_eq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
    have hcase : ∀ a₀ a₁ a₂ a₃ : ZMod 2, ![a₀, a₁, a₂, a₃] ≠ ![0, 1, 0, 0] →
        ∃ x y : Fin 4 → ZMod 2, matrixSeqBilin ex49B x y = ![a₀, a₁, a₂, a₃] := by
      intro a₀ a₁ a₂ a₃ hne'; fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃
      · exact ⟨![0,0,0,0], ![0,0,0,0], by decide⟩
      · exact ⟨![0,0,1,1], ![0,1,0,1], by decide⟩
      · exact ⟨![0,0,0,1], ![1,0,1,0], by decide⟩
      · exact ⟨![0,0,1,1], ![1,1,0,1], by decide⟩
      · exact absurd rfl hne'
      · exact ⟨![0,0,0,1], ![1,1,1,0], by decide⟩
      · exact ⟨![0,0,1,0], ![0,1,0,1], by decide⟩
      · exact ⟨![0,0,0,1], ![0,1,0,0], by decide⟩
      · exact ⟨![0,0,1,1], ![0,1,0,0], by decide⟩
      · exact ⟨![0,0,0,1], ![0,0,1,0], by decide⟩
      · exact ⟨![0,0,1,1], ![1,1,0,0], by decide⟩
      · exact ⟨![0,0,0,1], ![1,0,0,0], by decide⟩
      · exact ⟨![0,0,0,1], ![1,1,0,0], by decide⟩
      · exact ⟨![0,1,0,1], ![1,0,0,1], by decide⟩
      · exact ⟨![0,0,0,1], ![0,1,1,0], by decide⟩
      · exact ⟨![0,0,1,0], ![0,1,0,0], by decide⟩
    rw [hv_eq] at hne ⊢; obtain ⟨x, y, hxy⟩ := hcase (v 0) (v 1) (v 2) (v 3) hne
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, hxy⟩
  have hEq : S = Finset.univ.erase (![0, 1, 0, 0] : Fin 4 → ZMod 2) := by
    refine le_antisymm ?_ hsub
    intro v hv; exact Finset.mem_erase.mpr ⟨fun he ↦ hmiss (he ▸ hv), Finset.mem_univ _⟩
  change S.card = 15
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]; norm_num

/-- Because their matrix spans have dimensions `4 ≠ 3`, `ex49B` and `ex49C` are not matrix-space
congruent. -/
theorem not_areCongruentMatrixSpaces_ex49 : ¬ AreCongruentMatrixSpaces ex49B ex49C := by
  rintro ⟨A, hmap⟩
  have hfin := LinearEquiv.finrank_map_eq (congruenceLinearEquiv A)
    (Submodule.span (ZMod 2) (Set.range ex49C))
  rw [hmap, ← finrank_squareSubmodule_matrixSeqAlg ex49B,
    ← finrank_squareSubmodule_matrixSeqAlg ex49C, finrank_squareSubmodule_ex49B,
    finrank_squareSubmodule_ex49C] at hfin
  omega

/-- Because `finrank R² = 4 ≠ 3 = finrank S²` (and `ex49B`, `ex49C` are not matrix-space
congruent), `MatrixSeqAlg ex49B` and `MatrixSeqAlg ex49C` are not isomorphic. -/
theorem not_nonempty_ex49_equiv :
    ¬ Nonempty (MatrixSeqAlg ex49B ≃ₙₐ[ZMod 2] MatrixSeqAlg ex49C) := by
  rintro ⟨e⟩; have h := finrank_squareSubmodule_eq_of_equiv e
  rw [finrank_squareSubmodule_ex49B, finrank_squareSubmodule_ex49C] at h; omega

/-- Defining matrix sequence $(B_1, B_2, B_1 + B_2, 0)$ of $4 \times 4$ alternating matrices over
$\mathbb{F}_2$ containing rank-$2$ blocks. -/
def ex413B : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  let B₁ := mkMat4 ![0, 1, 0, 0] ![1, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0]
  let B₂ := mkMat4 ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 1] ![0, 0, 1, 0]
  ![B₁, B₂, B₁ + B₂, 0]

/-- Defining matrix sequence $(C_1, C_2, C_1 + C_2, 0)$ of $4 \times 4$ alternating matrices over
$\mathbb{F}_2$ whose nonzero span elements all have full rank $4$. -/
def ex413C : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  let C₁ := mkMat4 ![0, 0, 1, 0] ![0, 0, 1, 1] ![1, 1, 0, 0] ![0, 1, 0, 0]
  let C₂ := mkMat4 ![0, 0, 1, 1] ![0, 0, 0, 1] ![1, 0, 0, 0] ![1, 1, 0, 0]
  ![C₁, C₂, C₁ + C₂, 0]

private lemma span_four_of_sum_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v₀ v₁ : V) :
    Submodule.span (ZMod 2) (Set.range (![v₀, v₁, v₀ + v₁, 0] : Fin 4 → V)) =
      Submodule.span (ZMod 2) (Set.range (![v₀, v₁] : Fin 2 → V)) :=
  le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
    rw [← hi]; fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.zero_mem _)
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      rw [← hi]; exact Submodule.subset_span ⟨i.castLE (by decide), by fin_cases i <;> rfl⟩)

/-- `MatrixSeqAlg ex413B` has $\dim R^2 = 2$. -/
theorem finrank_squareSubmodule_ex413B :
    Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex413B)) =
      2 := by
  rw [finrank_squareSubmodule_matrixSeqAlg, ex413B, span_four_of_sum_zero]
  refine finrank_span_range_of_li ?_; rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ i j : Fin 4, c 0 * ex413B 0 i j + c 1 * ex413B 1 i j = 0 := fun i j ↦ by
    simpa [Fin.sum_univ_two, ex413B] using congrFun (congrFun hc i) j
  have hc0 : c 0 = 0 := by simpa [ex413B, mkMat4] using hsum 0 1
  have hc1 : c 1 = 0 := by simpa [ex413B, mkMat4] using hsum 2 3
  intro i; fin_cases i <;> assumption

/-- `MatrixSeqAlg ex413C` also has $\dim R^2 = 2$. -/
theorem finrank_squareSubmodule_ex413C :
    Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex413C)) =
      2 := by
  rw [finrank_squareSubmodule_matrixSeqAlg, ex413C, span_four_of_sum_zero]
  refine finrank_span_range_of_li ?_; rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ i j : Fin 4, c 0 * ex413C 0 i j + c 1 * ex413C 1 i j = 0 := fun i j ↦ by
    simpa [Fin.sum_univ_two, ex413C] using congrFun (congrFun hc i) j
  have hc1 : c 1 = 0 := by simpa [ex413C, mkMat4] using hsum 0 3
  have hc0 : c 0 = 0 := by simpa [ex413C, mkMat4, hc1] using hsum 0 2
  intro i; fin_cases i <;> assumption

private lemma ex413C_zero_mul_one : ex413C 0 * ex413C 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `ex413B` and `ex413C` are not matrix-space congruent because `ex413B 0` has rank `2` while
every nonzero matrix in `span {ex413C 0, ex413C 1}` has rank `4`. -/
theorem not_areCongruentMatrixSpaces_ex413 : ¬ AreCongruentMatrixSpaces ex413B ex413C := by
  rintro ⟨A, hmap⟩
  have hB0_mem : ex413B 0 ∈ (Submodule.span (ZMod 2) (Set.range ex413C)).map
      (congruenceLinearEquiv A).toLinearMap := by rw [hmap]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨X, hX, hAX⟩ := Submodule.mem_map.mp hB0_mem
  have hrankX : X.rank = (ex413B 0).rank := by rw [← hAX]; exact rank_eq_of_isCongruent ⟨A, rfl⟩
  have hrankB0 : (ex413B 0).rank = 2 := by
    have hle2 : (ex413B 0).rank ≤ 2 :=
      Matrix.rank_le_card_of_support_subset _ {0, 1} fun i hi ↦ by
        fin_cases i
        · simp
        · simp
        · exact absurd (by ext j; fin_cases j <;> decide) hi
        · exact absurd (by ext j; fin_cases j <;> decide) hi
    have hge2 : 2 ≤ (ex413B 0).rank := by
      rw [Matrix.rank_eq_finrank_span_row]
      let f : Fin 2 → (Fin 4 → ZMod 2) := ![(ex413B 0).row 0, (ex413B 0).row 1]
      have hli : LinearIndependent (ZMod 2) f := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hsum : ∀ j : Fin 4, c 0 * (ex413B 0) 0 j + c 1 * (ex413B 0) 1 j = 0 := fun j ↦ by
          simpa [Fin.sum_univ_two, f] using congrFun hc j
        have hc1 : c 1 = 0 := by simpa [ex413B, mkMat4] using hsum 0
        have hc0 : c 0 = 0 := by simpa [ex413B, mkMat4] using hsum 1
        intro i; fin_cases i <;> assumption
      have hsub : Submodule.span (ZMod 2) (Set.range f) ≤
          Submodule.span (ZMod 2) (Set.range (ex413B 0).row) := Submodule.span_le.mpr
        fun _ ⟨i, hi⟩ ↦ by rw [← hi]; fin_cases i <;> exact Submodule.subset_span ⟨_, rfl⟩
      have hfin := Submodule.finrank_mono hsub
      rw [finrank_span_range_of_li hli] at hfin; exact hfin
    omega
  have hex : ex413C = ![ex413C 0, ex413C 1, ex413C 0 + ex413C 1, 0] := by
    ext k i j; fin_cases k <;> rfl
  rw [hex, span_four_of_sum_zero, Submodule.mem_span_range_iff_exists_fun] at hX
  obtain ⟨c, rfl⟩ := hX; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hrankX
  have h00 : (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)).rank = 0 := Matrix.rank_zero
  have hc10 : ex413C 1 * ex413C 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcsum : (ex413C 0 + ex413C 1) * (ex413C 0 + ex413C 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h01 : (ex413C 1).rank = 4 := rank_four_of_inv4 _ _ hc10 ex413C_zero_mul_one
  have h10 : (ex413C 0).rank = 4 := rank_four_of_inv4 _ _ ex413C_zero_mul_one hc10
  have h11 : (ex413C 0 + ex413C 1).rank = 4 := rank_four_of_inv4 _ _ hcsum hcsum
  rw [hrankB0] at hrankX; have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hz2 (c 0) with ha | ha <;> rcases hz2 (c 1) with hb | hb <;> rw [ha, hb] at hrankX
  · rw [zero_smul, zero_smul, add_zero, h00] at hrankX; omega
  · rw [zero_smul, one_smul, zero_add, h01] at hrankX; omega
  · rw [one_smul, zero_smul, add_zero, h10] at hrankX; omega
  · rw [one_smul, one_smul, h11] at hrankX; omega

/-- Hence `MatrixSeqAlg ex413B` and `MatrixSeqAlg ex413C` are non-isomorphic despite sharing
$\dim R^2 = 2$. -/
theorem not_nonempty_ex413_equiv :
    ¬ Nonempty (MatrixSeqAlg ex413B ≃ₙₐ[ZMod 2] MatrixSeqAlg ex413C) := by
  have hndB : IsNondegenerateBilinMap (matrixSeqBilin ex413B) := fun x hx ↦ by
    have h4 : ∀ i : Fin 4, x i = 0 := fun i ↦ by
      fin_cases i
      · simpa [ex413B, mkMat4, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          using congrFun (hx ![0, 1, 0, 0]).1 0
      · simpa [ex413B, mkMat4, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          using congrFun (hx ![1, 0, 0, 0]).1 0
      · simpa [ex413B, mkMat4, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          using congrFun (hx ![0, 0, 0, 1]).1 1
      · simpa [ex413B, mkMat4, matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          using congrFun (hx ![0, 0, 1, 0]).1 1
    ext i; exact h4 i
  have hndC : IsNondegenerateBilinMap (matrixSeqBilin ex413C) := fun x hx ↦ by
    have hvec : x ᵥ* ex413C 0 = 0 := funext fun j ↦ by
      have hj := congrFun (hx (Pi.single j 1)).1 0
      change dotProduct x (ex413C 0 *ᵥ Pi.single j 1) = 0 at hj
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hj
    calc x = x ᵥ* 1 := (Matrix.vecMul_one x).symm
      _ = (x ᵥ* ex413C 0) ᵥ* ex413C 1 := by rw [← ex413C_zero_mul_one, Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [nonempty_matrixSeqAlg_equiv_iff_areCongruentMatrixSpaces hndB hndC]
  exact not_areCongruentMatrixSpaces_ex413

end ConcreteExamples

end Papers.arxiv_2404_09315
