module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.StrictComplementarity

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full Row Rank of the Defining-System Jacobian (Proposition 5.1)

Formalizes Section 5 (`\label{S-6}`, lines 813–905) of O. I. Kostyukova, *Properties of the
complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`):

1. **Symmetric Kronecker anticommutator identity `(\ref{kr})`**: `symmKronecker_one_mulVec_svec`,
   $(X \otimes_s E(p))\,\mathrm{svec}(U) = \frac{1}{2}\mathrm{svec}(XU + UX)$, with isometric
   reindexing `symmSvec` / `symmSvecInv` on `Matrix.SymmFrobenius Q`.
2. **Defining system $\Omega(z)$, base point $z^0$, and block Jacobian (`\ref{zz}`)**:
   `omegaBlock`, `omegaSystem`, `omegaVecSystem`, `omegaSystem_eq_zero_iff`, `zZeroParam`,
   `zZeroVec`, `jacobianOmegaMatrix` ($[\mathcal{Q}(s) \mid 0 \dots \mathcal{L}(s) \dots 0]$),
   `jacobianOmegaMap`, `hasFDerivAt_omegaSystem`, and `hasFDerivAt_omegaVecSystem`.
3. **Proposition 5.1 (`\ref{PP10}`) and local independence**: `proposition_PP10`,
   `proposition_PP10_of_isDualStrictlyComplementary`, and `proposition_PP10_nhds`, proving full
   row rank $m = \sum_{s \in S} p_*(s)$, surjectivity of $\frac{\partial \Omega(z^0)}{\partial z}$,
   and persistence in a neighborhood of $z^0$.
4. **Worked $p = 3$ Jacobian check**: `workedEx_jacobian_fullRank`, verifying $p = 3$, $p_* = 6$,
   $S = \{0, 1\}$, $p(s) = 2$, $p_*(s) = 3$, $m = 6$, full row rank $6$, and neighborhood
   independence on the $3 \times 3$ example from Section 4.

## Main declarations

- `Papers.arxiv_2404_17375.symmKronecker_one_mulVec_svec`,
  `Papers.arxiv_2404_17375.symmSvec`, `Papers.arxiv_2404_17375.symmSvecInv`,
  `Papers.arxiv_2404_17375.symmSvecLinearEquiv`, `Papers.arxiv_2404_17375.symmAnticomm`.
- `Papers.arxiv_2404_17375.OmegaParam`, `Papers.arxiv_2404_17375.OmegaCodomain`,
  `Papers.arxiv_2404_17375.OmegaRowIdx`, `Papers.arxiv_2404_17375.OmegaColIdx`,
  `Papers.arxiv_2404_17375.omegaBlock`, `Papers.arxiv_2404_17375.omegaSystem`,
  `Papers.arxiv_2404_17375.omegaSystem_eq_zero_iff`,
  `Papers.arxiv_2404_17375.zZeroParam`, `Papers.arxiv_2404_17375.zZeroVec`,
  `Papers.arxiv_2404_17375.jacobianOmegaMap`, `Papers.arxiv_2404_17375.jacobianOmegaMatrix`,
  `Papers.arxiv_2404_17375.hasFDerivAt_omegaSystem`,
  `Papers.arxiv_2404_17375.hasFDerivAt_omegaVecSystem`.
- `Papers.arxiv_2404_17375.proposition_PP10`,
  `Papers.arxiv_2404_17375.proposition_PP10_of_isDualStrictlyComplementary`,
  `Papers.arxiv_2404_17375.proposition_PP10_nhds`.
- `Papers.arxiv_2404_17375.workedEx_jacobian_fullRank`.

## Source correspondence

`Complement.tex`, Section 5 (`\label{S-6}`, lines 813–905):
- Defining vectorization `(\ref{zz})` and system $\Omega(z)$ (lines 820–834): `OmegaParam`,
  `OmegaRowIdx`, `OmegaColIdx`, `omegaBlock`, `omegaSystem`, `omegaSystem_eq_zero_iff`,
  `zZeroParam`, `zZeroVec`.
- Symmetric Kronecker identity `(\ref{kr})` (lines 842–848): `symmKronecker_one_mulVec_svec`,
  `isSymm_symmKronecker_one`.
- Block Jacobian matrix $[\mathcal{Q}(s) \mid 0 \dots \mathcal{L}(s) \dots 0]$ (lines 849–862):
  `jacobianKBlock`, `jacobianLBlock`, `jacobianQBlock`, `jacobianOmegaMatrix`,
  `jacobianOmegaMap`, `hasFDerivAt_omegaSystem`, `hasFDerivAt_omegaVecSystem`.
- Proposition 5.1 (`\label{PP10}`, lines 836–891): `proposition_PP10`,
  `proposition_PP10_of_isDualStrictlyComplementary`.
- Neighborhood independence (lines 893–895): `proposition_PP10_nhds`.
- Worked $p = 3$ check (lines 898–904): `workedEx_jacobian_fullRank`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Symmetric Kronecker anticommutator identity `(\ref{kr})` and `svec` reindexing -/

section SymmKroneckerAnticomm

/-- **Symmetric Kronecker anticommutator identity `(\ref{kr})`**: for symmetric real matrices
`X, U : Matrix (Fin n) (Fin n) ℝ`, `(X ⊗_s 1) *ᵥ U.svec = ((1 / 2 : ℝ) • (X * U + U * X)).svec`. -/
theorem symmKronecker_one_mulVec_svec {n : ℕ} {X U : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hU : U.IsSymm) :
    Matrix.symmKronecker X 1 *ᵥ U.svec = ((1 / 2 : ℝ) • (X * U + U * X)).svec := by
  rw [Matrix.symmKronecker_mulVec_svec X 1 hU, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul, hX.eq]

/-- For symmetric `X`, `Matrix.symmKronecker X 1` is symmetric (`(X ⊗_s 1)ᵀ = X ⊗_s 1`). -/
theorem isSymm_symmKronecker_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    (Matrix.symmKronecker X 1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.symmKronecker_transpose, hX.eq, Matrix.transpose_one]

/-- Transpose action of `Matrix.symmKronecker X 1` on any upper-triangular vector `v` for
symmetric `X`. -/
theorem symmKronecker_one_transpose_mulVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (v : Matrix.UpperTriIdx n → ℝ) :
    (Matrix.symmKronecker X 1)ᵀ *ᵥ v =
      ((1 / 2 : ℝ) • (X * Matrix.svecInv v + Matrix.svecInv v * X)).svec := by
  rw [(isSymm_symmKronecker_one hX).eq, Matrix.symmKronecker_mulVec, Matrix.transpose_one,
    Matrix.mul_one, Matrix.one_mul, hX.eq]

/-- Symmetric vectorization `svec` on `Matrix.SymmFrobenius Q` for any finite type `Q` via
`Fintype.equivFin Q`. -/
noncomputable def symmSvec {Q : Type*} [Fintype Q] (A : Matrix.SymmFrobenius Q) :
    Matrix.UpperTriIdx (Fintype.card Q) → ℝ :=
  (symmFrobeniusEquiv (Fintype.equivFin Q) A).toMatrix.svec

/-- Inverse symmetric vectorization `svecInv` into `Matrix.SymmFrobenius Q` for any finite type
`Q`. -/
noncomputable def symmSvecInv {Q : Type*} [Fintype Q]
    (v : Matrix.UpperTriIdx (Fintype.card Q) → ℝ) : Matrix.SymmFrobenius Q :=
  (symmFrobeniusEquiv (Fintype.equivFin Q)).symm
    (Matrix.SymmFrobenius.ofIsSymm (Matrix.svecInv v) (Matrix.isSymm_svecInv v))

@[simp] lemma symmSvec_symmSvecInv {Q : Type*} [Fintype Q]
    (v : Matrix.UpperTriIdx (Fintype.card Q) → ℝ) :
    symmSvec (symmSvecInv v) = v := by simp [symmSvec, symmSvecInv]

@[simp] lemma symmSvecInv_symmSvec {Q : Type*} [Fintype Q] (A : Matrix.SymmFrobenius Q) :
    symmSvecInv (symmSvec A) = A := by
  apply (symmFrobeniusEquiv (Fintype.equivFin Q)).injective
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [symmSvecInv, symmSvec, LinearIsometryEquiv.apply_symm_apply,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact Matrix.svecInv_svec (symmFrobeniusEquiv (Fintype.equivFin Q) A).isSymm_toMatrix

@[simp] lemma symmSvec_zero {Q : Type*} [Fintype Q] :
    symmSvec (0 : Matrix.SymmFrobenius Q) = 0 := by simp [symmSvec]

@[simp] lemma symmSvec_add {Q : Type*} [Fintype Q] (A B : Matrix.SymmFrobenius Q) :
    symmSvec (A + B) = symmSvec A + symmSvec B := by simp [symmSvec]

@[simp] lemma symmSvec_smul {Q : Type*} [Fintype Q] (c : ℝ) (A : Matrix.SymmFrobenius Q) :
    symmSvec (c • A) = c • symmSvec A := by simp [symmSvec]

/-- Bundled `ℝ`-linear equivalence between `Matrix.SymmFrobenius Q` and
`Matrix.UpperTriIdx (Fintype.card Q) → ℝ`. -/
noncomputable def symmSvecLinearEquiv (Q : Type*) [Fintype Q] :
    Matrix.SymmFrobenius Q ≃ₗ[ℝ] (Matrix.UpperTriIdx (Fintype.card Q) → ℝ) where
  toFun := symmSvec
  invFun := symmSvecInv
  map_add' := symmSvec_add
  map_smul' := symmSvec_smul
  left_inv := symmSvecInv_symmSvec
  right_inv := symmSvec_symmSvecInv

/-- Frobenius inner product isometry of `symmSvec`:
`symmSvec A ⬝ᵥ symmSvec B = inner ℝ A B`. -/
theorem dotProduct_symmSvec_eq_inner {Q : Type*} [Fintype Q] (A B : Matrix.SymmFrobenius Q) :
    symmSvec A ⬝ᵥ symmSvec B = inner ℝ A B := by
  let A' := symmFrobeniusEquiv (Fintype.equivFin Q) A
  let B' := symmFrobeniusEquiv (Fintype.equivFin Q) B
  rw [symmSvec, symmSvec, Matrix.dotProduct_svec_eq_trace_mul A'.isSymm_toMatrix B'.isSymm_toMatrix,
    ← Matrix.SymmFrobenius.inner_eq_trace_mul, LinearIsometryEquiv.inner_map_map]

/-- Symmetric Jordan anticommutator `A * B + B * A` bundled in `Matrix.SymmFrobenius Q`. -/
def symmAnticomm {Q : Type*} [Fintype Q] (A B : Matrix.SymmFrobenius Q) :
    Matrix.SymmFrobenius Q :=
  Matrix.SymmFrobenius.ofIsSymm (A.toMatrix * B.toMatrix + B.toMatrix * A.toMatrix)
    (isSymm_mul_add_mul_comm A.isSymm_toMatrix B.isSymm_toMatrix)

@[simp] lemma toMatrix_symmAnticomm {Q : Type*} [Fintype Q] (A B : Matrix.SymmFrobenius Q) :
    (symmAnticomm A B).toMatrix = A.toMatrix * B.toMatrix + B.toMatrix * A.toMatrix := rfl

lemma symmAnticomm_comm {Q : Type*} [Fintype Q] (A B : Matrix.SymmFrobenius Q) :
    symmAnticomm A B = symmAnticomm B A := by ext i j; simp [add_comm]

@[simp] lemma symmAnticomm_zero_left {Q : Type*} [Fintype Q] (B : Matrix.SymmFrobenius Q) :
    symmAnticomm 0 B = 0 := by ext i j; simp

@[simp] lemma symmAnticomm_zero_right {Q : Type*} [Fintype Q] (A : Matrix.SymmFrobenius Q) :
    symmAnticomm A 0 = 0 := by ext i j; simp

lemma symmAnticomm_add_left {Q : Type*} [Fintype Q] (A₁ A₂ B : Matrix.SymmFrobenius Q) :
    symmAnticomm (A₁ + A₂) B = symmAnticomm A₁ B + symmAnticomm A₂ B := by
  ext i j; simp only [toMatrix_symmAnticomm, map_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_apply]; ring

lemma symmAnticomm_add_right {Q : Type*} [Fintype Q] (A B₁ B₂ : Matrix.SymmFrobenius Q) :
    symmAnticomm A (B₁ + B₂) = symmAnticomm A B₁ + symmAnticomm A B₂ := by
  ext i j; simp only [toMatrix_symmAnticomm, map_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_apply]; ring

lemma symmAnticomm_smul_left {Q : Type*} [Fintype Q] (c : ℝ) (A B : Matrix.SymmFrobenius Q) :
    symmAnticomm (c • A) B = c • symmAnticomm A B := by
  ext i j; simp only [toMatrix_symmAnticomm, map_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma symmAnticomm_smul_right {Q : Type*} [Fintype Q] (c : ℝ) (A B : Matrix.SymmFrobenius Q) :
    symmAnticomm A (c • B) = c • symmAnticomm A B := by
  ext i j; simp only [toMatrix_symmAnticomm, map_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Bundled continuous bilinear map `(A, B) ↦ symmAnticomm A B` on `Matrix.SymmFrobenius Q`. -/
noncomputable def symmAnticommBilin (Q : Type*) [Fintype Q] :
    Matrix.SymmFrobenius Q →L[ℝ] Matrix.SymmFrobenius Q →L[ℝ] Matrix.SymmFrobenius Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ symmAnticomm A B
            map_add' := symmAnticomm_add_right A
            map_smul' := fun c B ↦ symmAnticomm_smul_right c A B }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ symmAnticomm_add_left A₁ A₂ B
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun B ↦ symmAnticomm_smul_left c A B }

@[simp] lemma symmAnticommBilin_apply {Q : Type*} [Fintype Q]
    (A B : Matrix.SymmFrobenius Q) :
    symmAnticommBilin Q A B = symmAnticomm A B := rfl

/-- Self-adjointness of `symmAnticomm X ·` under the Frobenius inner product:
`inner ℝ Y (symmAnticomm X W) = inner ℝ (symmAnticomm X Y) W`. -/
theorem inner_symmAnticomm_left {Q : Type*} [Fintype Q] (X Y W : Matrix.SymmFrobenius Q) :
    inner ℝ Y (symmAnticomm X W) = inner ℝ (symmAnticomm X Y) W := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    toMatrix_symmAnticomm, toMatrix_symmAnticomm, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_add]
  have h1 : (Y.toMatrix * (X.toMatrix * W.toMatrix)).trace =
      (Y.toMatrix * X.toMatrix * W.toMatrix).trace := by simp only [Matrix.mul_assoc]
  have h2 : (Y.toMatrix * (W.toMatrix * X.toMatrix)).trace =
      (X.toMatrix * Y.toMatrix * W.toMatrix).trace := by
    calc (Y.toMatrix * (W.toMatrix * X.toMatrix)).trace
      _ = (Y.toMatrix * W.toMatrix * X.toMatrix).trace := by simp only [Matrix.mul_assoc]
      _ = (X.toMatrix * (Y.toMatrix * W.toMatrix)).trace := Matrix.trace_mul_comm _ _
      _ = (X.toMatrix * Y.toMatrix * W.toMatrix).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2, add_comm]

end SymmKroneckerAnticomm

/-! ### 2. Defining system $\Omega(z)$, base point $z^0$, and block Jacobian matrix -/

section DefiningSystemAndJacobian

/-- Matrix-space parameter domain $\mathbb{S}(P) \times \prod_{s \in S} \mathbb{S}(P_*(s))$
for the defining equations `(\ref{def-eq})`. -/
abbrev OmegaParam (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) : Type _ :=
  Matrix.SymmFrobenius P × ∀ s : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1)

/-- Matrix-space codomain $\prod_{s \in S} \mathbb{S}(P_*(s))$ for the defining equations
`(\ref{def-eq})`. -/
abbrev OmegaCodomain (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) : Type _ :=
  ∀ s : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1)

/-- Row index type $\bigsqcup_{s \in S} V(P_*(s))$ of cardinality
$m = \sum_{s \in S} p_*(s)$. -/
abbrev OmegaRowIdx (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) : Type _ :=
  Σ s : ↥S, Matrix.UpperTriIdx (activeSupport τ J_part s.1).card

/-- Column index type $V(P) \oplus \bigsqcup_{s \in S} V(P_*(s))$ of cardinality $p_* + m$. -/
abbrev OmegaColIdx (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) : Type _ :=
  Matrix.UpperTriIdx (Fintype.card P) ⊕ OmegaRowIdx P τ S J_part

/-- Total row dimension $m = \sum_{s \in S} p(s)(p(s) + 1) / 2$. -/
theorem card_omegaRowIdx (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) :
    Fintype.card (OmegaRowIdx P τ S J_part) =
      ∑ s ∈ S, (activeSupport τ J_part s).card * ((activeSupport τ J_part s).card + 1) / 2 := by
  rw [Fintype.card_sigma,
    Finset.sum_coe_sort S fun s ↦ Fintype.card (Matrix.UpperTriIdx (activeSupport τ J_part s).card)]
  exact Finset.sum_congr rfl fun s _ ↦ Matrix.card_upperTriIdx _

/-- Total column dimension $p_* + m$. -/
theorem card_omegaColIdx (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) :
    Fintype.card (OmegaColIdx P τ S J_part) =
      Fintype.card P * (Fintype.card P + 1) / 2 +
        ∑ s ∈ S, (activeSupport τ J_part s).card * ((activeSupport τ J_part s).card + 1) / 2 := by
  rw [Fintype.card_sum, Matrix.card_upperTriIdx, card_omegaRowIdx]

/-- Canonical equivalence identifying `↥(activeSupport τ J_part s)` with
`Fin (activeSupport τ J_part s).card`. -/
noncomputable def blockEquivFin {P ι σ : Type*} [Fintype P] (τ : ι → P → ℝ)
    (J_part : σ → Finset ι) (s : σ) :
    ↥(activeSupport τ J_part s) ≃ Fin (activeSupport τ J_part s).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (activeSupport τ J_part s))

/-- Symmetric vectorization on an active-support block `activeSupport τ J_part s`. -/
noncomputable def blockSvec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (A : Matrix.SymmFrobenius ↥(activeSupport τ J_part s)) :
    Matrix.UpperTriIdx (activeSupport τ J_part s).card → ℝ :=
  (symmFrobeniusEquiv (blockEquivFin τ J_part s) A).toMatrix.svec

/-- Inverse symmetric vectorization on an active-support block `activeSupport τ J_part s`. -/
noncomputable def blockSvecInv {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (v : Matrix.UpperTriIdx (activeSupport τ J_part s).card → ℝ) :
    Matrix.SymmFrobenius ↥(activeSupport τ J_part s) :=
  (symmFrobeniusEquiv (blockEquivFin τ J_part s)).symm
    (Matrix.SymmFrobenius.ofIsSymm (Matrix.svecInv v) (Matrix.isSymm_svecInv v))

@[simp] lemma blockSvec_blockSvecInv {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (v : Matrix.UpperTriIdx (activeSupport τ J_part s).card → ℝ) :
    blockSvec s (blockSvecInv s v) = v := by simp [blockSvec, blockSvecInv]

@[simp] lemma blockSvecInv_blockSvec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (A : Matrix.SymmFrobenius ↥(activeSupport τ J_part s)) :
    blockSvecInv s (blockSvec s A) = A := by
  apply (symmFrobeniusEquiv (blockEquivFin τ J_part s)).injective
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [blockSvecInv, blockSvec, LinearIsometryEquiv.apply_symm_apply,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact Matrix.svecInv_svec (symmFrobeniusEquiv (blockEquivFin τ J_part s) A).isSymm_toMatrix

@[simp] lemma blockSvec_zero {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ) :
    blockSvec (τ := τ) (J_part := J_part) s 0 = 0 := by simp [blockSvec]

@[simp] lemma blockSvec_add {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (A B : Matrix.SymmFrobenius ↥(activeSupport τ J_part s)) :
    blockSvec s (A + B) = blockSvec s A + blockSvec s B := by simp [blockSvec]

@[simp] lemma blockSvec_smul {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ) (c : ℝ)
    (A : Matrix.SymmFrobenius ↥(activeSupport τ J_part s)) :
    blockSvec s (c • A) = c • blockSvec s A := by simp [blockSvec]

lemma dotProduct_blockSvec_eq_inner {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} (s : σ)
    (A B : Matrix.SymmFrobenius ↥(activeSupport τ J_part s)) :
    blockSvec s A ⬝ᵥ blockSvec s B = inner ℝ A B := by
  let A' := symmFrobeniusEquiv (blockEquivFin τ J_part s) A
  let B' := symmFrobeniusEquiv (blockEquivFin τ J_part s) B
  rw [blockSvec, blockSvec,
    Matrix.dotProduct_svec_eq_trace_mul A'.isSymm_toMatrix B'.isSymm_toMatrix,
    ← Matrix.SymmFrobenius.inner_eq_trace_mul, LinearIsometryEquiv.inner_map_map]

/-- Vectorization $z = (\mathrm{svec}(X), (\mathrm{svec}(W(s)))_{s \in S}) \in \mathbb{R}^{p_* + m}$
(`(\ref{zz})`, lines 823–826). -/
noncomputable def omegaParamToVec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι}
    (z : OmegaParam P τ S J_part) : OmegaColIdx P τ S J_part → ℝ
  | .inl u => symmSvec z.1 u
  | .inr ⟨s, w⟩ => blockSvec s.1 (z.2 s) w

/-- Inverse vectorization from $\mathbb{R}^{p_* + m}$ to `OmegaParam P τ S J_part`. -/
noncomputable def omegaVecToParam {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι}
    (v : OmegaColIdx P τ S J_part → ℝ) : OmegaParam P τ S J_part :=
  ⟨symmSvecInv (fun u ↦ v (.inl u)), fun s ↦ blockSvecInv s.1 (fun w ↦ v (.inr ⟨s, w⟩))⟩

/-- Bundled `ℝ`-linear equivalence
`OmegaParam P τ S J_part ≃ₗ[ℝ] (OmegaColIdx P τ S J_part → ℝ)`. -/
noncomputable def omegaParamLinearEquiv (P : Type*) {ι σ : Type*} [Fintype P] (τ : ι → P → ℝ)
    (S : Finset σ) (J_part : σ → Finset ι) :
    OmegaParam P τ S J_part ≃ₗ[ℝ] (OmegaColIdx P τ S J_part → ℝ) where
  toFun := omegaParamToVec
  invFun := omegaVecToParam
  map_add' z₁ z₂ := by ext (u | ⟨s, w⟩) <;> simp [omegaParamToVec]
  map_smul' c z := by ext (u | ⟨s, w⟩) <;> simp [omegaParamToVec]
  left_inv z :=
    Prod.ext (symmSvecInv_symmSvec z.1) (funext fun s ↦ blockSvecInv_blockSvec s.1 (z.2 s))
  right_inv v := by ext (u | ⟨s, w⟩) <;> simp [omegaParamToVec, omegaVecToParam]

@[simp] lemma omegaParamToVec_omegaVecToParam {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (v : OmegaColIdx P τ S J_part → ℝ) :
    omegaParamToVec (omegaVecToParam v) = v :=
  (omegaParamLinearEquiv P τ S J_part).right_inv v

@[simp] lemma omegaVecToParam_omegaParamToVec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    omegaVecToParam (omegaParamToVec z) = z :=
  (omegaParamLinearEquiv P τ S J_part).left_inv z

/-- Vectorization `OmegaCodomain P τ S J_part → (OmegaRowIdx P τ S J_part → ℝ)`. -/
noncomputable def omegaCodomainToVec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι}
    (y : OmegaCodomain P τ S J_part) : OmegaRowIdx P τ S J_part → ℝ :=
  fun ⟨s, w⟩ ↦ blockSvec s.1 (y s) w

/-- Component evaluation of `omegaCodomainToVec`. -/
lemma omegaCodomainToVec_apply {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (y : OmegaCodomain P τ S J_part)
    (sr : OmegaRowIdx P τ S J_part) :
    omegaCodomainToVec y sr = blockSvec sr.1.1 (y sr.1) sr.2 := rfl

/-- Inverse vectorization `(OmegaRowIdx P τ S J_part → ℝ) → OmegaCodomain P τ S J_part`. -/
noncomputable def omegaVecToCodomain {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι}
    (v : OmegaRowIdx P τ S J_part → ℝ) : OmegaCodomain P τ S J_part :=
  fun s ↦ blockSvecInv s.1 (fun w ↦ v ⟨s, w⟩)

/-- Bundled `ℝ`-linear equivalence
`OmegaCodomain P τ S J_part ≃ₗ[ℝ] (OmegaRowIdx P τ S J_part → ℝ)`. -/
noncomputable def omegaCodomainLinearEquiv (P : Type*) {ι σ : Type*} [Fintype P]
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) :
    OmegaCodomain P τ S J_part ≃ₗ[ℝ] (OmegaRowIdx P τ S J_part → ℝ) where
  toFun := omegaCodomainToVec
  invFun := omegaVecToCodomain
  map_add' y₁ y₂ := by ext ⟨s, w⟩; simp [omegaCodomainToVec]
  map_smul' c y := by ext ⟨s, w⟩; simp [omegaCodomainToVec]
  left_inv y := funext fun s ↦ blockSvecInv_blockSvec s.1 (y s)
  right_inv v := by
    ext ⟨s, w⟩
    dsimp only [omegaCodomainToVec, omegaVecToCodomain]
    simp

@[simp] lemma omegaCodomainToVec_omegaVecToCodomain {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (v : OmegaRowIdx P τ S J_part → ℝ) :
    omegaCodomainToVec (omegaVecToCodomain v) = v :=
  (omegaCodomainLinearEquiv P τ S J_part).right_inv v

@[simp] lemma omegaVecToCodomain_omegaCodomainToVec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (y : OmegaCodomain P τ S J_part) :
    omegaVecToCodomain (omegaCodomainToVec y) = y :=
  (omegaCodomainLinearEquiv P τ S J_part).left_inv y

/-- Matrix-valued block anticommutator $\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s)$ for
$s \in S$. -/
noncomputable def omegaBlockMat {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S) :
    Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1) :=
  symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) z.1) (z.2 s)

/-- Matrix-valued defining map
$z \mapsto (\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s))_{s \in S}$. -/
noncomputable def omegaSystemMat {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) : OmegaCodomain P τ S J_part :=
  fun s ↦ omegaBlockMat z s

/-- Vectorized block function
$\Omega(z, s) := \mathrm{svec}(\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s)) \in
\mathbb{R}^{p_*(s)}$ (line 830). -/
noncomputable def omegaBlock {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S) :
    Matrix.UpperTriIdx (activeSupport τ J_part s.1).card → ℝ :=
  blockSvec s.1 (omegaBlockMat z s)

/-- Stacked vectorized defining map
$\Omega(z) := (\Omega^\top(z, s), s \in S)^\top \in \mathbb{R}^m$ (line 831). -/
noncomputable def omegaSystem {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) : OmegaRowIdx P τ S J_part → ℝ :=
  omegaCodomainToVec (omegaSystemMat z)

/-- Coordinate-space defining map $\Omega : \mathbb{R}^{p_* + m} \to \mathbb{R}^m$ sending
$v = \mathrm{omegaParamToVec}(z)$ to $\Omega(z)$. -/
noncomputable def omegaVecSystem {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (v : OmegaColIdx P τ S J_part → ℝ) :
    OmegaRowIdx P τ S J_part → ℝ :=
  omegaSystem (omegaVecToParam v)

/-- **Equivalence with defining equations `(\ref{def-eq})`** (lines 833–834):
$\Omega(z) = \mathbf{0}$ holds if and only if
$\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s) = 0$ for every $s \in S$. -/
theorem omegaSystem_eq_zero_iff {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    omegaSystem z = 0 ↔
      ∀ (s : σ) (hs : s ∈ S),
        (principalSubmatrix (activeSupport τ J_part s) z.1).toMatrix *
          (z.2 ⟨s, hs⟩).toMatrix +
        (z.2 ⟨s, hs⟩).toMatrix *
          (principalSubmatrix (activeSupport τ J_part s) z.1).toMatrix = 0 := by
  refine ⟨fun h0 s hs ↦ ?_, fun h ↦ ?_⟩
  · have hrow : omegaBlock z ⟨s, hs⟩ = 0 := funext fun w ↦ congrFun h0 ⟨⟨s, hs⟩, w⟩
    have hmat : omegaBlockMat z ⟨s, hs⟩ = 0 := by
      have h1 := congrArg (blockSvecInv (τ := τ) (J_part := J_part) s) hrow
      rw [omegaBlock, blockSvecInv_blockSvec] at h1
      refine h1.trans ?_
      ext i j; simp [blockSvecInv, Matrix.svecInv_def]
    exact congrArg Matrix.SymmFrobenius.toMatrix hmat
  · ext ⟨⟨s, hs⟩, w⟩
    have hmat : omegaBlockMat z ⟨s, hs⟩ = 0 :=
      Matrix.SymmFrobenius.toMatrix_injective (h s hs)
    simp [omegaSystem, omegaCodomainToVec, omegaSystemMat, hmat]

/-- Base parameter $z^0 = (X^0, (\mathcal{A}(U^0(s), s))_{s \in S})$ (`\ref{zz}`, lines 826–829). -/
noncomputable def zZeroParam {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (X₀ : Matrix.SymmFrobenius P)
    (U₀_part : σ → Matrix.SymmFrobenius P) : OmegaParam P τ S J_part :=
  ⟨X₀, fun s ↦ principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)⟩

/-- Vectorized base point $z^0 \in \mathbb{R}^{p_* + m}$ (`\ref{zz}`, lines 826–829). -/
noncomputable def zZeroVec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (X₀ : Matrix.SymmFrobenius P)
    (U₀_part : σ → Matrix.SymmFrobenius P) : OmegaColIdx P τ S J_part → ℝ :=
  omegaParamToVec (zZeroParam X₀ U₀_part)

/-- Symmetric Kronecker block $\mathcal{K}(s) := W(s) \otimes_s E(p(s))$ (line 851). -/
noncomputable def jacobianKBlock {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S) :
    Matrix (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card)
      (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card) ℝ :=
  Matrix.symmKronecker
    (symmFrobeniusEquiv (blockEquivFin τ J_part s.1) (z.2 s)).toMatrix 1

/-- Symmetric Kronecker block $\mathcal{L}(s) := X(s) \otimes_s E(p(s))$ (line 851). -/
noncomputable def jacobianLBlock {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S) :
    Matrix (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card)
      (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card) ℝ :=
  Matrix.symmKronecker
    (symmFrobeniusEquiv (blockEquivFin τ J_part s.1)
      (principalSubmatrix (activeSupport τ J_part s.1) z.1)).toMatrix 1

/-- $p_*(s) \times p_*$ Jacobian block $\mathcal{Q}(s)$ representing
`dX ↦ (1 / 2) • svec (W(s) * A(dX, s) + A(dX, s) * W(s))` (lines 860–862). -/
noncomputable def jacobianQBlock {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S) :
    Matrix (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card)
      (Matrix.UpperTriIdx (Fintype.card P)) ℝ :=
  Matrix.of fun r u ↦
    blockSvec s.1 ((1 / 2 : ℝ) •
      symmAnticomm (z.2 s)
        (principalSubmatrix (activeSupport τ J_part s.1) (symmSvecInv (Pi.single u 1)))) r

/-- Explicit block Jacobian matrix $\frac{1}{2} \frac{\partial \Omega(z)}{\partial z} \in
\mathbb{R}^{m \times (p_* + m)}$ with block row $s \in S$ equal to
`[Q(s) | 0 ... L(s) ... 0]` (lines 853–862). -/
noncomputable def jacobianOmegaMatrix {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    Matrix (OmegaRowIdx P τ S J_part) (OmegaColIdx P τ S J_part) ℝ := by
  classical
  exact Matrix.of fun ⟨s, r⟩ col ↦
    match col with
    | .inl u => jacobianQBlock z s r u
    | .inr ⟨s', c⟩ => if h : s = s' then jacobianLBlock z s r (h ▸ c) else 0

/-- Matrix-space Jacobian linear map corresponding to `jacobianOmegaMatrix z`:
`(dX, dW) ↦ fun s ↦ (1 / 2) • (symmAnticomm (A(X, s)) (dW s) + symmAnticomm (A(dX, s)) (W s))`. -/
noncomputable def jacobianOmegaMap {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    OmegaParam P τ S J_part →ₗ[ℝ] OmegaCodomain P τ S J_part where
  toFun dz s :=
    (1 / 2 : ℝ) •
      (symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) z.1) (dz.2 s) +
       symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) dz.1) (z.2 s))
  map_add' dz₁ dz₂ := funext fun s ↦ by
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [map_add, symmAnticomm_add_right, symmAnticomm_add_left, ← smul_add]
    congr 1; abel
  map_smul' c dz := funext fun s ↦ by
    dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [map_smul, symmAnticomm_smul_right, symmAnticomm_smul_left, ← smul_add, smul_comm]

/-- Component evaluation of `jacobianOmegaMap`. -/
lemma jacobianOmegaMap_apply {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z dz : OmegaParam P τ S J_part) (s : ↥S) :
    jacobianOmegaMap z dz s =
      (1 / 2 : ℝ) •
        (symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) z.1) (dz.2 s) +
         symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) dz.1) (z.2 s)) :=
  rfl

/-- Coordinate-space linear map induced by `jacobianOmegaMatrix z`. -/
noncomputable def jacobianOmegaVecLinearMap {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    (OmegaColIdx P τ S J_part → ℝ) →ₗ[ℝ] (OmegaRowIdx P τ S J_part → ℝ) :=
  Matrix.mulVecLin (jacobianOmegaMatrix z)

private lemma jacobianLBlock_mulVec_blockSvec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S)
    (dW_s : Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1)) :
    jacobianLBlock z s *ᵥ blockSvec s.1 dW_s =
      blockSvec s.1 ((1 / 2 : ℝ) •
        symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) z.1) dW_s) := by
  let e := blockEquivFin τ J_part s.1
  let Xs0 := principalSubmatrix (activeSupport τ J_part s.1) z.1
  let Xs := symmFrobeniusEquiv e Xs0
  let dWs := symmFrobeniusEquiv e dW_s
  change Matrix.symmKronecker Xs.toMatrix 1 *ᵥ dWs.toMatrix.svec =
    (symmFrobeniusEquiv e ((1 / 2 : ℝ) • symmAnticomm Xs0 dW_s)).toMatrix.svec
  rw [symmKronecker_one_mulVec_svec Xs.isSymm_toMatrix dWs.isSymm_toMatrix]
  congr 1; ext i j
  simp only [Xs, dWs, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    symmFrobeniusEquiv_toMatrix_apply, map_smul, toMatrix_symmAnticomm, smul_eq_mul]
  congr 1; congr 1
  · exact e.symm.sum_comp fun k ↦ Xs0.toMatrix (e.symm i) k * dW_s.toMatrix k (e.symm j)
  · exact e.symm.sum_comp fun k ↦ dW_s.toMatrix (e.symm i) k * Xs0.toMatrix k (e.symm j)

private lemma jacobianQBlock_mulVec_symmSvec {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S)
    (dX : Matrix.SymmFrobenius P) :
    jacobianQBlock z s *ᵥ symmSvec dX =
      blockSvec s.1 ((1 / 2 : ℝ) •
        symmAnticomm (z.2 s) (principalSubmatrix (activeSupport τ J_part s.1) dX)) := by
  let L : Matrix.SymmFrobenius P →ₗ[ℝ]
      (Matrix.UpperTriIdx (activeSupport τ J_part s.1).card → ℝ) :=
    { toFun := fun X ↦ blockSvec s.1 ((1 / 2 : ℝ) •
        symmAnticomm (z.2 s) (principalSubmatrix (activeSupport τ J_part s.1) X))
      map_add' := fun X₁ X₂ ↦ by
        rw [map_add, symmAnticomm_add_right, smul_add, blockSvec_add]
      map_smul' := fun c X ↦ by
        rw [map_smul, symmAnticomm_smul_right, smul_comm, blockSvec_smul, RingHom.id_apply] }
  have hdX : dX = ∑ u : Matrix.UpperTriIdx (Fintype.card P),
      symmSvec dX u • symmSvecInv (Pi.single u 1) := by
    apply (symmSvecLinearEquiv P).injective; ext v; simp [symmSvecLinearEquiv, Pi.single_apply]
  ext r
  calc (jacobianQBlock z s *ᵥ symmSvec dX) r
    _ = ∑ u : Matrix.UpperTriIdx (Fintype.card P),
          symmSvec dX u * L (symmSvecInv (Pi.single u 1)) r := by
        simp only [Matrix.mulVec, dotProduct, jacobianQBlock, Matrix.of_apply, L, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    _ = L (∑ u : Matrix.UpperTriIdx (Fintype.card P),
          symmSvec dX u • symmSvecInv (Pi.single u 1)) r := by
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = L dX r := by rw [← hdX]

/-- Exact matrix representation of `jacobianOmegaMap z` in `symmSvec` coordinates:
`omegaCodomainToVec (jacobianOmegaMap z dz) = jacobianOmegaMatrix z *ᵥ omegaParamToVec dz`. -/
theorem omegaCodomainToVec_jacobianOmegaMap {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z dz : OmegaParam P τ S J_part) :
    omegaCodomainToVec (jacobianOmegaMap z dz) =
      jacobianOmegaMatrix z *ᵥ omegaParamToVec dz := by
  classical
  ext ⟨s, r⟩
  simp only [omegaCodomainToVec, jacobianOmegaMap, LinearMap.coe_mk, AddHom.coe_mk,
    blockSvec_add, blockSvec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hleft : ∑ u : Matrix.UpperTriIdx (Fintype.card P),
      jacobianOmegaMatrix z ⟨s, r⟩ (.inl u) * omegaParamToVec dz (.inl u) =
      blockSvec s.1 ((1 / 2 : ℝ) •
        symmAnticomm (z.2 s) (principalSubmatrix (activeSupport τ J_part s.1) dz.1)) r := by
    have hq := congrFun (jacobianQBlock_mulVec_symmSvec z s dz.1) r
    simpa [jacobianOmegaMatrix, omegaParamToVec, Matrix.mulVec, dotProduct] using hq
  have hright : ∑ s' : ↥S, ∑ c : Matrix.UpperTriIdx (activeSupport τ J_part s'.1).card,
      jacobianOmegaMatrix z ⟨s, r⟩ (.inr ⟨s', c⟩) * omegaParamToVec dz (.inr ⟨s', c⟩) =
      blockSvec s.1 ((1 / 2 : ℝ) •
        symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) z.1) (dz.2 s)) r := by
    rw [Finset.sum_eq_single s]
    · have hl := congrFun (jacobianLBlock_mulVec_blockSvec z s (dz.2 s)) r
      simpa [jacobianOmegaMatrix, omegaParamToVec, Matrix.mulVec, dotProduct] using hl
    · intro s' _ hs'
      exact Finset.sum_eq_zero fun c _ ↦ by simp [jacobianOmegaMatrix, Ne.symm hs']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s))
  rw [hleft, hright, symmAnticomm_comm (z.2 s)]
  simp only [blockSvec_smul, Pi.smul_apply, smul_eq_mul, mul_add]
  exact add_comm _ _

/-- Columns of $\mathcal{Q}(s)$ indexed by pairs outside $V(P_*(s))$ vanish (line 861). -/
theorem jacobianQBlock_col_eq_zero_of_notMem {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) (s : ↥S)
    {u : Matrix.UpperTriIdx (Fintype.card P)}
    (hu : (Fintype.equivFin P).symm u.1.1 ∉ activeSupport τ J_part s.1 ∨
      (Fintype.equivFin P).symm u.1.2 ∉ activeSupport τ J_part s.1) :
    (fun r ↦ jacobianQBlock z s r u) = 0 := by
  have hsub0 :
      principalSubmatrix (activeSupport τ J_part s.1) (symmSvecInv (Pi.single u 1)) = 0 := by
    ext i j
    change (symmSvecInv (Pi.single u (1 : ℝ))).toMatrix i.1 j.1 = 0
    simp only [symmSvecInv, symmFrobeniusEquiv_symm_toMatrix_apply,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    have hpair : ∀ x y : ↥(activeSupport τ J_part s.1),
        (Fintype.equivFin P x.1, Fintype.equivFin P y.1) ≠ (u.1.1, u.1.2) := by
      intro x y heq
      rcases hu with h1 | h2
      · apply h1
        rw [← congrArg Prod.fst heq, (Fintype.equivFin P).symm_apply_apply]; exact x.2
      · apply h2
        rw [← congrArg Prod.snd heq, (Fintype.equivFin P).symm_apply_apply]; exact y.2
    set a := Fintype.equivFin P i.1
    set b := Fintype.equivFin P j.1
    rw [Matrix.svecInv_def, Matrix.of_apply]
    split_ifs with heq hlt
    · have hne : (⟨(a, a), le_rfl⟩ : Matrix.UpperTriIdx (Fintype.card P)) ≠ u := fun h ↦
        hpair i j (Prod.ext (congrArg (fun x ↦ x.1.1) h)
          (heq.symm.trans (congrArg (fun x ↦ x.1.2) h)))
      simp [Pi.single_eq_of_ne hne]
    · have hne : (⟨(a, b), hlt⟩ : Matrix.UpperTriIdx (Fintype.card P)) ≠ u := fun h ↦
        hpair i j (congrArg Subtype.val h)
      simp [Pi.single_eq_of_ne hne]
    · have hne : (⟨(b, a), le_of_not_ge hlt⟩ : Matrix.UpperTriIdx (Fintype.card P)) ≠ u := fun h ↦
        hpair j i (congrArg Subtype.val h)
      simp [Pi.single_eq_of_ne hne]
  ext r; simp [jacobianQBlock, hsub0]

/-- Fréchet differentiability of `omegaSystem` at any `z : OmegaParam P τ S J_part`. Since
`jacobianKBlock` and `jacobianLBlock` are defined without the factor `2` from `(X ⊗_s 1) svec(U) =
(1/2) svec(XU + UX)`, the Fréchet derivative of `omegaSystem` is `2 • (omegaCodomainLinearEquiv ∘
jacobianOmegaMap z)`. -/
theorem hasFDerivAt_omegaSystem {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part) :
    HasFDerivAt (omegaSystem (P := P) (τ := τ) (S := S) (J_part := J_part))
      ((2 : ℝ) • ((omegaCodomainLinearEquiv P τ S J_part).toLinearMap.toContinuousLinearMap.comp
        (jacobianOmegaMap z).toContinuousLinearMap)) z := by
  let f₁ : ∀ s : ↥S, OmegaParam P τ S J_part →L[ℝ]
      Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1) := fun s ↦
    (principalSubmatrix (activeSupport τ J_part s.1)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Matrix.SymmFrobenius P)
        (∀ s' : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s'.1)))
  let f₂ : ∀ s : ↥S, OmegaParam P τ S J_part →L[ℝ]
      Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1) := fun s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun s' : ↥S ↦
      Matrix.SymmFrobenius ↥(activeSupport τ J_part s'.1)) s).comp
      (ContinuousLinearMap.snd ℝ (Matrix.SymmFrobenius P)
        (∀ s' : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s'.1)))
  have hsysMat : HasFDerivAt (omegaSystemMat (P := P) (τ := τ) (S := S) (J_part := J_part))
      (ContinuousLinearMap.pi fun s : ↥S ↦
        ((symmAnticommBilin ↥(activeSupport τ J_part s.1)) (f₁ s z)).comp (f₂ s) +
          ((symmAnticommBilin ↥(activeSupport τ J_part s.1)).flip (f₂ s z)).comp (f₁ s)) z :=
    hasFDerivAt_pi.mpr fun s ↦
      (symmAnticommBilin ↥(activeSupport τ J_part s.1)).hasFDerivAt_of_bilinear
        (f₁ s).hasFDerivAt (f₂ s).hasFDerivAt
  let eCod : OmegaCodomain P τ S J_part →L[ℝ] (OmegaRowIdx P τ S J_part → ℝ) :=
    (omegaCodomainLinearEquiv P τ S J_part).toLinearMap.toContinuousLinearMap
  have hcomp := eCod.hasFDerivAt.comp z hsysMat
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dz ↦ funext fun ⟨s, r⟩ ↦ ?_
  simp only [eCod, f₁, f₂, omegaCodomainLinearEquiv, omegaCodomainToVec, jacobianOmegaMap,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    symmAnticommBilin_apply, Pi.smul_apply, Pi.add_apply, blockSvec_smul, blockSvec_add,
    smul_eq_mul]
  ring

/-- Coordinate-space Fréchet differentiability of `omegaVecSystem` at `v`. -/
theorem hasFDerivAt_omegaVecSystem {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (v : OmegaColIdx P τ S J_part → ℝ) :
    HasFDerivAt (omegaVecSystem (P := P) (τ := τ) (S := S) (J_part := J_part))
      ((2 : ℝ) •
        (jacobianOmegaVecLinearMap (z := omegaVecToParam v)).toContinuousLinearMap) v := by
  let eParam : (OmegaColIdx P τ S J_part → ℝ) →L[ℝ] OmegaParam P τ S J_part :=
    (omegaParamLinearEquiv P τ S J_part).symm.toLinearMap.toContinuousLinearMap
  have hcomp := (hasFDerivAt_omegaSystem (omegaVecToParam v)).comp v eParam.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext dv sr
  simp only [eParam, omegaParamLinearEquiv, jacobianOmegaVecLinearMap,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_symm_mk, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul]
  change 2 * omegaCodomainToVec (jacobianOmegaMap (omegaVecToParam v) (omegaVecToParam dv)) sr =
    2 * (jacobianOmegaMatrix (omegaVecToParam v) *ᵥ dv) sr
  rw [omegaCodomainToVec_jacobianOmegaMap, omegaParamToVec_omegaVecToParam]

end DefiningSystemAndJacobian

/-! ### 3. Proposition 5.1 and neighborhood full row rank -/

section PropositionPP10

private lemma rank_and_surj_of_transpose_inj {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z : OmegaParam P τ S J_part)
    (hinj_T : Function.Injective (Matrix.mulVecLin (jacobianOmegaMatrix z)ᵀ)) :
    (jacobianOmegaMatrix z).rank = Fintype.card (OmegaRowIdx P τ S J_part) ∧
      Function.Surjective (jacobianOmegaMap z) := by
  have hrank : (jacobianOmegaMatrix z).rank = Fintype.card (OmegaRowIdx P τ S J_part) := by
    rw [← Matrix.rank_transpose]
    exact (LinearMap.finrank_range_of_inj hinj_T).trans (Module.finrank_fintype_fun_eq_card _)
  refine ⟨hrank, fun y ↦ ?_⟩
  have hrange_top : LinearMap.range (Matrix.mulVecLin (jacobianOmegaMatrix z)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact hrank.trans (Module.finrank_fintype_fun_eq_card _).symm
  obtain ⟨v, hv⟩ := show omegaCodomainToVec y ∈
      LinearMap.range (Matrix.mulVecLin (jacobianOmegaMatrix z)) by
    rw [hrange_top]; exact Submodule.mem_top
  have hvec :
      omegaCodomainToVec (jacobianOmegaMap z (omegaVecToParam v)) = omegaCodomainToVec y := by
    rw [omegaCodomainToVec_jacobianOmegaMap, omegaParamToVec_omegaVecToParam]
    exact hv
  have hsymm :=
    congrArg (omegaVecToCodomain (P := P) (τ := τ) (S := S) (J_part := J_part)) hvec
  simp only [omegaVecToCodomain_omegaCodomainToVec] at hsymm
  exact ⟨omegaVecToParam v, hsymm⟩

private lemma zeroExtend_symmAnticomm_mem_span_rankOneSymm {P ι σ : Type*} [Fintype P]
    [LinearOrder ι] {X₀ U_s : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S)
    (hU_face : U_s ∈ faceCpCone τ J_part s) (hU_cp : U_s ∈ cpCone P)
    (hinner0 : inner ℝ X₀ U_s = 0)
    (Y_s : Matrix.SymmFrobenius ↥(activeSupport τ J_part s))
    (hXY : symmAnticomm (principalSubmatrix (activeSupport τ J_part s) X₀) Y_s = 0) :
    zeroExtendSubmatrix (activeSupport τ J_part s)
        (symmAnticomm (principalSubmatrix (activeSupport τ J_part s) U_s) Y_s) ∈
      Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s) := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  let P_s := activeSupport τ J_part s
  let Xs := principalSubmatrix P_s X₀
  let Ws := principalSubmatrix P_s U_s
  let Zs := symmAnticomm Ws Y_s
  have hXs_psd : Xs.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp
    (principalSubmatrix_activeSupport_mem_psdCone hX₀ hτ hmax.1 hJne hs)
  have hWs_psd : Ws.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp
    (cpCone_le_psdCone ↥P_s (principalSubmatrix_mem_cpCone P_s hU_cp))
  have hinner_XW : inner ℝ Ws Xs = 0 := by
    rw [real_inner_comm, ← inner_zeroExtendSubmatrix_left,
      zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone hU_face]
    exact hinner0
  have hWX0 : Ws.toMatrix * Xs.toMatrix = 0 :=
    (hWs_psd.trace_mul_eq_zero_iff hXs_psd).mp
      ((Matrix.SymmFrobenius.inner_eq_trace_mul Ws Xs).symm.trans hinner_XW)
  have hXZ0 : Xs.toMatrix * Zs.toMatrix = 0 := by
    have hYWs : Zs.toMatrix = Y_s.toMatrix * Ws.toMatrix + Ws.toMatrix * Y_s.toMatrix := by
      simp only [Zs, toMatrix_symmAnticomm, add_comm]
    rw [hYWs]
    exact mul_anticomm_eq_zero_of_posSemidef hXs_psd hWs_psd hWX0
      (congrArg Matrix.SymmFrobenius.toMatrix hXY)
  have hker := kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax hs
  have hker' : Submodule.span ℝ
      ((fun j : ι ↦ fun k : ↥P_s ↦ τ j k.1) '' (J_part s : Set ι)) =
      kerSubspace Xs.toMatrix := by
    rw [hker, Set.image_eq_range]; rfl
  obtain ⟨β, hβ⟩ := exists_sum_upperPairs_outerSelf_of_span_kerSubspace hXZ0 hker'
  have hext : zeroExtendSubmatrix P_s Zs =
      ∑ p ∈ upperPairs (J_part s), β p • rankOneSymm (τ p.1 + τ p.2) := by
    rw [hβ, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_smul]; congr 1
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
    have hvan : ∀ k ∉ P_s, ∀ q : P, (rankOneSymm (τ p.1 + τ p.2)).toMatrix k q = 0 := by
      intro k hk q
      have hk1 : τ p.1 k = 0 := notMem_vecSupp_iff.mp fun h ↦
        hk (vecSupp_subset_activeSupport τ J_part hp1 h)
      have hk2 : τ p.2 k = 0 := notMem_vecSupp_iff.mp fun h ↦
        hk (vecSupp_subset_activeSupport τ J_part hp2 h)
      simp [hk1, hk2]
    have hround := zeroExtendSubmatrix_principalSubmatrix_of_vanishes P_s hvan
    have hprin : principalSubmatrix P_s (rankOneSymm (τ p.1 + τ p.2)) =
        Matrix.SymmFrobenius.outerSelf
          (WithLp.toLp 2 (fun k : ↥P_s ↦ τ p.1 k.1 + τ p.2 k.1)) := rfl
    rwa [hprin] at hround
  rw [hext]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
  rw [← span_faceCpCone_eq_span_rankOneSymm]
  exact Submodule.subset_span (rankOneSymm_add_mem_faceCpCone hp1 hp2)

/-- **Proposition 5.1 (`\label{PP10}`, lines 836–891)**: suppose $(X^0, U^0) \in
\mathbb{C}(\mathcal{COP}(p))$ has $T_a(X^0) \ne \emptyset$ and satisfies Assumption jj)
(`IsFaceSpanIndependent τ S J_part`), $U^0 = \sum_{s \in S} U^0(s)$ ($U^0(s) \in \mathcal{F}(s)$),
and condition iii) of Proposition 3.3 ($\mathcal{A}(X^0, s) + \mathcal{A}(U^0(s), s) \succ 0$ for
$s \in S$). Then at $z^0 = (\mathrm{svec}(X^0), (\mathrm{svec}(\mathcal{A}(U^0(s), s)))_{s \in S})$,
`jacobianOmegaMatrix z⁰` has full row rank $m = \sum_{s \in S} p_*(s)$ and `jacobianOmegaMap z⁰`
is surjective. -/
theorem proposition_PP10 {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hind : IsFaceSpanIndependent τ S J_part)
    {U₀_part : σ → Matrix.SymmFrobenius P}
    (hU₀_face : ∀ s ∈ S, U₀_part s ∈ faceCpCone τ J_part s)
    (hU₀_sum : U₀ = ∑ s ∈ S, U₀_part s)
    (hiii : ∀ s ∈ S,
      principalSubmatrix (activeSupport τ J_part s) X₀ +
        principalSubmatrix (activeSupport τ J_part s) (U₀_part s) ∈
          interior (ProperCone.psdCone ↥(activeSupport τ J_part s) :
            Set (Matrix.SymmFrobenius ↥(activeSupport τ J_part s)))) :
    let z0 := zZeroParam X₀ U₀_part (τ := τ) (S := S) (J_part := J_part)
    (jacobianOmegaMatrix z0).rank = Fintype.card (OmegaRowIdx P τ S J_part) ∧
      Function.Surjective (jacobianOmegaMap z0) := by
  classical
  intro z0
  have hX₀ : X₀ ∈ copositiveCone P := hXU.1
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  have hU₀_cp : ∀ s ∈ S, U₀_part s ∈ cpCone P := fun s hs ↦
    faceCpCone_le_cpCone (fun j hj k ↦ (hτ j (hmax.1.part_subset hs hj)).1.1 k) (hU₀_face s hs)
  have hinner_part0 : ∀ s ∈ S, inner ℝ X₀ (U₀_part s) = 0 := by
    have hsum0 : ∑ s ∈ S, inner ℝ X₀ (U₀_part s) = 0 := by
      rw [← inner_sum, ← hU₀_sum, hXU.2.2]
    have hnn : ∀ s ∈ S, 0 ≤ inner ℝ X₀ (U₀_part s) := fun s hs ↦ by
      rw [real_inner_comm]; exact (innerDual_cpCone P ▸ hX₀) (hU₀_cp s hs)
    exact fun s hs ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 s hs
  apply rank_and_surj_of_transpose_inj z0
  rw [injective_iff_map_eq_zero]
  intro v hv0
  rw [Matrix.mulVecLin_apply] at hv0
  let Y : OmegaCodomain P τ S J_part := omegaVecToCodomain v
  have horth : ∀ dz : OmegaParam P τ S J_part,
      ∑ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 dz s) = 0 := fun dz ↦ by
    have hdot : v ⬝ᵥ (jacobianOmegaMatrix z0 *ᵥ omegaParamToVec dz) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv0, zero_dotProduct]
    rw [← omegaCodomainToVec_jacobianOmegaMap z0 dz] at hdot
    have heq : v ⬝ᵥ omegaCodomainToVec (jacobianOmegaMap z0 dz) =
        ∑ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 dz s) := by
      change ∑ sr : OmegaRowIdx P τ S J_part,
        v sr * omegaCodomainToVec (jacobianOmegaMap z0 dz) sr = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hYs : blockSvec s.1 (Y s) = fun w ↦ v ⟨s, w⟩ := by ext w; simp [Y, omegaVecToCodomain]
      rw [← dotProduct_blockSvec_eq_inner s.1 (Y s) (jacobianOmegaMap z0 dz s), hYs]; rfl
    exact heq.symm.trans hdot
  have hXY_zero : ∀ s : ↥S,
      symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) X₀) (Y s) = 0 := by
    intro s
    let A_s := symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) X₀) (Y s)
    have hinnerA : inner ℝ A_s A_s = 0 := by
      let dz : OmegaParam P τ S J_part := ⟨0, fun s' ↦ if h : s' = s then h ▸ A_s else 0⟩
      have h0 := horth dz
      have hterm : ∀ s' : ↥S, inner ℝ (Y s') (jacobianOmegaMap z0 dz s') =
          if s' = s then (1 / 2 : ℝ) * inner ℝ A_s A_s else 0 := fun s' ↦ by
        by_cases h : s' = s
        · subst h
          have hdz1 : dz.1 = 0 := rfl
          have hdz2 : dz.2 s' = A_s := by simp [dz]
          have hz1 : z0.1 = X₀ := rfl
          simp only [jacobianOmegaMap, LinearMap.coe_mk, AddHom.coe_mk, hdz1, hdz2, hz1,
            map_zero, symmAnticomm_zero_left, add_zero, inner_smul_right,
            inner_symmAnticomm_left, A_s]
          simp
        · have hdz1 : dz.1 = 0 := rfl
          have hdz2 : dz.2 s' = 0 := by simp [dz, h]
          simp [jacobianOmegaMap, hdz1, hdz2, h]
      simp_rw [hterm, Finset.sum_ite_eq'] at h0
      simp only [Finset.mem_univ, ite_true] at h0
      linarith
    exact inner_self_eq_zero.mp hinnerA
  let Z : ∀ s : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1) := fun s ↦
    symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)) (Y s)
  have hZ_sum0 : ∑ s : ↥S, zeroExtendSubmatrix (activeSupport τ J_part s.1) (Z s) = 0 := by
    let B_sum : Matrix.SymmFrobenius P :=
      ∑ s : ↥S, zeroExtendSubmatrix (activeSupport τ J_part s.1) (Z s)
    have hinnerB : inner ℝ B_sum B_sum = 0 := by
      have h0 := horth ⟨B_sum, 0⟩
      have hterm : ∀ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 ⟨B_sum, 0⟩ s) =
          (1 / 2 : ℝ) *
            inner ℝ (zeroExtendSubmatrix (activeSupport τ J_part s.1) (Z s)) B_sum := fun s ↦ by
        have hz2 : z0.2 s = principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1) := rfl
        simp only [jacobianOmegaMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          symmAnticomm_zero_right, zero_add, hz2, inner_smul_right]
        rw [symmAnticomm_comm (principalSubmatrix _ B_sum), inner_symmAnticomm_left]
        change (1 / 2 : ℝ) * inner ℝ (Z s) (principalSubmatrix _ B_sum) =
          (1 / 2 : ℝ) * inner ℝ (zeroExtendSubmatrix _ (Z s)) B_sum
        rw [real_inner_comm _ (Z s), ← inner_zeroExtendSubmatrix_left, real_inner_comm _ B_sum]
      simp_rw [hterm, ← Finset.mul_sum, ← sum_inner] at h0; linarith
    exact inner_self_eq_zero.mp hinnerB
  have hZ_each0 : ∀ s : ↥S, Z s = 0 := by
    have hZ_mem : ∀ s : ↥S, zeroExtendSubmatrix (activeSupport τ J_part s.1) (Z s) ∈
        Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1) := fun s ↦
      zeroExtend_symmAnticomm_mem_span_rankOneSymm hX₀ hne hJ hmax s.2
        (hU₀_face s.1 s.2) (hU₀_cp s.1 s.2) (hinner_part0 s.1 s.2) (Y s) (hXY_zero s)
    have hEachExt0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind Finset.univ
      (fun s : ↥S ↦ zeroExtendSubmatrix (activeSupport τ J_part s.1) (Z s))
      (fun s _ ↦ hZ_mem s) hZ_sum0
    intro s
    have h0 := congrArg (principalSubmatrix (activeSupport τ J_part s.1))
      (hEachExt0 s (Finset.mem_univ s))
    simpa only [principalSubmatrix_zeroExtendSubmatrix, map_zero] using h0
  have hY_each0 : ∀ s : ↥S, Y s = 0 := fun s ↦ by
    apply Matrix.SymmFrobenius.toMatrix_injective
    have hadd_posDef : ((principalSubmatrix (activeSupport τ J_part s.1) X₀).toMatrix +
        (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)).toMatrix).PosDef := by
      simpa only [map_add] using ProperCone.mem_interior_psdCone_iff.mp (hiii s.1 s.2)
    have hYW0 : (Y s).toMatrix *
          (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)).toMatrix +
        (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)).toMatrix *
          (Y s).toMatrix = 0 := by
      have hZ0 := congrArg Matrix.SymmFrobenius.toMatrix (hZ_each0 s)
      simpa only [Z, toMatrix_symmAnticomm, map_zero, add_comm] using hZ0
    exact eq_zero_of_anticomm_eq_zero_of_add_posDef (Y s).isSymm_toMatrix
      (congrArg Matrix.SymmFrobenius.toMatrix (hXY_zero s)) hadd_posDef hYW0
  have hY0 : Y = 0 := funext hY_each0
  calc v = omegaCodomainToVec Y := (omegaCodomainToVec_omegaVecToCodomain v).symm
    _ = 0 := by ext ⟨s, w⟩; simp [omegaCodomainToVec, hY0]

/-- **Proposition 5.1 (`\label{PP10}`, dual strict complementarity form)**: under Assumptions j)
(`IsDualStrictlyComplementary X₀ U₀`) and jj) (`IsFaceSpanIndependent τ S J_part`), the unique
face-cone decomposition $U^0 = \sum_{s \in S} U^0(s)$ from Proposition 3.3 produces a base point
$z^0$ at which $\frac{\partial \Omega(z^0)}{\partial z}$ has full row rank $m$ and
`jacobianOmegaMap z⁰` is surjective. -/
theorem proposition_PP10_of_isDualStrictlyComplementary {P ι σ : Type*} [Fintype P]
    [LinearOrder ι] {X₀ U₀ : Matrix.SymmFrobenius P}
    (hXU : (X₀, U₀) ∈ copositiveComplementaritySet P) (hne : (normZeroSet X₀).Nonempty)
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ)
    {S : Finset σ} {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hdual : IsDualStrictlyComplementary X₀ U₀) (hind : IsFaceSpanIndependent τ S J_part) :
    ∃ U₀_part : σ → Matrix.SymmFrobenius P,
      (∀ s ∈ S, U₀_part s ∈ faceCpCone τ J_part s) ∧
      U₀ = ∑ s ∈ S, U₀_part s ∧
      let z0 := zZeroParam X₀ U₀_part (τ := τ) (S := S) (J_part := J_part)
      (jacobianOmegaMatrix z0).rank = Fintype.card (OmegaRowIdx P τ S J_part) ∧
        Function.Surjective (jacobianOmegaMap z0) := by
  obtain ⟨U₀_part, hUp_face, hU₀_eq, -, hrest⟩ :=
    proposition_P_A hXU.1 hne hJ hmax hdual hind
  exact ⟨U₀_part, hUp_face, hU₀_eq,
    proposition_PP10 hXU hne hJ hmax hind hUp_face hU₀_eq fun s hs ↦ (hrest s hs).2.2.2⟩

private noncomputable def jacobianOmegaMatrixLinearMap {P ι σ : Type*} [Fintype P]
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} :
    OmegaParam P τ S J_part →ₗ[ℝ]
      Matrix (OmegaRowIdx P τ S J_part) (OmegaColIdx P τ S J_part) ℝ where
  toFun := jacobianOmegaMatrix
  map_add' z₁ z₂ := by
    classical
    ext ⟨s, r⟩ (u | ⟨s', c⟩)
    · simp only [jacobianOmegaMatrix, Matrix.of_apply, jacobianQBlock, Prod.snd_add,
        symmAnticomm_add_left, smul_add, blockSvec_add, Pi.add_apply, Matrix.add_apply]
    · simp only [jacobianOmegaMatrix, Matrix.of_apply, Matrix.add_apply]
      split_ifs with h
      · simp only [jacobianLBlock, Prod.fst_add, map_add, Matrix.symmKronecker_apply,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        rw [add_add_add_comm, smul_add, Matrix.svec_add, Pi.add_apply]
      · simp
  map_smul' a z := by
    classical
    ext ⟨s, r⟩ (u | ⟨s', c⟩)
    · simp only [jacobianOmegaMatrix, Matrix.of_apply, jacobianQBlock, Prod.smul_snd,
        symmAnticomm_smul_left, blockSvec_smul, Pi.smul_apply, Matrix.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [jacobianOmegaMatrix, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
        smul_eq_mul]
      split_ifs with h
      · simp only [jacobianLBlock, Prod.smul_fst, map_smul, Matrix.symmKronecker_apply,
          Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
        rw [← smul_add, smul_comm, Matrix.svec_smul, Pi.smul_apply, smul_eq_mul]
      · simp

private lemma continuous_jacobianOmegaMatrix {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} :
    Continuous (jacobianOmegaMatrix (P := P) (τ := τ) (S := S) (J_part := J_part)) :=
  (jacobianOmegaMatrixLinearMap (P := P) (τ := τ) (S := S)
    (J_part := J_part)).continuous_of_finiteDimensional

/-- **Neighborhood full row rank and functional independence (lines 893–895)**: whenever
`jacobianOmegaMatrix z⁰` has full row rank $m$, `jacobianOmegaMatrix z` retains full row rank $m$
and `jacobianOmegaMap z` remains surjective for all $z$ in an open neighborhood of $z^0$. -/
theorem proposition_PP10_nhds {P ι σ : Type*} [Fintype P] {τ : ι → P → ℝ}
    {S : Finset σ} {J_part : σ → Finset ι} (z0 : OmegaParam P τ S J_part)
    (hfull : (jacobianOmegaMatrix z0).rank = Fintype.card (OmegaRowIdx P τ S J_part)) :
    ∀ᶠ z in 𝓝 z0,
      (jacobianOmegaMatrix z).rank = Fintype.card (OmegaRowIdx P τ S J_part) ∧
      Function.Surjective (jacobianOmegaMap z) := by
  classical
  let R := OmegaRowIdx P τ S J_part
  let C := OmegaColIdx P τ S J_part
  let cols : C → (R → ℝ) := fun c r ↦ jacobianOmegaMatrix z0 r c
  have hspan_top : Submodule.span ℝ (Set.range cols) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange : LinearMap.range (Matrix.mulVecLin (jacobianOmegaMatrix z0)) =
        Submodule.span ℝ (Set.range cols) := by rw [Matrix.range_mulVecLin]; rfl
    rw [← hrange]
    exact hfull.trans (Module.finrank_fintype_fun_eq_card _).symm
  obtain ⟨s_idx, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range cols)
  rw [hspan_top] at hs_span
  have : Finite s_idx := (Set.finite_range cols).subset hs_sub
  have : Fintype s_idx := Fintype.ofFinite s_idx
  have hcard_s : Fintype.card s_idx = Fintype.card R := by
    have hfin := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    exact hfin.symm
  let σ_idx : R ≃ s_idx := (Fintype.equivFin R).trans (Fintype.equivFinOfCardEq hcard_s).symm
  choose e he using fun r : R ↦ hs_sub (σ_idx r).2
  have hsub_li : LinearIndependent ℝ (fun r : R ↦ cols (e r)) := by
    have hcomp : (fun r : R ↦ cols (e r)) = (fun x : s_idx ↦ (x : R → ℝ)) ∘ σ_idx := by
      ext r c; exact congrFun (he r) c
    rw [hcomp]; exact hs_li.comp σ_idx σ_idx.injective
  have hdet0 : ((jacobianOmegaMatrix z0).submatrix id e).det ≠ 0 := by
    let M : Matrix R R ℝ := (jacobianOmegaMatrix z0).submatrix id e
    have hinj_mul : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff.mpr hsub_li
    rw [← Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_def]
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨w, rfl⟩ :=
        LinearMap.injective_iff_surjective.mp (show Function.Injective M.mulVecLin from hinj_mul) v
      exact dotProduct_self_eq_zero.mp (hv w)
    · apply hinj_mul
      rw [Matrix.mulVec_zero]
      ext r
      simpa [Pi.single_apply] using hw (Pi.single r 1)
  have hcont_det : Continuous (fun z : OmegaParam P τ S J_part ↦
      ((jacobianOmegaMatrix z).submatrix id e).det) :=
    Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp ((continuous_apply (id i)).comp
        (continuous_jacobianOmegaMatrix (P := P) (τ := τ) (S := S) (J_part := J_part))))
  refine (hcont_det.continuousAt.eventually_ne hdet0).mono fun z hz_det ↦ ?_
  apply rank_and_surj_of_transpose_inj z
  rw [injective_iff_map_eq_zero]; intro v hv0; rw [Matrix.mulVecLin_apply] at hv0
  have hdet_T : (((jacobianOmegaMatrix z).submatrix id e)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hz_det
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_T))
  ext r
  rw [Matrix.mulVec_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Pi.zero_apply]
  have h0r := congrFun hv0 (e r)
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] using h0r

end PropositionPP10

/-! ### 4. Worked $p = 3$ Jacobian check (Section 5, lines 898–904) -/

section WorkedExample

/-- Vector $a = (1, -1, 1)^\top$ in the worked $p = 3$ example. -/
def workedExA : Fin 3 → ℝ := ![1, -1, 1]

/-- Vector $b = (1, 1, 0)^\top$ in the worked $p = 3$ example. -/
def workedExB : Fin 3 → ℝ := ![1, 1, 0]

/-- Vector $c = (0, 1, 1)^\top$ in the worked $p = 3$ example. -/
def workedExC : Fin 3 → ℝ := ![0, 1, 1]

/-- Copositive matrix $X^0$ in the worked $p = 3$ example. -/
noncomputable def workedExX₀ : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (!![0, 0, 1; 0, 0, 0; 1, 0, 0] + Matrix.vecMulVec workedExA workedExA)
    (by
      have hA0 : workedExA 0 = 1 := rfl
      have hA1 : workedExA 1 = -1 := rfl
      have hA2 : workedExA 2 = 1 := rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec_apply, hA0, hA1, hA2])

/-- Face-cone components $U^0(0) = b b^\top$ and $U^0(1) = c c^\top$ in the worked $p = 3$
example. -/
noncomputable def workedExU₀Part : Fin 2 → Matrix.SymmFrobenius (Fin 3)
  | 0 => rankOneSymm workedExB
  | 1 => rankOneSymm workedExC

/-- Completely positive dual matrix $U^0 = U^0(0) + U^0(1)$ in the worked $p = 3$ example. -/
noncomputable def workedExU₀ : Matrix.SymmFrobenius (Fin 3) :=
  workedExU₀Part 0 + workedExU₀Part 1

/-- Normalized minimal zeros $\tau(0) = \frac{1}{2} b$ and $\tau(1) = \frac{1}{2} c$ in the
worked $p = 3$ example. -/
noncomputable def workedExTau₀ : Fin 2 → Fin 3 → ℝ
  | 0 => (1 / 2 : ℝ) • workedExB
  | 1 => (1 / 2 : ℝ) • workedExC

/-- Maximal-clique partition $J(0) = \{0\}$ and $J(1) = \{1\}$ in the worked $p = 3$ example. -/
def workedExJPart : Fin 2 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {1}

/-- **Worked $p = 3$ Jacobian full-rank check (Section 4 & Section 5, lines 741–781, 898–904)**:
for $a = (1, -1, 1)^\top$, $b = (1, 1, 0)^\top$, $c = (0, 1, 1)^\top$,
$X^0 = \left(\begin{smallmatrix}0&0&1\\0&0&0\\1&0&0\end{smallmatrix}\right) + a a^\top$,
$U^0(0) = b b^\top$, and $U^0(1) = c c^\top$:
1. $(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(3))$ with $T_a(X^0) = \{\tau(0), \tau(1)\}$,
   $P_*(0) = \{0, 1\}$, and $P_*(1) = \{1, 2\}$;
2. `OmegaRowIdx` has cardinality $m = 6$ and `OmegaColIdx` has cardinality $p_* + m = 12$;
3. `jacobianOmegaMatrix z⁰` has full row rank $6$, `jacobianOmegaMap z⁰` is surjective, and
   both properties persist in a neighborhood of $z^0$. -/
theorem workedEx_jacobian_fullRank :
    let S : Finset (Fin 2) := Finset.univ
    let z0 := zZeroParam workedExX₀ workedExU₀Part
      (τ := workedExTau₀) (S := S) (J_part := workedExJPart)
    (workedExX₀, workedExU₀) ∈ copositiveComplementaritySet (Fin 3) ∧
    Fintype.card (OmegaRowIdx (Fin 3) workedExTau₀ S workedExJPart) = 6 ∧
    Fintype.card (OmegaColIdx (Fin 3) workedExTau₀ S workedExJPart) = 12 ∧
    (jacobianOmegaMatrix z0).rank = 6 ∧
    Function.Surjective (jacobianOmegaMap z0) ∧
    ∀ᶠ z in 𝓝 z0,
      (jacobianOmegaMatrix z).rank = 6 ∧ Function.Surjective (jacobianOmegaMap z) := by
  intro S z0
  let J : Finset (Fin 2) := Finset.univ
  have hX₀_entries : workedExX₀.toMatrix = !![1, -1, 2; -1, 1, -1; 2, -1, 1] := by
    have hA0 : workedExA 0 = 1 := rfl
    have hA1 : workedExA 1 = -1 := rfl
    have hA2 : workedExA 2 = 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [workedExX₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
       rw [Matrix.add_apply, Matrix.vecMulVec_apply]
       simp [hA0, hA1, hA2, one_add_one_eq_two])
  have hquad_formula : ∀ t : Fin 3 → ℝ,
      t ⬝ᵥ (workedExX₀.toMatrix *ᵥ t) = 2 * (t 0 * t 2) + (t 0 - t 1 + t 2) ^ 2 := by
    intro t; rw [hX₀_entries]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  have hX₀_cop : workedExX₀ ∈ copositiveCone (Fin 3) := fun t ht ↦ by
    rw [hquad_formula]
    have h1 : 0 ≤ 2 * (t 0 * t 2) := by have := ht 0; have := ht 2; positivity
    exact add_nonneg h1 (sq_nonneg _)
  have htau_all : ∀ j : Fin 2, workedExTau₀ j ∈ normZeroSet workedExX₀ := fun j ↦ by
    fin_cases j
    · refine ⟨⟨fun k ↦ by fin_cases k <;> simp [workedExTau₀, workedExB],
        by simp [workedExTau₀, workedExB, Fin.sum_univ_three]; norm_num⟩, ?_⟩
      rw [hquad_formula]; simp [workedExTau₀, workedExB]
    · refine ⟨⟨fun k ↦ by fin_cases k <;> simp [workedExTau₀, workedExC],
        by simp [workedExTau₀, workedExC, Fin.sum_univ_three]; norm_num⟩, ?_⟩
      rw [hquad_formula]; simp [workedExTau₀, workedExC]
  have hnorm_eq : normZeroSet workedExX₀ = {workedExTau₀ 0, workedExTau₀ 1} := by
    ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hq0 := ht.2; rw [hquad_formula] at hq0
      have h1 : 0 ≤ 2 * (t 0 * t 2) := by have := ht.1.1 0; have := ht.1.1 2; positivity
      have h2 : 0 ≤ (t 0 - t 1 + t 2) ^ 2 := sq_nonneg _
      have h02 : t 0 * t 2 = 0 := by linarith
      have hlin : t 0 - t 1 + t 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hsum1 : t 0 + t 1 + t 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using ht.1.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp h02 with ht0 | ht2
      · right; ext k; fin_cases k <;> simp [workedExTau₀, workedExC] <;> linarith
      · left; ext k; fin_cases k <;> simp [workedExTau₀, workedExB] <;> linarith
    · rcases ht with rfl | rfl
      · exact htau_all 0
      · exact htau_all 1
  have hne : (normZeroSet workedExX₀).Nonempty := ⟨workedExTau₀ 0, htau_all 0⟩
  have hXU : (workedExX₀, workedExU₀) ∈ copositiveComplementaritySet (Fin 3) := by
    refine ⟨hX₀_cop, ?_, ?_⟩
    · dsimp only
      rw [innerDual_copositiveCone]
      exact (cpCone (Fin 3)).add_mem
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> simp [workedExB])
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> simp [workedExC])
    · rw [workedExU₀, inner_add_right, workedExU₀Part, workedExU₀Part,
        inner_rankOneSymm_right, inner_rankOneSymm_right, hX₀_entries]
      simp [workedExB, workedExC, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hJ : IsZeroVertexIndexing workedExX₀ J workedExTau₀ := by
    refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | rfl | (have h := congrFun hij 0; simp [workedExTau₀, workedExB, workedExC] at h)
    · have himg : workedExTau₀ '' (J : Set (Fin 2)) = {workedExTau₀ 0, workedExTau₀ 1} := by
        ext v; simp only [J, Finset.coe_univ, Set.image_univ, Set.mem_range,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
          fun h ↦ by rcases h with rfl | rfl <;> exact ⟨_, rfl⟩⟩
      rw [zeroVertexSet_def, hnorm_eq, ← himg]
      refine Subset.antisymm ?_ extremePoints_convexHull_subset
      rw [himg]; rintro v (rfl | rfl)
      · refine ⟨subset_convexHull ℝ _ (Or.inl rfl), fun x hx y hy hz ↦ ?_⟩
        rw [convexHull_pair] at hx hy
        obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hx; obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := hy
        obtain ⟨c, d, hc, hd, hcd, hcomb⟩ := hz
        have h0 := congrFun hcomb 0; simp [workedExTau₀, workedExB, workedExC] at h0
        have hb1_0 : b₁ = 0 := by nlinarith
        have hb2_0 : b₂ = 0 := by nlinarith
        subst hb1_0 hb2_0
        have ha1 : a₁ = 1 := by linarith
        have ha2 : a₂ = 1 := by linarith
        subst ha1 ha2; simp
      · refine ⟨subset_convexHull ℝ _ (Or.inr rfl), fun x hx y hy hz ↦ ?_⟩
        rw [convexHull_pair] at hx hy
        obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hx; obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := hy
        obtain ⟨c, d, hc, hd, hcd, hcomb⟩ := hz
        have h2 := congrFun hcomb 2; simp [workedExTau₀, workedExB, workedExC] at h2
        have ha1_0 : a₁ = 0 := by nlinarith
        have ha2_0 : a₂ = 0 := by nlinarith
        subst ha1_0 ha2_0
        have hb1 : b₁ = 1 := by linarith
        have hb2 : b₂ = 1 := by linarith
        subst hb1 hb2; simp
  have hnot_compat : ¬ ZeroCompatible workedExX₀ (workedExTau₀ 0) (workedExTau₀ 1) := by
    rw [zeroCompatible_iff_dotProduct_eq_zero hX₀_cop (htau_all 0) (htau_all 1), hX₀_entries]
    simp [workedExTau₀, workedExB, workedExC, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num
  have hmax : IsMaximalZeroCover workedExX₀ J workedExTau₀ S workedExJPart := by
    rw [isMaximalZeroCover_iff_maximalCliques hX₀_cop (fun j _ ↦ htau_all j) Finset.univ_nonempty]
    refine ⟨fun s _ s' _ hss' ↦ by fin_cases s <;> fin_cases s' <;> simp_all [workedExJPart],
      fun s _ ↦ ?_, fun C hC ↦ ?_⟩
    · fin_cases s
      · refine ⟨⟨Finset.subset_univ _, Finset.singleton_nonempty 0, fun i hi j hj ↦ ?_⟩,
          fun C' hC' hsub ↦ ?_⟩
        · simp only [workedExJPart, Finset.mem_singleton] at hi hj; subst hi hj
          exact zeroCompatible_refl hX₀_cop (htau_all 0)
        · ext x; simp only [workedExJPart, Finset.mem_singleton]; fin_cases x
          · exact ⟨fun _ ↦ hsub (Finset.mem_singleton_self 0), fun _ ↦ rfl⟩
          · exact ⟨fun h ↦ False.elim (one_ne_zero h),
              fun hx1 ↦ False.elim
                (hnot_compat (hC'.2.2 0 (hsub (Finset.mem_singleton_self 0)) 1 hx1))⟩
      · refine ⟨⟨Finset.subset_univ _, Finset.singleton_nonempty 1, fun i hi j hj ↦ ?_⟩,
          fun C' hC' hsub ↦ ?_⟩
        · simp only [workedExJPart, Finset.mem_singleton] at hi hj; subst hi hj
          exact zeroCompatible_refl hX₀_cop (htau_all 1)
        · ext x; simp only [workedExJPart, Finset.mem_singleton]; fin_cases x
          · exact ⟨fun h ↦ False.elim (zero_ne_one h),
              fun hx0 ↦ False.elim
                (hnot_compat (hC'.2.2 0 hx0 1 (hsub (Finset.mem_singleton_self 1))))⟩
          · exact ⟨fun _ ↦ hsub (Finset.mem_singleton_self 1), fun _ ↦ rfl⟩
    · obtain ⟨j₀, hj₀⟩ := hC.1.2.1; fin_cases j₀
      · dsimp only at hj₀
        refine ⟨0, Finset.mem_univ 0, ?_⟩
        ext x; simp only [workedExJPart, Finset.mem_singleton]; fin_cases x
        · exact ⟨fun _ ↦ hj₀, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ False.elim (one_ne_zero h),
            fun hx1 ↦ False.elim (hnot_compat (hC.1.2.2 0 hj₀ 1 hx1))⟩
      · dsimp only at hj₀
        refine ⟨1, Finset.mem_univ 1, ?_⟩
        ext x; simp only [workedExJPart, Finset.mem_singleton]; fin_cases x
        · exact ⟨fun h ↦ False.elim (zero_ne_one h),
            fun hx0 ↦ False.elim (hnot_compat (hC.1.2.2 0 hx0 1 hj₀))⟩
        · exact ⟨fun _ ↦ hj₀, fun _ ↦ rfl⟩
  have hind : IsFaceSpanIndependent workedExTau₀ S workedExJPart := by
    rw [isFaceSpanIndependent_def, iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro T v hv hsum s hsT
    let w : ↥S → Matrix.SymmFrobenius (Fin 3) := fun r ↦ if hr : r ∈ T then v r else 0
    have hw_mem : ∀ r : ↥S,
        w r ∈ Submodule.span ℝ (Set.singleton (rankOneSymm (workedExTau₀ r.1))) := fun r ↦ by
      dsimp only [w]; split_ifs with hr
      · have hface_eq : normZeroFace workedExTau₀ workedExJPart r.1 = {workedExTau₀ r.1} := by
          ext t; fin_cases r <;> simp [normZeroFace_def, workedExJPart]
        have hv_r := hv r hr
        rw [hface_eq] at hv_r
        rwa [Set.image_singleton] at hv_r
      · exact Submodule.zero_mem _
    choose c hc using fun r : ↥S ↦ Submodule.mem_span_singleton.mp (hw_mem r)
    have hw_sum : ∑ r : ↥S, w r = 0 := by
      have hsub : ∑ r : ↥S, w r = ∑ r ∈ T, v r := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun r _ hnot ↦ by
          dsimp only [w]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot)]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        dsimp only [w]
        exact dite_eq_left_iff.mpr fun h ↦ absurd hr h
      exact hsub.trans hsum
    have hw_sum' : w ⟨0, Finset.mem_univ 0⟩ + w ⟨1, Finset.mem_univ 1⟩ = 0 := by
      have h2 : ∑ i : Fin 2, w ⟨i, Finset.mem_univ i⟩ = 0 := by
        rw [← hw_sum]
        exact Fintype.sum_bijective (fun i : Fin 2 ↦ (⟨i, Finset.mem_univ i⟩ : ↥S))
          ⟨fun _ _ h ↦ Subtype.mk.inj h, fun ⟨i, _⟩ ↦ ⟨i, rfl⟩⟩ _ _ fun _ ↦ rfl
      simpa [Fin.sum_univ_two] using h2
    have h00 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hw_sum') 0) 0
    have h22 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hw_sum') 2) 2
    rw [← hc ⟨0, Finset.mem_univ 0⟩, ← hc ⟨1, Finset.mem_univ 1⟩] at h00 h22
    simp [workedExTau₀, workedExB, workedExC] at h00 h22
    have hc0 : c ⟨0, Finset.mem_univ 0⟩ = 0 := by linarith
    have hc1 : c ⟨1, Finset.mem_univ 1⟩ = 0 := by linarith
    have hw_all0 : ∀ r : ↥S, w r = 0 := fun r ↦ by
      rcases r with ⟨r, hr⟩; fin_cases r <;> simp [← hc, hc0, hc1]
    simpa [w, hsT] using hw_all0 s
  have hU₀_face : ∀ s ∈ S, workedExU₀Part s ∈ faceCpCone workedExTau₀ workedExJPart s := by
    intro s _; fin_cases s
    · change workedExU₀Part 0 ∈ faceCpCone workedExTau₀ workedExJPart 0
      have hB2 : workedExB = (2 : ℝ) • workedExTau₀ 0 := by
        ext k; fin_cases k <;> simp [workedExTau₀, workedExB]
      have hU0 : workedExU₀Part 0 = (4 : ℝ) • rankOneSymm (workedExTau₀ 0) := by
        rw [workedExU₀Part, hB2, rankOneSymm_smul]; norm_num
      rw [hU0]; exact (faceCpCone workedExTau₀ workedExJPart 0).smul_mem (by norm_num)
        (PointedCone.subset_hull ⟨workedExTau₀ 0,
          tau_mem_normZeroFace workedExTau₀ workedExJPart (Finset.mem_singleton_self 0), rfl⟩)
    · change workedExU₀Part 1 ∈ faceCpCone workedExTau₀ workedExJPart 1
      have hC2 : workedExC = (2 : ℝ) • workedExTau₀ 1 := by
        ext k; fin_cases k <;> simp [workedExTau₀, workedExC]
      have hU1 : workedExU₀Part 1 = (4 : ℝ) • rankOneSymm (workedExTau₀ 1) := by
        rw [workedExU₀Part, hC2, rankOneSymm_smul]; norm_num
      rw [hU1]; exact (faceCpCone workedExTau₀ workedExJPart 1).smul_mem (by norm_num)
        (PointedCone.subset_hull ⟨workedExTau₀ 1,
          tau_mem_normZeroFace workedExTau₀ workedExJPart (Finset.mem_singleton_self 1), rfl⟩)
  have hU₀_sum : workedExU₀ = ∑ s ∈ S, workedExU₀Part s := by
    simp [S, Fin.sum_univ_two, workedExU₀]
  have hP0 : activeSupport workedExTau₀ workedExJPart 0 = {0, 1} := by
    ext k; fin_cases k <;>
      simp [workedExJPart, workedExTau₀, workedExB, mem_vecSupp_iff]
  have hP1 : activeSupport workedExTau₀ workedExJPart 1 = {1, 2} := by
    ext k; fin_cases k <;>
      simp [workedExJPart, workedExTau₀, workedExC, mem_vecSupp_iff]
  have hiii : ∀ s ∈ S,
      principalSubmatrix (activeSupport workedExTau₀ workedExJPart s) workedExX₀ +
        principalSubmatrix (activeSupport workedExTau₀ workedExJPart s) (workedExU₀Part s) ∈
          interior (ProperCone.psdCone ↥(activeSupport workedExTau₀ workedExJPart s) :
            Set (Matrix.SymmFrobenius ↥(activeSupport workedExTau₀ workedExJPart s))) := by
    intro s _; rw [ProperCone.mem_interior_psdCone_iff]
    have hdiag2 : (principalSubmatrix (activeSupport workedExTau₀ workedExJPart s) workedExX₀ +
        principalSubmatrix (activeSupport workedExTau₀ workedExJPart s)
          (workedExU₀Part s)).toMatrix =
        (2 : ℝ) • (1 : Matrix ↥(activeSupport workedExTau₀ workedExJPart s)
          ↥(activeSupport workedExTau₀ workedExJPart s) ℝ) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases s
      · change (principalSubmatrix (activeSupport workedExTau₀ workedExJPart 0) workedExX₀ +
            principalSubmatrix (activeSupport workedExTau₀ workedExJPart 0)
              (workedExU₀Part 0)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ =
            ((2 : ℝ) • (1 : Matrix ↥(activeSupport workedExTau₀ workedExJPart 0)
              ↥(activeSupport workedExTau₀ workedExJPart 0) ℝ)) ⟨i, hi⟩ ⟨j, hj⟩
        have hi0 : i ∈ activeSupport workedExTau₀ workedExJPart 0 := hi
        have hj0 : j ∈ activeSupport workedExTau₀ workedExJPart 0 := hj
        rw [hP0] at hi0 hj0; simp only [Finset.mem_insert, Finset.mem_singleton] at hi0 hj0
        rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl <;>
          simp [map_add, hX₀_entries, workedExU₀Part, workedExB] <;> norm_num
      · change (principalSubmatrix (activeSupport workedExTau₀ workedExJPart 1) workedExX₀ +
            principalSubmatrix (activeSupport workedExTau₀ workedExJPart 1)
              (workedExU₀Part 1)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ =
            ((2 : ℝ) • (1 : Matrix ↥(activeSupport workedExTau₀ workedExJPart 1)
              ↥(activeSupport workedExTau₀ workedExJPart 1) ℝ)) ⟨i, hi⟩ ⟨j, hj⟩
        have hi1 : i ∈ activeSupport workedExTau₀ workedExJPart 1 := hi
        have hj1 : j ∈ activeSupport workedExTau₀ workedExJPart 1 := hj
        rw [hP1] at hi1 hj1; simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
        rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl <;>
          simp [map_add, hX₀_entries, workedExU₀Part, workedExC] <;> norm_num
    rw [hdiag2]; exact Matrix.PosDef.one.smul zero_lt_two
  have hcard_row : Fintype.card (OmegaRowIdx (Fin 3) workedExTau₀ S workedExJPart) = 6 := by
    rw [card_omegaRowIdx]; simp [S, Fin.sum_univ_two, hP0, hP1]
  have hcard_col : Fintype.card (OmegaColIdx (Fin 3) workedExTau₀ S workedExJPart) = 12 := by
    rw [card_omegaColIdx]; simp [S, Fin.sum_univ_two, hP0, hP1]
  obtain ⟨hrank, hsurj⟩ := proposition_PP10 hXU hne hJ hmax hind hU₀_face hU₀_sum hiii
  rw [hcard_row] at hrank
  refine ⟨hXU, hcard_row, hcard_col, hrank, hsurj, ?_⟩
  have hnhds := proposition_PP10_nhds z0 (hrank.trans hcard_row.symm)
  rw [hcard_row] at hnhds; exact hnhds

end WorkedExample

end Papers.arxiv_2404_17375
