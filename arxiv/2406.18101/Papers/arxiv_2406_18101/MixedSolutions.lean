module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_18101.CauchyKernel
public import Papers.arxiv_2406_18101.JordanSolutions
public import Papers.arxiv_2406_18101.PlaneWaveSolutions

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mixed Diagonal and Multiple-Jordan-Block Solutions (Section 3, Case 3)

Formalization of the Case 3 mixed spectral configuration (`\eqref{Ga,Lb-gen}`–`\eqref{KP-r-M-g-H}`)
combining `N₁` diagonal eigenvalues with `S` Jordan blocks of sizes `B 0, ..., B (S - 1)` from
Section 3 of `arXiv:2406.18101v1`:

1. **Mixed block matrices and vectors**: `BlockIdx`, `mixedBlockK`, `mixedBlockL`,
   `mixedBlockF`, `mixedBlockH`, `mixedBlockG`, `mixedBlockM`, `mixedVec`, and
   `mixedBlockScalar`.
2. **Mixed Sylvester equation and spectral coprimality**: `mixedSylvester_block_eq`,
   `mixedSylvester_eq`, `charpoly_mixedBlockK`, `charpoly_neg_mixedBlockL`,
   `mixedBlockIsCoprime_charpoly`, and `mixedIsCoprime_charpoly`.
3. **Complete Case 3 dispersion verification**: `mixedVecR`, `mixedVecS`, `mixedVecRBase`,
   `mixedVecSBase`, `mixed_dispersion_ext1`, and `mixed_dispersion_base`.

## Main declarations

* `BlockIdx`, `mixedBlockK`, `mixedBlockL`, `mixedBlockF`, `mixedBlockH`, `mixedBlockG`,
  `mixedBlockM`, `mixedVec`, `mixedBlockScalar`: Case 3 block constructions.
* `mixedSylvester_block_eq`, `mixedSylvester_eq`: Case 3 Sylvester identities.
* `mixedBlockIsCoprime_charpoly`, `mixedIsCoprime_charpoly`: Case 3 spectral coprimality.
* `mixedVecR`, `mixedVecS`, `mixedVecRBase`, `mixedVecSBase`, `mixed_dispersion_ext1`,
  `mixed_dispersion_base`: Case 3 dispersion and commutation theorems.

## Source correspondence

Corresponds to Section `\label{sec-3}`, Case 3 (`\eqref{Ga,Lb-gen}`–`\eqref{KP-r-M-g-H}`) of
`arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

section Case3Mixed

/-- Index type for a mixed block configuration with `N₁` diagonal eigenvalues and `S` Jordan
blocks of sizes `B 0, ..., B (S - 1)`. -/
abbrev BlockIdx (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) :=
  Fin N₁ ⊕ (Σ b : Fin S, Fin (B b))

/-- Mixed block spectral matrix `K = Diag(D^{[N_1]}(k_D), J^{[B_0]}(k_{J,0}), ...)`
(`\eqref{Ga,Lb-gen}`). -/
def mixedBlockK (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (kD : Fin N₁ → ℂ) (kJ : Fin S → ℂ) :
    Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal kD) 0 0
    (Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (kJ b))

/-- Definitional expansion of `mixedBlockK`. -/
theorem mixedBlockK_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (kD : Fin N₁ → ℂ) (kJ : Fin S → ℂ) :
    mixedBlockK N₁ B kD kJ = Matrix.fromBlocks (Matrix.diagonal kD) 0 0
      (Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (kJ b)) := rfl

/-- Mixed block spectral matrix `L = Diag(D^{[N_1]}(l_D), J^{[B_0]}(l_{J,0}), ...)`
(`\eqref{Ga,Lb-gen}`). -/
def mixedBlockL (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (lD : Fin N₁ → ℂ) (lJ : Fin S → ℂ) :
    Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal lD) 0 0
    (Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (lJ b))

/-- Definitional expansion of `mixedBlockL`. -/
theorem mixedBlockL_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (lD : Fin N₁ → ℂ) (lJ : Fin S → ℂ) :
    mixedBlockL N₁ B lD lJ = Matrix.fromBlocks (Matrix.diagonal lD) 0 0
      (Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (lJ b)) := rfl

/-- Mixed block left Toeplitz factor `F = Diag(D^{[N_1]}(r_D), T^{[B_0]}(r_{J,0}), ...)`
(`\eqref{KP-r-M-g-F}`). -/
def mixedBlockF (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) : Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal rD) 0 0
    (Matrix.blockDiagonal' fun b ↦ lowerToeplitz (B b) (rJ b))

/-- Definitional expansion of `mixedBlockF`. -/
theorem mixedBlockF_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) :
    mixedBlockF N₁ B rD rJ = Matrix.fromBlocks (Matrix.diagonal rD) 0 0
      (Matrix.blockDiagonal' fun b ↦ lowerToeplitz (B b) (rJ b)) := rfl

/-- Mixed block right skew-Toeplitz factor `H = Diag(D^{[N_1]}(s_D), H^{[B_0]}(s_{J,0}), ...)`
(`\eqref{KP-r-M-g-H}`). -/
def mixedBlockH (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (sD : Fin N₁ → ℂ)
    (sJ : ∀ b : Fin S, Fin (B b) → ℂ) : Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal sD) 0 0
    (Matrix.blockDiagonal' fun b ↦ skewLowerToeplitz (B b) (sJ b))

/-- Definitional expansion of `mixedBlockH`. -/
theorem mixedBlockH_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (sD : Fin N₁ → ℂ)
    (sJ : ∀ b : Fin S, Fin (B b) → ℂ) :
    mixedBlockH N₁ B sD sJ = Matrix.fromBlocks (Matrix.diagonal sD) 0 0
      (Matrix.blockDiagonal' fun b ↦ skewLowerToeplitz (B b) (sJ b)) := rfl

/-- Mixed block Cauchy kernel `G` with `(1,1)` block `1 / (k_{D,i} + l_{D,j})`, off-diagonal blocks
`G_{DJ}` and `G_{JD}`, and Jordan blocks `G_{JJ}`. -/
noncomputable def mixedBlockG (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ) :
    Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun (i j : Fin N₁) ↦ 1 / (kD i + lD j))
    (Matrix.of fun (i : Fin N₁) ⟨b, v⟩ ↦ (-1 : ℂ) ^ (v : ℕ) / (kD i + lJ b) ^ ((v : ℕ) + 1))
    (Matrix.of fun ⟨b, u⟩ (j : Fin N₁) ↦ (-1 : ℂ) ^ (u : ℕ) / (kJ b + lD j) ^ ((u : ℕ) + 1))
    (Matrix.of fun ⟨b₁, u⟩ ⟨b₂, v⟩ ↦
      cauchyJordanRect (B b₁) (B b₂) (kJ b₁) (lJ b₂) u v)

/-- Definitional expansion of `mixedBlockG`. -/
theorem mixedBlockG_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ) :
    mixedBlockG N₁ B kD lD kJ lJ = Matrix.fromBlocks
      (Matrix.of fun (i j : Fin N₁) ↦ 1 / (kD i + lD j))
      (Matrix.of fun (i : Fin N₁) ⟨b, v⟩ ↦ (-1 : ℂ) ^ (v : ℕ) / (kD i + lJ b) ^ ((v : ℕ) + 1))
      (Matrix.of fun ⟨b, u⟩ (j : Fin N₁) ↦ (-1 : ℂ) ^ (u : ℕ) / (kJ b + lD j) ^ ((u : ℕ) + 1))
      (Matrix.of fun ⟨b₁, u⟩ ⟨b₂, v⟩ ↦
        cauchyJordanRect (B b₁) (B b₂) (kJ b₁) (lJ b₂) u v) := rfl

/-- Mixed block Cauchy matrix `M = F G H`. -/
noncomputable def mixedBlockM (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (rD sD : Fin N₁ → ℂ) (rJ sJ : ∀ b : Fin S, Fin (B b) → ℂ) :
    Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  mixedBlockF N₁ B rD rJ * mixedBlockG N₁ B kD lD kJ lJ * mixedBlockH N₁ B sD sJ

/-- Definitional expansion of `mixedBlockM`. -/
theorem mixedBlockM_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (rD sD : Fin N₁ → ℂ) (rJ sJ : ∀ b : Fin S, Fin (B b) → ℂ) :
    mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ =
      mixedBlockF N₁ B rD rJ * mixedBlockG N₁ B kD lD kJ lJ * mixedBlockH N₁ B sD sJ := rfl

/-- Concatenated block vector `Sum.elim rD (fun ⟨b, u⟩ ↦ rJ b u)` on `BlockIdx N₁ B`. -/
def mixedVec {N₁ S : ℕ} {B : Fin S → ℕ} (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) : BlockIdx N₁ B → ℂ :=
  Sum.elim rD fun ⟨b, u⟩ ↦ rJ b u

/-- Definitional expansion of `mixedVec`. -/
theorem mixedVec_def {N₁ S : ℕ} {B : Fin S → ℕ} (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) :
    mixedVec rD rJ = Sum.elim rD fun ⟨b, u⟩ ↦ rJ b u := rfl

/-- Evaluation of `mixedVec` on diagonal indices. -/
@[simp, grind =]
theorem mixedVec_inl {N₁ S : ℕ} {B : Fin S → ℕ} (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) (i : Fin N₁) :
    mixedVec rD rJ (Sum.inl i) = rD i := rfl

/-- Evaluation of `mixedVec` on Jordan block indices. -/
@[simp, grind =]
theorem mixedVec_inr {N₁ S : ℕ} {B : Fin S → ℕ} (rD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) (b : Fin S) (u : Fin (B b)) :
    mixedVec rD rJ (Sum.inr ⟨b, u⟩) = rJ b u := rfl

/-- Block-scalar `C` matrix for Case 3: `Diag(D^{[N_1]}(c_D), c_{J,0} I, ...)`. -/
def mixedBlockScalar (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD : Fin N₁ → ℂ) (cJ : Fin S → ℂ) :
    Matrix (BlockIdx N₁ B) (BlockIdx N₁ B) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal cD) 0 0
    (Matrix.blockDiagonal' fun b ↦ cJ b • (1 : Matrix (Fin (B b)) (Fin (B b)) ℂ))

/-- Definitional expansion of `mixedBlockScalar`. -/
theorem mixedBlockScalar_def (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD : Fin N₁ → ℂ) (cJ : Fin S → ℂ) :
    mixedBlockScalar N₁ B cD cJ = Matrix.fromBlocks (Matrix.diagonal cD) 0 0
      (Matrix.blockDiagonal' fun b ↦ cJ b • (1 : Matrix (Fin (B b)) (Fin (B b)) ℂ)) := rfl

private theorem sum_sigma_block_eq {S : ℕ} {B : Fin S → ℕ} (b : Fin S)
    (f : (Σ b' : Fin S, Fin (B b')) → ℂ)
    (hf : ∀ b' ≠ b, ∀ w : Fin (B b'), f ⟨b', w⟩ = 0) :
    (∑ x : Σ b' : Fin S, Fin (B b'), f x) = ∑ w : Fin (B b), f ⟨b, w⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b
    (fun b' _ hb' ↦ Finset.sum_eq_zero fun w _ ↦ hf b' hb' w)
    (fun h ↦ absurd (Finset.mem_univ b) h)]

private theorem mul_blockDiagonal'_apply {S : ℕ} {B : Fin S → ℕ} {α : Type*}
    (X : Matrix α (Σ b : Fin S, Fin (B b)) ℂ)
    (Y : ∀ b : Fin S, Matrix (Fin (B b)) (Fin (B b)) ℂ)
    (i : α) (b : Fin S) (v : Fin (B b)) :
    (X * Matrix.blockDiagonal' Y) i ⟨b, v⟩ = ∑ u : Fin (B b), X i ⟨b, u⟩ * Y b u v := by
  rw [Matrix.mul_apply, sum_sigma_block_eq b _ fun b' hb' u ↦ by
    rw [Matrix.blockDiagonal'_apply_ne Y u v hb', mul_zero]]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]

private theorem blockDiagonal'_mul_apply {S : ℕ} {B : Fin S → ℕ} {β : Type*}
    (Y : ∀ b : Fin S, Matrix (Fin (B b)) (Fin (B b)) ℂ)
    (Z : Matrix (Σ b : Fin S, Fin (B b)) β ℂ)
    (b : Fin S) (u : Fin (B b)) (j : β) :
    (Matrix.blockDiagonal' Y * Z) ⟨b, u⟩ j = ∑ w : Fin (B b), Y b u w * Z ⟨b, w⟩ j := by
  rw [Matrix.mul_apply, sum_sigma_block_eq b _ fun b' hb' w ↦ by
    rw [Matrix.blockDiagonal'_apply_ne Y u w hb'.symm, zero_mul]]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]

private theorem blockDiagonal'_mulVec_apply {S : ℕ} {B : Fin S → ℕ}
    (Y : ∀ b : Fin S, Matrix (Fin (B b)) (Fin (B b)) ℂ)
    (v : (Σ b : Fin S, Fin (B b)) → ℂ) (b : Fin S) (u : Fin (B b)) :
    (Matrix.blockDiagonal' Y *ᵥ v) ⟨b, u⟩ = ∑ w : Fin (B b), Y b u w * v ⟨b, w⟩ := by
  rw [mulVec, dotProduct, sum_sigma_block_eq b _ fun b' hb' w ↦ by
    rw [Matrix.blockDiagonal'_apply_ne Y u w hb'.symm, zero_mul]]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]

private theorem blockDiagonal'_transpose_mulVec_apply {S : ℕ} {B : Fin S → ℕ}
    (Y : ∀ b : Fin S, Matrix (Fin (B b)) (Fin (B b)) ℂ)
    (v : (Σ b : Fin S, Fin (B b)) → ℂ) (b : Fin S) (u : Fin (B b)) :
    ((Matrix.blockDiagonal' Y)ᵀ *ᵥ v) ⟨b, u⟩ = ∑ w : Fin (B b), (Y b)ᵀ u w * v ⟨b, w⟩ := by
  rw [mulVec, dotProduct]; simp_rw [Matrix.transpose_apply]
  rw [sum_sigma_block_eq b _ fun b' hb' w ↦ by
    rw [Matrix.blockDiagonal'_apply_ne Y w u hb', zero_mul]]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]

private theorem cauchy_vec_sylvester_entry {M : ℕ} (a b : ℂ) (hab : a + b ≠ 0) (w : Fin M) :
    let g : Fin M → ℂ := fun u ↦ (-1 : ℂ) ^ (u : ℕ) / (a + b) ^ ((u : ℕ) + 1)
    a * g w + (g w * b + if h : 0 < (w : ℕ) then g ⟨(w : ℕ) - 1, by omega⟩ else 0) =
      if (w : ℕ) = 0 then 1 else 0 := by
  intro g
  by_cases hw : 0 < (w : ℕ)
  · obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (w : ℕ) ≠ 0)
    rw [dite_eq_left hw, ite_eq_right (by omega)]
    simp only [g, hw', show w' + 1 - 1 = w' by omega]
    rw [show (-1 : ℂ) ^ (w' + 1) = -((-1 : ℂ) ^ w') by rw [pow_succ]; ring,
      show (a + b) ^ (w' + 1 + 1) = (a + b) ^ (w' + 1) * (a + b) by rw [pow_succ]]
    field_simp; ring
  · have hw0 : (w : ℕ) = 0 := by omega
    rw [dite_eq_right hw, ite_eq_left hw0]
    simp only [g, hw0, pow_zero, zero_add, pow_one]; field_simp; ring

private theorem sum_mul_matrix_entry {M : ℕ} (f : Fin M → ℂ) (A B : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin M) :
    (∑ w : Fin M, (∑ u : Fin M, f u * A u w) * B w v) =
      ∑ u : Fin M, f u * (A * B) u v := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring

private theorem sum_matrix_mul_entry {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (g : Fin M → ℂ)
    (u : Fin M) :
    (∑ w : Fin M, A u w * (∑ v : Fin M, B w v * g v)) =
      ∑ v : Fin M, (A * B) u v * g v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by ring

private theorem mixedBlockDJ_sylvester (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD : Fin N₁ → ℂ) (lJ : Fin S → ℂ) (rD : Fin N₁ → ℂ)
    (sJ : ∀ b : Fin S, Fin (B b) → ℂ) (hDJ : ∀ i b, kD i + lJ b ≠ 0) :
    let GDJ : Matrix (Fin N₁) (Σ b : Fin S, Fin (B b)) ℂ :=
      Matrix.of fun (i : Fin N₁) ⟨b, v⟩ ↦ (-1 : ℂ) ^ (v : ℕ) / (kD i + lJ b) ^ ((v : ℕ) + 1)
    let HJ := Matrix.blockDiagonal' fun b ↦ skewLowerToeplitz (B b) (sJ b)
    let LJ := Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (lJ b)
    Matrix.diagonal kD * (Matrix.diagonal rD * GDJ * HJ) +
      (Matrix.diagonal rD * GDJ * HJ) * LJ = vecMulVec rD (fun ⟨b, v⟩ ↦ sJ b v) := by
  intro GDJ HJ LJ
  ext i ⟨b, v⟩
  rw [Matrix.add_apply, Matrix.diagonal_mul, mul_blockDiagonal'_apply, mul_blockDiagonal'_apply]
  have hterm : ∀ w : Fin (B b), (Matrix.diagonal rD * GDJ * HJ) i ⟨b, w⟩ =
      rD i * ∑ u : Fin (B b), GDJ i ⟨b, u⟩ * skewLowerToeplitz (B b) (sJ b) u w := fun w ↦ by
    rw [mul_blockDiagonal'_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.diagonal_mul, mul_assoc]
  simp_rw [hterm]
  have h1 : (∑ w : Fin (B b),
      (rD i * ∑ u : Fin (B b), GDJ i ⟨b, u⟩ * skewLowerToeplitz (B b) (sJ b) u w) *
        jordanBlock (B b) (lJ b) w v) =
      rD i * ∑ w : Fin (B b),
        (∑ u : Fin (B b), GDJ i ⟨b, u⟩ * (jordanBlock (B b) (lJ b))ᵀ u w) *
          skewLowerToeplitz (B b) (sJ b) w v := by
    have hswap1 : (∑ w : Fin (B b),
        (rD i * ∑ u : Fin (B b), GDJ i ⟨b, u⟩ * skewLowerToeplitz (B b) (sJ b) u w) *
          jordanBlock (B b) (lJ b) w v) =
        rD i * ∑ u : Fin (B b), GDJ i ⟨b, u⟩ *
          (skewLowerToeplitz (B b) (sJ b) * jordanBlock (B b) (lJ b)) u v := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact sum_mul_matrix_entry _ _ _ v
    rw [hswap1, skewLowerToeplitz_mul_jordanBlock]
    congr 1
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [h1]
  simp_rw [Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm (kD i), ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcol : ∀ w : Fin (B b),
      (kD i * (GDJ i ⟨b, w⟩ * skewLowerToeplitz (B b) (sJ b) w v) +
        (∑ u : Fin (B b), GDJ i ⟨b, u⟩ * (jordanBlock (B b) (lJ b))ᵀ u w) *
          skewLowerToeplitz (B b) (sJ b) w v) =
      (if (w : ℕ) = 0 then 1 else 0) * skewLowerToeplitz (B b) (sJ b) w v := fun w ↦ by
    rw [sum_mul_jordanBlock_transpose]
    simp only [GDJ, Matrix.of_apply]
    linear_combination skewLowerToeplitz (B b) (sJ b) w v *
      cauchy_vec_sylvester_entry (kD i) (lJ b) (hDJ i b) w
  simp_rw [hcol]
  let w0 : Fin (B b) := ⟨0, Fin.pos v⟩
  rw [Finset.sum_eq_single w0 (fun w _ hw ↦ by
    rw [ite_eq_right (fun h ↦ hw (Fin.ext h)), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ w0) h)]
  simp [w0, skewLowerToeplitz_apply, vecMulVec_apply]

private theorem mixedBlockJD_sylvester (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kJ : Fin S → ℂ) (lD : Fin N₁ → ℂ)
    (rJ : ∀ b : Fin S, Fin (B b) → ℂ) (sD : Fin N₁ → ℂ)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) :
    let GJD : Matrix (Σ b : Fin S, Fin (B b)) (Fin N₁) ℂ :=
      Matrix.of fun ⟨b, u⟩ (j : Fin N₁) ↦ (-1 : ℂ) ^ (u : ℕ) / (kJ b + lD j) ^ ((u : ℕ) + 1)
    let KJ := Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (kJ b)
    let FJ := Matrix.blockDiagonal' fun b ↦ lowerToeplitz (B b) (rJ b)
    KJ * (FJ * GJD * Matrix.diagonal sD) +
      (FJ * GJD * Matrix.diagonal sD) * Matrix.diagonal lD =
      vecMulVec (fun ⟨b, u⟩ ↦ rJ b u) sD := by
  intro GJD KJ FJ
  ext ⟨b, u⟩ j
  rw [Matrix.add_apply, blockDiagonal'_mul_apply, Matrix.mul_diagonal]
  have hterm : ∀ w : Fin (B b), (FJ * GJD * Matrix.diagonal sD) ⟨b, w⟩ j =
      (∑ v : Fin (B b), lowerToeplitz (B b) (rJ b) w v * GJD ⟨b, v⟩ j) * sD j := fun w ↦ by
    rw [Matrix.mul_diagonal, blockDiagonal'_mul_apply]
  simp_rw [hterm]
  have h1 : (∑ w : Fin (B b), jordanBlock (B b) (kJ b) u w *
      ((∑ v : Fin (B b), lowerToeplitz (B b) (rJ b) w v * GJD ⟨b, v⟩ j) * sD j)) =
      (∑ w : Fin (B b), lowerToeplitz (B b) (rJ b) u w *
        (∑ v : Fin (B b), jordanBlock (B b) (kJ b) w v * GJD ⟨b, v⟩ j)) * sD j := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_matrix_mul_entry, jordanBlock_mul_lowerToeplitz, ← sum_matrix_mul_entry]
  rw [h1, mul_right_comm _ (sD j), ← add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hrow : ∀ w : Fin (B b),
      (lowerToeplitz (B b) (rJ b) u w *
          (∑ v : Fin (B b), jordanBlock (B b) (kJ b) w v * GJD ⟨b, v⟩ j) +
        (lowerToeplitz (B b) (rJ b) u w * GJD ⟨b, w⟩ j) * lD j) =
      lowerToeplitz (B b) (rJ b) u w * (if (w : ℕ) = 0 then 1 else 0) := fun w ↦ by
    rw [sum_jordanBlock_mul]
    simp only [GJD, Matrix.of_apply]
    linear_combination lowerToeplitz (B b) (rJ b) u w *
      cauchy_vec_sylvester_entry (kJ b) (lD j) (hJD b j) w
  simp_rw [hrow]
  let w0 : Fin (B b) := ⟨0, Fin.pos u⟩
  rw [Finset.sum_eq_single w0 (fun w _ hw ↦ by
    rw [ite_eq_right (fun h ↦ hw (Fin.ext h)), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ w0) h)]
  simp [w0, lowerToeplitz_apply, vecMulVec_apply]

private theorem mixedBlockJJ_sylvester {S : ℕ} (B : Fin S → ℕ)
    (kJ lJ : Fin S → ℂ) (rJ sJ : ∀ b : Fin S, Fin (B b) → ℂ)
    (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0) :
    let GJJ : Matrix (Σ b : Fin S, Fin (B b)) (Σ b : Fin S, Fin (B b)) ℂ :=
      Matrix.of fun ⟨b₁, u⟩ ⟨b₂, v⟩ ↦ cauchyJordanRect (B b₁) (B b₂) (kJ b₁) (lJ b₂) u v
    let KJ := Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (kJ b)
    let LJ := Matrix.blockDiagonal' fun b ↦ jordanBlock (B b) (lJ b)
    let FJ := Matrix.blockDiagonal' fun b ↦ lowerToeplitz (B b) (rJ b)
    let HJ := Matrix.blockDiagonal' fun b ↦ skewLowerToeplitz (B b) (sJ b)
    KJ * (FJ * GJJ * HJ) + (FJ * GJJ * HJ) * LJ =
      vecMulVec (fun ⟨b₁, u⟩ ↦ rJ b₁ u) (fun ⟨b₂, v⟩ ↦ sJ b₂ v) := by
  intro GJJ KJ LJ FJ HJ
  ext ⟨b₁, u⟩ ⟨b₂, v⟩
  have hmid : ∀ (x : Fin (B b₁)) (y : Fin (B b₂)),
      (FJ * GJJ * HJ) ⟨b₁, x⟩ ⟨b₂, y⟩ =
        (lowerToeplitz (B b₁) (rJ b₁) * cauchyJordanRect (B b₁) (B b₂) (kJ b₁) (lJ b₂) *
          skewLowerToeplitz (B b₂) (sJ b₂)) x y := fun x y ↦ by
    rw [mul_blockDiagonal'_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [blockDiagonal'_mul_apply, Matrix.mul_apply]; rfl
  rw [Matrix.add_apply, blockDiagonal'_mul_apply, mul_blockDiagonal'_apply]
  simp_rw [hmid]
  have hsylv := jordanSylvester_rect_eq (B b₁) (B b₂) (kJ b₁) (lJ b₂) (hJJ b₁ b₂) (rJ b₁) (sJ b₂)
  simpa only [Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply] using
    congr_fun (congr_fun hsylv u) v

/-- Block-level Case 3 Sylvester equation on `BlockIdx N₁ B`. -/
theorem mixedSylvester_block_eq (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (rD sD : Fin N₁ → ℂ) (rJ sJ : ∀ b : Fin S, Fin (B b) → ℂ)
    (hDD : ∀ i j, kD i + lD j ≠ 0) (hDJ : ∀ i b, kD i + lJ b ≠ 0)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0) :
    mixedBlockK N₁ B kD kJ * mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ +
      mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ * mixedBlockL N₁ B lD lJ =
      vecMulVec (mixedVec rD rJ) (mixedVec sD sJ) := by
  rw [mixedBlockK_def, mixedBlockL_def, mixedBlockM_def, mixedBlockF_def, mixedBlockG_def,
    mixedBlockH_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.fromBlocks_add]
  have h11 : Matrix.diagonal kD * (Matrix.diagonal rD *
      (Matrix.of fun (i j : Fin N₁) ↦ 1 / (kD i + lD j)) * Matrix.diagonal sD) +
      (Matrix.diagonal rD * (Matrix.of fun (i j : Fin N₁) ↦ 1 / (kD i + lD j)) *
        Matrix.diagonal sD) * Matrix.diagonal lD = vecMulVec rD sD := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      vecMulVec_apply]
    have h := hDD i j; field_simp
  rw [h11, mixedBlockDJ_sylvester N₁ B kD lJ rD sJ hDJ,
    mixedBlockJD_sylvester N₁ B kJ lD rJ sD hJD, mixedBlockJJ_sylvester B kJ lJ rJ sJ hJJ]
  ext x y
  rcases x with i | ⟨b₁, u⟩ <;> rcases y with j | ⟨b₂, v⟩ <;>
    simp [vecMulVec_apply, mixedVec]

private theorem reindex_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  simp

/-- Reindexed Case 3 Sylvester equation (`\eqref{Ga,Lb-gen}`–`\eqref{KP-r-M-g-H}`) along any
equivalence `e : BlockIdx N₁ B ≃ Fin N`. -/
theorem mixedSylvester_eq {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (rD sD : Fin N₁ → ℂ) (rJ sJ : ∀ b : Fin S, Fin (B b) → ℂ)
    (hDD : ∀ i j, kD i + lD j ≠ 0) (hDJ : ∀ i b, kD i + lJ b ≠ 0)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0)
    (e : BlockIdx N₁ B ≃ Fin N) :
    let K := Matrix.reindex e e (mixedBlockK N₁ B kD kJ)
    let L := Matrix.reindex e e (mixedBlockL N₁ B lD lJ)
    let M := Matrix.reindex e e (mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ)
    let r := mixedVec rD rJ ∘ e.symm
    let s := mixedVec sD sJ ∘ e.symm
    K * M + M * L = vecMulVec r s := by
  have hre := congrArg (Matrix.reindex e e)
    (mixedSylvester_block_eq N₁ B kD lD kJ lJ rD sD rJ sJ hDD hDJ hJD hJJ)
  change Matrix.reindex e e
      (mixedBlockK N₁ B kD kJ * mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ) +
    Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ rD sD rJ sJ * mixedBlockL N₁ B lD lJ) = _ at hre
  rw [← reindex_mul_self, ← reindex_mul_self] at hre
  refine hre.trans ?_
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, vecMulVec_apply]

private theorem charpoly_fromBlocks_diag {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A 0 0 D).charpoly = A.charpoly * D.charpoly := by
  change (Matrix.scalar (m ⊕ n) Polynomial.X -
    (Matrix.fromBlocks A 0 0 D).map Polynomial.C).det = A.charpoly * D.charpoly
  have hmat : Matrix.scalar (m ⊕ n) Polynomial.X - (Matrix.fromBlocks A 0 0 D).map Polynomial.C =
      Matrix.fromBlocks (Matrix.scalar m Polynomial.X - A.map Polynomial.C) 0 0
        (Matrix.scalar n Polynomial.X - D.map Polynomial.C) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂]; rfl

private theorem charpoly_blockDiagonal' {S : ℕ} {B : Fin S → ℕ}
    (M : ∀ b : Fin S, Matrix (Fin (B b)) (Fin (B b)) ℂ) :
    (Matrix.blockDiagonal' M).charpoly = ∏ b : Fin S, (M b).charpoly := by
  change (Matrix.scalar (Σ b : Fin S, Fin (B b)) Polynomial.X -
    (Matrix.blockDiagonal' M).map Polynomial.C).det = ∏ b : Fin S, (M b).charpoly
  let N := fun b ↦ Matrix.scalar (Fin (B b)) Polynomial.X - (M b).map Polynomial.C
  have hmat : Matrix.scalar (Σ b : Fin S, Fin (B b)) Polynomial.X -
      (Matrix.blockDiagonal' M).map Polynomial.C = Matrix.blockDiagonal' N := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [N, Matrix.blockDiagonal'_apply_eq, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.sub_apply, Matrix.map_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    · simp [N, Matrix.scalar_apply, Matrix.blockDiagonal'_apply, hb]
  rw [hmat]
  have htri : (Matrix.blockDiagonal' N).BlockTriangular Sigma.fst := fun ⟨b₁, i⟩ ⟨b₂, j⟩ hb ↦
    Matrix.blockDiagonal'_apply_ne N i j (ne_of_gt hb)
  rw [htri.det_fintype]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  let eb : { x : (Σ b' : Fin S, Fin (B b')) // x.1 = b } ≃ Fin (B b) :=
    ⟨fun ⟨⟨_, i⟩, h⟩ ↦ h ▸ i, fun i ↦ ⟨⟨b, i⟩, rfl⟩, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : Matrix.reindex eb eb ((Matrix.blockDiagonal' N).toSquareBlock Sigma.fst b) = N b := by
    ext i j; simp [eb, Matrix.toSquareBlock_def, Matrix.blockDiagonal'_apply_eq]
  rw [← Matrix.det_reindex_self eb, hsub]; rfl

/-- Characteristic polynomial of `mixedBlockK`:
`(\prod_i (X - C k_{D,i})) * (\prod_b (X - C k_{J,b})^{B b})`. -/
theorem charpoly_mixedBlockK (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD : Fin N₁ → ℂ) (kJ : Fin S → ℂ) :
    (mixedBlockK N₁ B kD kJ).charpoly =
      (∏ i : Fin N₁, (Polynomial.X - Polynomial.C (kD i))) *
        (∏ b : Fin S, (Polynomial.X - Polynomial.C (kJ b)) ^ (B b)) := by
  rw [mixedBlockK_def, charpoly_fromBlocks_diag, Matrix.charpoly_diagonal, charpoly_blockDiagonal']
  congr 1; exact Finset.prod_congr rfl fun b _ ↦ charpoly_jordanBlock (B b) (kJ b)

/-- Characteristic polynomial of `-mixedBlockL`:
`(\prod_j (X - C (-l_{D,j}))) * (\prod_b (X - C (-l_{J,b}))^{B b})`. -/
theorem charpoly_neg_mixedBlockL (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (lD : Fin N₁ → ℂ) (lJ : Fin S → ℂ) :
    (-mixedBlockL N₁ B lD lJ).charpoly =
      (∏ j : Fin N₁, (Polynomial.X - Polynomial.C (-lD j))) *
        (∏ b : Fin S, (Polynomial.X - Polynomial.C (-lJ b)) ^ (B b)) := by
  have hneg : -mixedBlockL N₁ B lD lJ =
      Matrix.fromBlocks (Matrix.diagonal fun j ↦ -lD j) 0 0
        (Matrix.blockDiagonal' fun b ↦ -jordanBlock (B b) (lJ b)) := by
    ext x y
    rcases x with i | ⟨b₁, u⟩ <;> rcases y with j | ⟨b₂, v⟩
    · by_cases hij : i = j <;> simp [mixedBlockL_def, hij]
    · simp [mixedBlockL_def]
    · simp [mixedBlockL_def]
    · by_cases hb : b₁ = b₂
      · subst hb; simp [mixedBlockL_def, Matrix.blockDiagonal'_apply_eq]
      · simp [mixedBlockL_def, Matrix.blockDiagonal'_apply, hb]
  rw [hneg, charpoly_fromBlocks_diag, Matrix.charpoly_diagonal, charpoly_blockDiagonal']
  congr 1; exact Finset.prod_congr rfl fun b _ ↦ charpoly_neg_jordanBlock (B b) (lJ b)

/-- Block-level Case 3 spectral coprimality on `BlockIdx N₁ B`. -/
theorem mixedBlockIsCoprime_charpoly (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (hDD : ∀ i j, kD i + lD j ≠ 0)
    (hDJ : ∀ i b, B b ≠ 0 → kD i + lJ b ≠ 0)
    (hJD : ∀ b j, B b ≠ 0 → kJ b + lD j ≠ 0)
    (hJJ : ∀ b₁ b₂, B b₁ ≠ 0 → B b₂ ≠ 0 → kJ b₁ + lJ b₂ ≠ 0) :
    IsCoprime (mixedBlockK N₁ B kD kJ).charpoly (-mixedBlockL N₁ B lD lJ).charpoly := by
  rw [charpoly_mixedBlockK, charpoly_neg_mixedBlockL,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro μ
  simp only [map_mul, map_prod, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sub_neg_eq_add]
  by_cases hK : (∏ i : Fin N₁, (μ - kD i)) = 0 ∨ (∏ b : Fin S, (μ - kJ b) ^ B b) = 0
  · refine Or.inr (mul_ne_zero ?_ ?_)
    · rw [Finset.prod_ne_zero_iff]; rintro j _ hj
      rcases hK with hKD | hKJ
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hKD
        exact hDD i j (by rw [← sub_eq_zero.mp hi, hj])
      · obtain ⟨b, _, hb⟩ := Finset.prod_eq_zero_iff.mp hKJ
        rw [pow_eq_zero_iff'] at hb
        exact hJD b j hb.2 (by rw [← sub_eq_zero.mp hb.1, hj])
    · rw [Finset.prod_ne_zero_iff]; rintro b' _ hb'
      rw [pow_eq_zero_iff'] at hb'
      rcases hK with hKD | hKJ
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hKD
        exact hDJ i b' hb'.2 (by rw [← sub_eq_zero.mp hi, hb'.1])
      · obtain ⟨b, _, hb⟩ := Finset.prod_eq_zero_iff.mp hKJ
        rw [pow_eq_zero_iff'] at hb
        exact hJJ b b' hb.2 hb'.2 (by rw [← sub_eq_zero.mp hb.1, hb'.1])
  · push Not at hK; exact Or.inl (mul_ne_zero hK.1 hK.2)

/-- Reindexed Case 3 spectral coprimality along any `e : BlockIdx N₁ B ≃ Fin N`. -/
theorem mixedIsCoprime_charpoly {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (kD lD : Fin N₁ → ℂ) (kJ lJ : Fin S → ℂ)
    (hDD : ∀ i j, kD i + lD j ≠ 0)
    (hDJ : ∀ i b, B b ≠ 0 → kD i + lJ b ≠ 0)
    (hJD : ∀ b j, B b ≠ 0 → kJ b + lD j ≠ 0)
    (hJJ : ∀ b₁ b₂, B b₁ ≠ 0 → B b₂ ≠ 0 → kJ b₁ + lJ b₂ ≠ 0)
    (e : BlockIdx N₁ B ≃ Fin N) :
    IsCoprime (Matrix.reindex e e (mixedBlockK N₁ B kD kJ)).charpoly
      (-Matrix.reindex e e (mixedBlockL N₁ B lD lJ)).charpoly := by
  have hneg : -Matrix.reindex e e (mixedBlockL N₁ B lD lJ) =
      Matrix.reindex e e (-mixedBlockL N₁ B lD lJ) := by
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hneg, Matrix.charpoly_reindex, Matrix.charpoly_reindex]
  exact mixedBlockIsCoprime_charpoly N₁ B kD lD kJ lJ hDD hDJ hJD hJJ

/-- Block-scalar `C` commutes with `mixedBlockK`. -/
theorem mixedBlockScalar_comm_K (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD kD : Fin N₁ → ℂ) (cJ kJ : Fin S → ℂ) :
    Commute (mixedBlockScalar N₁ B cD cJ) (mixedBlockK N₁ B kD kJ) := by
  rw [Commute, SemiconjBy, mixedBlockScalar_def, mixedBlockK_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  · ext ⟨b₁, u⟩ ⟨b₂, v⟩
    by_cases hb : b₁ = b₂
    · subst hb
      rw [blockDiagonal'_mul_apply, blockDiagonal'_mul_apply,
        Finset.sum_eq_single u
          (fun w _ hw ↦ by simp [Matrix.blockDiagonal'_apply_eq, Ne.symm hw])
          (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v
          (fun w _ hw ↦ by simp [Matrix.blockDiagonal'_apply_eq, hw])
          (fun h ↦ absurd (Finset.mem_univ v) h)]
      simp [Matrix.blockDiagonal'_apply_eq, mul_comm]
    · rw [blockDiagonal'_mul_apply, blockDiagonal'_mul_apply,
        Finset.sum_eq_zero fun w _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne (fun b ↦ jordanBlock (B b) (kJ b)) w v hb, mul_zero],
        Finset.sum_eq_zero fun w _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne
            (fun b ↦ cJ b • (1 : Matrix (Fin (B b)) (Fin (B b)) ℂ)) w v hb, mul_zero]]

/-- Block-scalar `C` commutes with `mixedBlockL`. -/
theorem mixedBlockScalar_comm_L (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD lD : Fin N₁ → ℂ) (cJ lJ : Fin S → ℂ) :
    Commute (mixedBlockScalar N₁ B cD cJ) (mixedBlockL N₁ B lD lJ) :=
  mixedBlockScalar_comm_K N₁ B cD lD cJ lJ

/-- Reindexed block-scalar `C` commutes with reindexed `mixedBlockK`. -/
theorem mixedBlockScalar_reindex_comm_K {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD kD : Fin N₁ → ℂ) (cJ kJ : Fin S → ℂ) (e : BlockIdx N₁ B ≃ Fin N) :
    Commute (Matrix.reindex e e (mixedBlockScalar N₁ B cD cJ))
      (Matrix.reindex e e (mixedBlockK N₁ B kD kJ)) := by
  rw [Commute, SemiconjBy, reindex_mul_self, reindex_mul_self,
    (mixedBlockScalar_comm_K N₁ B cD kD cJ kJ).eq]

/-- Reindexed block-scalar `C` commutes with reindexed `mixedBlockL`. -/
theorem mixedBlockScalar_reindex_comm_L {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (cD lD : Fin N₁ → ℂ) (cJ lJ : Fin S → ℂ) (e : BlockIdx N₁ B ≃ Fin N) :
    Commute (Matrix.reindex e e (mixedBlockScalar N₁ B cD cJ))
      (Matrix.reindex e e (mixedBlockL N₁ B lD lJ)) :=
  mixedBlockScalar_reindex_comm_K N₁ B cD lD cJ lJ e

/-- Case 3 mixed column vector `r` on `BlockIdx N₁ B`. -/
noncomputable def mixedVecR (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (kD eta0D : Fin N₁ → ℂ) (kJ eta0J : Fin S → ℂ)
    (CIntD : ℝ → Fin N₁ → ℂ) (CIntJ : ℝ → Fin S → ℂ)
    (n m : ℤ) (x : ℝ) : BlockIdx N₁ B → ℂ :=
  mixedVec
    (fun i ↦ pwfRhoExt p q (kD i) (eta0D i) (fun t ↦ CIntD t i) n m x)
    (fun b u ↦ jordanVecR (B b) p q (kJ b) (eta0J b) (fun t ↦ CIntJ t b) n m x u)

/-- Unextended (`CInt = 0`) Case 3 mixed column vector `r` on `BlockIdx N₁ B`. -/
noncomputable def mixedVecRBase (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (kD eta0D : Fin N₁ → ℂ) (kJ eta0J : Fin S → ℂ)
    (n m : ℤ) (x : ℝ) : BlockIdx N₁ B → ℂ :=
  mixedVecR N₁ B p q kD eta0D kJ eta0J 0 0 n m x

/-- Case 3 mixed row vector `s` on `BlockIdx N₁ B`. -/
noncomputable def mixedVecS (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (lD zeta0D : Fin N₁ → ℂ) (lJ zeta0J : Fin S → ℂ)
    (CIntD : ℝ → Fin N₁ → ℂ) (CIntJ : ℝ → Fin S → ℂ)
    (n m : ℤ) (x : ℝ) : BlockIdx N₁ B → ℂ :=
  mixedVec
    (fun j ↦ pwfSigmaExt p q (lD j) (zeta0D j) (fun t ↦ CIntD t j) n m x)
    (fun b v ↦ jordanVecS (B b) p q (lJ b) (zeta0J b) (fun t ↦ CIntJ t b) n m x v)

/-- Unextended (`CInt = 0`) Case 3 mixed row vector `s` on `BlockIdx N₁ B`. -/
noncomputable def mixedVecSBase (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (lD zeta0D : Fin N₁ → ℂ) (lJ zeta0J : Fin S → ℂ)
    (n m : ℤ) (x : ℝ) : BlockIdx N₁ B → ℂ :=
  mixedVecS N₁ B p q lD zeta0D lJ zeta0J 0 0 n m x

private theorem reindex_affine_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (a : ℂ) (A : Matrix α α ℂ) (v : α → ℂ) :
    (a • 1 + Matrix.reindex e e A) *ᵥ (v ∘ e.symm) = ((a • 1 + A) *ᵥ v) ∘ e.symm := by
  ext idx
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, mulVec, dotProduct, Matrix.reindex_apply]
  rw [← e.sum_comp]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
    smul_eq_mul, e.symm_apply_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (e.symm idx)
    (fun x _ hx ↦ by
      rw [ite_eq_right (fun h ↦ hx (e.symm_apply_eq.mpr h).symm), mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (e.apply_symm_apply idx).symm, mul_one]

private theorem reindex_sub_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (a : ℂ) (L : Matrix α α ℂ) (v : α → ℂ) :
    (a • 1 - (Matrix.reindex e e L)ᵀ) *ᵥ (v ∘ e.symm) = ((a • 1 - Lᵀ) *ᵥ v) ∘ e.symm := by
  ext idx
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.reindex_apply]
  rw [← e.sum_comp]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, smul_eq_mul, e.symm_apply_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single (e.symm idx)
    (fun x _ hx ↦ by
      rw [ite_eq_right (fun h ↦ hx (e.symm_apply_eq.mpr h).symm), mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (e.apply_symm_apply idx).symm, mul_one]

private theorem reindex_add_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K C : Matrix α α ℂ) (v : α → ℂ) :
    (Matrix.reindex e e K + Matrix.reindex e e C) *ᵥ (v ∘ e.symm) =
      ((K + C) *ᵥ v) ∘ e.symm := by
  ext idx
  simp only [Matrix.add_mulVec, Pi.add_apply, Function.comp_apply, mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rw [← e.sum_comp]
  simp [add_mul, Finset.sum_add_distrib]

private theorem reindex_add_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (L C : Matrix α α ℂ) (v : α → ℂ) :
    ((Matrix.reindex e e L + Matrix.reindex e e C)ᵀ) *ᵥ (v ∘ e.symm) =
      ((L + C)ᵀ *ᵥ v) ∘ e.symm := by
  ext idx
  simp only [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply, Function.comp_apply,
    mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply]
  rw [← e.sum_comp]
  simp [add_mul, Finset.sum_add_distrib]

private theorem mixedVecR_affine_aux (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (a : ℂ) (kD : Fin N₁ → ℂ) (kJ : Fin S → ℂ)
    (rD1 rD0 : Fin N₁ → ℂ) (rJ1 rJ0 : ∀ b : Fin S, Fin (B b) → ℂ)
    (hD : ∀ i, rD1 i = (a + kD i) * rD0 i)
    (hJ : ∀ b, rJ1 b = (a • 1 + jordanBlock (B b) (kJ b)) *ᵥ rJ0 b) :
    mixedVec rD1 rJ1 = (a • 1 + mixedBlockK N₁ B kD kJ) *ᵥ mixedVec rD0 rJ0 := by
  ext y
  rcases y with i | ⟨b, u⟩
  · simp only [mixedVec_inl, mixedBlockK_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, Sum.elim_inl, Matrix.mulVec_diagonal, Function.comp_apply]
    rw [hD i, add_mul]
  · simp only [mixedVec_inr, mixedBlockK_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, Sum.elim_inr]
    have hcomp : (mixedVec rD0 rJ0 ∘ Sum.inr : (Σ b : Fin S, Fin (B b)) → ℂ) =
        fun x ↦ rJ0 x.1 x.2 := rfl
    rw [hcomp, blockDiagonal'_mulVec_apply]
    have hu := congr_fun (hJ b) u
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hu
    exact hu

private theorem mixedVecS_affine_aux (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (a : ℂ) (lD : Fin N₁ → ℂ) (lJ : Fin S → ℂ)
    (sD1 sD0 : Fin N₁ → ℂ) (sJ1 sJ0 : ∀ b : Fin S, Fin (B b) → ℂ)
    (hD : ∀ j, (a - lD j) * sD1 j = sD0 j)
    (hJ : ∀ b, (a • 1 - (jordanBlock (B b) (lJ b))ᵀ) *ᵥ sJ1 b = sJ0 b) :
    (a • 1 - (mixedBlockL N₁ B lD lJ)ᵀ) *ᵥ mixedVec sD1 sJ1 = mixedVec sD0 sJ0 := by
  ext y
  rcases y with j | ⟨b, v⟩
  · simp only [mixedVec_inl, mixedBlockL_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
      Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Function.comp_apply]
    rw [← sub_mul, hD j]
  · simp only [mixedVec_inr, mixedBlockL_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
      Sum.elim_inr]
    have hcomp : (mixedVec sD1 sJ1 ∘ Sum.inr : (Σ b : Fin S, Fin (B b)) → ℂ) =
        fun x ↦ sJ1 x.1 x.2 := rfl
    rw [hcomp, blockDiagonal'_transpose_mulVec_apply]
    have hv := congr_fun (hJ b) v
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hv
    exact hv

/-- Complete verification of Case 3 (mixed diagonal and multiple Jordan blocks, reindexed via
`e : BlockIdx N₁ B ≃ Fin N`) Sylvester, `(n, m)`-shift, `x`-derivative, and commutation
conditions for the first-type extended system. -/
theorem mixed_dispersion_ext1 {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (kD lD eta0D zeta0D : Fin N₁ → ℂ) (kJ lJ eta0J zeta0J : Fin S → ℂ)
    (CIntD cD : ℝ → Fin N₁ → ℂ) (CIntJ cJ : ℝ → Fin S → ℂ)
    (hCD : ∀ i x, HasDerivAt (fun t ↦ CIntD t i) (cD x i) x)
    (hCJ : ∀ b x, HasDerivAt (fun t ↦ CIntJ t b) (cJ x b) x)
    (hpKD : ∀ i, p + kD i ≠ 0) (hqKD : ∀ i, q + kD i ≠ 0)
    (hpLD : ∀ i, p - lD i ≠ 0) (hqLD : ∀ i, q - lD i ≠ 0)
    (hpKJ : ∀ b, p + kJ b ≠ 0) (hqKJ : ∀ b, q + kJ b ≠ 0)
    (hpLJ : ∀ b, p - lJ b ≠ 0) (hqLJ : ∀ b, q - lJ b ≠ 0)
    (hDD : ∀ i j, kD i + lD j ≠ 0) (hDJ : ∀ i b, kD i + lJ b ≠ 0)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0)
    (e : BlockIdx N₁ B ≃ Fin N) :
    let K := Matrix.reindex e e (mixedBlockK N₁ B kD kJ)
    let L := Matrix.reindex e e (mixedBlockL N₁ B lD lJ)
    let C : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun x ↦ Matrix.reindex e e (mixedBlockScalar N₁ B (cD x) (cJ x))
    let r : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x ↦ mixedVecR N₁ B p q kD eta0D kJ eta0J CIntD CIntJ n m x ∘ e.symm
    let s : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x ↦ mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n m x ∘ e.symm
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ Matrix.reindex e e
        (mixedBlockM N₁ B kD lD kJ lJ
          (fun i ↦ pwfRhoExt p q (kD i) (eta0D i) (fun t ↦ CIntD t i) n m x)
          (fun j ↦ pwfSigmaExt p q (lD j) (zeta0D j) (fun t ↦ CIntD t j) n m x)
          (fun b u ↦ jordanVecR (B b) p q (kJ b) (eta0J b) (fun t ↦ CIntJ t b) n m x u)
          (fun b v ↦ jordanVecS (B b) p q (lJ b) (zeta0J b) (fun t ↦ CIntJ t b) n m x v))
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN (fun n m ↦ r n m x) n m = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM (fun n m ↦ r n m x) n m = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, (p • 1 - Lᵀ) *ᵥ shiftN (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x, (q • 1 - Lᵀ) *ᵥ shiftM (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) (((K + C x) *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) (((L + C x)ᵀ *ᵥ s n m x) j) x) ∧
    (∀ x, Commute (C x) L ∧ Commute (C x) K) := by
  refine ⟨mixedIsCoprime_charpoly N₁ B kD lD kJ lJ hDD
    (fun i b _ ↦ hDJ i b) (fun b j _ ↦ hJD b j) (fun b₁ b₂ _ _ ↦ hJJ b₁ b₂) e,
    fun n m x ↦ mixedSylvester_eq N₁ B kD lD kJ lJ _ _ _ _ hDD hDJ hJD hJJ e,
    ?_, ?_, ?_, ?_, ?_, ?_,
    fun x ↦ ⟨mixedBlockScalar_reindex_comm_L N₁ B (cD x) lD (cJ x) lJ e,
      mixedBlockScalar_reindex_comm_K N₁ B (cD x) kD (cJ x) kJ e⟩⟩
  · intro n m x; rw [reindex_affine_mulVec]
    exact congrArg (· ∘ e.symm) (mixedVecR_affine_aux N₁ B p kD kJ _ _ _ _
      (fun i ↦ shiftN_pwfRhoExt p q (kD i) (eta0D i) (fun t ↦ CIntD t i) n m x (hpKD i))
      (fun b ↦ shiftN_jordanVecR (B b) p q (kJ b) (eta0J b) (fun t ↦ CIntJ t b) n m x
        (hpKJ b) (Or.inr (hqKJ b))))
  · intro n m x; rw [reindex_affine_mulVec]
    exact congrArg (· ∘ e.symm) (mixedVecR_affine_aux N₁ B q kD kJ _ _ _ _
      (fun i ↦ shiftM_pwfRhoExt p q (kD i) (eta0D i) (fun t ↦ CIntD t i) n m x (hqKD i))
      (fun b ↦ shiftM_jordanVecR (B b) p q (kJ b) (eta0J b) (fun t ↦ CIntJ t b) n m x
        (Or.inr (hpKJ b)) (hqKJ b)))
  · intro n m x
    change (p • 1 - (Matrix.reindex e e (mixedBlockL N₁ B lD lJ))ᵀ) *ᵥ
        (mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ (n + 1) m x ∘ e.symm) =
      mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n m x ∘ e.symm
    rw [reindex_sub_transpose_mulVec]
    exact congrArg (· ∘ e.symm) (mixedVecS_affine_aux N₁ B p lD lJ _ _ _ _
      (fun j ↦ shiftN_pwfSigmaExt p q (lD j) (zeta0D j) (fun t ↦ CIntD t j) n m x (hpLD j))
      (fun b ↦ shiftN_jordanVecS (B b) p q (lJ b) (zeta0J b) (fun t ↦ CIntJ t b) n m x
        (hpLJ b) (Or.inr (hqLJ b))))
  · intro n m x
    change (q • 1 - (Matrix.reindex e e (mixedBlockL N₁ B lD lJ))ᵀ) *ᵥ
        (mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n (m + 1) x ∘ e.symm) =
      mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n m x ∘ e.symm
    rw [reindex_sub_transpose_mulVec]
    exact congrArg (· ∘ e.symm) (mixedVecS_affine_aux N₁ B q lD lJ _ _ _ _
      (fun j ↦ shiftM_pwfSigmaExt p q (lD j) (zeta0D j) (fun t ↦ CIntD t j) n m x (hqLD j))
      (fun b ↦ shiftM_jordanVecS (B b) p q (lJ b) (zeta0J b) (fun t ↦ CIntJ t b) n m x
        (Or.inr (hpLJ b)) (hqLJ b)))
  · intro n m x idx
    rw [reindex_add_mulVec, Function.comp_apply]
    rcases hidx : e.symm idx with i | ⟨b, u⟩
    · rw [show (fun t ↦ (mixedVecR N₁ B p q kD eta0D kJ eta0J CIntD CIntJ n m t ∘ e.symm) idx) =
          fun t ↦ pwfRhoExt p q (kD i) (eta0D i) (fun τ ↦ CIntD τ i) n m t from
          funext fun t ↦ by simp [Function.comp_apply, hidx, mixedVecR]]
      refine (hasDerivAt_pwfRhoExt p q (kD i) (eta0D i) n m (hCD i x)).congr_deriv ?_
      simp only [mixedVecR, mixedVec, mixedBlockK_def, mixedBlockScalar_def,
        Matrix.fromBlocks_add, add_zero, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        Sum.elim_inl, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Function.comp_apply]
      ring
    · rw [show (fun t ↦ (mixedVecR N₁ B p q kD eta0D kJ eta0J CIntD CIntJ n m t ∘ e.symm) idx) =
          fun t ↦ jordanVecR (B b) p q (kJ b) (eta0J b) (fun τ ↦ CIntJ τ b) n m t u from
          funext fun t ↦ by simp [Function.comp_apply, hidx, mixedVecR]]
      refine (hasDerivAt_jordanVecR (B b) p q (kJ b) (eta0J b) (CInt := fun t ↦ CIntJ t b)
        (c₁ := fun t ↦ cJ t b) n m (Or.inr (hpKJ b)) (Or.inr (hqKJ b)) (hCJ b x) u).congr_deriv ?_
      simp only [mixedVecR, mixedVec, mixedBlockK_def, mixedBlockScalar_def,
        Matrix.fromBlocks_add, add_zero, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        Sum.elim_inr, Matrix.add_mulVec, Pi.add_apply]
      rw [blockDiagonal'_mulVec_apply, blockDiagonal'_mulVec_apply]
      simp [mulVec, dotProduct, jordanVecR_apply]
  · intro n m x idx
    rw [reindex_add_transpose_mulVec, Function.comp_apply]
    rcases hidx : e.symm idx with j | ⟨b, v⟩
    · rw [show (fun t ↦ (mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n m t ∘ e.symm) idx) =
          fun t ↦ pwfSigmaExt p q (lD j) (zeta0D j) (fun τ ↦ CIntD τ j) n m t from
          funext fun t ↦ by simp [Function.comp_apply, hidx, mixedVecS]]
      refine (hasDerivAt_pwfSigmaExt p q (lD j) (zeta0D j) n m (hCD j x)).congr_deriv ?_
      simp only [mixedVecS, mixedVec, mixedBlockL_def, mixedBlockScalar_def,
        Matrix.fromBlocks_add, add_zero, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_inl, Matrix.transpose_add,
        Matrix.diagonal_transpose, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
        Function.comp_apply]
      ring
    · rw [show (fun t ↦ (mixedVecS N₁ B p q lD zeta0D lJ zeta0J CIntD CIntJ n m t ∘ e.symm) idx) =
          fun t ↦ jordanVecS (B b) p q (lJ b) (zeta0J b) (fun τ ↦ CIntJ τ b) n m t v from
          funext fun t ↦ by simp [Function.comp_apply, hidx, mixedVecS]]
      refine (hasDerivAt_jordanVecS (B b) p q (lJ b) (zeta0J b) (CInt := fun t ↦ CIntJ t b)
        (c₁ := fun t ↦ cJ t b) n m (Or.inr (hpLJ b)) (Or.inr (hqLJ b)) (hCJ b x) v).congr_deriv ?_
      simp only [mixedVecS, mixedVec, mixedBlockL_def, mixedBlockScalar_def,
        Matrix.fromBlocks_add, add_zero, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_inr, Matrix.transpose_add,
        Matrix.add_mulVec, Pi.add_apply]
      rw [blockDiagonal'_transpose_mulVec_apply, blockDiagonal'_transpose_mulVec_apply]
      simp [mulVec, dotProduct, jordanVecS_apply]

/-- Unextended (`CInt = 0`) Case 3 mixed verification for `SemiDiscreteKP` and second-type
dressed systems. -/
theorem mixed_dispersion_base {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ) (p q : ℂ)
    (kD lD eta0D zeta0D : Fin N₁ → ℂ) (kJ lJ eta0J zeta0J : Fin S → ℂ)
    (hpKD : ∀ i, p + kD i ≠ 0) (hqKD : ∀ i, q + kD i ≠ 0)
    (hpLD : ∀ i, p - lD i ≠ 0) (hqLD : ∀ i, q - lD i ≠ 0)
    (hpKJ : ∀ b, p + kJ b ≠ 0) (hqKJ : ∀ b, q + kJ b ≠ 0)
    (hpLJ : ∀ b, p - lJ b ≠ 0) (hqLJ : ∀ b, q - lJ b ≠ 0)
    (hDD : ∀ i j, kD i + lD j ≠ 0) (hDJ : ∀ i b, kD i + lJ b ≠ 0)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0)
    (e : BlockIdx N₁ B ≃ Fin N) :
    let K := Matrix.reindex e e (mixedBlockK N₁ B kD kJ)
    let L := Matrix.reindex e e (mixedBlockL N₁ B lD lJ)
    let r : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x ↦ mixedVecRBase N₁ B p q kD eta0D kJ eta0J n m x ∘ e.symm
    let s : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x ↦ mixedVecSBase N₁ B p q lD zeta0D lJ zeta0J n m x ∘ e.symm
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ Matrix.reindex e e
        (mixedBlockM N₁ B kD lD kJ lJ
          (fun i ↦ pwfRho p q (kD i) (eta0D i) n m x)
          (fun j ↦ pwfSigma p q (lD j) (zeta0D j) n m x)
          (fun b u ↦ jordanVecRBase (B b) p q (kJ b) (eta0J b) n m x u)
          (fun b v ↦ jordanVecSBase (B b) p q (lJ b) (zeta0J b) n m x v))
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN (fun n m ↦ r n m x) n m = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM (fun n m ↦ r n m x) n m = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftN (fun n m ↦ s n m x) n m ᵥ* (p • 1 - L) = s n m x) ∧
    (∀ n m x, shiftM (fun n m ↦ s n m x) n m ᵥ* (q • 1 - L) = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) ((K *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) ((s n m x ᵥ* L) j) x) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs, _⟩ :=
    mixed_dispersion_ext1 N₁ B p q kD lD eta0D zeta0D kJ lJ eta0J zeta0J 0 0 0 0
      (fun _ x ↦ hasDerivAt_const x (0 : ℂ)) (fun _ x ↦ hasDerivAt_const x (0 : ℂ))
      hpKD hqKD hpLD hqLD hpKJ hqKJ hpLJ hqLJ hDD hDJ hJD hJJ e
  have hM : (fun n m x ↦ Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRhoExt p q (kD i) (eta0D i) (fun t ↦ (0 : ℝ → Fin N₁ → ℂ) t i) n m x)
        (fun j ↦ pwfSigmaExt p q (lD j) (zeta0D j) (fun t ↦ (0 : ℝ → Fin N₁ → ℂ) t j) n m x)
        (fun b u ↦
          jordanVecR (B b) p q (kJ b) (eta0J b) (fun t ↦ (0 : ℝ → Fin S → ℂ) t b) n m x u)
        (fun b v ↦
          jordanVecS (B b) p q (lJ b) (zeta0J b) (fun t ↦ (0 : ℝ → Fin S → ℂ) t b) n m x v))) =
      fun n m x ↦ Matrix.reindex e e
        (mixedBlockM N₁ B kD lD kJ lJ
          (fun i ↦ pwfRho p q (kD i) (eta0D i) n m x)
          (fun j ↦ pwfSigma p q (lD j) (zeta0D j) n m x)
          (fun b u ↦ jordanVecRBase (B b) p q (kJ b) (eta0J b) n m x u)
          (fun b v ↦ jordanVecSBase (B b) p q (lJ b) (zeta0J b) n m x v)) := by
    funext n m x; congr 2 <;> ext <;> simp
  have hC0 : ∀ x, mixedBlockScalar N₁ B ((0 : ℝ → Fin N₁ → ℂ) x) ((0 : ℝ → Fin S → ℂ) x) = 0 := by
    intro x; ext a b; rcases a with i | ⟨b₁, u⟩ <;> rcases b with j | ⟨b₂, v⟩ <;>
      simp [mixedBlockScalar_def, Matrix.blockDiagonal'_apply]
  have hr : mixedVecRBase N₁ B p q kD eta0D kJ eta0J =
      mixedVecR N₁ B p q kD eta0D kJ eta0J 0 0 := rfl
  have hs : mixedVecSBase N₁ B p q lD zeta0D lJ zeta0J =
      mixedVecS N₁ B p q lD zeta0D lJ zeta0J 0 0 := rfl
  rw [hr, hs]
  refine ⟨hcop, hM ▸ hsylv, hsn, hsm,
    fun n m x ↦ by rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]; exact htn n m x,
    fun n m x ↦ by rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]; exact htm n m x,
    fun n m x i ↦ by
      simp only [hC0, Matrix.reindex_apply, Matrix.submatrix_zero] at hdxr
      simpa using hdxr n m x i,
    fun n m x j ↦ by
      rw [← Matrix.mulVec_transpose]
      simp only [hC0, Matrix.reindex_apply, Matrix.submatrix_zero] at hdxs
      simpa using hdxs n m x j⟩

end Case3Mixed

end Papers.arxiv_2406_18101
