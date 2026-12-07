module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19890.TBGValley

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valley-Plus-Spin Chiral TBG-2 Ground State Manifold and Hidden `U(4) × U(4)` Symmetry

This module formalizes the valleyful and spinful chiral TBG-2 Hartree-Fock ground-state
classification (Theorem 3, `thm:tbg-2-valley-spin`) and the hidden `U(4) × U(4)` symmetry action on
Hartree-Fock ground states (Remark 2(2)).

## Main declarations

- `Papers.arxiv_2403_19890.valleySpinPermEquiv`, `Papers.arxiv_2403_19890.valleySpinPerm`,
  `Papers.arxiv_2403_19890.valleySpinSymGroup`,
  `Papers.arxiv_2403_19890.valleySpinSymGroup_mem_unitary`,
  `Papers.arxiv_2403_19890.valleySpinSymGroup_one`:
  Chern-sector grouping permutation and hidden `U(4) × U(4)` unitary representation.
- `Papers.arxiv_2403_19890.chernOpValleySpin`: valley-plus-spin Chern number operator.
- `Papers.arxiv_2403_19890.tbg2_valley_spin_ground_states`: Theorem 3 (`thm:tbg-2-valley-spin`).
- `Papers.arxiv_2403_19890.valleySpinSymGroup_preserves_isHFGroundState`: Remark 2(2) hidden
  `U(4) × U(4)` invariance of the Hartree-Fock ground-state manifold.

## Source correspondence

Formalizes Section 5.2 (`thm:tbg-2-valley-spin` and the `U(4) × U(4)` part of Remark 2(2)) of
`arXiv:2403.19890v1`.

## Formalization Notes

Theorem 3 (`thm:tbg-2-valley-spin`) requires the sharp non-degenerate momentum-grid condition
`1 < nkx * nky` (`¬(nkx = 1 ∧ nky = 1)`); see `README.md#formalization-notes` and
`tbg2_valley_spin_counterexample_1x1` in `Papers/arxiv_2403_19890/BoundaryAndErrata.lean`.
-/

public section

open QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

local notation "sqNormC(" v ")" => ((‖v‖ ^ 2 : ℝ) : ℂ)

section ValleySpinTBG2

/-- Permutation bijection on `Fin 8` mapping grouped indices `{0, 1, 2, 3}` to Chern `+` physical
indices `{0, 3, 4, 7}` and `{4, 5, 6, 7}` to Chern `-` physical indices `{1, 2, 5, 6}`. -/
def valleySpinPermEquiv : Fin 8 ≃ Fin 8 where
  toFun := ![0, 3, 4, 7, 1, 2, 5, 6]
  invFun := ![0, 4, 5, 1, 2, 6, 7, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `8 × 8` permutation matrix `Π_{V+S}` grouping positive- and negative-Chern bands. -/
def valleySpinPerm : Matrix (Fin 8) (Fin 8) ℂ :=
  (1 : Matrix (Fin 8) (Fin 8) ℂ).submatrix valleySpinPermEquiv id

lemma valleySpinPerm_def :
    valleySpinPerm = (1 : Matrix (Fin 8) (Fin 8) ℂ).submatrix valleySpinPermEquiv id := by rfl

lemma valleySpinPerm_apply (i j : Fin 8) :
    valleySpinPerm i j = if valleySpinPermEquiv i = j then 1 else 0 := by
  simp [valleySpinPerm, Matrix.one_apply]

private lemma valleySpinPerm_mem_unitary :
    valleySpinPerm ∈ unitary (Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [valleySpinPerm_def]
  exact (Matrix.submatrix_equiv_mem_unitary (A := (1 : Matrix (Fin 8) (Fin 8) ℂ))
    (e₁ := valleySpinPermEquiv) (e₂ := Equiv.refl (Fin 8))).mpr (one_mem _)

@[simp]
lemma valleySpinPerm_mul_conjTranspose : valleySpinPerm * valleySpinPermᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using valleySpinPerm_mem_unitary.2

@[simp]
lemma valleySpinPerm_conjTranspose_mul : valleySpinPermᴴ * valleySpinPerm = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using valleySpinPerm_mem_unitary.1

private lemma valleySpinPerm_conj_invol (X : Matrix (Fin 8) (Fin 8) ℂ) :
    valleySpinPermᴴ * (valleySpinPerm * X * valleySpinPermᴴ) * valleySpinPerm = X := by
  calc valleySpinPermᴴ * (valleySpinPerm * X * valleySpinPermᴴ) * valleySpinPerm
      = (valleySpinPermᴴ * valleySpinPerm) * X * (valleySpinPermᴴ * valleySpinPerm) := by
          simp only [Matrix.mul_assoc]
    _ = X := by rw [valleySpinPerm_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]

/-- Hidden `U(4) × U(4)` symmetry representation in the physical valley-plus-spin basis. -/
def valleySpinSymGroup (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  valleySpinPermᴴ *
    (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
    valleySpinPerm

lemma valleySpinSymGroup_def (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ) :
    valleySpinSymGroup U₁ U₂ =
      valleySpinPermᴴ *
        (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
        valleySpinPerm := by rfl

/-- Every element of `valleySpinSymGroup` is an `8 × 8` unitary matrix. -/
theorem valleySpinSymGroup_mem_unitary (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ) :
    valleySpinSymGroup U₁ U₂ ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  have hPi : valleySpinPerm ∈ unitary (Matrix (Fin 8) (Fin 8) ℂ) := valleySpinPerm_mem_unitary
  have hPiStar : valleySpinPermᴴ ∈ unitary (Matrix (Fin 8) (Fin 8) ℂ) := Unitary.star_mem hPi
  have hblk : (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) ∈
      unitary (Matrix (Fin 8) (Fin 8) ℂ) :=
    Matrix.submatrix_equiv_mem_unitary.mpr (fromBlocks_mem_unitary U₁ U₂)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPiStar hblk) hPi

@[simp]
lemma valleySpinSymGroup_one :
    valleySpinSymGroup (1 : Matrix.unitaryGroup (Fin 4) ℂ) 1 = 1 := by
  rw [valleySpinSymGroup_def, show (1 : Matrix.unitaryGroup (Fin 4) ℂ).1 = 1 from rfl,
    Matrix.fromBlocks_one, Matrix.submatrix_one_equiv, Matrix.mul_one,
    valleySpinPerm_conjTranspose_mul]

/-- The valley-plus-spin Chern number operator `I_2 ⊗ σ_z τ_z = diag(1,-1,-1,1,1,-1,-1,1)`. -/
def chernOpValleySpin : Matrix (Fin 8) (Fin 8) ℂ := Matrix.diagonal ![1, -1, -1, 1, 1, -1, -1, 1]

lemma chernOpValleySpin_def :
    chernOpValleySpin = Matrix.diagonal ![1, -1, -1, 1, 1, -1, -1, 1] := by rfl

private lemma valleySpinPerm_mul_left (M : Matrix (Fin 8) (Fin 8) ℂ) :
    valleySpinPerm * M = M.submatrix valleySpinPermEquiv id := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleySpinPermEquiv i)]
  · simp [valleySpinPerm_apply]
  · intro x _ hx; simp [valleySpinPerm_apply, Ne.symm hx]
  · simp

private lemma mul_valleySpinPerm_conjTranspose (M : Matrix (Fin 8) (Fin 8) ℂ) :
    M * valleySpinPermᴴ = M.submatrix id valleySpinPermEquiv := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleySpinPermEquiv j)]
  · simp [valleySpinPerm_apply, Matrix.conjTranspose_apply]
  · intro x _ hx; simp [valleySpinPerm_apply, Matrix.conjTranspose_apply, Ne.symm hx]
  · simp

private lemma valleySpinPerm_conjTranspose_mul_left (M : Matrix (Fin 8) (Fin 8) ℂ) :
    valleySpinPermᴴ * M = M.submatrix valleySpinPermEquiv.symm id := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleySpinPermEquiv.symm i)]
  · simp [valleySpinPerm_apply, Matrix.conjTranspose_apply]
  · intro x _ hx
    have hne : valleySpinPermEquiv x ≠ i :=
      fun h ↦ hx (by simpa [h] using (valleySpinPermEquiv.symm_apply_apply x).symm)
    simp [valleySpinPerm_apply, Matrix.conjTranspose_apply, hne]
  · simp

private lemma mul_valleySpinPerm (M : Matrix (Fin 8) (Fin 8) ℂ) :
    M * valleySpinPerm = M.submatrix id valleySpinPermEquiv.symm := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleySpinPermEquiv.symm j)]
  · simp [valleySpinPerm_apply]
  · intro x _ hx
    have hne : valleySpinPermEquiv x ≠ j :=
      fun h ↦ hx (by simpa [h] using (valleySpinPermEquiv.symm_apply_apply x).symm)
    simp [valleySpinPerm_apply, hne]
  · simp

private lemma valleySpin_sign_isLeft (i : Fin 8) :
    (![true, false, false, true, true, false, false, true] : Fin 8 → Bool)
      (valleySpinPermEquiv i) = (finHalfSumEquiv4 i).isLeft := by
  fin_cases i <;> simp [valleySpinPermEquiv]

private lemma valleySpin_sign_symm_isLeft (i : Fin 8) :
    (![true, false, false, true, true, false, false, true] : Fin 8 → Bool) i =
      (finHalfSumEquiv4 (valleySpinPermEquiv.symm i)).isLeft := by
  fin_cases i <;> simp [valleySpinPermEquiv]

private lemma valleySpin_blockDiag_of_chern (X : Matrix (Fin 8) (Fin 8) ℂ)
    (hchern : ∀ m n : Fin 8,
      (![true, false, false, true, true, false, false, true] : Fin 8 → Bool) m ≠
        (![true, false, false, true, true, false, false, true] : Fin 8 → Bool) n → X m n = 0) :
    ∃ X₁₁ X₂₂ : Matrix (Fin 4) (Fin 4) ℂ,
      valleySpinPerm * X * valleySpinPermᴴ =
        (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) := by
  let Y := valleySpinPerm * X * valleySpinPermᴴ
  refine ⟨Matrix.of fun i j ↦ Y ((finHalfSumEquiv4).symm (Sum.inl i))
      ((finHalfSumEquiv4).symm (Sum.inl j)),
    Matrix.of fun i j ↦ Y ((finHalfSumEquiv4).symm (Sum.inr i))
      ((finHalfSumEquiv4).symm (Sum.inr j)), ?_⟩
  ext i j
  have hYij : Y i j = X (valleySpinPermEquiv i) (valleySpinPermEquiv j) := by
    simp [Y, valleySpinPerm_mul_left, mul_valleySpinPerm_conjTranspose]
  change Y i j = _
  rw [Matrix.submatrix_apply]
  cases hi : finHalfSumEquiv4 i with
  | inl a =>
    cases hj : finHalfSumEquiv4 j with
    | inl b =>
      have hi' : (finHalfSumEquiv4).symm (Sum.inl a) = i := by rw [← hi, Equiv.symm_apply_apply]
      have hj' : (finHalfSumEquiv4).symm (Sum.inl b) = j := by rw [← hj, Equiv.symm_apply_apply]
      simp [hi', hj']
    | inr b =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hYij]; refine hchern _ _ ?_
      rw [valleySpin_sign_isLeft, valleySpin_sign_isLeft, hi, hj]; simp
  | inr a =>
    cases hj : finHalfSumEquiv4 j with
    | inl b =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hYij]; refine hchern _ _ ?_
      rw [valleySpin_sign_isLeft, valleySpin_sign_isLeft, hi, hj]; simp
    | inr b =>
      have hi' : (finHalfSumEquiv4).symm (Sum.inr a) = i := by rw [← hi, Equiv.symm_apply_apply]
      have hj' : (finHalfSumEquiv4).symm (Sum.inr b) = j := by rw [← hj, Equiv.symm_apply_apply]
      simp [hi', hj']

private lemma valleySpin_diag_entry (a b : ℂ) (i : Fin 8) :
    (![a, b, b, a, a, b, b, a] : Fin 8 → ℂ) i =
      if (finHalfSumEquiv4 (valleySpinPermEquiv.symm i)).isLeft then a else b := by
  rw [← valleySpin_sign_symm_isLeft]
  fin_cases i <;> rfl

/-- Block-diagonal matrices in the permuted valley-plus-spin Chern basis commute with
`diag(a, b, b, a, a, b, b, a)`. -/
lemma valleySpin_diag_comm_of_blockDiag (a b : ℂ) (X₁₁ X₂₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    let X := valleySpinPermᴴ *
      (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
      valleySpinPerm
    X * Matrix.diagonal ![a, b, b, a, a, b, b, a] =
      Matrix.diagonal ![a, b, b, a, a, b, b, a] * X := by
  intro X
  have hX (i j : Fin 8) :
      X i j = Matrix.fromBlocks X₁₁ 0 0 X₂₂
        (finHalfSumEquiv4 (valleySpinPermEquiv.symm i))
        (finHalfSumEquiv4 (valleySpinPermEquiv.symm j)) := by
    simp [X, valleySpinPerm_conjTranspose_mul_left, mul_valleySpinPerm]
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hX i j,
    valleySpin_diag_entry, valleySpin_diag_entry]
  cases hi : finHalfSumEquiv4 (valleySpinPermEquiv.symm i) <;>
    cases hj : finHalfSumEquiv4 (valleySpinPermEquiv.symm j) <;> simp [mul_comm]

private lemma valleySpin_trace_diag_of_blockDiag (a b : ℂ) (X₁₁ X₂₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.diagonal ![a, b, b, a, a, b, b, a] *
      (valleySpinPermᴴ *
        (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
        valleySpinPerm - (1 / 2 : ℂ) • 1)).trace =
      a * (X₁₁.trace - 2) + b * (X₂₂.trace - 2) := by
  have hdiag (i : Fin 8) :
      (valleySpinPermᴴ *
        (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
        valleySpinPerm) i i =
        Matrix.fromBlocks X₁₁ 0 0 X₂₂
          (finHalfSumEquiv4 (valleySpinPermEquiv.symm i))
          (finHalfSumEquiv4 (valleySpinPermEquiv.symm i)) := by
    simp [valleySpinPerm_conjTranspose_mul_left, mul_valleySpinPerm]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, mul_one, hdiag, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp [valleySpinPermEquiv]
  ring

/-- Conjugation of a valley-plus-spin block-diagonal matrix by `valleySpinSymGroup U₁ U₂`. -/
lemma valleySpin_unitary_conj_blockDiag (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ)
    (D₁ D₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    valleySpinSymGroup U₁ U₂ *
        (valleySpinPermᴴ *
          (Matrix.fromBlocks D₁ 0 0 D₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
          valleySpinPerm) * (valleySpinSymGroup U₁ U₂)ᴴ =
      valleySpinPermᴴ *
        (Matrix.fromBlocks (U₁.1 * D₁ * U₁.1ᴴ) 0 0 (U₂.1 * D₂ * U₂.1ᴴ)).submatrix
          (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm := by
  have hsub_mul (A B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) :
      A.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
          B.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) =
        (A * B).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) :=
    Matrix.submatrix_mul_equiv A B (finHalfSumEquiv4) (finHalfSumEquiv4) (finHalfSumEquiv4)
  have hsub_ct (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) :
      (A.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4))ᴴ =
        Aᴴ.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) := by ext i j; simp
  let A := Matrix.fromBlocks U₁.1 0 0 U₂.1
  let B := Matrix.fromBlocks D₁ 0 0 D₂
  have hAB : A * B * Aᴴ = Matrix.fromBlocks (U₁.1 * D₁ * U₁.1ᴴ) 0 0 (U₂.1 * D₂ * U₂.1ᴴ) := by
    simp [A, B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  rw [valleySpinSymGroup_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hsub_ct]
  change valleySpinPermᴴ * A.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm *
      (valleySpinPermᴴ * B.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm) *
      (valleySpinPermᴴ * (Aᴴ.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
        valleySpinPerm)) = _
  calc valleySpinPermᴴ * A.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm *
        (valleySpinPermᴴ * B.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm) *
        (valleySpinPermᴴ * (Aᴴ.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
          valleySpinPerm))
      = valleySpinPermᴴ * (A.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
          ((valleySpinPerm * valleySpinPermᴴ) *
            B.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4)) *
          ((valleySpinPerm * valleySpinPermᴴ) *
            Aᴴ.submatrix (finHalfSumEquiv4) (finHalfSumEquiv4))) * valleySpinPerm := by
          simp only [Matrix.mul_assoc]
    _ = valleySpinPermᴴ * ((A * B * Aᴴ).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4)) *
          valleySpinPerm := by
          rw [valleySpinPerm_mul_conjTranspose, Matrix.one_mul, Matrix.one_mul, hsub_mul, hsub_mul]
    _ = _ := by rw [hAB]

/-- Explicit diagonal form of a valley-plus-spin block-diagonal diagonal matrix in the physical
basis. -/
lemma valleySpin_block_diagonal_eq (f g : Fin 4 → ℂ) :
    valleySpinPermᴴ *
        (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
          (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm =
      Matrix.diagonal ![f 0, g 0, g 1, f 1, f 2, g 2, g 3, f 3] := by
  rw [valleySpinPerm_conjTranspose_mul_left, mul_valleySpinPerm]
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  fin_cases i <;> fin_cases j <;> simp [valleySpinPermEquiv]

private def revFin4 : Fin 4 ≃ Fin 4 where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def revFin4Unitary : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨(1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix revFin4 id,
    by simpa [Matrix.unitaryGroup] using
      (Matrix.submatrix_equiv_mem_unitary (A := (1 : Matrix (Fin 4) (Fin 4) ℂ))
        (e₁ := revFin4) (e₂ := Equiv.refl (Fin 4))).mpr (one_mem _)⟩

private lemma revFin4_conj_diagonal (a b c d : ℂ) :
    revFin4Unitary.1 * Matrix.diagonal ![a, b, c, d] * revFin4Unitary.1ᴴ =
      Matrix.diagonal ![d, c, b, a] := by
  ext i j
  simp only [revFin4Unitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [revFin4]

section ValleySpinTheorem

variable {nkx nky : ℕ} [NeZero nkx] [NeZero nky]

/-- Classification of valleyful and spinful chiral TBG-2 Hartree-Fock ground states at
half-filling: under `GridAssumption` and the sharp non-degenerate grid condition `1 < nkx * nky`
(`¬(nkx = 1 ∧ nky = 1)`), the Hartree-Fock ground states are precisely the translation-invariant
states with constant diagonal block `U P₀ U†`, where `U ∈ U(4) × U(4)` (`valleySpinSymGroup U₁ U₂`)
and `P₀` is one of the five canonical diagonal generators `diag(1,0,0,1,1,0,0,1)`,
`diag(1,1,0,1,1,0,0,0)`, `diag(1,1,1,1,0,0,0,0)`, `diag(0,0,1,0,0,1,1,1)`, or
`diag(0,1,1,0,0,1,1,0)`. -/
theorem tbg2_valley_spin_ground_states (Z : TBG2ZeroMode)
    (V : CoulombPotential (tbgValleySpinBloch Z nkx nky).toFlatBandSystem)
    (hGrid : (tbgValleySpinBloch Z nkx nky).toFlatBandSystem.GridAssumption)
    (hnt : 1 < nkx * nky)
    (P : Matrix (ModeIndex 4 nkx nky) (ModeIndex 4 nkx nky) ℂ) :
    IsHFGroundState (tbgValleySpinBloch Z nkx nky).toFlatBandSystem V P ↔
      IsTranslationInvariant P ∧
        ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ) (P₀ : Matrix (Fin 8) (Fin 8) ℂ),
          (P₀ = Matrix.diagonal ![1, 0, 0, 1, 1, 0, 0, 1] ∨
           P₀ = Matrix.diagonal ![1, 1, 0, 1, 1, 0, 0, 0] ∨
           P₀ = Matrix.diagonal ![1, 1, 1, 1, 0, 0, 0, 0] ∨
           P₀ = Matrix.diagonal ![0, 0, 1, 0, 0, 1, 1, 1] ∨
           P₀ = Matrix.diagonal ![0, 1, 1, 0, 0, 1, 1, 0]) ∧
          ∀ k : KGrid nkx nky,
            block P k k = valleySpinSymGroup U₁ U₂ * P₀ * (valleySpinSymGroup U₁ U₂)ᴴ := by
  let S := (tbgValleySpinBloch Z nkx nky).toFlatBandSystem
  have hpair : ∀ k r, (tbgValleySpinBloch Z nkx nky).pairProduct k k r = Matrix.diagonal fun m ↦
      if (![true, false, false, true, true, false, false, true] : Fin 8 → Bool) m then
        sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)) := by
    intro k r; rw [tbgValleySpinBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
  have hff (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
      S.formFactorGrid k' q' = Matrix.diagonal fun m ↦
        if (![true, false, false, true, true, false, false, true] : Fin 8 → Bool) m then
          (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k' q' 0 0
        else (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k' q' 1 1 := by
    rw [show S.formFactorGrid k' q' = _ from tbgValleySpinBloch_formFactor_eq Z nkx nky k' q']
    congr 1; ext m; fin_cases m <;> rfl
  constructor
  · intro hP
    obtain ⟨htrans, kstar, hchern⟩ :=
      tbg_translation_invariant_and_chern_comm_of_nontrivial Z (tbgValleySpinBloch Z nkx nky)
        ![true, false, false, true, true, false, false, true] hpair hff hP hGrid hnt
    obtain ⟨P₁₁, P₂₂, hblk⟩ := valleySpin_blockDiag_of_chern (block P kstar kstar) hchern
    have hPstar_eq : block P kstar kstar =
        valleySpinPermᴴ *
          (Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix (finHalfSumEquiv4) (finHalfSumEquiv4) *
          valleySpinPerm := by rw [← hblk, valleySpinPerm_conj_invol]
    have hcomm_star (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
        block P kstar kstar * S.formFactorGrid k' q' =
          S.formFactorGrid k' q' * block P kstar kstar := by
      rw [hPstar_eq, show S.formFactorGrid k' q' = _ from
        tbgValleySpinBloch_formFactor_eq Z nkx nky k' q']
      exact valleySpin_diag_comm_of_blockDiag _ _ P₁₁ P₂₂
    have hconst : ∀ k : KGrid nkx nky, block P k k = block P kstar kstar :=
      block_diag_eq_of_comm_formFactor hP hGrid hcomm_star
    have hcond := (block_diag_const_isHFGroundState_iff S V htrans hconst).mp hP
    have hH_blk : (Matrix.fromBlocks P₁₁ 0 0 P₂₂).IsHermitian := by
      have hHstar : (valleySpinPerm * block P kstar kstar * valleySpinPermᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hcond.1.eq, Matrix.mul_assoc]
      rw [hblk] at hHstar
      ext a b; simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hHstar.eq ((finHalfSumEquiv4).symm a)) ((finHalfSumEquiv4).symm b)
    have hI_blk : Matrix.fromBlocks P₁₁ 0 0 P₂₂ * Matrix.fromBlocks P₁₁ 0 0 P₂₂ =
        Matrix.fromBlocks P₁₁ 0 0 P₂₂ := by
      have hIstar : (valleySpinPerm * block P kstar kstar * valleySpinPermᴴ) *
          (valleySpinPerm * block P kstar kstar * valleySpinPermᴴ) =
          valleySpinPerm * block P kstar kstar * valleySpinPermᴴ := by
        calc valleySpinPerm * block P kstar kstar * valleySpinPermᴴ *
              (valleySpinPerm * block P kstar kstar * valleySpinPermᴴ)
            = valleySpinPerm * (block P kstar kstar * ((valleySpinPermᴴ * valleySpinPerm) *
                block P kstar kstar)) * valleySpinPermᴴ := by simp only [Matrix.mul_assoc]
          _ = valleySpinPerm * block P kstar kstar * valleySpinPermᴴ := by
              rw [valleySpinPerm_conjTranspose_mul, Matrix.one_mul, hcond.2.1]
      rw [hblk] at hIstar
      rw [Matrix.submatrix_mul_equiv (Matrix.fromBlocks P₁₁ 0 0 P₂₂)
        (Matrix.fromBlocks P₁₁ 0 0 P₂₂) (finHalfSumEquiv4) (finHalfSumEquiv4)
        (finHalfSumEquiv4)] at hIstar
      ext a b; simpa using
        congrFun (congrFun hIstar ((finHalfSumEquiv4).symm a)) ((finHalfSumEquiv4).symm b)
    have hH1 : P₁₁.IsHermitian := by
      ext i j; simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hH_blk.eq (Sum.inl i)) (Sum.inl j)
    have hH2 : P₂₂.IsHermitian := by
      ext i j; simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hH_blk.eq (Sum.inr i)) (Sum.inr j)
    have hI1 : P₁₁ * P₁₁ = P₁₁ := by
      ext i j; simpa [Matrix.fromBlocks_multiply] using
        congrFun (congrFun hI_blk (Sum.inl i)) (Sum.inl j)
    have hI2 : P₂₂ * P₂₂ = P₂₂ := by
      ext i j; simpa [Matrix.fromBlocks_multiply] using
        congrFun (congrFun hI_blk (Sum.inr i)) (Sum.inr j)
    obtain ⟨r₁, U₁, hr₁, htr₁, hP1⟩ := exists_unitary_conj_diagonal_of_hermitian_idempotent hH1 hI1
    obtain ⟨r₂, U₂, hr₂, htr₂, hP2⟩ := exists_unitary_conj_diagonal_of_hermitian_idempotent hH2 hI2
    have hrsum : r₁ + r₂ = 4 := by
      have htr4 := hcond.2.2.1
      rw [hPstar_eq, Matrix.trace_mul_cycle, valleySpinPerm_mul_conjTranspose,
        Matrix.one_mul] at htr4
      have hsub : ((Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix (finHalfSumEquiv4)
          (finHalfSumEquiv4)).trace = P₁₁.trace + P₂₂.trace := by
        change ∑ i : Fin 8, _ = ∑ i : Fin 4, P₁₁ i i + ∑ i : Fin 4, P₂₂ i i
        rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
        simp; ring
      exact Nat.cast_injective (show ((r₁ + r₂ : ℕ) : ℂ) = ((4 : ℕ) : ℂ) by
        push_cast; rw [← htr₁, ← htr₂, ← hsub, htr4]; norm_num)
    refine ⟨htrans, ?_⟩
    have hstd (f g : Fin 4 → ℂ) (V₁ V₂ : Matrix.unitaryGroup (Fin 4) ℂ)
        (h1 : P₁₁ = V₁.1 * Matrix.diagonal f * V₁.1ᴴ)
        (h2 : P₂₂ = V₂.1 * Matrix.diagonal g * V₂.1ᴴ) :
        ∀ k, block P k k = valleySpinSymGroup V₁ V₂ *
          Matrix.diagonal ![f 0, g 0, g 1, f 1, f 2, g 2, g 3, f 3] *
          (valleySpinSymGroup V₁ V₂)ᴴ := fun k ↦ by
      rw [hconst k, hPstar_eq, h1, h2, ← valleySpin_block_diagonal_eq]
      exact (valleySpin_unitary_conj_blockDiag V₁ V₂ _ _).symm
    interval_cases r₁ <;> interval_cases r₂
    all_goals try omega
    · refine ⟨U₁, U₂, Matrix.diagonal ![0, 1, 1, 0, 0, 1, 1, 0], by tauto, ?_⟩
      simpa using hstd (fun i ↦ if i.val < 0 then 1 else 0) (fun i ↦ if i.val < 4 then 1 else 0)
        U₁ U₂ hP1 hP2
    · let V₁ : Matrix.unitaryGroup (Fin 4) ℂ := U₁ * revFin4Unitary
      let V₂ : Matrix.unitaryGroup (Fin 4) ℂ := U₂ * revFin4Unitary
      have h1' : P₁₁ = V₁.1 * Matrix.diagonal ![0, 0, 0, 1] * V₁.1ᴴ := by
        have hdiag1 : Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 1 then (1 : ℂ) else 0) =
            Matrix.diagonal ![1, 0, 0, 0] := by congr 1; ext i; fin_cases i <;> simp
        rw [hP1, hdiag1, ← revFin4_conj_diagonal 0 0 0 1]
        simp [V₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have h2' : P₂₂ = V₂.1 * Matrix.diagonal ![0, 1, 1, 1] * V₂.1ᴴ := by
        have hdiag2 : Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 3 then (1 : ℂ) else 0) =
            Matrix.diagonal ![1, 1, 1, 0] := by congr 1; ext i; fin_cases i <;> simp
        rw [hP2, hdiag2, ← revFin4_conj_diagonal 0 1 1 1]
        simp [V₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      refine ⟨V₁, V₂, Matrix.diagonal ![0, 0, 1, 0, 0, 1, 1, 1], by tauto, ?_⟩
      simpa using hstd ![0, 0, 0, 1] ![0, 1, 1, 1] V₁ V₂ h1' h2'
    · refine ⟨U₁, U₂, Matrix.diagonal ![1, 1, 1, 1, 0, 0, 0, 0], by tauto, ?_⟩
      simpa using hstd (fun i ↦ if i.val < 2 then 1 else 0) (fun i ↦ if i.val < 2 then 1 else 0)
        U₁ U₂ hP1 hP2
    · refine ⟨U₁, U₂, Matrix.diagonal ![1, 1, 0, 1, 1, 0, 0, 0], by tauto, ?_⟩
      simpa using hstd (fun i ↦ if i.val < 3 then 1 else 0) (fun i ↦ if i.val < 1 then 1 else 0)
        U₁ U₂ hP1 hP2
    · refine ⟨U₁, U₂, Matrix.diagonal ![1, 0, 0, 1, 1, 0, 0, 1], by tauto, ?_⟩
      simpa using hstd (fun i ↦ if i.val < 4 then 1 else 0) (fun i ↦ if i.val < 0 then 1 else 0)
        U₁ U₂ hP1 hP2
  · rintro ⟨htrans, U₁, U₂, P₀, hP₀_cases, hdiag⟩
    have hex_blk : ∃ f g : Fin 4 → ℂ, (∀ i, f i = 0 ∨ f i = 1) ∧ (∀ i, g i = 0 ∨ g i = 1) ∧
        (Matrix.diagonal f).trace + (Matrix.diagonal g).trace = 4 ∧
        P₀ = valleySpinPermᴴ *
          (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
            (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm := by
      rcases hP₀_cases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨![1, 1, 1, 1], ![0, 0, 0, 0], fun i ↦ by fin_cases i <;> simp,
          fun i ↦ by fin_cases i <;> simp,
          by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four],
          by simpa using (valleySpin_block_diagonal_eq ![1, 1, 1, 1] ![0, 0, 0, 0]).symm⟩
      · exact ⟨![1, 1, 1, 0], ![1, 0, 0, 0], fun i ↦ by fin_cases i <;> simp,
          fun i ↦ by fin_cases i <;> simp,
          by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four],
          by simpa using (valleySpin_block_diagonal_eq ![1, 1, 1, 0] ![1, 0, 0, 0]).symm⟩
      · exact ⟨![1, 1, 0, 0], ![1, 1, 0, 0], fun i ↦ by fin_cases i <;> simp,
          fun i ↦ by fin_cases i <;> simp,
          by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four],
          by simpa using (valleySpin_block_diagonal_eq ![1, 1, 0, 0] ![1, 1, 0, 0]).symm⟩
      · exact ⟨![0, 0, 0, 1], ![0, 1, 1, 1], fun i ↦ by fin_cases i <;> simp,
          fun i ↦ by fin_cases i <;> simp,
          by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four],
          by simpa using (valleySpin_block_diagonal_eq ![0, 0, 0, 1] ![0, 1, 1, 1]).symm⟩
      · exact ⟨![0, 0, 0, 0], ![1, 1, 1, 1], fun i ↦ by fin_cases i <;> simp,
          fun i ↦ by fin_cases i <;> simp,
          by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four],
          by simpa using (valleySpin_block_diagonal_eq ![0, 0, 0, 0] ![1, 1, 1, 1]).symm⟩
    obtain ⟨f, g, hf, hg, htrD, hP₀_eq⟩ := hex_blk
    let U := valleySpinSymGroup U₁ U₂
    have hU := valleySpinSymGroup_mem_unitary U₁ U₂
    have hU_rl : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
    rw [block_diag_const_isHFGroundState_iff S V htrans hdiag]
    have hP₀_diag : P₀ = Matrix.diagonal ![f 0, g 0, g 1, f 1, f 2, g 2, g 3, f 3] :=
      hP₀_eq.trans (valleySpin_block_diagonal_eq f g)
    have hdiag_01 (i : Fin 8) :
        (![f 0, g 0, g 1, f 1, f 2, g 2, g 3, f 3] : Fin 8 → ℂ) i = 0 ∨
        (![f 0, g 0, g 1, f 1, f 2, g 2, g 3, f 3] : Fin 8 → ℂ) i = 1 := by
      fin_cases i; exacts [hf 0, hg 0, hg 1, hf 1, hf 2, hg 2, hg 3, hf 3]
    have hP₀H : P₀.IsHermitian := by
      rw [hP₀_diag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; ext i; rcases hdiag_01 i with h | h <;> simp [h]
    have hP₀I : P₀ * P₀ = P₀ := by
      rw [hP₀_diag, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; rcases hdiag_01 i with h | h <;> simp [h]
    have hP₀tr : P₀.trace = ((4 : ℕ) : ℂ) := by
      rcases hP₀_cases with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_eight]
    have hrew : U * P₀ * Uᴴ = valleySpinPermᴴ *
        (Matrix.fromBlocks (U₁.1 * Matrix.diagonal f * U₁.1ᴴ) 0 0
          (U₂.1 * Matrix.diagonal g * U₂.1ᴴ)).submatrix
            (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm := by
      rw [hP₀_eq]; exact valleySpin_unitary_conj_blockDiag U₁ U₂ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP₀H.eq, Matrix.mul_assoc]
    · calc (U * P₀ * Uᴴ) * (U * P₀ * Uᴴ)
          = U * P₀ * (Uᴴ * U) * P₀ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (P₀ * P₀) * Uᴴ := by rw [hU_rl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * P₀ * Uᴴ := by rw [hP₀I]
    · rw [Matrix.trace_mul_cycle, hU_rl, Matrix.one_mul, hP₀tr]
    · intro G
      have htr_U1 : (U₁.1 * Matrix.diagonal f * U₁.1ᴴ).trace = (Matrix.diagonal f).trace := by
        rw [Matrix.trace_mul_cycle,
          show U₁.1ᴴ * U₁.1 = 1 from by simpa [Matrix.star_eq_conjTranspose] using U₁.2.1,
          Matrix.one_mul]
      have htr_U2 : (U₂.1 * Matrix.diagonal g * U₂.1ᴴ).trace = (Matrix.diagonal g).trace := by
        rw [Matrix.trace_mul_cycle,
          show U₂.1ᴴ * U₂.1 = 1 from by simpa [Matrix.star_eq_conjTranspose] using U₂.2.1,
          Matrix.one_mul]
      have hterm (k : KGrid nkx nky) :
          (S.formFactorGrid k (recipLift nkx nky G) * (U * P₀ * Uᴴ - (1 / 2 : ℂ) • 1)).trace =
            ((Matrix.diagonal f).trace - 2) *
              ((tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
                (recipLift nkx nky G) * Matrix.diagonal ![1, -1]).trace := by
        rw [show S.formFactorGrid k (recipLift nkx nky G) = _ from
            tbgValleySpinBloch_formFactor_eq Z nkx nky k (recipLift nkx nky G),
          hrew, valleySpin_trace_diag_of_blockDiag, htr_U1, htr_U2]
        have hsp : ((tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
            (recipLift nkx nky G) * Matrix.diagonal ![1, -1]).trace =
            (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
              (recipLift nkx nky G) 0 0 -
            (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
              (recipLift nkx nky G) 1 1 := by
          rw [Matrix.trace, Fin.sum_univ_two]
          simp only [Matrix.diag, Matrix.mul_diagonal, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, mul_neg]; ring
        rw [hsp]
        linear_combination ((tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
          (recipLift nkx nky G) 1 1) * htrD
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
        tbgSpinlessBloch_sum_rule, mul_zero]
    · intro k q'
      rw [hrew, show S.formFactorGrid k q' = _ from
        tbgValleySpinBloch_formFactor_eq Z nkx nky k q']
      exact valleySpin_diag_comm_of_blockDiag _ _ _ _

private lemma blockConst_mul_eq_one {M : ℕ} (A B : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
    (hAB : A * B = 1) :
    (Matrix.of fun a b : ModeIndex M nkx nky ↦ if a.mom = b.mom then A a.band b.band else 0) *
      (Matrix.of fun a b : ModeIndex M nkx nky ↦ if a.mom = b.mom then B a.band b.band else 0) =
      1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.of_apply]
  let e : ModeIndex M nkx nky ≃ Fin (2 * M) × KGrid nkx nky :=
    ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ j : ModeIndex M nkx nky,
      (if a.mom = j.mom then A a.band j.band else 0) *
        (if j.mom = b.mom then B j.band b.band else 0)) =
      ∑ p : Fin (2 * M) × KGrid nkx nky,
        (if a.mom = p.2 then A a.band p.1 else 0) *
          (if p.2 = b.mom then B p.1 b.band else 0) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type_right, Finset.sum_eq_single a.mom]
  · by_cases hm : a.mom = b.mom
    · have hmul := congrFun (congrFun hAB a.band) b.band
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      simp only [hm, ↓reduceIte, ModeIndex.ext_iff, and_true]; exact hmul
    · have hne : a ≠ b := fun h ↦ hm (congrArg ModeIndex.mom h)
      simp [hm, hne]
  · intro k _ hk; exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hk]
  · simp

/-- The hidden `U(4) × U(4)` group acts on valley-plus-spin TBG-2 Hartree-Fock ground states by
blockwise unitary conjugation. -/
theorem valleySpinSymGroup_preserves_isHFGroundState (Z : TBG2ZeroMode)
    (V : CoulombPotential (tbgValleySpinBloch Z nkx nky).toFlatBandSystem)
    (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ)
    {P : Matrix (ModeIndex 4 nkx nky) (ModeIndex 4 nkx nky) ℂ}
    (hP : IsHFGroundState (tbgValleySpinBloch Z nkx nky).toFlatBandSystem V P) :
    let U : Matrix (ModeIndex 4 nkx nky) (ModeIndex 4 nkx nky) ℂ :=
      Matrix.of fun a b ↦ if a.mom = b.mom then valleySpinSymGroup U₁ U₂ a.band b.band else 0
    IsHFGroundState (tbgValleySpinBloch Z nkx nky).toFlatBandSystem V (U * P * Uᴴ) := by
  intro U
  let S := (tbgValleySpinBloch Z nkx nky).toFlatBandSystem
  have hUm := valleySpinSymGroup_mem_unitary U₁ U₂
  have hU_lr : valleySpinSymGroup U₁ U₂ * (valleySpinSymGroup U₁ U₂)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hUm.2
  have hU_rl : (valleySpinSymGroup U₁ U₂)ᴴ * valleySpinSymGroup U₁ U₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hUm.1
  have hU_ct : Uᴴ = Matrix.of fun a b : ModeIndex 4 nkx nky ↦
      if a.mom = b.mom then (valleySpinSymGroup U₁ U₂)ᴴ a.band b.band else 0 := by
    ext a b; by_cases hm : a.mom = b.mom <;> simp [U, Matrix.conjTranspose_apply, hm, eq_comm]
  have hU_full_lr : U * Uᴴ = 1 := by rw [hU_ct]; exact blockConst_mul_eq_one _ _ hU_lr
  have hU_full_rl : Uᴴ * U = 1 := by rw [hU_ct]; exact blockConst_mul_eq_one _ _ hU_rl
  have hU_comm_sf (q' : ℤ × ℤ) : U * shiftedFormFactor S q' = shiftedFormFactor S q' * U := by
    apply block_ext; intro k k'
    have hblk_U (k₁ k₂ : KGrid nkx nky) :
        block U k₁ k₂ = if k₁ = k₂ then valleySpinSymGroup U₁ U₂ else 0 := by
      ext m n; by_cases hk : k₁ = k₂ <;> simp [U, block_apply, hk]
    rw [block_mul_shiftedFormFactor, block_shiftedFormFactor_mul, hblk_U, hblk_U]
    by_cases hk : k = k' - toKGrid nkx nky q'
    · subst hk; simp only [sub_add_cancel, ↓reduceIte]
      rw [show S.formFactorGrid (k' - toKGrid nkx nky q') q' = _ from
        tbgValleySpinBloch_formFactor_eq Z nkx nky _ q']
      exact valleySpin_diag_comm_of_blockDiag _ _ U₁.1 U₂.1
    · have hk2 : k + toKGrid nkx nky q' ≠ k' := fun h ↦ hk (eq_sub_of_add_eq h)
      simp [hk, hk2]
  rcases (isHFGroundState_iff_trace_and_comm S V P).mp hP with ⟨hH, hI, htr, hQ, hcomm⟩
  rw [isHFGroundState_iff_trace_and_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  · calc (U * P * Uᴴ) * (U * P * Uᴴ)
        = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by rw [hU_full_rl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hI]
  · rw [Matrix.trace_mul_cycle, hU_full_rl, Matrix.one_mul, htr]
  · intro q'
    have hQeq : shiftedOneRDM (U * P * Uᴴ) = U * shiftedOneRDM P * Uᴴ := by
      rw [shiftedOneRDM_def, shiftedOneRDM_def, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_full_lr]
    rw [hQeq, ← Matrix.mul_assoc (shiftedFormFactor S q'),
      Matrix.trace_mul_cycle (shiftedFormFactor S q') (U * shiftedOneRDM P) Uᴴ,
      show Uᴴ * shiftedFormFactor S q' * (U * shiftedOneRDM P) =
          (Uᴴ * shiftedFormFactor S q' * U) * shiftedOneRDM P by simp only [Matrix.mul_assoc],
      show Uᴴ * shiftedFormFactor S q' * U = shiftedFormFactor S q' from by
        rw [Matrix.mul_assoc, ← hU_comm_sf q', ← Matrix.mul_assoc, hU_full_rl, Matrix.one_mul]]
    exact hQ q'
  · intro q'
    have h1 : (U * P * Uᴴ) * shiftedFormFactor S q' = U * (P * shiftedFormFactor S q') * Uᴴ := by
      calc U * P * Uᴴ * shiftedFormFactor S q'
          = U * P * (Uᴴ * shiftedFormFactor S q' * U) * Uᴴ := by
            simp only [Matrix.mul_assoc, hU_full_lr, Matrix.mul_one]
        _ = U * (P * shiftedFormFactor S q') * Uᴴ := by
            rw [Matrix.mul_assoc Uᴴ, ← hU_comm_sf q', ← Matrix.mul_assoc Uᴴ, hU_full_rl,
              Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have h2 : shiftedFormFactor S q' * (U * P * Uᴴ) = U * (shiftedFormFactor S q' * P) * Uᴴ := by
      calc shiftedFormFactor S q' * (U * P * Uᴴ)
          = (shiftedFormFactor S q' * U) * P * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = (U * shiftedFormFactor S q') * P * Uᴴ := by rw [hU_comm_sf q']
        _ = U * (shiftedFormFactor S q' * P) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hcomm q', Matrix.mul_zero, Matrix.zero_mul]

end ValleySpinTheorem

end ValleySpinTBG2

end Papers.arxiv_2403_19890
