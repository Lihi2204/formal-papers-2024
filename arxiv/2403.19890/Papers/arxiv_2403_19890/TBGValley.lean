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

public import Papers.arxiv_2403_19890.TBGManifold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valleyful Chiral TBG-2 Ground State Manifold and Hidden Symmetry

This module formalizes the valleyful, spinless chiral TBG-2 ground-state classification
(Theorem 2, `thm:tbg-2-valley`) and the three properties of the hidden `U(2) × U(2)` symmetry
group documented in Remark 2 of `arXiv:2403.19890v1`.

## Main declarations

- `Papers.arxiv_2403_19890.valleyPermEquiv`, `Papers.arxiv_2403_19890.valleyPerm`,
  `Papers.arxiv_2403_19890.valleySymGroup`,
  `Papers.arxiv_2403_19890.valleySymGroup_mem_unitary`:
  permutation matrix `Π` and hidden `U(2) × U(2)` unitary representation.
- `Papers.arxiv_2403_19890.chernOpValley`, `Papers.arxiv_2403_19890.comm_chernOpValley_iff`:
  Remark 2(1) characterization of commutativity with `σ_z τ_z`.
- `Papers.arxiv_2403_19890.tbg2_valley_ground_states`: Theorem 2 (`thm:tbg-2-valley`).
- `Papers.arxiv_2403_19890.valleySymGroup_preserves_isHFGroundState`: Remark 2(2).
- `Papers.arxiv_2403_19890.valley_qh_orbit_pos`, `Papers.arxiv_2403_19890.valley_qh_orbit_neg`,
  `Papers.arxiv_2403_19890.valley_ivc_orbit_nontrivial`: Remark 2(3).

## Source correspondence

Formalizes Section 5.2 (`thm:tbg-2-valley` and Remark 2) of `arXiv:2403.19890v1`.
-/

public section

open QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

local notation "sqNormC(" v ")" => ((‖v‖ ^ 2 : ℝ) : ℂ)

section ValleyTBG2

/-- Permutation bijection on `Fin 4` grouping Chern `+` indices `{0, 3}` before `{1, 2}`. -/
def valleyPermEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `4 × 4` involutive permutation matrix `Π` swapping indices `1 ↔ 3`. -/
def valleyPerm : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix valleyPermEquiv id

lemma valleyPerm_def :
    valleyPerm = (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix valleyPermEquiv id := by rfl

lemma valleyPerm_apply (i j : Fin 4) :
    valleyPerm i j = if valleyPermEquiv i = j then 1 else 0 := by
  simp [valleyPerm, Matrix.one_apply]

lemma valleyPermEquiv_invol (i : Fin 4) : valleyPermEquiv (valleyPermEquiv i) = i :=
  valleyPermEquiv.left_inv i

lemma valleyPerm_mul_left (M : Matrix (Fin 4) (Fin 4) ℂ) :
    valleyPerm * M = M.submatrix valleyPermEquiv id := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleyPermEquiv i)]
  · simp [valleyPerm_apply]
  · intro x _ hx; simp [valleyPerm_apply, Ne.symm hx]
  · simp

lemma mul_valleyPerm (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M * valleyPerm = M.submatrix id valleyPermEquiv := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (valleyPermEquiv j)]
  · simp [valleyPerm_apply, valleyPermEquiv_invol]
  · intro x _ hx
    have hne : valleyPermEquiv x ≠ j := fun h ↦ hx (by
      have := congrArg valleyPermEquiv h
      rwa [valleyPermEquiv_invol] at this)
    simp [valleyPerm_apply, hne]
  · simp

@[simp]
lemma valleyPerm_conjTranspose : valleyPermᴴ = valleyPerm := by
  ext i j
  rw [Matrix.conjTranspose_apply, valleyPerm_apply, valleyPerm_apply]
  fin_cases i <;> fin_cases j <;> simp [valleyPermEquiv]

@[simp]
lemma valleyPerm_mul_self : valleyPerm * valleyPerm = 1 := by
  rw [valleyPerm_mul_left]; ext i j
  rw [Matrix.submatrix_apply, id_eq, valleyPerm_apply, Matrix.one_apply, valleyPermEquiv_invol]

private lemma valleyPerm_conj_invol (X : Matrix (Fin 4) (Fin 4) ℂ) :
    valleyPerm * (valleyPerm * X * valleyPerm) * valleyPerm = X := by
  calc valleyPerm * (valleyPerm * X * valleyPerm) * valleyPerm
      = (valleyPerm * valleyPerm) * X * (valleyPerm * valleyPerm) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [valleyPerm_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Hidden `U(2) × U(2)` symmetry representation in the physical valley basis:
`Π * blockDiag(U₁, U₂) * Π`. -/
def valleySymGroup (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  valleyPerm * (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
    valleyPerm

lemma valleySymGroup_def (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    valleySymGroup U₁ U₂ =
      valleyPerm *
        (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
        valleyPerm := by rfl

/-- Every element of `valleySymGroup` is a `4 × 4` unitary matrix. -/
theorem valleySymGroup_mem_unitary (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    valleySymGroup U₁ U₂ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hPi : valleyPerm ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, valleyPerm_conjTranspose,
      valleyPerm_mul_self]; exact ⟨rfl, rfl⟩
  have hblk : (Matrix.fromBlocks U₁.1 0 0 U₂.1).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) ∈
      unitary (Matrix (Fin 4) (Fin 4) ℂ) :=
    Matrix.submatrix_equiv_mem_unitary.mpr (fromBlocks_mem_unitary U₁ U₂)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPi hblk) hPi

/-- The valley Chern number operator `σ_z τ_z = diag(1, -1, -1, 1)`. -/
def chernOpValley : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, -1, -1, 1]

lemma chernOpValley_def : chernOpValley = Matrix.diagonal ![1, -1, -1, 1] := by rfl

lemma valleyPerm_conj_diagonal4 (a b : ℂ) :
    valleyPerm * Matrix.diagonal ![a, b, b, a] * valleyPerm = Matrix.diagonal ![a, a, b, b] := by
  rw [valleyPerm_mul_left, mul_valleyPerm]
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  fin_cases i <;> fin_cases j <;> simp [valleyPermEquiv]

/-- Commutation with the valley Chern operator `[σ_z τ_z, X] = 0` holds iff `Π X Π` is
block-diagonal in the `2 + 2` Chern basis. -/
theorem comm_chernOpValley_iff (X : Matrix (Fin 4) (Fin 4) ℂ) :
    chernOpValley * X - X * chernOpValley = 0 ↔
      ∃ X₁₁ X₂₂ : Matrix (Fin 2) (Fin 2) ℂ,
        valleyPerm * X * valleyPerm =
          (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) := by
  constructor
  · intro hcomm
    let Y := valleyPerm * X * valleyPerm
    have hYcomm : Matrix.diagonal (![1, 1, -1, -1] : Fin 4 → ℂ) * Y =
        Y * Matrix.diagonal (![1, 1, -1, -1] : Fin 4 → ℂ) := by
      have h1 : chernOpValley * X = X * chernOpValley := sub_eq_zero.mp hcomm
      have hD : valleyPerm * chernOpValley * valleyPerm = Matrix.diagonal ![1, 1, -1, -1] :=
        valleyPerm_conj_diagonal4 1 (-1)
      rw [← hD]
      calc valleyPerm * chernOpValley * valleyPerm * Y
          = valleyPerm * chernOpValley * (valleyPerm * valleyPerm) * X * valleyPerm := by
            simp only [Y, Matrix.mul_assoc]
        _ = valleyPerm * (chernOpValley * X) * valleyPerm := by
            rw [valleyPerm_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = valleyPerm * (X * chernOpValley) * valleyPerm := by rw [h1]
        _ = valleyPerm * X * (valleyPerm * valleyPerm) * chernOpValley * valleyPerm := by
            rw [valleyPerm_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Y * (valleyPerm * chernOpValley * valleyPerm) := by simp only [Y, Matrix.mul_assoc]
    refine ⟨Matrix.of fun i j ↦ Y ((finHalfSumEquiv2).symm (Sum.inl i))
        ((finHalfSumEquiv2).symm (Sum.inl j)),
      Matrix.of fun i j ↦ Y ((finHalfSumEquiv2).symm (Sum.inr i))
        ((finHalfSumEquiv2).symm (Sum.inr j)), ?_⟩
    have hds (x : Fin 4) :
        (![1, 1, -1, -1] : Fin 4 → ℂ) x = if (finHalfSumEquiv2 x).isLeft then 1 else -1 := by
      fin_cases x <;> simp
    ext i j
    have hij := congrFun (congrFun hYcomm i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hds i, hds j] at hij
    change Y i j = _
    rw [Matrix.submatrix_apply]
    cases hi : finHalfSumEquiv2 i with
    | inl a =>
      cases hj : finHalfSumEquiv2 j with
      | inl b =>
        have hi' : finHalfSumEquiv2.symm (Sum.inl a) = i := by rw [← hi, Equiv.symm_apply_apply]
        have hj' : finHalfSumEquiv2.symm (Sum.inl b) = j := by rw [← hj, Equiv.symm_apply_apply]
        simp [hi', hj']
      | inr b =>
        rw [hi, hj] at hij
        have heq : Y i j = -Y i j := by
          simpa only [Sum.isLeft_inl, ↓reduceIte, one_mul, Sum.isLeft_inr, Bool.false_eq_true,
            mul_neg, mul_one] using hij
        have hY0 : Y i j = 0 := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          calc (2 : ℂ) * Y i j = Y i j + Y i j := two_mul _
            _ = (-Y i j) + Y i j := by rw [← heq]
            _ = 0 := neg_add_cancel _
            _ = 2 * 0 := by rw [mul_zero]
        simp [hY0]
    | inr a =>
      cases hj : finHalfSumEquiv2 j with
      | inl b =>
        rw [hi, hj] at hij
        have heq : -Y i j = Y i j := by
          simpa only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
            Sum.isLeft_inl, mul_one] using hij
        have hY0 : Y i j = 0 := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          calc (2 : ℂ) * Y i j = Y i j + Y i j := two_mul _
            _ = (-Y i j) + Y i j := by rw [heq]
            _ = 0 := neg_add_cancel _
            _ = 2 * 0 := by rw [mul_zero]
        simp [hY0]
      | inr b =>
        have hi' : finHalfSumEquiv2.symm (Sum.inr a) = i := by rw [← hi, Equiv.symm_apply_apply]
        have hj' : finHalfSumEquiv2.symm (Sum.inr b) = j := by rw [← hj, Equiv.symm_apply_apply]
        simp [hi', hj']
  · rintro ⟨X₁₁, X₂₂, hY⟩
    have hX : X = valleyPerm *
        (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
          valleyPerm := by rw [← hY, valleyPerm_conj_invol]
    rw [hX, sub_eq_zero, chernOpValley_def]
    ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, valleyPerm_mul_left, mul_valleyPerm,
      Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq]
    fin_cases i <;> fin_cases j <;> simp [valleyPermEquiv]

/-- Block-diagonal matrices in the permuted valley basis commute with `diag(a, b, b, a)`. -/
lemma valley_diag_comm_of_blockDiag (a b : ℂ) (X₁₁ X₂₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    let X := valleyPerm *
      (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
      valleyPerm
    X * Matrix.diagonal ![a, b, b, a] = Matrix.diagonal ![a, b, b, a] * X := by
  intro X; ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [X]
  rw [valleyPerm_mul_left, mul_valleyPerm, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, id_eq]
  fin_cases i <;> fin_cases j <;> simp [valleyPermEquiv, mul_comm]

private lemma valley_trace_diag_of_blockDiag (a b : ℂ) (X₁₁ X₂₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.diagonal ![a, b, b, a] *
      (valleyPerm *
        (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
        valleyPerm - (1 / 2 : ℂ) • 1)).trace =
      a * (X₁₁.trace - 1) + b * (X₂₂.trace - 1) := by
  rw [valleyPerm_mul_left, mul_valleyPerm]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, mul_one, Matrix.submatrix_apply, Fin.sum_univ_four,
    Fin.sum_univ_two, id_eq]
  simp [valleyPermEquiv]
  ring

/-- Conjugation of a valley block-diagonal matrix by `valleySymGroup U₁ U₂`. -/
lemma valley_unitary_conj_blockDiag (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (D₁ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    valleySymGroup U₁ U₂ *
        (valleyPerm *
          (Matrix.fromBlocks D₁ 0 0 D₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
          valleyPerm) * (valleySymGroup U₁ U₂)ᴴ =
      valleyPerm *
        (Matrix.fromBlocks (U₁.1 * D₁ * U₁.1ᴴ) 0 0 (U₂.1 * D₂ * U₂.1ᴴ)).submatrix
          (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm := by
  have hsub_mul (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
      A.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
          B.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) =
        (A * B).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) :=
    Matrix.submatrix_mul_equiv A B (finHalfSumEquiv2) (finHalfSumEquiv2) (finHalfSumEquiv2)
  have hsub_ct (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
      (A.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2))ᴴ =
        Aᴴ.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) := by ext i j; simp
  let A := Matrix.fromBlocks U₁.1 0 0 U₂.1
  let B := Matrix.fromBlocks D₁ 0 0 D₂
  have hAB : A * B * Aᴴ = Matrix.fromBlocks (U₁.1 * D₁ * U₁.1ᴴ) 0 0 (U₂.1 * D₂ * U₂.1ᴴ) := by
    simp [A, B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  rw [valleySymGroup_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    valleyPerm_conjTranspose, hsub_ct]
  change valleyPerm * A.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm *
      (valleyPerm * B.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm) *
      (valleyPerm * (Aᴴ.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm)) = _
  calc valleyPerm * A.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm *
        (valleyPerm * B.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm) *
        (valleyPerm * (Aᴴ.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm))
      = valleyPerm * (A.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
          ((valleyPerm * valleyPerm) * B.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2)) *
          ((valleyPerm * valleyPerm) * Aᴴ.submatrix (finHalfSumEquiv2) (finHalfSumEquiv2))) *
          valleyPerm := by simp only [Matrix.mul_assoc]
    _ = valleyPerm * ((A * B * Aᴴ).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2)) *
          valleyPerm := by
        rw [valleyPerm_mul_self, Matrix.one_mul, Matrix.one_mul, hsub_mul, hsub_mul]
    _ = _ := by rw [hAB]

/-- Explicit diagonal form of a valley block-diagonal diagonal matrix in the physical basis. -/
lemma valley_block_diagonal_eq (f g : Fin 2 → ℂ) :
    valleyPerm *
        (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
          (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm =
      Matrix.diagonal ![f 0, g 1, g 0, f 1] := by
  rw [valleyPerm_mul_left, mul_valleyPerm]
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  fin_cases i <;> fin_cases j <;> simp [valleyPermEquiv]

private def swapFin2Unitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma swapFin2_conj_diag (a b : ℂ) :
    swapFin2Unitary.1 * Matrix.diagonal (![a, b] : Fin 2 → ℂ) * swapFin2Unitary.1ᴴ =
      Matrix.diagonal ![b, a] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [swapFin2Unitary, Matrix.conjTranspose_apply]

section ValleyTheorem

variable {nkx nky : ℕ} [NeZero nkx] [NeZero nky]

/-- Classification of valleyful, spinless chiral TBG-2 Hartree-Fock ground states at half-filling:
under `GridAssumption` and the sharp non-degenerate grid condition `1 < nkx * nky`
(`¬(nkx = 1 ∧ nky = 1)`), the Hartree-Fock ground states are precisely the translation-invariant
states with constant diagonal block `U P₀ U†`, where `U ∈ U(2) × U(2)` (`valleySymGroup U₁ U₂`)
and `P₀ ∈ {diag(1,0,0,1), diag(1,1,0,0), diag(0,1,1,0)}`. -/
theorem tbg2_valley_ground_states (Z : TBG2ZeroMode)
    (V : CoulombPotential (tbgValleyBloch Z nkx nky).toFlatBandSystem)
    (hGrid : (tbgValleyBloch Z nkx nky).toFlatBandSystem.GridAssumption)
    (hnt : 1 < nkx * nky)
    (P : Matrix (ModeIndex 2 nkx nky) (ModeIndex 2 nkx nky) ℂ) :
    IsHFGroundState (tbgValleyBloch Z nkx nky).toFlatBandSystem V P ↔
      IsTranslationInvariant P ∧
        ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (P₀ : Matrix (Fin 4) (Fin 4) ℂ),
          (P₀ = Matrix.diagonal ![1, 0, 0, 1] ∨
           P₀ = Matrix.diagonal ![1, 1, 0, 0] ∨
           P₀ = Matrix.diagonal ![0, 1, 1, 0]) ∧
          ∀ k : KGrid nkx nky,
            block P k k = valleySymGroup U₁ U₂ * P₀ * (valleySymGroup U₁ U₂)ᴴ := by
  let S := (tbgValleyBloch Z nkx nky).toFlatBandSystem
  have hpair : ∀ k r, (tbgValleyBloch Z nkx nky).pairProduct k k r = Matrix.diagonal fun m ↦
      if (![true, false, false, true] : Fin 4 → Bool) m then sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)) := by
    intro k r; rw [tbgValleyBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
  have hff (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
      S.formFactorGrid k' q' = Matrix.diagonal fun m ↦
        if (![true, false, false, true] : Fin 4 → Bool) m then
          (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k' q' 0 0
        else (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k' q' 1 1 := by
    rw [show S.formFactorGrid k' q' = _ from tbgValleyBloch_formFactor_eq Z nkx nky k' q']
    congr 1; ext m; fin_cases m <;> rfl
  constructor
  · intro hP
    obtain ⟨htrans, kstar, hchern⟩ :=
      tbg_translation_invariant_and_chern_comm_of_nontrivial Z (tbgValleyBloch Z nkx nky)
        ![true, false, false, true] hpair hff hP hGrid hnt
    have hcomm_chern : chernOpValley * block P kstar kstar -
        block P kstar kstar * chernOpValley = 0 := by
      ext m n
      by_cases hs : (![true, false, false, true] : Fin 4 → Bool) m =
          (![true, false, false, true] : Fin 4 → Bool) n
      · fin_cases m <;> fin_cases n <;> simp [chernOpValley, Matrix.mul_diagonal,
          Matrix.diagonal_mul] at hs ⊢
      · rw [Matrix.sub_apply, Matrix.zero_apply, chernOpValley_def, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hchern m n hs, mul_zero, zero_mul, sub_self]
    obtain ⟨P₁₁, P₂₂, hblk⟩ := (comm_chernOpValley_iff (block P kstar kstar)).mp hcomm_chern
    have hPstar_eq : block P kstar kstar =
        valleyPerm *
          (Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
          valleyPerm := by rw [← hblk, valleyPerm_conj_invol]
    have hcomm_star (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
        block P kstar kstar * S.formFactorGrid k' q' =
          S.formFactorGrid k' q' * block P kstar kstar := by
      rw [hPstar_eq, show S.formFactorGrid k' q' = _ from
        tbgValleyBloch_formFactor_eq Z nkx nky k' q']
      exact valley_diag_comm_of_blockDiag _ _ P₁₁ P₂₂
    have hconst : ∀ k : KGrid nkx nky, block P k k = block P kstar kstar :=
      block_diag_eq_of_comm_formFactor hP hGrid hcomm_star
    have hcond := (block_diag_const_isHFGroundState_iff S V htrans hconst).mp hP
    have hH_blk : (Matrix.fromBlocks P₁₁ 0 0 P₂₂).IsHermitian := by
      have hHstar : (valleyPerm * block P kstar kstar * valleyPerm).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          valleyPerm_conjTranspose, hcond.1.eq, Matrix.mul_assoc]
      rw [hblk] at hHstar
      ext a b
      have h := congrFun (congrFun hHstar.eq ((finHalfSumEquiv2).symm a))
        ((finHalfSumEquiv2).symm b)
      simpa [Matrix.conjTranspose_apply] using h
    have hI_blk : Matrix.fromBlocks P₁₁ 0 0 P₂₂ * Matrix.fromBlocks P₁₁ 0 0 P₂₂ =
        Matrix.fromBlocks P₁₁ 0 0 P₂₂ := by
      have hIstar : (valleyPerm * block P kstar kstar * valleyPerm) *
          (valleyPerm * block P kstar kstar * valleyPerm) =
          valleyPerm * block P kstar kstar * valleyPerm := by
        calc valleyPerm * block P kstar kstar * valleyPerm *
              (valleyPerm * block P kstar kstar * valleyPerm)
            = valleyPerm * (block P kstar kstar * ((valleyPerm * valleyPerm) *
                block P kstar kstar)) * valleyPerm := by simp only [Matrix.mul_assoc]
          _ = valleyPerm * block P kstar kstar * valleyPerm := by
              rw [valleyPerm_mul_self, Matrix.one_mul, hcond.2.1]
      rw [hblk] at hIstar
      rw [Matrix.submatrix_mul_equiv (Matrix.fromBlocks P₁₁ 0 0 P₂₂)
        (Matrix.fromBlocks P₁₁ 0 0 P₂₂) (finHalfSumEquiv2) (finHalfSumEquiv2)
        (finHalfSumEquiv2)] at hIstar
      ext a b
      have h := congrFun (congrFun hIstar ((finHalfSumEquiv2).symm a)) ((finHalfSumEquiv2).symm b)
      simpa using h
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
    have hrsum : r₁ + r₂ = 2 := by
      have htr2 := hcond.2.2.1
      rw [hPstar_eq, Matrix.trace_mul_cycle, valleyPerm_mul_self, Matrix.one_mul] at htr2
      have hsub : ((Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix (finHalfSumEquiv2)
          (finHalfSumEquiv2)).trace = P₁₁.trace + P₂₂.trace := by
        change ∑ i : Fin 4, _ = ∑ i : Fin 2, P₁₁ i i + ∑ i : Fin 2, P₂₂ i i
        rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp; ring
      exact Nat.cast_injective (show ((r₁ + r₂ : ℕ) : ℂ) = ((2 : ℕ) : ℂ) by
        push_cast; rw [← htr₁, ← htr₂, ← hsub, htr2]; norm_num)
    refine ⟨htrans, ?_⟩
    interval_cases r₁ <;> interval_cases r₂
    all_goals try omega
    · have hD1 : Matrix.diagonal (fun i : Fin 2 ↦ if i.val < 0 then (1 : ℂ) else 0) =
          Matrix.diagonal ![0, 0] := by congr 1; ext i; fin_cases i <;> rfl
      have hD2 : Matrix.diagonal (fun i : Fin 2 ↦ if i.val < 2 then (1 : ℂ) else 0) =
          Matrix.diagonal ![1, 1] := by congr 1; ext i; fin_cases i <;> rfl
      have hrep : Matrix.diagonal (![0, 1, 1, 0] : Fin 4 → ℂ) =
          valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![0, 0]) 0 0
            (Matrix.diagonal ![1, 1])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
            valleyPerm := by simpa using (valley_block_diagonal_eq ![0, 0] ![1, 1]).symm
      refine ⟨U₁, U₂, Matrix.diagonal ![0, 1, 1, 0], Or.inr (Or.inr rfl), fun k ↦ ?_⟩
      rw [hconst k, hPstar_eq, hP1, hP2, hD1, hD2, hrep]
      exact (valley_unitary_conj_blockDiag U₁ U₂ _ _).symm
    · have hD1 : Matrix.diagonal (fun i : Fin 2 ↦ if i.val < 1 then (1 : ℂ) else 0) =
          Matrix.diagonal ![1, 0] := by congr 1; ext i; fin_cases i <;> rfl
      let V₂ : Matrix.unitaryGroup (Fin 2) ℂ := U₂ * swapFin2Unitary
      have hP2' : P₂₂ = V₂.1 * Matrix.diagonal ![0, 1] * V₂.1ᴴ := by
        rw [hP2, hD1, ← swapFin2_conj_diag 0 1]
        simp [V₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have h1100 : Matrix.diagonal (![1, 1, 0, 0] : Fin 4 → ℂ) =
          valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![1, 0]) 0 0
            (Matrix.diagonal ![0, 1])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
            valleyPerm := by simpa using (valley_block_diagonal_eq ![1, 0] ![0, 1]).symm
      refine ⟨U₁, V₂, Matrix.diagonal ![1, 1, 0, 0], Or.inr (Or.inl rfl), fun k ↦ ?_⟩
      rw [hconst k, hPstar_eq, hP1, hD1, hP2', h1100]
      exact (valley_unitary_conj_blockDiag U₁ V₂ _ _).symm
    · have hD1 : Matrix.diagonal (fun i : Fin 2 ↦ if i.val < 2 then (1 : ℂ) else 0) =
          Matrix.diagonal ![1, 1] := by congr 1; ext i; fin_cases i <;> rfl
      have hD2 : Matrix.diagonal (fun i : Fin 2 ↦ if i.val < 0 then (1 : ℂ) else 0) =
          Matrix.diagonal ![0, 0] := by congr 1; ext i; fin_cases i <;> rfl
      have hrep : Matrix.diagonal (![1, 0, 0, 1] : Fin 4 → ℂ) =
          valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![1, 1]) 0 0
            (Matrix.diagonal ![0, 0])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
            valleyPerm := by simpa using (valley_block_diagonal_eq ![1, 1] ![0, 0]).symm
      refine ⟨U₁, U₂, Matrix.diagonal ![1, 0, 0, 1], Or.inl rfl, fun k ↦ ?_⟩
      rw [hconst k, hPstar_eq, hP1, hP2, hD1, hD2, hrep]
      exact (valley_unitary_conj_blockDiag U₁ U₂ _ _).symm
  · rintro ⟨htrans, U₁, U₂, P₀, hP₀_cases, hdiag⟩
    have hex_blk : ∃ f g : Fin 2 → ℂ, (Matrix.diagonal f).trace + (Matrix.diagonal g).trace = 2 ∧
        P₀ = valleyPerm *
          (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
            (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm := by
      rcases hP₀_cases with rfl | rfl | rfl
      · exact ⟨![1, 1], ![0, 0], by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two],
          by simpa using (valley_block_diagonal_eq ![1, 1] ![0, 0]).symm⟩
      · exact ⟨![1, 0], ![0, 1], by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two],
          by simpa using (valley_block_diagonal_eq ![1, 0] ![0, 1]).symm⟩
      · exact ⟨![0, 0], ![1, 1], by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two],
          by simpa using (valley_block_diagonal_eq ![0, 0] ![1, 1]).symm⟩
    obtain ⟨f, g, htrD, hP₀_eq⟩ := hex_blk
    let U := valleySymGroup U₁ U₂
    have hU := valleySymGroup_mem_unitary U₁ U₂
    have hU_rl : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
    rw [block_diag_const_isHFGroundState_iff S V htrans hdiag]
    have hP₀H : P₀.IsHermitian := by
      rcases hP₀_cases with rfl | rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hP₀I : P₀ * P₀ = P₀ := by
      rcases hP₀_cases with rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four])
    have hP₀tr : P₀.trace = ((2 : ℕ) : ℂ) := by
      rcases hP₀_cases with rfl | rfl | rfl <;>
        norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    have hrew : U * P₀ * Uᴴ = valleyPerm *
        (Matrix.fromBlocks (U₁.1 * Matrix.diagonal f * U₁.1ᴴ) 0 0
          (U₂.1 * Matrix.diagonal g * U₂.1ᴴ)).submatrix
            (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm := by
      rw [hP₀_eq]; exact valley_unitary_conj_blockDiag U₁ U₂ _ _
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
            ((Matrix.diagonal f).trace - 1) *
              ((tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k
                (recipLift nkx nky G) * Matrix.diagonal ![1, -1]).trace := by
        rw [show S.formFactorGrid k (recipLift nkx nky G) = _ from
            tbgValleyBloch_formFactor_eq Z nkx nky k (recipLift nkx nky G),
          hrew, valley_trace_diag_of_blockDiag, htr_U1, htr_U2]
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
      rw [hrew, show S.formFactorGrid k q' = _ from tbgValleyBloch_formFactor_eq Z nkx nky k q']
      exact valley_diag_comm_of_blockDiag _ _ _ _

/-- The hidden `U(2) × U(2)` group acts on valleyful TBG-2 Hartree-Fock ground states by blockwise
unitary conjugation. -/
theorem valleySymGroup_preserves_isHFGroundState (Z : TBG2ZeroMode)
    (V : CoulombPotential (tbgValleyBloch Z nkx nky).toFlatBandSystem)
    (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {P : Matrix (ModeIndex 2 nkx nky) (ModeIndex 2 nkx nky) ℂ}
    (hP : IsHFGroundState (tbgValleyBloch Z nkx nky).toFlatBandSystem V P) :
    let U : Matrix (ModeIndex 2 nkx nky) (ModeIndex 2 nkx nky) ℂ :=
      Matrix.of fun a b ↦ if a.mom = b.mom then valleySymGroup U₁ U₂ a.band b.band else 0
    IsHFGroundState (tbgValleyBloch Z nkx nky).toFlatBandSystem V (U * P * Uᴴ) := by
  intro U
  let S := (tbgValleyBloch Z nkx nky).toFlatBandSystem
  have hUm := valleySymGroup_mem_unitary U₁ U₂
  have hU_lr : valleySymGroup U₁ U₂ * (valleySymGroup U₁ U₂)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hUm.2
  have hU_rl : (valleySymGroup U₁ U₂)ᴴ * valleySymGroup U₁ U₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hUm.1
  have hU_full_lr : U * Uᴴ = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    let e : ModeIndex 2 nkx nky ≃ Fin 4 × KGrid nkx nky :=
      ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun j ↦ U a j * Uᴴ j b)
      (fun p ↦ U a ⟨p.1, p.2⟩ * Uᴴ ⟨p.1, p.2⟩ b) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Finset.sum_eq_single a.mom]
    · by_cases hm : a.mom = b.mom
      · have hmul := congrFun (congrFun hU_lr a.band) b.band
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, hm, ↓reduceIte,
          ModeIndex.ext_iff, and_true] at hmul ⊢
        simpa [Matrix.conjTranspose_apply] using hmul
      · have hne : a ≠ b := fun h ↦ hm (congrArg ModeIndex.mom h)
        simp only [hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun r _ ↦ by simp [U, Matrix.conjTranspose_apply, Ne.symm hm]
    · intro k _ hk; exact Finset.sum_eq_zero fun r _ ↦ by simp [U, Ne.symm hk]
    · simp
  have hU_full_rl : Uᴴ * U = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    let e : ModeIndex 2 nkx nky ≃ Fin 4 × KGrid nkx nky :=
      ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun j ↦ Uᴴ a j * U j b)
      (fun p ↦ Uᴴ a ⟨p.1, p.2⟩ * U ⟨p.1, p.2⟩ b) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Finset.sum_eq_single a.mom]
    · by_cases hm : a.mom = b.mom
      · have hmul := congrFun (congrFun hU_rl a.band) b.band
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, hm, ↓reduceIte,
          ModeIndex.ext_iff, and_true] at hmul ⊢
        simpa [Matrix.conjTranspose_apply] using hmul
      · have hne : a ≠ b := fun h ↦ hm (congrArg ModeIndex.mom h)
        simp only [hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun r _ ↦ by simp [U, Matrix.conjTranspose_apply, hm]
    · intro k _ hk; exact Finset.sum_eq_zero fun r _ ↦ by simp [U, Matrix.conjTranspose_apply, hk]
    · simp
  have hU_comm_sf (q' : ℤ × ℤ) : U * shiftedFormFactor S q' = shiftedFormFactor S q' * U := by
    apply block_ext; intro k k'
    have hblk_U (k₁ k₂ : KGrid nkx nky) :
        block U k₁ k₂ = if k₁ = k₂ then valleySymGroup U₁ U₂ else 0 := by
      ext m n; by_cases hk : k₁ = k₂ <;> simp [U, block_apply, hk]
    rw [block_mul_shiftedFormFactor, block_shiftedFormFactor_mul, hblk_U, hblk_U]
    by_cases hk : k = k' - toKGrid nkx nky q'
    · subst hk
      simp only [sub_add_cancel, ↓reduceIte]
      rw [show S.formFactorGrid (k' - toKGrid nkx nky q') q' = _ from
          tbgValleyBloch_formFactor_eq Z nkx nky _ q']
      exact valley_diag_comm_of_blockDiag _ _ U₁.1 U₂.1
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

end ValleyTheorem

/-- The positive-Chern quantum Hall orbit `{U diag(1,0,0,1) U†}` under `U(2) × U(2)` is a
singleton. -/
theorem valley_qh_orbit_pos (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    valleySymGroup U₁ U₂ * Matrix.diagonal ![1, 0, 0, 1] * (valleySymGroup U₁ U₂)ᴴ =
      Matrix.diagonal ![1, 0, 0, 1] := by
  have hrep : Matrix.diagonal (![1, 0, 0, 1] : Fin 4 → ℂ) =
      valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![1, 1]) 0 0
        (Matrix.diagonal ![0, 0])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
        valleyPerm := by simpa using (valley_block_diagonal_eq ![1, 1] ![0, 0]).symm
  have h1 : Matrix.diagonal (![1, 1] : Fin 2 → ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : Matrix.diagonal (![0, 0] : Fin 2 → ℂ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hrep, valley_unitary_conj_blockDiag, h1, h0, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    show U₁.1 * U₁.1ᴴ = 1 from by simpa [Matrix.star_eq_conjTranspose] using U₁.2.2, ← h1, ← h0]

/-- The negative-Chern quantum Hall orbit `{U diag(0,1,1,0) U†}` under `U(2) × U(2)` is a
singleton. -/
theorem valley_qh_orbit_neg (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    valleySymGroup U₁ U₂ * Matrix.diagonal ![0, 1, 1, 0] * (valleySymGroup U₁ U₂)ᴴ =
      Matrix.diagonal ![0, 1, 1, 0] := by
  have hrep : Matrix.diagonal (![0, 1, 1, 0] : Fin 4 → ℂ) =
      valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![0, 0]) 0 0
        (Matrix.diagonal ![1, 1])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
        valleyPerm := by simpa using (valley_block_diagonal_eq ![0, 0] ![1, 1]).symm
  have h1 : Matrix.diagonal (![1, 1] : Fin 2 → ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : Matrix.diagonal (![0, 0] : Fin 2 → ℂ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hrep, valley_unitary_conj_blockDiag, h1, h0, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    show U₂.1 * U₂.1ᴴ = 1 from by simpa [Matrix.star_eq_conjTranspose] using U₂.2.2, ← h1, ← h0]

/-- The intervalley-coherent (IVC) orbit of `diag(1,1,0,0)` under `U(2) × U(2)` is nontrivial and
contains distinct elements. -/
theorem valley_ivc_orbit_nontrivial :
    ∃ U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ,
      valleySymGroup U₁ U₂ * Matrix.diagonal ![1, 1, 0, 0] * (valleySymGroup U₁ U₂)ᴴ ≠
        Matrix.diagonal ![1, 1, 0, 0] := by
  refine ⟨swapFin2Unitary, 1, fun heq ↦ ?_⟩
  have h1100 : Matrix.diagonal (![1, 1, 0, 0] : Fin 4 → ℂ) =
      valleyPerm * (Matrix.fromBlocks (Matrix.diagonal ![1, 0]) 0 0
        (Matrix.diagonal ![0, 1])).submatrix (finHalfSumEquiv2) (finHalfSumEquiv2) *
        valleyPerm := by simpa using (valley_block_diagonal_eq ![1, 0] ![0, 1]).symm
  have hconj : valleySymGroup swapFin2Unitary 1 * Matrix.diagonal ![1, 1, 0, 0] *
      (valleySymGroup swapFin2Unitary 1)ᴴ = Matrix.diagonal ![0, 1, 0, 1] := by
    rw [h1100, valley_unitary_conj_blockDiag, swapFin2_conj_diag 1 0,
      show (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 = 1 from rfl, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, valley_block_diagonal_eq]
    rfl
  rw [hconj] at heq
  have h00 := congrFun (congrFun heq 0) 0
  norm_num at h00

end ValleyTBG2

end Papers.arxiv_2403_19890
