module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilse C. F. Ipsen, Arvind K. Saibaba,
   "Stable Rank and Intrinsic Dimension of Real and Complex Matrices", arXiv:2407.21594 (v2),
   https://arxiv.org/abs/2407.21594, DOI: https://doi.org/10.1137/24m1681537. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21594.Defs

import Papers.arxiv_2407_21594.BasicProperties
import Papers.arxiv_2407_21594.SchattenAux
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Nonsingular Multiplication, Congruence, and Unitary Invariance

This module formalizes Section 4.1 of Ipsen and Saibaba (`arXiv:2407.21594v2`), illustrating how the
stable rank `Papers.«arxiv-2407.21594».stableRank` and intrinsic dimension
`Papers.«arxiv-2407.21594».intrinsicDimension` behave under multiplication by nonsingular
matrices, congruence transformations, and unitary (or real orthogonal) transformations.

## Main declarations

- **Unitary invariance and nonsingular multiplication (Section 4.1)**:
  - `Papers.«arxiv-2407.21594».stableRank_unitary_mul_unitary`: two-sided unitary/orthogonal
    invariance of `stableRank`.
  - `Papers.«arxiv-2407.21594».exists_isUnit_mul_stableRank_eq_rank`: multiplication on the right
    by an invertible matrix can raise `stableRank` to `A.rank`.
  - `Papers.«arxiv-2407.21594».exists_isUnit_mul_stableRank_eq_one_add`,
    `Papers.«arxiv-2407.21594».exists_isUnit_mul_stableRank_lt_one_add`,
    `Papers.«arxiv-2407.21594».tendsto_one_add_rank_sub_one_mul_sq`: when `2 ≤ A.rank`,
    multiplication on the right by an invertible matrix can lower `stableRank` arbitrarily close
    to `1` via `1 + (A.rank - 1) * α ^ 2`.
- **Unitary similarity and congruence transformations (Section 4.1)**:
  - `Papers.«arxiv-2407.21594».intrinsicDimension_unitary_conj`: unitary/orthogonal similarity
    invariance of `intrinsicDimension`.
  - `Papers.«arxiv-2407.21594».exists_isUnit_conj_intrinsicDimension_eq_rank`: congruence by an
    invertible matrix can raise `intrinsicDimension` of a positive semidefinite matrix to
    `A.rank`.
  - `Papers.«arxiv-2407.21594».exists_isUnit_conj_intrinsicDimension_eq_one_add`,
    `Papers.«arxiv-2407.21594».exists_isUnit_conj_intrinsicDimension_lt_one_add`,
    `Papers.«arxiv-2407.21594».tendsto_one_add_rank_sub_one_mul`,
    `Papers.«arxiv-2407.21594».exists_congruence_missing_conjTranspose_ne`: when `2 ≤ A.rank`,
    congruence by an invertible matrix can lower `intrinsicDimension` arbitrarily close to `1` via
    `1 + (A.rank - 1) * α`, together with a `2 × 2` witness distinguishing `B = V * D` from
    `B' = V * D * Vᴴ`.

## Source correspondence

Corresponds to Section 4.1 (`\label{s_rankeq}`, `\label{s_nonsing}`) of `arXiv:2407.21594v2`:
- Example `\label{ex_eqsr1}`: `exists_isUnit_mul_stableRank_eq_rank`.
- Example `\label{ex_eqsr2}`: `exists_isUnit_mul_stableRank_eq_one_add`,
  `exists_isUnit_mul_stableRank_lt_one_add`, `tendsto_one_add_rank_sub_one_mul_sq`.
- Unlabelled remark on unitary invariance: `stableRank_unitary_mul_unitary`.
- Example `\label{ex_eqid1}`: `exists_isUnit_conj_intrinsicDimension_eq_rank`.
- Example `\label{ex_eqid2}`: `exists_isUnit_conj_intrinsicDimension_eq_one_add`,
  `exists_isUnit_conj_intrinsicDimension_lt_one_add`, `tendsto_one_add_rank_sub_one_mul`,
  `exists_congruence_missing_conjTranspose_ne`.
- Remark `\label{r_eqid1}`: `intrinsicDimension_unitary_conj`.

## Formalization notes

In Section 4.1 (Example `\label{ex_eqid2}`) of `arXiv:2407.21594v2`, the displayed congruence
factor `B` omits the trailing factor `V*`, whereas the subsequent line writes
`B* A B = V diag(1, α, ..., α, 0, ..., 0) V*`. For `B = V D`, one obtains
`diag(1, α, ..., α, 0, ..., 0)` without the outer conjugation by `V`
(`exists_congruence_missing_conjTranspose_ne`), while setting `B = V D V*` yields the displayed
expression verbatim (`exists_isUnit_conj_intrinsicDimension_eq_one_add`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Filter Matrix Topology
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### Private Helper Lemmas -/

section Helpers

private lemma isUnit_of_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) : IsUnit (U : Matrix n n 𝕜) :=
  (isUnit_iff_isUnit_det _).mpr (UnitaryGroup.det_isUnit U)

private lemma isUnit_conjTranspose_of_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (U : unitaryGroup n 𝕜) : IsUnit (U : Matrix n n 𝕜)ᴴ := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using isUnit_of_mem_unitaryGroup (star U)

private lemma isUnit_diagonal_of_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → 𝕜} (hd : ∀ i, d i ≠ 0) : IsUnit (diagonal d) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (hd i))

private lemma l2_opNorm_diagonal_of_nonneg_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1)
    (hdle : ∀ i, d i ≤ 1) : ‖diagonal (fun i : n ↦ (d i : 𝕜))‖ = 1 := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    simpa [RCLike.norm_ofReal, abs_of_nonneg (hd i)] using hdle i
  · obtain ⟨i₀, hi₀⟩ := hdmax
    have h1 : ‖((d i₀ : ℝ) : 𝕜)‖ = 1 := by simp [hi₀]
    exact h1 ▸ norm_le_pi_norm (fun i : n ↦ (d i : 𝕜)) i₀

private lemma stableRank_diagonal_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1) (hdle : ∀ i, d i ≤ 1) :
    stableRank (diagonal (fun i : n ↦ (d i : 𝕜))) = ∑ i : n, d i ^ 2 := by
  rw [stableRank_eq_schattenNorm_two_sq_div,
    l2_opNorm_diagonal_of_nonneg_le_one hd hdmax hdle, one_pow, div_one, schattenNorm_diagonal]
  have hsum_nonneg : 0 ≤ ∑ i : n, ‖(d i : 𝕜)‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]
  norm_num

private lemma intrinsicDimension_diagonal_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1)
    (hdle : ∀ i, d i ≤ 1) :
    intrinsicDimension (diagonal (fun i : n ↦ (d i : 𝕜))) = ∑ i : n, d i := by
  rw [intrinsicDimension_def, l2_opNorm_diagonal_of_nonneg_le_one hd hdmax hdle, div_one,
    trace_diagonal, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

private lemma exists_svd_rank {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    ∃ (U V : unitaryGroup n 𝕜) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜) ∧
      A.rank = Fintype.card {i : n // 0 < σ i} := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 := A.submatrix e.symm e.symm
  obtain ⟨U', V', hA'⟩ := exists_unitary_mul_diagonal_mul_unitary A'
  let U : unitaryGroup n 𝕜 := ⟨(U' : Matrix _ _ 𝕜).submatrix e e,
    submatrix_equiv_mem_unitary.mpr U'.2⟩
  let V : unitaryGroup n 𝕜 := ⟨(V' : Matrix _ _ 𝕜).submatrix e e,
    submatrix_equiv_mem_unitary.mpr V'.2⟩
  let σ : n → ℝ := fun i ↦ (toEuclideanLin A').singularValues (e i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (toEuclideanLin A').singularValues_nonneg (e i)
  have hA_eq : A = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜) := by
    let D' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 :=
      diagonal (fun i : Fin (Fintype.card n) ↦ ((toEuclideanLin A').singularValues i : 𝕜))
    have hdiag_sub : D'.submatrix e e = diagonal (fun i ↦ (σ i : 𝕜)) := by
      ext i j
      simp [D', σ, submatrix_apply, diagonal_apply]
    calc A = A'.submatrix e e := by simp [A']
      _ = ((U' : Matrix _ _ 𝕜) * D' * (V' : Matrix _ _ 𝕜)).submatrix e e :=
          congrArg (fun M ↦ M.submatrix e e) hA'
      _ = ((U' : Matrix _ _ 𝕜) * D').submatrix e e * (V : Matrix n n 𝕜) :=
          (submatrix_mul_equiv _ _ e e e).symm
      _ = (U : Matrix n n 𝕜) * D'.submatrix e e * (V : Matrix n n 𝕜) := by
          rw [← submatrix_mul_equiv (U' : Matrix _ _ 𝕜) D' e e e]
      _ = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜) := by
          rw [hdiag_sub]
  have hrank : A.rank = Fintype.card {i : n // 0 < σ i} := by
    have hUdet : IsUnit (U : Matrix n n 𝕜).det := UnitaryGroup.det_isUnit U
    have hVdet : IsUnit (V : Matrix n n 𝕜).det := UnitaryGroup.det_isUnit V
    conv_lhs => rw [hA_eq]
    rw [rank_mul_eq_left_of_isUnit_det _ _ hVdet, rank_mul_eq_right_of_isUnit_det _ _ hUdet,
      Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    rw [RCLike.ofReal_ne_zero, (hσ_nonneg i).lt_iff_ne, ne_comm]
  exact ⟨U, V, σ, hσ_nonneg, hA_eq, hrank⟩

private lemma posSemidef_spectral_rank {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ (V : unitaryGroup n 𝕜) (ev : n → ℝ),
      (∀ i, 0 ≤ ev i) ∧
      (V : Matrix n n 𝕜)ᴴ * A * (V : Matrix n n 𝕜) = diagonal (fun i ↦ (ev i : 𝕜)) ∧
      A.rank = Fintype.card {i : n // 0 < ev i} := by
  let V : unitaryGroup n 𝕜 := hA.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := fun i ↦ hA.eigenvalues_nonneg i
  have hdiag :
      (V : Matrix n n 𝕜)ᴴ * A * (V : Matrix n n 𝕜) = diagonal (fun i ↦ (ev i : 𝕜)) := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose, Function.comp_def] using h
  have hrank : A.rank = Fintype.card {i : n // 0 < ev i} := by
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    rw [(hev_nonneg i).lt_iff_ne, ne_comm]
  exact ⟨V, ev, hev_nonneg, hdiag, hrank⟩

private lemma card_filter_erase_pos {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → ℝ) {i₀ : n} (hi₀ : 0 < f i₀) :
    ((Finset.univ.erase i₀).filter fun i : n ↦ 0 < f i).card =
      Fintype.card {i : n // 0 < f i} - 1 := by
  have hsub_eq :
      (Finset.univ.filter fun i : n ↦ 0 < f i).erase i₀ =
        (Finset.univ.erase i₀).filter fun i : n ↦ 0 < f i := by
    ext i; simp [and_comm]
  have hmem : i₀ ∈ Finset.univ.filter fun i : n ↦ 0 < f i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  rw [← hsub_eq, Finset.card_erase_of_mem hmem, Fintype.card_subtype]

end Helpers

/-! ### Section 4.1: Multiplication by Nonsingular Matrices -/

section NonsingularMul

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Unitary invariance of the stable rank**: multiplying on the left and right by unitary (or
real orthogonal) matrices preserves `stableRank`. -/
theorem stableRank_unitary_mul_unitary [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (U : unitaryGroup m 𝕜) (V : unitaryGroup n 𝕜) :
    stableRank ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) = stableRank A := by
  have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp U.2)
  have hV : ((V : Matrix n n 𝕜)ᴴ)ᴴ * (V : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [conjTranspose_conjTranspose, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff.mp V.2)
  rw [stableRank_def, stableRank_def]
  have hf :
      @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm
          ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
        @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A := by
    open scoped Matrix.Norms.Frobenius in
    calc ‖(U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)‖
        = ‖(U : Matrix m m 𝕜) * A * ((V : Matrix n n 𝕜)ᴴ)ᴴ‖ := by
          rw [conjTranspose_conjTranspose]
      _ = ‖(U : Matrix m m 𝕜) * A‖ :=
          frobenius_norm_mul_conjTranspose_of_conjTranspose_mul_self hV ((U : Matrix m m 𝕜) * A)
      _ = ‖A‖ := frobenius_norm_mul_left_of_conjTranspose_mul_self hU A
  have hop :
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm
          ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
        @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
    calc ‖(U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)‖
        = ‖(U : Matrix m m 𝕜) * A * ((V : Matrix n n 𝕜)ᴴ)ᴴ‖ := by
          rw [conjTranspose_conjTranspose]
      _ = ‖(U : Matrix m m 𝕜) * A‖ :=
          l2_opNorm_mul_conjTranspose_of_conjTranspose_mul_self hV ((U : Matrix m m 𝕜) * A)
      _ = ‖A‖ := l2_opNorm_mul_left_of_conjTranspose_mul_self hU A
  rw [hf, hop]

/-- **Maximizing stable rank by right multiplication**: for any square matrix `A` with
`1 ≤ A.rank`, there exists an invertible matrix `B` such that
`stableRank A ≤ stableRank (A * B)` and `stableRank (A * B) = A.rank`. -/
theorem exists_isUnit_mul_stableRank_eq_rank [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : 1 ≤ A.rank) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧ stableRank A ≤ stableRank (A * B) ∧
      stableRank (A * B) = (A.rank : ℝ) := by
  obtain ⟨U, V, σ, hσ_nonneg, hA_eq, hrank⟩ := exists_svd_rank A
  have hpos_nonempty : Nonempty {i : n // 0 < σ i} :=
    Fintype.card_pos_iff.mp (hrank ▸ Nat.pos_of_ne_zero (by omega))
  obtain ⟨i₀, hi₀⟩ := hpos_nonempty
  let d : n → 𝕜 := fun i ↦ if 0 < σ i then ((σ i)⁻¹ : 𝕜) else 1
  let B : Matrix n n 𝕜 := (V : Matrix n n 𝕜)ᴴ * diagonal d
  have hB_unit : IsUnit B := by
    refine (isUnit_conjTranspose_of_mem_unitaryGroup V).mul
      (isUnit_diagonal_of_ne_zero fun i ↦ ?_)
    dsimp only [d]
    split_ifs with h
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr h.ne')
    · exact one_ne_zero
  let p : n → ℝ := fun i ↦ if 0 < σ i then 1 else 0
  have hAB : A * B = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) := by
    have hV : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp V.2)
    calc A * B
        = (U : Matrix n n 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) *
            ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) * diagonal d) := by
          rw [hA_eq]; simp only [B, Matrix.mul_assoc]
      _ = (U : Matrix n n 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) * diagonal d) := by
          rw [hV, Matrix.mul_one]
      _ = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) := by
          congr 1; rw [diagonal_mul_diagonal]; congr 1; funext i
          dsimp only [d, p]
          split_ifs with h
          · simp [RCLike.ofReal_ne_zero.mpr h.ne']
          · have h0 : σ i = 0 := le_antisymm (not_lt.mp h) (hσ_nonneg i)
            simp [h0]
  have hsr : stableRank (A * B) = (A.rank : ℝ) := by
    rw [hAB]
    have h1 := stableRank_unitary_mul_unitary (diagonal (fun i : n ↦ (p i : 𝕜))) U 1
    simp only [Submonoid.coe_one, Matrix.mul_one] at h1
    rw [h1, stableRank_diagonal_of_nonneg (fun i ↦ by dsimp only [p]; split_ifs <;> norm_num)
      ⟨i₀, by simp [p, hi₀]⟩ (fun i ↦ by dsimp only [p]; split_ifs <;> norm_num)]
    have hsum : ∑ i : n, p i ^ 2 = (Fintype.card {i : n // 0 < σ i} : ℝ) := by
      have hite (i : n) : p i ^ 2 = if 0 < σ i then (1 : ℝ) else 0 := by
        dsimp only [p]; split_ifs <;> norm_num
      simp_rw [hite, Finset.sum_boole, Fintype.card_subtype]
    rw [hsum, hrank]
  exact ⟨B, hB_unit, hsr ▸ stableRank_le_rank A, hsr⟩

/-- **Lowering stable rank arbitrarily close to `1` by right multiplication**: for any square
matrix `A` with `2 ≤ A.rank` and any `α ∈ (0, 1)`, there exists an invertible matrix `B` with
`stableRank (A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2`. -/
theorem exists_isUnit_mul_stableRank_eq_one_add [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : 2 ≤ A.rank) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧
      stableRank (A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2 := by
  obtain ⟨U, V, σ, hσ_nonneg, hA_eq, hrank⟩ := exists_svd_rank A
  have hpos_nonempty : Nonempty {i : n // 0 < σ i} :=
    Fintype.card_pos_iff.mp (hrank ▸ by omega)
  obtain ⟨i₀, hi₀⟩ := hpos_nonempty
  let d : n → 𝕜 := fun i ↦
    if i = i₀ then ((σ i)⁻¹ : 𝕜) else if 0 < σ i then ((α / σ i : ℝ) : 𝕜) else 1
  let B : Matrix n n 𝕜 := (V : Matrix n n 𝕜)ᴴ * diagonal d
  have hB_unit : IsUnit B := by
    refine (isUnit_conjTranspose_of_mem_unitaryGroup V).mul
      (isUnit_diagonal_of_ne_zero fun i ↦ ?_)
    dsimp only [d]
    split_ifs with h1 h2
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr (h1 ▸ hi₀).ne')
    · exact RCLike.ofReal_ne_zero.mpr (div_pos hα₀ h2).ne'
    · exact one_ne_zero
  let p : n → ℝ := fun i ↦ if i = i₀ then 1 else if 0 < σ i then α else 0
  have hAB : A * B = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) := by
    have hV : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp V.2)
    calc A * B
        = (U : Matrix n n 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) *
            ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) * diagonal d) := by
          rw [hA_eq]; simp only [B, Matrix.mul_assoc]
      _ = (U : Matrix n n 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) * diagonal d) := by
          rw [hV, Matrix.mul_one]
      _ = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) := by
          congr 1; rw [diagonal_mul_diagonal]; congr 1; funext i
          dsimp only [d, p]
          split_ifs with h1 h2
          · subst h1; simp [RCLike.ofReal_ne_zero.mpr hi₀.ne']
          · rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ h2.ne']
          · have h0 : σ i = 0 := le_antisymm (not_lt.mp h2) (hσ_nonneg i)
            simp [h0]
  have hsr : stableRank (A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2 := by
    rw [hAB]
    have h1 := stableRank_unitary_mul_unitary (diagonal (fun i : n ↦ (p i : 𝕜))) U 1
    simp only [Submonoid.coe_one, Matrix.mul_one] at h1
    rw [h1, stableRank_diagonal_of_nonneg
      (fun i ↦ by dsimp only [p]; split_ifs <;> linarith)
      ⟨i₀, by simp [p]⟩
      (fun i ↦ by dsimp only [p]; split_ifs <;> linarith)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₀_sq : p i₀ ^ 2 = 1 := by simp [p]
    have herase :
        ∑ i ∈ Finset.univ.erase i₀, p i ^ 2 = ((A.rank - 1 : ℕ) : ℝ) * α ^ 2 := by
      have hterm (i : n) (hi : i ∈ Finset.univ.erase i₀) :
          p i ^ 2 = if 0 < σ i then α ^ 2 else 0 := by
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        dsimp only [p]
        rw [ite_eq_right hne]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, nsmul_eq_mul, card_filter_erase_pos σ hi₀, ← hrank]
    rw [hi₀_sq, herase]
  exact ⟨B, hB_unit, hsr⟩

/-- **Epsilon-closeness corollary for stable rank**: if `2 ≤ A.rank`, then for every `ε > 0`
there exists an invertible matrix `B` with `1 < stableRank (A * B) < 1 + ε`. -/
theorem exists_isUnit_mul_stableRank_lt_one_add [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : 2 ≤ A.rank) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧ 1 < stableRank (A * B) ∧ stableRank (A * B) < 1 + ε := by
  set c : ℝ := ((A.rank - 1 : ℕ) : ℝ)
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (by omega)
  have hc_pos : 0 < c := by linarith
  let α : ℝ := min (1 / 2) (ε / (2 * c))
  have hα₀ : 0 < α := lt_min (by norm_num) (div_pos hε (by linarith))
  have hα₁ : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨B, hB_unit, hB_eq⟩ := exists_isUnit_mul_stableRank_eq_one_add hA hα₀ hα₁
  have hα_sq_lt : α ^ 2 < α := by nlinarith [min_le_left (1 / 2) (ε / (2 * c))]
  have hα_le : α ≤ ε / (2 * c) := min_le_right _ _
  have hcα_pos : 0 < c * α ^ 2 := mul_pos hc_pos (sq_pos_of_pos hα₀)
  have hcα_lt : c * α ^ 2 < ε := by
    calc c * α ^ 2 < c * α := mul_lt_mul_of_pos_left hα_sq_lt hc_pos
      _ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left hα_le hc_pos.le
      _ = ε / 2 := by field_simp [hc_pos.ne']
      _ < ε := half_lt_self hε
  exact ⟨B, hB_unit, by rw [hB_eq]; linarith, by rw [hB_eq]; linarith⟩

/-- As `α → 0`, the lowered stable rank expression `1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2`
converges to `1`. -/
theorem tendsto_one_add_rank_sub_one_mul_sq (A : Matrix n n 𝕜) :
    Filter.Tendsto (fun α : ℝ ↦ 1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (fun α : ℝ ↦ 1 + ((A.rank - 1 : ℕ) : ℝ) * α ^ 2) := by fun_prop
  simpa using hcont.tendsto 0

/-- **Unitary similarity invariance of the intrinsic dimension**: for any square matrix `A` and
unitary (or real orthogonal) matrix `U`,
`intrinsicDimension (Uᴴ * A * U) = intrinsicDimension A`. -/
theorem intrinsicDimension_unitary_conj [DecidableEq n]
    (A : Matrix n n 𝕜) (U : unitaryGroup n 𝕜) :
    intrinsicDimension ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) = intrinsicDimension A := by
  have hU : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp U.2)
  have htr : ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)).trace = A.trace := by
    rw [trace_mul_cycle, hU, Matrix.one_mul]
  have hop : ‖(U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)‖ = ‖A‖ := by
    have h1 : ‖(U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)‖ = ‖(U : Matrix n n 𝕜)ᴴ * A‖ := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using
        CStarRing.norm_mul_coe_unitary ((U : Matrix n n 𝕜)ᴴ * A) U
    have h2 : ‖(U : Matrix n n 𝕜)ᴴ * A‖ = ‖A‖ := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using
        CStarRing.norm_coe_unitary_mul (star U) A
    exact h1.trans h2
  rw [intrinsicDimension_def, intrinsicDimension_def, htr, hop]

/-- **Maximizing intrinsic dimension by congruence**: for any positive semidefinite matrix `A`
with `1 ≤ A.rank`, there exists an invertible matrix `B` such that `(Bᴴ * A * B).PosSemidef`,
`intrinsicDimension A ≤ intrinsicDimension (Bᴴ * A * B)`, and
`intrinsicDimension (Bᴴ * A * B) = A.rank`. -/
theorem exists_isUnit_conj_intrinsicDimension_eq_rank [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hr : 1 ≤ A.rank) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧ (Bᴴ * A * B).PosSemidef ∧
      intrinsicDimension A ≤ intrinsicDimension (Bᴴ * A * B) ∧
      intrinsicDimension (Bᴴ * A * B) = (A.rank : ℝ) := by
  obtain ⟨V, ev, hev_nonneg, hdiag, hrank⟩ := posSemidef_spectral_rank hA
  have hpos_nonempty : Nonempty {i : n // 0 < ev i} :=
    Fintype.card_pos_iff.mp (hrank ▸ Nat.pos_of_ne_zero (by omega))
  obtain ⟨i₀, hi₀⟩ := hpos_nonempty
  let d : n → 𝕜 := fun i ↦ if 0 < ev i then ((√(ev i))⁻¹ : 𝕜) else 1
  let B : Matrix n n 𝕜 := (V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ
  have hB_unit : IsUnit B := by
    refine ((isUnit_of_mem_unitaryGroup V).mul (isUnit_diagonal_of_ne_zero fun i ↦ ?_)).mul
      (isUnit_conjTranspose_of_mem_unitaryGroup V)
    dsimp only [d]
    split_ifs with h
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')
    · exact one_ne_zero
  have hB_herm : Bᴴ = B := by
    have hd_star : star d = d := by
      funext i
      dsimp only [Pi.star_apply, d]
      split_ifs <;> simp [RCLike.star_def]
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, hd_star,
      Matrix.mul_assoc]
  let p : n → ℝ := fun i ↦ if 0 < ev i then 1 else 0
  have hBAB : Bᴴ * A * B = (V : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) *
      (V : Matrix n n 𝕜)ᴴ := by
    calc Bᴴ * A * B
        = ((V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ) * A *
            ((V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ) := by
          rw [hB_herm]
      _ = (V : Matrix n n 𝕜) * (diagonal d * ((V : Matrix n n 𝕜)ᴴ * A * (V : Matrix n n 𝕜)) *
            diagonal d) * (V : Matrix n n 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜) * (diagonal d * diagonal (fun i ↦ (ev i : 𝕜)) * diagonal d) *
            (V : Matrix n n 𝕜)ᴴ := by
          rw [hdiag]
      _ = (V : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ := by
          congr 2; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i
          dsimp only [d, p]
          split_ifs with h
          · rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
            congr 1
            field_simp [(Real.sqrt_pos.mpr h).ne']
            exact (Real.sq_sqrt h.le).symm
          · have h0 : ev i = 0 := le_antisymm (not_lt.mp h) (hev_nonneg i)
            simp [h0]
  have hid : intrinsicDimension (Bᴴ * A * B) = (A.rank : ℝ) := by
    rw [hBAB]
    have hconj := intrinsicDimension_unitary_conj (diagonal (fun i : n ↦ (p i : 𝕜))) (star V)
    simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] at hconj
    rw [hconj, intrinsicDimension_diagonal_of_nonneg
      (fun i ↦ by dsimp only [p]; split_ifs <;> norm_num)
      ⟨i₀, by simp [p, hi₀]⟩ (fun i ↦ by dsimp only [p]; split_ifs <;> norm_num)]
    have hsum : ∑ i : n, p i = (Fintype.card {i : n // 0 < ev i} : ℝ) := by
      have hite (i : n) : p i = if 0 < ev i then (1 : ℝ) else 0 := rfl
      simp_rw [hite, Finset.sum_boole, Fintype.card_subtype]
    rw [hsum, hrank]
  exact ⟨B, hB_unit, hA.conjTranspose_mul_mul_same B,
    hid ▸ intrinsicDimension_le_rank_of_posSemidef hA, hid⟩

/-- **Lowering intrinsic dimension arbitrarily close to `1` by congruence**: for any positive
semidefinite matrix `A` with `2 ≤ A.rank` and any `α ∈ (0, 1)`, there exists an invertible matrix
`B` such that `(Bᴴ * A * B).PosSemidef` and
`intrinsicDimension (Bᴴ * A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α`. -/
theorem exists_isUnit_conj_intrinsicDimension_eq_one_add [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hr : 2 ≤ A.rank) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧ (Bᴴ * A * B).PosSemidef ∧
      intrinsicDimension (Bᴴ * A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α := by
  obtain ⟨V, ev, hev_nonneg, hdiag, hrank⟩ := posSemidef_spectral_rank hA
  have hpos_nonempty : Nonempty {i : n // 0 < ev i} :=
    Fintype.card_pos_iff.mp (hrank ▸ by omega)
  obtain ⟨i₀, hi₀⟩ := hpos_nonempty
  let d : n → 𝕜 := fun i ↦
    if i = i₀ then ((√(ev i))⁻¹ : 𝕜) else if 0 < ev i then ((√(α / ev i) : ℝ) : 𝕜) else 1
  let B : Matrix n n 𝕜 := (V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ
  have hB_unit : IsUnit B := by
    refine ((isUnit_of_mem_unitaryGroup V).mul (isUnit_diagonal_of_ne_zero fun i ↦ ?_)).mul
      (isUnit_conjTranspose_of_mem_unitaryGroup V)
    dsimp only [d]
    split_ifs with h1 h2
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (h1 ▸ hi₀)).ne')
    · exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hα₀ h2)).ne'
    · exact one_ne_zero
  have hB_herm : Bᴴ = B := by
    have hd_star : star d = d := by
      funext i
      dsimp only [Pi.star_apply, d]
      split_ifs <;> simp [RCLike.star_def]
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, hd_star,
      Matrix.mul_assoc]
  let p : n → ℝ := fun i ↦ if i = i₀ then 1 else if 0 < ev i then α else 0
  have hBAB : Bᴴ * A * B = (V : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) *
      (V : Matrix n n 𝕜)ᴴ := by
    calc Bᴴ * A * B
        = ((V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ) * A *
            ((V : Matrix n n 𝕜) * diagonal d * (V : Matrix n n 𝕜)ᴴ) := by
          rw [hB_herm]
      _ = (V : Matrix n n 𝕜) * (diagonal d * ((V : Matrix n n 𝕜)ᴴ * A * (V : Matrix n n 𝕜)) *
            diagonal d) * (V : Matrix n n 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜) * (diagonal d * diagonal (fun i ↦ (ev i : 𝕜)) * diagonal d) *
            (V : Matrix n n 𝕜)ᴴ := by
          rw [hdiag]
      _ = (V : Matrix n n 𝕜) * diagonal (fun i ↦ (p i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ := by
          congr 2; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i
          dsimp only [d, p]
          split_ifs with h1 h2
          · subst h1
            rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
            congr 1
            field_simp [(Real.sqrt_pos.mpr hi₀).ne']
            exact (Real.sq_sqrt hi₀.le).symm
          · rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
            congr 1
            have hsq : √(α / ev i) * √(α / ev i) = α / ev i :=
              Real.mul_self_sqrt (div_pos hα₀ h2).le
            calc √(α / ev i) * ev i * √(α / ev i)
                = (√(α / ev i) * √(α / ev i)) * ev i := by ring
              _ = (α / ev i) * ev i := by rw [hsq]
              _ = α := div_mul_cancel₀ _ h2.ne'
          · have h0 : ev i = 0 := le_antisymm (not_lt.mp h2) (hev_nonneg i)
            simp [h0]
  have hid : intrinsicDimension (Bᴴ * A * B) = 1 + ((A.rank - 1 : ℕ) : ℝ) * α := by
    rw [hBAB]
    have hconj := intrinsicDimension_unitary_conj (diagonal (fun i : n ↦ (p i : 𝕜))) (star V)
    simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] at hconj
    rw [hconj, intrinsicDimension_diagonal_of_nonneg
      (fun i ↦ by dsimp only [p]; split_ifs <;> linarith)
      ⟨i₀, by simp [p]⟩
      (fun i ↦ by dsimp only [p]; split_ifs <;> linarith)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₀_val : p i₀ = 1 := by simp [p]
    have herase :
        ∑ i ∈ Finset.univ.erase i₀, p i = ((A.rank - 1 : ℕ) : ℝ) * α := by
      have hterm (i : n) (hi : i ∈ Finset.univ.erase i₀) :
          p i = if 0 < ev i then α else 0 := by
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        dsimp only [p]
        rw [ite_eq_right hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, nsmul_eq_mul, card_filter_erase_pos ev hi₀, ← hrank]
    rw [hi₀_val, herase]
  exact ⟨B, hB_unit, hA.conjTranspose_mul_mul_same B, hid⟩

/-- **Epsilon-closeness corollary for intrinsic dimension**: if `A` is positive semidefinite with
`2 ≤ A.rank`, then for every `ε > 0` there exists an invertible matrix `B` with
`(Bᴴ * A * B).PosSemidef` and `1 < intrinsicDimension (Bᴴ * A * B) < 1 + ε`. -/
theorem exists_isUnit_conj_intrinsicDimension_lt_one_add [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hr : 2 ≤ A.rank) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix n n 𝕜, IsUnit B ∧ (Bᴴ * A * B).PosSemidef ∧
      1 < intrinsicDimension (Bᴴ * A * B) ∧ intrinsicDimension (Bᴴ * A * B) < 1 + ε := by
  set c : ℝ := ((A.rank - 1 : ℕ) : ℝ)
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (by omega)
  have hc_pos : 0 < c := by linarith
  let α : ℝ := min (1 / 2) (ε / (2 * c))
  have hα₀ : 0 < α := lt_min (by norm_num) (div_pos hε (by linarith))
  have hα₁ : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨B, hB_unit, hB_psd, hB_eq⟩ :=
    exists_isUnit_conj_intrinsicDimension_eq_one_add hA hr hα₀ hα₁
  have hα_le : α ≤ ε / (2 * c) := min_le_right _ _
  have hcα_pos : 0 < c * α := mul_pos hc_pos hα₀
  have hcα_lt : c * α < ε := by
    calc c * α ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left hα_le hc_pos.le
      _ = ε / 2 := by field_simp [hc_pos.ne']
      _ < ε := half_lt_self hε
  exact ⟨B, hB_unit, hB_psd, by rw [hB_eq]; linarith, by rw [hB_eq]; linarith⟩

/-- As `α → 0`, the lowered intrinsic dimension expression `1 + ((A.rank - 1 : ℕ) : ℝ) * α`
converges to `1`. -/
theorem tendsto_one_add_rank_sub_one_mul (A : Matrix n n 𝕜) :
    Filter.Tendsto (fun α : ℝ ↦ 1 + ((A.rank - 1 : ℕ) : ℝ) * α) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (fun α : ℝ ↦ 1 + ((A.rank - 1 : ℕ) : ℝ) * α) := by fun_prop
  simpa using hcont.tendsto 0

/-- **Congruence factor counterexample**: on `Fin 2`, taking the orthogonal swap matrix `V`,
`A = V * diagonal ![4, 1] * Vᴴ`, `α = 1 / 2`, and `D = diagonal ![1 / 2, √(1 / 2)]`, the factor
`B = V * D` (without trailing `Vᴴ`) gives
`Bᴴ * A * B = diagonal ![1, 1 / 2] ≠ V * diagonal ![1, 1 / 2] * Vᴴ`, whereas `B' = V * D * Vᴴ`
satisfies `B'ᴴ * A * B' = V * diagonal ![1, 1 / 2] * Vᴴ`. -/
theorem exists_congruence_missing_conjTranspose_ne :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := V * diagonal ![4, 1] * Vᴴ
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, √(1 / 2)]
    let B : Matrix (Fin 2) (Fin 2) ℝ := V * D
    let B' : Matrix (Fin 2) (Fin 2) ℝ := V * D * Vᴴ
    A.PosDef ∧
      V ∈ unitaryGroup (Fin 2) ℝ ∧
      IsUnit B ∧
      IsUnit B' ∧
      Bᴴ * A * B ≠ V * diagonal ![1, 1 / 2] * Vᴴ ∧
      B'ᴴ * A * B' = V * diagonal ![1, 1 / 2] * Vᴴ := by
  intro V A D B B'
  have hV_unitary : V ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_mul : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV_unitary
  have hV_isUnit : IsUnit V := isUnit_of_mem_unitaryGroup ⟨V, hV_unitary⟩
  have hV_conj_isUnit : IsUnit Vᴴ := isUnit_conjTranspose_of_mem_unitaryGroup ⟨V, hV_unitary⟩
  have hD_isUnit : IsUnit D := isUnit_diagonal_of_ne_zero fun i ↦ by
    fin_cases i
    · norm_num
    · exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hB_isUnit : IsUnit B := hV_isUnit.mul hD_isUnit
  have hB'_isUnit : IsUnit B' := hB_isUnit.mul hV_conj_isUnit
  have hA_eq : A = diagonal ![1, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, V, Matrix.mul_apply, conjTranspose_apply, star_trivial, diagonal_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hA_pd : A.PosDef := by
    rw [hA_eq, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hD_herm : Dᴴ = D := by simp [D]
  have hsq_half : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hDAD : D * diagonal ![4, 1] * D = diagonal ![1, 1 / 2] := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i
    · simp; norm_num
    · simpa [mul_assoc] using congrArg (· * (1 : ℝ)) hsq_half
  have hB_calc : Bᴴ * A * B = diagonal ![1, 1 / 2] := by
    calc Bᴴ * A * B
        = Dᴴ * (Vᴴ * V) * diagonal ![4, 1] * (Vᴴ * V) * D := by
          simp only [B, A, conjTranspose_mul, Matrix.mul_assoc]
      _ = D * diagonal ![4, 1] * D := by rw [hV_mul, hD_herm, Matrix.mul_one, Matrix.mul_one]
      _ = diagonal ![1, 1 / 2] := hDAD
  have hB'_calc : B'ᴴ * A * B' = V * diagonal ![1, 1 / 2] * Vᴴ := by
    calc B'ᴴ * A * B'
        = V * (Dᴴ * (Vᴴ * V) * diagonal ![4, 1] * (Vᴴ * V) * D) * Vᴴ := by
          simp only [B', A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V * (D * diagonal ![4, 1] * D) * Vᴴ := by
          rw [hV_mul, hD_herm, Matrix.mul_one, Matrix.mul_one]
      _ = V * diagonal ![1, 1 / 2] * Vᴴ := by rw [hDAD]
  have hne : Bᴴ * A * B ≠ V * diagonal ![1, 1 / 2] * Vᴴ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hB_calc] at h00
    simp only [V, Matrix.mul_apply, conjTranspose_apply, star_trivial, diagonal_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  exact ⟨hA_pd, hV_unitary, hB_isUnit, hB'_isUnit, hne, hB'_calc⟩

end NonsingularMul

end Papers.arxiv_2407_21594
