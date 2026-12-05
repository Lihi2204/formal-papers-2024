module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2409_01244.Defs

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-! # Unmodified Cycle-Star Spectrum, Schur Secular Equations, and Bordered Star Matrices
Spectrum and spectral gap of `L_G`, Schur secular determinants `P_1`, `P_2` for `L_{G_p}`, explicit
resolvent `(L_2 - λ I)⁻¹`, and bordered-matrix lemmas from `arXiv:2409.01244v1` (Sections 4.1, 4.2,
5.1(i), 5.2, and Appendix B of `main.tex`), under standard Lean
axioms.
## Main declarations
- **Appendix B**: `det_fromBlocks_of_isUnit_bottomRight`, `inv_fromBlocks_of_isUnit_bottomRight`,
  `starBorderMatrix`, `det_starBorderMatrix`, `finrank_ker_starBorderMatrix_one`,
  `starBorderMatrixPrintedPos`, `lemmaB2_printed_sign_counterexample`.
- **Sections 4.1 & 4.2**: `cycleBlockL1`, `starBlockL2`, `charpoly_cycleLaplacian`,
  `spectrumComplex_cycleLaplacian`, `charpoly_starBlockL2_factored`, `spectrumComplex_starBlockL2`,
  `charpoly_unmodifiedLaplacian`, `spectrumComplex_unmodifiedLaplacian`,
  `rootMultiplicity_betaPlus_unmodifiedLaplacian`, `spectralGapRe_unmodifiedLaplacian`.
- **Sections 5.1(i) & 5.2**: `muFn`, `yFn`, `secularMatrixM1`, `secularP1`, `secularMatrixM2Raw`,
  `secularP2Raw`, `secularMatrixM2`, `secularP2`, `det_modifiedLaplacian_sub_eq_mul_secularP1`,
  `one_mem_spectrumComplex_modifiedLaplacian`, `inv_starBlockL2_sub_smul_one_apply`,
  `contDiffAt_secularP2`, `det_modifiedLaplacian_sub_eq_mul_secularP2`,
  `rootMultiplicity_one_modifiedLaplacian_iff_iteratedDeriv_secularP2`.
## Source correspondence
- Appendix B (`main.tex` lines 1478–1548): Lemmas B.1–B.2.
- Sections 4.1–4.2 (`main.tex` lines 539–653): Notation 5, Lemmas 1–2, Proposition 1, Remark 6.
- Sections 5.1(i), 5.2 (lines 710–720, 785–868): Definition 7(i), Remark 11, and Lemmas 11–14.
## Source notes
- In `arXiv:2409.01244v1`, Lemma B.2 (`main.tex` line 1516) typesets the bottom-left block of `M(λ)`
  as `\mathbf{1}_{m-1}` (`+ v_0` in line 1535) rather than `-\mathbf{1}_{m-1}` as in `L_2 - λ I`
  (line 557), `M_1(λ)` (line 1013), and (B.1) (line 1523); see `starBorderMatrixPrintedPos` and
  `lemmaB2_printed_sign_counterexample`. -/

@[expose] public section
namespace Papers.arxiv_2409_01244
open Finset Matrix Polynomial
open scoped Topology
/-! ### 1. Appendix B Technical Lemmas -/
/-- Determinant and inverse formulas for `2 × 2` block matrices via Schur complements. -/
theorem det_fromBlocks_of_isUnit_bottomRight {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) (hD : IsUnit D) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let _ := hD.invertible; simpa [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C D
theorem det_fromBlocks_of_isUnit_topLeft {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  let _ := hA.invertible; simpa [invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B C D
theorem inv_fromBlocks_of_isUnit_bottomRight {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) (hD : IsUnit D) (hE : IsUnit (A - B * D⁻¹ * C)) :
    IsUnit (fromBlocks A B C D) ∧ (fromBlocks A B C D)⁻¹ =
      fromBlocks (A - B * D⁻¹ * C)⁻¹ (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹)) (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let _ := hD.invertible; have hE' : IsUnit (A - B * ⅟D * C) := by
    simpa [invOf_eq_nonsing_inv] using hE
  let _ := hE'.invertible; let _ : Invertible (fromBlocks A B C D) := fromBlocks₂₂Invertible A B C D
  refine ⟨isUnit_of_invertible _, ?_⟩
  simpa [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C D

/-- Bordered `m × m` star-type matrix `M(λ)` with hub row perturbation `fX` and bottom-left column
`-\mathbf{1}_{m-1}`, together with its determinant, secular equation, and `λ = 1` kernels. -/
def starBorderMatrix (m : ℕ) (fX : Fin m → ℝ → ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ if i.1 = 0 then (if j.1 = 0 then (m : ℝ) - lam + fX i lam else -1 + fX j lam)
    else if j.1 = 0 then -1 else if i = j then 1 - lam else 0
@[simp, grind =] theorem starBorderMatrix_apply (m : ℕ) (fX : Fin m → ℝ → ℝ) (lam : ℝ)
    (i j : Fin m) : starBorderMatrix m fX lam i j =
      if i.1 = 0 then (if j.1 = 0 then (m : ℝ) - lam + fX i lam else -1 + fX j lam)
      else if j.1 = 0 then -1 else if i = j then 1 - lam else 0 := rfl
theorem det_starBorderMatrix {m : ℕ} (hm : 2 ≤ m) (fX : Fin m → ℝ → ℝ) (lam : ℝ) :
    (starBorderMatrix m fX lam).det = (1 - lam) ^ (m - 2) *
      (lam ^ 2 - (1 + (m : ℝ) + fX ⟨0, by omega⟩ lam) * lam + 1 + ∑ i : Fin m, fX i lam) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩; by_cases hlam : lam = 1
  · subst hlam; rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
    · rw [det_fin_two, Fin.sum_univ_two]; simp only [starBorderMatrix_apply, Fin.val_zero,
        Fin.val_one, one_ne_zero, ↓reduceIte]; norm_num; ring
    · rw [sub_self, zero_pow (by omega), zero_mul]; exact det_zero_of_row_eq (i := ⟨1, by omega⟩)
        (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) (by ext k; simp [starBorderMatrix_apply])
  · have hsub : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
    let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (by omega))
    let A : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ ((d + 1 : ℕ) : ℝ) - lam + fX 0 lam
    let B : Matrix (Fin 1) (Fin d) ℝ := of fun _ j ↦ -1 + fX j.succ lam
    let C : Matrix (Fin d) (Fin 1) ℝ := of fun _ _ ↦ -1
    let D : Matrix (Fin d) (Fin d) ℝ := (1 - lam) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hsubm : (starBorderMatrix (d + 1) fX lam).submatrix e e = fromBlocks A B C D := by
      ext (i | i) (j | j); exacts [by fin_cases i; fin_cases j; simp [e, A]; rfl,
        by fin_cases i; simp [e, B], by fin_cases j; simp [e, C],
        by rcases eq_or_ne i j with rfl | hij <;> [simp [e, D]; simp [e, D, hij]]]
    have hD_inv : D * ((1 - lam)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      dsimp [D]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ hsub, one_smul]
    have hD_unit : IsUnit D := (isUnit_iff_isUnit_det D).mpr (by simp [D, isUnit_iff_ne_zero, hsub])
    rw [← det_submatrix_equiv_self e, hsubm, det_fromBlocks_of_isUnit_bottomRight A B C D hD_unit,
      inv_eq_right_inv hD_inv, show D.det = (1 - lam) ^ d by simp [D]]
    have hBC : (B * ((1 - lam)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * C) 0 0 =
        -(1 - lam)⁻¹ * ∑ j : Fin d, (-1 + fX j.succ lam) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul]; simp only [B, C, of_apply, mul_neg, mul_one, sum_neg_distrib]; ring
    have hE : (A - B * ((1 - lam)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * C).det =
        ((d + 1 : ℕ) : ℝ) - lam + fX 0 lam + (1 - lam)⁻¹ * ∑ j : Fin d, (-1 + fX j.succ lam) := by
      rw [det_fin_one, Matrix.sub_apply, hBC]; simp [A]
    rw [hE, Fin.sum_univ_succ (fun i : Fin (d + 1) ↦ fX i lam), sum_add_distrib, sum_const,
      card_fin, nsmul_eq_mul, show d + 1 - 2 = d - 1 by omega,
      show (1 - lam) ^ d = (1 - lam) ^ (d - 1) * (1 - lam) by
        rw [← pow_succ, show d - 1 + 1 = d by omega]]
    change _ = (1 - lam) ^ (d - 1) * (lam ^ 2 - (1 + ((d + 1 : ℕ) : ℝ) + fX 0 lam) * lam + 1 +
      (fX 0 lam + ∑ i : Fin d, fX i.succ lam)); push_cast; field_simp [hsub]; ring
theorem exists_mulVec_starBorderMatrix_eq_zero_iff {m : ℕ} (hm : 4 ≤ m) (fX : Fin m → ℝ → ℝ)
    (lam₀ : ℝ) : (∃ v : Fin m → ℝ, v ≠ 0 ∧ starBorderMatrix m fX lam₀ *ᵥ v = 0) ↔ lam₀ = 1 ∨
      lam₀ ^ 2 - (1 + (m : ℝ) + fX ⟨0, by omega⟩ lam₀) * lam₀ + 1 + ∑ i : Fin m, fX i lam₀ = 0 := by
  rw [exists_mulVec_eq_zero_iff, det_starBorderMatrix (by omega) fX lam₀, mul_eq_zero,
    pow_eq_zero_iff (by omega : m - 2 ≠ 0), sub_eq_zero, eq_comm (a := (1 : ℝ))]
theorem hub_eq_zero_of_mulVec_starBorderMatrix_one {m : ℕ} (hm : 2 ≤ m) {fX : Fin m → ℝ → ℝ}
    {v : Fin m → ℝ} (hv : starBorderMatrix m fX 1 *ᵥ v = 0) : v ⟨0, by omega⟩ = 0 := by
  have h1 := congrFun hv ⟨1, by omega⟩; rw [mulVec, dotProduct, sum_eq_single ⟨0, by omega⟩] at h1
  exacts [by simp at h1; linarith, fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)],
    fun h ↦ (h (mem_univ _)).elim]
private lemma vecMul_starBorderMatrix_one_apply {m : ℕ} (hm : 1 ≤ m) (fX : Fin m → ℝ → ℝ)
    (v : Fin m → ℝ) (j : Fin m) : (v ᵥ* starBorderMatrix m fX 1) j =
      if j.1 = 0 then v ⟨0, by omega⟩ * ((m : ℝ) + fX ⟨0, by omega⟩ 1) - ∑ i : Fin m, v i
      else v ⟨0, by omega⟩ * (-1 + fX j 1) := by
  let i0 : Fin m := ⟨0, by omega⟩; rw [vecMul, dotProduct]; by_cases hj : j.1 = 0
  · rw [(Fin.ext hj : j = i0), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [i0]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, sum_eq_single i0]; exacts [by simp [i0, hj],
      fun k _ hk ↦ by simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h), hj],
      fun h ↦ (h (mem_univ _)).elim]
private lemma vecMul_starBorderMatrix_one_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) {fX : Fin m → ℝ → ℝ}
    (hX : ∃ i : Fin m, i.1 ≠ 0 ∧ fX i 1 ≠ 1) {v : Fin m → ℝ} :
    v ᵥ* starBorderMatrix m fX 1 = 0 ↔ v ⟨0, by omega⟩ = 0 ∧ ∑ i : Fin m, v i = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv0, hsum⟩ ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hXi₀⟩ := hX; have hi := congrFun hv i₀
    rw [vecMul_starBorderMatrix_one_apply (by omega), Pi.zero_apply,
      ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim] at hi
    have hv0 : v ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hi).resolve_right fun h ↦ hXi₀ (by linarith)
    have h0 := congrFun hv ⟨0, by omega⟩
    rw [vecMul_starBorderMatrix_one_apply (by omega), Pi.zero_apply] at h0
    simp only [↓reduceIte, hv0, zero_mul, zero_sub, neg_eq_zero] at h0; exact ⟨hv0, h0⟩
  · ext j; rw [vecMul_starBorderMatrix_one_apply (by omega), Pi.zero_apply]; split_ifs <;> simp [*]
theorem hub_eq_zero_of_vecMul_starBorderMatrix_one {m : ℕ} (hm : 4 ≤ m) {fX : Fin m → ℝ → ℝ}
    (hX : ∃ i : Fin m, i.1 ≠ 0 ∧ fX i 1 ≠ 1) {v : Fin m → ℝ}
    (hv : v ᵥ* starBorderMatrix m fX 1 = 0) : v ⟨0, by omega⟩ = 0 ∧ ∑ i : Fin m, v i = 0 :=
  (vecMul_starBorderMatrix_one_eq_zero_iff (by omega) hX).mp hv
private lemma finrank_ker_eq_finrank_ker_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    Module.finrank ℝ (LinearMap.ker (toLin' M)) = Module.finrank ℝ (LinearMap.ker (toLin' Mᵀ)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' M)
  have h2 := LinearMap.finrank_range_add_finrank_ker (toLin' Mᵀ)
  have hr : Module.finrank ℝ (LinearMap.range (toLin' Mᵀ)) =
    Module.finrank ℝ (LinearMap.range (toLin' M)) := M.rank_transpose; omega
theorem finrank_ker_transpose_starBorderMatrix_one {m : ℕ} (hm : 4 ≤ m) {fX : Fin m → ℝ → ℝ}
    (hX : ∃ i : Fin m, i.1 ≠ 0 ∧ fX i 1 ≠ 1) :
    Module.finrank ℝ (LinearMap.ker (toLin' (starBorderMatrix m fX 1)ᵀ)) = m - 2 := by
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (LinearMap.proj ⟨0, by omega⟩)
    { toFun := fun v ↦ ∑ i : Fin m, v i, map_add' := fun _ _ ↦ sum_add_distrib,
      map_smul' := fun c v ↦ by simp [mul_sum] }
  have hker : LinearMap.ker (toLin' (starBorderMatrix m fX 1)ᵀ) = LinearMap.ker φ := by
    ext v; rw [LinearMap.mem_ker, toLin'_apply, mulVec_transpose,
      vecMul_starBorderMatrix_one_eq_zero_iff (by omega) hX, LinearMap.mem_ker]
    simp [φ, Prod.ext_iff]
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩; let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨Function.update (Function.update (0 : Fin m → ℝ) i1 (b - a)) i0 a,
      Prod.ext (by simp [φ, i0]) ?_⟩
    change ∑ i : Fin m, Function.update (Function.update (0 : Fin m → ℝ) i1 (b - a)) i0 a i = b
    rw [sum_eq_add i0 i1 h01]; exacts [by simp [h01.symm], fun c _ hc ↦ by simp [hc.1, hc.2],
      fun h ↦ (h (mem_univ _)).elim, fun h ↦ (h (mem_univ _)).elim]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at hrn; rw [hker]; omega
theorem finrank_ker_starBorderMatrix_one {m : ℕ} (hm : 4 ≤ m) {fX : Fin m → ℝ → ℝ}
    (hX : ∃ i : Fin m, i.1 ≠ 0 ∧ fX i 1 ≠ 1) :
    Module.finrank ℝ (LinearMap.ker (toLin' (starBorderMatrix m fX 1))) = m - 2 := by
  rw [finrank_ker_eq_finrank_ker_transpose, finrank_ker_transpose_starBorderMatrix_one hm hX]

/-- Literal printed version of the matrix in Lemma B.2 with `+\mathbf{1}_{m-1}` in column `0`,
its secular equation, and the `m = 4, fX = 0` counterexample to (B.1). -/
def starBorderMatrixPrintedPos (m : ℕ) (fX : Fin m → ℝ → ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ if i.1 = 0 then (if j.1 = 0 then (m : ℝ) - lam + fX i lam else -1 + fX j lam)
    else if j.1 = 0 then 1 else if i = j then 1 - lam else 0
@[simp, grind =] theorem starBorderMatrixPrintedPos_apply (m : ℕ) (fX : Fin m → ℝ → ℝ) (lam : ℝ)
    (i j : Fin m) : starBorderMatrixPrintedPos m fX lam i j =
      if i.1 = 0 then (if j.1 = 0 then (m : ℝ) - lam + fX i lam else -1 + fX j lam)
      else if j.1 = 0 then 1 else if i = j then 1 - lam else 0 := rfl
theorem exists_mulVec_starBorderMatrixPrintedPos_eq_zero_iff {m : ℕ} (hm : 4 ≤ m)
    (fX : Fin m → ℝ → ℝ) (lam₀ : ℝ) :
    (∃ v : Fin m → ℝ, v ≠ 0 ∧ starBorderMatrixPrintedPos m fX lam₀ *ᵥ v = 0) ↔
      lam₀ = 1 ∨ lam₀ ^ 2 - (1 + (m : ℝ) + fX ⟨0, by omega⟩ lam₀) * lam₀ + (2 * (m : ℝ) - 1 +
        fX ⟨0, by omega⟩ lam₀ - ∑ i ∈ univ.filter (fun i : Fin m ↦ i.1 ≠ 0), fX i lam₀) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal fun i ↦ if i.1 = 0 then -1 else 1
  let X' : Fin (d + 1) → ℝ → ℝ := fun i lam ↦ if i.1 = 0 then fX i lam else 2 - fX i lam
  have hsim : starBorderMatrixPrintedPos (d + 1) fX lam₀ =
      D * starBorderMatrix (d + 1) X' lam₀ * D := by
    ext i j; simp only [D, X', mul_diagonal, diagonal_mul, starBorderMatrixPrintedPos_apply,
      starBorderMatrix_apply]; by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]
    ring
  have hD2 : D.det * D.det = 1 := by
    rw [← det_mul, show D * D = 1 by
      ext i j; by_cases hij : i = j <;> [subst hij; simp [D, hij]]
      simp only [D, diagonal_mul, diagonal_apply_eq, one_apply_eq]; split_ifs <;> norm_num, det_one]
  have hsumX' : 1 + ∑ i : Fin (d + 1), X' i lam₀ = 2 * ((d + 1 : ℕ) : ℝ) - 1 + fX 0 lam₀ -
      ∑ i ∈ univ.filter (fun i : Fin (d + 1) ↦ i.1 ≠ 0), fX i lam₀ := by
    rw [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [X', sum_sub_distrib]; ring
  rw [exists_mulVec_eq_zero_iff, hsim, det_mul, det_mul, mul_right_comm, hD2, one_mul,
    ← exists_mulVec_eq_zero_iff, exists_mulVec_starBorderMatrix_eq_zero_iff hm X' lam₀]
  rw [show (0 : Fin (d + 1)) = ⟨0, by omega⟩ from rfl] at hsumX'
  rw [show X' ⟨0, by omega⟩ lam₀ = fX ⟨0, by omega⟩ lam₀ from rfl]
  exact or_congr_right ⟨fun h ↦ by linarith [hsumX'], fun h ↦ by linarith [hsumX']⟩
theorem lemmaB2_printed_sign_counterexample : let lam₀ := betaPlus 4 1
    4 ≤ (4 : ℕ) ∧ lam₀ ^ 2 - (1 + (4 : ℝ) + (0 : Fin 4 → ℝ → ℝ) ⟨0, by omega⟩ lam₀) * lam₀ + 1 +
      ∑ i : Fin 4, (0 : Fin 4 → ℝ → ℝ) i lam₀ = 0 ∧
      ∀ v : Fin 4 → ℝ, starBorderMatrixPrintedPos 4 0 lam₀ *ᵥ v = 0 → v = 0 := by
  dsimp only
  have hquad := (starQuad_eq_zero_iff (m := 4) (w := 1) (by omega) (by positivity)).mpr (.inr rfl)
  rw [starQuad_def] at hquad
  have hgt : 4 < betaPlus 4 1 := four_lt_betaPlus (by omega) (by norm_num)
  refine ⟨le_rfl, by norm_num at hquad ⊢; linarith, fun v hv ↦ ?_⟩; by_contra hv0
  have hex := (exists_mulVec_starBorderMatrixPrintedPos_eq_zero_iff (by omega) 0
    (betaPlus 4 1)).mp ⟨v, hv0, hv⟩
  simp only [Pi.zero_apply, sum_const_zero, add_zero, sub_zero] at hex
  norm_num at hquad hex; rcases hex with h1 | h2 <;> linarith

/-! ### 2. Sections 4.1 & 4.2 Unmodified Spectrum and Spectral Gap -/
/-- Perturbed cycle block `L_1 = L_{C_n} + D_Δ` and perturbed star block `L_2 = L_{S_m} + D_C`. -/
def cycleBlockL1 (n : ℕ) (delta : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cycleLaplacian n + modDiag n delta
lemma cycleBlockL1_def (n : ℕ) (delta : ℝ) :
    cycleBlockL1 n delta = cycleLaplacian n + modDiag n delta := rfl
@[simp] theorem cycleBlockL1_zero (n : ℕ) : cycleBlockL1 n 0 = cycleLaplacian n := by
  simp [cycleBlockL1_def]
/-- Perturbed star block `L_2(w) = L_{S_m} + D_C(w)`. -/
def starBlockL2 (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ := starLaplacian m + cutsetDiag m w
lemma starBlockL2_def (m : ℕ) (w : ℝ) : starBlockL2 m w = starLaplacian m + cutsetDiag m w := rfl
theorem modifiedLaplacian_eq_fromBlocks_blocks (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) :
    modifiedLaplacian n m wVec deltaVec = fromBlocks (cycleBlockL1 n (modSum deltaVec))
      (-modMatrix n deltaVec) (-cutsetMatrix m wVec) (starBlockL2 m (cutsetSum wVec)) :=
  modifiedLaplacian_eq_fromBlocks n m wVec deltaVec
theorem unmodifiedLaplacian_eq_fromBlocks_blocks (n m : ℕ) (wVec : Fin n → ℝ) :
    unmodifiedLaplacian n m wVec =
      fromBlocks (cycleLaplacian n) 0 (-cutsetMatrix m wVec) (starBlockL2 m (cutsetSum wVec)) :=
  unmodifiedLaplacian_eq_fromBlocks n m wVec

/-- Spectrum and root multiplicities of `cycleLaplacian n` (`3 ≤ n`). -/
theorem cycleLaplacian_eq_two_smul_one_sub_adjMatrix {n : ℕ} (hn : 3 ≤ n) :
    cycleLaplacian n = (2 : ℝ) • 1 - (SimpleGraph.cycleGraph n).adjMatrix ℝ := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · simp [cycleLaplacian_diag hn]
  · rw [cycleLaplacian_apply_of_ne hij]; simp [hij, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
private lemma cos_cycleFourierFreq_eq {n : ℕ} (hn : 0 < n) (k : Fin n) :
    Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) := by
  rw [SimpleGraph.cycleFourierFreq_apply]; split_ifs with hk; · rfl
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show 2 * Real.pi * ((n - k.1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi -
    2 * Real.pi * (k.1 : ℝ) / (n : ℝ) by rw [Nat.cast_sub k.isLt.le]; field_simp [hn_ne],
    Real.cos_two_pi_sub]
private lemma roots_charpoly_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly.roots = (univ : Finset (Fin n)).val.map
      (fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))) := by
  ext θ; rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph hn, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun k _ ↦ by
    rw [cos_cycleFourierFreq_eq (by omega) k, eq_comm])
theorem charpoly_cycleLaplacian {n : ℕ} (hn : 3 ≤ n) : (cycleLaplacian n).charpoly =
    ∏ j : Fin n, (X - C (2 - 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)))) := by
  let A : Matrix (Fin n) (Fin n) ℝ := (SimpleGraph.cycleGraph n).adjMatrix ℝ
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, SimpleGraph.transpose_adjMatrix]
  have haeval : cycleLaplacian n = aeval A (C 2 - X : ℝ[X]) := by
    rw [cycleLaplacian_eq_two_smul_one_sub_adjMatrix hn, map_sub, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one]
  rw [haeval, charpoly_aeval_eq_prod_roots_charpoly_of_splits hA_herm.splits_charpoly,
    roots_charpoly_adjMatrix_cycleGraph hn, Finset.prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_C, eval_X]
private lemma two_sub_two_cos_eq_alpha {n : ℕ} (j : ℕ) :
    2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) = alpha n (2 * j) := by
  rw [alpha_def]; push_cast; ring_nf
private lemma alpha_two_mul_sub {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    alpha n (2 * (n - k)) = alpha n (2 * k) := by
  rw [← two_sub_two_cos_eq_alpha, ← two_sub_two_cos_eq_alpha]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show 2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi -
    2 * Real.pi * (k : ℝ) / (n : ℝ) by rw [Nat.cast_sub hk]; field_simp [hn_ne],
    Real.cos_two_pi_sub]
theorem hasRealSpectrum_cycleLaplacian {n : ℕ} (hn : 3 ≤ n) :
    hasRealSpectrum (cycleLaplacian n) := by
  rw [hasRealSpectrum_iff_splits, charpoly_cycleLaplacian hn]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _
private lemma rootMultiplicity_cycleLaplacian_eq_count {n : ℕ} (hn : 3 ≤ n) (μ : ℝ) :
    rootMultiplicity μ (cycleLaplacian n).charpoly =
      Module.finrank ℝ ((SimpleGraph.cycleGraph n).adjEuclideanEigenspace (2 - μ)) := by
  rw [SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    roots_charpoly_adjMatrix_cycleGraph hn, ← count_roots]
  let s := (univ : Finset (Fin n)).val.map
    (fun j : Fin n ↦ 2 - 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)))
  have hc : (cycleLaplacian n).charpoly = (s.map (fun r : ℝ ↦ X - C r)).prod := by
    rw [charpoly_cycleLaplacian hn, Finset.prod]; simp only [s, Multiset.map_map, Function.comp_def]
  have hroots : (cycleLaplacian n).charpoly.roots = ((univ : Finset (Fin n)).val.map
      (fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)))).map (2 - ·) := by
    rw [hc, roots_multiset_prod_X_sub_C]; simp only [s, Multiset.map_map, Function.comp_def]
  rw [hroots, show μ = 2 - (2 - μ) by ring,
    Multiset.count_map_eq_count' (fun x : ℝ ↦ 2 - x) _ (fun a b h ↦ by linarith)]; ring_nf
theorem rootMultiplicity_cycleLaplacian_zero {n : ℕ} (hn : 3 ≤ n) :
    rootMultiplicity 0 (cycleLaplacian n).charpoly = 1 := by
  rw [rootMultiplicity_cycleLaplacian_eq_count hn, sub_zero]
  exact SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_two hn
theorem rootMultiplicity_cycleLaplacian_four_of_even {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    rootMultiplicity 4 (cycleLaplacian n).charpoly = 1 := by
  rw [rootMultiplicity_cycleLaplacian_eq_count hn, show (2 : ℝ) - 4 = -2 by norm_num]
  exact SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even hn he
theorem rootMultiplicity_cycleLaplacian_four_of_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    rootMultiplicity 4 (cycleLaplacian n).charpoly = 0 := by
  rw [rootMultiplicity_cycleLaplacian_eq_count hn, show (2 : ℝ) - 4 = -2 by norm_num,
    SimpleGraph.adjEuclideanEigenspace_cycleGraph_neg_two_of_odd hn ho, finrank_bot]
theorem rootMultiplicity_cycleLaplacian_even {n : ℕ} (hn : 3 ≤ n) {l : ℕ} (hl0 : 0 < l)
    (hln : l < n) (he : Even l) : rootMultiplicity (alpha n l) (cycleLaplacian n).charpoly = 2 := by
  obtain ⟨k, hk⟩ := he; rw [show l = 2 * k by omega, rootMultiplicity_cycleLaplacian_eq_count hn,
    ← two_sub_two_cos_eq_alpha, sub_sub_cancel]
  exact SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_cos hn (by omega) (by omega)
theorem spectrumComplex_cycleLaplacian {n : ℕ} (hn : 3 ≤ n) :
    spectrumComplex (cycleLaplacian n) = {z : ℂ | ∃ l ≤ n, Even l ∧ z = (alpha n l : ℂ)} := by
  ext z; simp only [Set.mem_ofPred_eq]; refine ⟨fun hz ↦ ?_, ?_⟩
  · have hzre : (z.re : ℂ) = z := Complex.ext rfl (hasRealSpectrum_cycleLaplacian hn z hz).symm
    rw [← hzre, ofReal_mem_spectrumComplex_iff, charpoly_cycleLaplacian hn, IsRoot.def, eval_prod,
      prod_eq_zero_iff] at hz
    obtain ⟨j, -, hj⟩ := hz; simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [two_sub_two_cos_eq_alpha] at hj
    exact if hle : 2 * j.1 ≤ n then ⟨2 * j.1, hle, even_two_mul j.1, by rw [← hzre, hj]⟩
      else ⟨2 * (n - j.1), by omega, even_two_mul _, by
        rw [alpha_two_mul_sub (by omega) j.isLt.le, ← hzre, hj]⟩
  · rintro ⟨l, hln, ⟨k, rfl⟩, rfl⟩
    rw [ofReal_mem_spectrumComplex_iff, charpoly_cycleLaplacian hn, IsRoot.def, eval_prod,
      prod_eq_zero_iff, show k + k = 2 * k by omega]; by_cases hkn : k < n
    · exact ⟨⟨k, hkn⟩, mem_univ _, by simp [two_sub_two_cos_eq_alpha]⟩
    · rw [show k = 0 by omega]; exact ⟨⟨0, by omega⟩, mem_univ _, by simp⟩

/-- Characteristic polynomial, spectrum, and root multiplicities of `starBlockL2 m w`. -/
theorem starBlockL2_sub_smul_one_eq_starBorderMatrix {m : ℕ} (hm : 1 ≤ m) (w lam : ℝ) :
    starBlockL2 m w - lam • 1 =
      starBorderMatrix m (fun i _ ↦ if i.1 = 0 then w - 1 else 0) lam := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · by_cases hi0 : i.1 = 0 <;> [(simp [starBlockL2_def, starLaplacian_diag_hub hm hi0, hi0]; ring);
      simp [starBlockL2_def, starLaplacian_diag_leaf hi0, hi0]]
  · rw [starBlockL2_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero, sub_zero, cutsetDiag_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), add_zero, starLaplacian_apply_of_ne hij,
      starBorderMatrix_apply]; by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    exacts [(hij (Fin.ext (hi0.trans hj0.symm))).elim, by simp [hi0, hj0],
      by simp [hi0, hj0], by simp [hi0, hj0, hij]]
theorem det_starBlockL2_sub_smul_one {m : ℕ} (hm : 2 ≤ m) (w lam : ℝ) :
    (starBlockL2 m w - lam • 1).det = (1 - lam) ^ (m - 2) * starQuad m w lam := by
  rw [starBlockL2_sub_smul_one_eq_starBorderMatrix (by omega) w lam, det_starBorderMatrix hm,
    sum_eq_single (⟨0, by omega⟩ : Fin m)]
  exacts [by simp only [↓reduceIte, starQuad_def]; ring,
    fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)], fun h ↦ (h (mem_univ _)).elim]
private lemma det_sub_smul_one_eq_sign_eval_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (lam : ℝ) :
    (M - lam • 1).det = (-1 : ℝ) ^ Fintype.card V * M.charpoly.eval lam := by
  rw [show M - lam • (1 : Matrix V V ℝ) = -(Matrix.scalar V lam - M) by
    ext i j; rcases eq_or_ne i j with rfl | hij <;>
      [simp [scalar_apply, sub_eq_add_neg, add_comm]; simp [hij]], det_neg, eval_charpoly]
theorem charpoly_starBlockL2 {m : ℕ} (hm : 2 ≤ m) (w : ℝ) : (starBlockL2 m w).charpoly =
    (X - 1) ^ (m - 2) * (X ^ 2 - C ((m : ℝ) + w) * X + C w) := by
  refine Polynomial.funext fun lam ↦ ?_
  have hdet := congrArg ((-1 : ℝ) ^ m * ·) (det_starBlockL2_sub_smul_one hm w lam)
  rw [det_sub_smul_one_eq_sign_eval_charpoly, Fintype.card_fin, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, ← mul_assoc] at hdet
  set k := m - 2; have hm_eq : (-1 : ℝ) ^ m * (1 - lam) ^ k = (lam - 1) ^ k := by
    rw [show m = k + 2 by omega, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one, ← mul_pow]
    congr 1; ring
  rw [hdet, hm_eq, starQuad_def]; simp [eval_mul, eval_pow, eval_sub, eval_add]
theorem charpoly_starBlockL2_factored {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    (starBlockL2 m w).charpoly =
      (X - 1) ^ (m - 2) * (X - C (betaMinus m w)) * (X - C (betaPlus m w)) := by
  rw [charpoly_starBlockL2 (by omega), mul_assoc]; congr 1; refine Polynomial.funext fun lam ↦ ?_
  have h := starQuad_eq_mul_sub hm hw lam; rw [starQuad_def] at h
  simpa [eval_mul, eval_sub, eval_add, eval_pow] using h
private lemma one_lt_betaPlus {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) : 1 < betaPlus m w :=
  ((starQuad_lt_zero_iff hm hw).mp
    (by rw [starQuad_def]; linarith [Nat.ofNat_le_cast (α := ℝ).mpr hm])).2
theorem hasRealSpectrum_starBlockL2 {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    hasRealSpectrum (starBlockL2 m w) := by
  rw [hasRealSpectrum_iff_splits, charpoly_starBlockL2_factored hm hw,
    show (X - (1 : ℝ[X])) = X - C (1 : ℝ) by simp]
  exact (((Splits.X_sub_C (1 : ℝ)).pow (m - 2)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
theorem spectrumComplex_starBlockL2 {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    spectrumComplex (starBlockL2 m w) = {(betaMinus m w : ℂ), 1, (betaPlus m w : ℂ)} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hzre : (z.re : ℂ) = z := Complex.ext rfl (hasRealSpectrum_starBlockL2 hm hw z hz).symm
    rw [← hzre, ofReal_mem_spectrumComplex_iff, charpoly_starBlockL2_factored hm hw,
      IsRoot.def] at hz
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, mul_eq_zero,
      pow_eq_zero_iff (by omega : m - 2 ≠ 0), sub_eq_zero] at hz; rcases hz with (h1 | h2) | h3
    exacts [.inr (.inl (by rw [← hzre, h1, Complex.ofReal_one])), .inl (by rw [← hzre, h2]),
      .inr (.inr (by rw [← hzre, h3]))]
  · have hmem : ∀ r : ℝ, ((starBlockL2 m w).charpoly).IsRoot r →
        (r : ℂ) ∈ spectrumComplex (starBlockL2 m w) := fun _ ↦ ofReal_mem_spectrumComplex_iff.mpr
    rcases hz with rfl | rfl | rfl
    · exact hmem _ (by rw [charpoly_starBlockL2_factored hm hw, IsRoot.def]; simp)
    · simpa using hmem 1 (by
        rw [charpoly_starBlockL2_factored hm hw, IsRoot.def]
        simp [zero_pow (by omega : m - 2 ≠ 0)])
    · exact hmem _ (by rw [charpoly_starBlockL2_factored hm hw, IsRoot.def]; simp)
private lemma rootMultiplicity_starBlockL2_eq {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) (r : ℝ) :
    rootMultiplicity r (starBlockL2 m w).charpoly = (if r = 1 then m - 2 else 0) +
      (if r = betaMinus m w then 1 else 0) + (if r = betaPlus m w then 1 else 0) := by
  have hp0 := (starBlockL2 m w).charpoly_monic.ne_zero
  rw [charpoly_starBlockL2_factored hm hw] at hp0 ⊢
  rw [rootMultiplicity_mul hp0, rootMultiplicity_mul (left_ne_zero_of_mul hp0),
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]; congr 2; by_cases h : r = 1
  · subst h; rw [ite_eq_left_iff.mpr fun f ↦ (f rfl).elim,
      show (X - (1 : ℝ[X])) = X - C (1 : ℝ) by simp, rootMultiplicity_X_sub_C_pow]
  · rw [ite_eq_right_iff.mpr fun e ↦ (h e).elim]; exact rootMultiplicity_eq_zero (by
      rw [IsRoot.def]; simp [pow_eq_zero_iff (by omega : m - 2 ≠ 0), sub_eq_zero, h])
theorem rootMultiplicity_starBlockL2_betaMinus {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    rootMultiplicity (betaMinus m w) (starBlockL2 m w).charpoly = 1 := by
  rw [rootMultiplicity_starBlockL2_eq hm hw]
  simp [(betaMinus_lt_one hm hw).ne, (betaMinus_lt_betaPlus hm hw).ne]
theorem rootMultiplicity_starBlockL2_betaPlus {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    rootMultiplicity (betaPlus m w) (starBlockL2 m w).charpoly = 1 := by
  rw [rootMultiplicity_starBlockL2_eq hm hw]
  simp [(one_lt_betaPlus hm hw).ne', (betaMinus_lt_betaPlus hm hw).ne']
theorem rootMultiplicity_starBlockL2_one {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    rootMultiplicity 1 (starBlockL2 m w).charpoly = m - 2 := by
  rw [rootMultiplicity_starBlockL2_eq hm hw]
  simp [(betaMinus_lt_one hm hw).ne', (one_lt_betaPlus hm hw).ne]

/-- Characteristic polynomial, real spectrum, eigenvalue set, `β⁺` simplicity, and spectral gap of
the unmodified cycle-star Laplacian `L_G`. -/
theorem charpoly_unmodifiedLaplacian (n m : ℕ) (wVec : Fin n → ℝ) :
    (unmodifiedLaplacian n m wVec).charpoly =
      (cycleLaplacian n).charpoly * (starBlockL2 m (cutsetSum wVec)).charpoly := by
  rw [unmodifiedLaplacian_eq_fromBlocks_blocks, charpoly_fromBlocks_zero₁₂]
theorem hasRealSpectrum_unmodifiedLaplacian {n m : ℕ} {wVec : Fin n → ℝ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (hw : 0 ≤ cutsetSum wVec) : hasRealSpectrum (unmodifiedLaplacian n m wVec) := by
  rw [hasRealSpectrum_iff_splits, charpoly_unmodifiedLaplacian]
  exact ((hasRealSpectrum_iff_splits.mp (hasRealSpectrum_cycleLaplacian hn))).mul
    (hasRealSpectrum_iff_splits.mp (hasRealSpectrum_starBlockL2 hm hw))
theorem spectrumComplex_unmodifiedLaplacian {n m : ℕ} {wVec : Fin n → ℝ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (hw : 0 ≤ cutsetSum wVec) : spectrumComplex (unmodifiedLaplacian n m wVec) =
      {z : ℂ | ∃ l ≤ n, Even l ∧ z = (alpha n l : ℂ)} ∪
        {(betaMinus m (cutsetSum wVec) : ℂ), 1, (betaPlus m (cutsetSum wVec) : ℂ)} := by
  ext z; rw [mem_spectrumComplex_iff, charpoly_unmodifiedLaplacian, Polynomial.map_mul, IsRoot.def,
    eval_mul, mul_eq_zero, ← IsRoot.def, ← IsRoot.def, ← mem_spectrumComplex_iff,
    ← mem_spectrumComplex_iff, spectrumComplex_cycleLaplacian hn, spectrumComplex_starBlockL2 hm hw,
    Set.mem_union]
theorem rootMultiplicity_betaPlus_unmodifiedLaplacian {n m : ℕ} {wVec : Fin n → ℝ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (hw_pos : 0 < cutsetSum wVec) :
    rootMultiplicity (betaPlus m (cutsetSum wVec)) (unmodifiedLaplacian n m wVec).charpoly = 1 := by
  have hgt4 : 4 < betaPlus m (cutsetSum wVec) := four_lt_betaPlus hm hw_pos
  have hnot_cyc : ¬ ((cycleLaplacian n).charpoly).IsRoot (betaPlus m (cutsetSum wVec)) := by
    rw [← ofReal_mem_spectrumComplex_iff, spectrumComplex_cycleLaplacian hn]
    rintro ⟨l, -, -, hl⟩; linarith [Complex.ofReal_injective hl, alpha_le_four n l]
  rw [charpoly_unmodifiedLaplacian, rootMultiplicity_mul (mul_ne_zero
    (cycleLaplacian n).charpoly_monic.ne_zero
    (starBlockL2 m (cutsetSum wVec)).charpoly_monic.ne_zero),
    rootMultiplicity_eq_zero hnot_cyc, zero_add, rootMultiplicity_starBlockL2_betaPlus hm hw_pos.le]
theorem spectralGapRe_unmodifiedLaplacian {n m : ℕ} {wVec : Fin n → ℝ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hw_pos : 0 < cutsetSum wVec) : spectralGapRe (unmodifiedLaplacian n m wVec) =
      min (alpha n 2) (betaMinus m (cutsetSum wVec)) := by
  set w := cutsetSum wVec; have hb_pos : 0 < betaMinus m w := betaMinus_pos hm hw_pos
  have ha2_pos : 0 < alpha n 2 := alpha_pos (by omega) (by omega)
  have hnot0_star : ¬ ((starBlockL2 m w).charpoly).IsRoot 0 := by
    rw [← ofReal_mem_spectrumComplex_iff, spectrumComplex_starBlockL2 hm hw_pos.le]
    rintro (h | h | h); exacts [hb_pos.ne' (Complex.ofReal_injective h.symm), by simp at h,
      by linarith [Complex.ofReal_injective h.symm, four_lt_betaPlus hm hw_pos]]
  have hmult0 : rootMultiplicity 0 (unmodifiedLaplacian n m wVec).charpoly = 1 := by
    rw [charpoly_unmodifiedLaplacian, rootMultiplicity_mul (mul_ne_zero
      (cycleLaplacian n).charpoly_monic.ne_zero (starBlockL2 m w).charpoly_monic.ne_zero),
      rootMultiplicity_cycleLaplacian_zero hn, rootMultiplicity_eq_zero hnot0_star, add_zero]
  have hlower : ∀ z ∈ spectrumComplex (unmodifiedLaplacian n m wVec), z ≠ 0 →
      min (alpha n 2) (betaMinus m w) ≤ z.re := by
    intro z hz hzne; rw [spectrumComplex_unmodifiedLaplacian hn hm hw_pos.le] at hz
    rcases hz with ⟨l, hln, ⟨k, rfl⟩, rfl⟩ | (rfl | rfl | rfl)
    · have hl2 : 2 ≤ k + k := by
        by_contra hlt; rw [show k = 0 by omega] at hzne; exact hzne (by simp)
      simpa using (min_le_left _ _).trans
        ((alpha_strictMonoOn (by omega : n ≠ 0)).monotoneOn (by simp; omega) hln hl2)
    · rw [Complex.ofReal_re]; exact min_le_right _ _
    · rw [Complex.one_re]; exact (min_le_right _ _).trans (betaMinus_lt_one hm hw_pos.le).le
    · rw [Complex.ofReal_re]; exact (min_le_right _ _).trans (betaMinus_lt_betaPlus hm hw_pos.le).le
  obtain ⟨-, -, ⟨z₀, ⟨hz₀_mem, hz₀_ne⟩, hz₀_re⟩, hle_all, -⟩ :=
    spectralGapRe_characterizations (by simp [Fintype.card_sum]; omega) hmult0
      (fun z hz hzne ↦ (lt_min ha2_pos hb_pos).trans_le (hlower z hz hzne))
  have ha2_mem : (alpha n 2 : ℂ) ∈ spectrumComplex (unmodifiedLaplacian n m wVec) :=
    (spectrumComplex_unmodifiedLaplacian hn hm hw_pos.le).symm ▸ .inl ⟨2, by omega, even_two, rfl⟩
  have hb_mem : (betaMinus m w : ℂ) ∈ spectrumComplex (unmodifiedLaplacian n m wVec) :=
    (spectrumComplex_unmodifiedLaplacian hn hm hw_pos.le).symm ▸ .inr (.inl rfl)
  exact le_antisymm
    (le_min (by simpa using hle_all _ ha2_mem (Complex.ofReal_ne_zero.mpr ha2_pos.ne'))
      (by simpa using hle_all _ hb_mem (Complex.ofReal_ne_zero.mpr hb_pos.ne')))
    (hz₀_re ▸ hlower z₀ hz₀_mem hz₀_ne)

/-! ### 3. Sections 5.1(i) & 5.2 General Secular Equations and `(L_2 - λ I)⁻¹` -/
/-- Auxiliary rational functions `μ(λ)`, `y(λ)` and Schur-complement secular matrices/determinants
`M_1`, `P_1`, `M_2`, `P_2`. -/
noncomputable def muFn (m : ℕ) (w lam : ℝ) : ℝ := (1 - lam) / starQuad m w lam
lemma muFn_def (m : ℕ) (w lam : ℝ) : muFn m w lam = (1 - lam) / starQuad m w lam := rfl
/-- Coupling rational factor `y(λ) = (δ - δ₀ λ) / (λ^2 - (m + w) λ + w)`. -/
noncomputable def yFn (m : ℕ) (w delta0 delta lam : ℝ) : ℝ :=
  (delta - delta0 * lam) / starQuad m w lam
lemma yFn_def (m : ℕ) (w delta0 delta lam : ℝ) :
    yFn m w delta0 delta lam = (delta - delta0 * lam) / starQuad m w lam := rfl
/-- Schur complement matrix `M_1(λ) = L_2 - λ I - C (L_1 - λ I)⁻¹ Δ`. -/
noncomputable def secularMatrixM1 (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ)
    (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ := starBlockL2 m (cutsetSum wVec) - lam • 1 -
      cutsetMatrix m wVec * (cycleBlockL1 n (modSum deltaVec) - lam • 1)⁻¹ * modMatrix n deltaVec
/-- Secular determinant `P_1(λ) = det(M_1(λ))`. -/
noncomputable def secularP1 (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) (lam : ℝ) : ℝ :=
  (secularMatrixM1 n m wVec deltaVec lam).det
/-- Raw Schur complement matrix `L_1 - λ I - Δ (L_2 - λ I)⁻¹ C`. -/
noncomputable def secularMatrixM2Raw (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ)
    (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ := cycleBlockL1 n (modSum deltaVec) - lam • 1 -
      modMatrix n deltaVec * (starBlockL2 m (cutsetSum wVec) - lam • 1)⁻¹ * cutsetMatrix m wVec
/-- Raw secular determinant `det(secularMatrixM2Raw)`. -/
noncomputable def secularP2Raw (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) (lam : ℝ) : ℝ :=
  (secularMatrixM2Raw n m wVec deltaVec lam).det
/-- Smoothly extended Schur complement matrix `M_2(λ) = L_1 - λ I - y(λ) C`. -/
noncomputable def secularMatrixM2 (n m : ℕ) (wVec : Fin n → ℝ) (delta0 delta lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cycleBlockL1 n delta - lam • 1 - yFn m (cutsetSum wVec) delta0 delta lam • cutsetMatrix n wVec
/-- Smoothly extended secular determinant `P_2(λ) = det(M_2(λ))`. -/
noncomputable def secularP2 (n m : ℕ) (wVec : Fin n → ℝ) (delta0 delta lam : ℝ) : ℝ :=
  (secularMatrixM2 n m wVec delta0 delta lam).det
theorem ofReal_notMem_spectrumComplex_iff_isUnit {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {lam : ℝ} : (lam : ℂ) ∉ spectrumComplex M ↔ IsUnit (M - lam • 1) := by
  rw [ofReal_mem_spectrumComplex_iff, IsRoot.def, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_sub_smul_one_eq_sign_eval_charpoly, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨pow_ne_zero _ (by norm_num), h⟩, fun ⟨_, h⟩ ↦ h⟩
private lemma modifiedLaplacian_sub_smul_one_eq_fromBlocks (n m : ℕ) (wVec : Fin n → ℝ)
    (deltaVec : Fin m → ℝ) (lam : ℝ) : modifiedLaplacian n m wVec deltaVec - lam • 1 =
      fromBlocks (cycleBlockL1 n (modSum deltaVec) - lam • 1) (-modMatrix n deltaVec)
        (-cutsetMatrix m wVec) (starBlockL2 m (cutsetSum wVec) - lam • 1) := by
  rw [modifiedLaplacian_eq_fromBlocks_blocks]; ext (i | i) (j | j)
  exacts [by rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]], by simp, by simp,
    by rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]]

/-- Schur determinant factorizations and iterated-derivative multiplicity characterizations. -/
theorem det_modifiedLaplacian_sub_eq_mul_secularP1 {n m : ℕ} {wVec : Fin n → ℝ}
    {deltaVec : Fin m → ℝ} {lam : ℝ} (hL1 : IsUnit (cycleBlockL1 n (modSum deltaVec) - lam • 1)) :
    (modifiedLaplacian n m wVec deltaVec - lam • 1).det =
      (cycleBlockL1 n (modSum deltaVec) - lam • 1).det * secularP1 n m wVec deltaVec lam := by
  simp [modifiedLaplacian_sub_smul_one_eq_fromBlocks, det_fromBlocks_of_isUnit_topLeft _ _ _ _ hL1,
    secularP1, secularMatrixM1, Matrix.neg_mul, Matrix.mul_neg]
theorem det_modifiedLaplacian_sub_eq_mul_secularP2Raw {n m : ℕ} {wVec : Fin n → ℝ}
    {deltaVec : Fin m → ℝ} {lam : ℝ} (hL2 : IsUnit (starBlockL2 m (cutsetSum wVec) - lam • 1)) :
    (modifiedLaplacian n m wVec deltaVec - lam • 1).det =
      (starBlockL2 m (cutsetSum wVec) - lam • 1).det * secularP2Raw n m wVec deltaVec lam := by
  simp [modifiedLaplacian_sub_smul_one_eq_fromBlocks,
    det_fromBlocks_of_isUnit_bottomRight _ _ _ _ hL2, secularP2Raw, secularMatrixM2Raw,
    Matrix.neg_mul, Matrix.mul_neg]
private lemma rootMultiplicity_eq_iff_iteratedDeriv_of_eventuallyEq_div {P Q : ℝ[X]} (hP : P ≠ 0)
    {a : ℝ} (hQa : Q.eval a ≠ 0) {f : ℝ → ℝ} (hfg : f =ᶠ[𝓝 a] fun x ↦ P.eval x / Q.eval x)
    (k : ℕ) : rootMultiplicity a P = k ↔
      (∀ j < k, iteratedDeriv j f a = 0) ∧ iteratedDeriv k f a ≠ 0 := by
  set g : ℝ → ℝ := fun x ↦ P.eval x / Q.eval x; simp_rw [fun j ↦ hfg.iteratedDeriv_eq j]
  have hstep : ∀ j : ℕ, (∀ i < j, iteratedDeriv i g a = 0) →
      (X - C a) ^ j ∣ P ∧ ((X - C a) ^ (j + 1) ∣ P ↔ iteratedDeriv j g a = 0) := fun j hj ↦ by
    have hsum0 : ∑ i ∈ range j, C (iteratedDeriv i g a / (i.factorial : ℝ)) * (X - C a) ^ i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [hj i (mem_range.mp hi)]
    have hdvd_j := Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul (P := P) hQa j
    have hdvd_succ := Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul (P := P) hQa (j + 1)
    rw [hsum0, zero_mul, sub_zero] at hdvd_j; rw [sum_range_succ, hsum0, zero_add] at hdvd_succ
    refine ⟨hdvd_j, ?_⟩; rw [dvd_iff_dvd_of_dvd_sub hdvd_succ, pow_succ, show
      C (iteratedDeriv j g a / (j.factorial : ℝ)) * (X - C a) ^ j * Q =
        (X - C a) ^ j * (C (iteratedDeriv j g a / (j.factorial : ℝ)) * Q) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero j (X_sub_C_ne_zero a)), dvd_iff_isRoot, IsRoot.def,
      eval_mul, eval_C, mul_eq_zero, or_iff_left hQa, div_eq_zero_iff,
      or_iff_left (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
  rw [le_antisymm_iff, and_comm, le_rootMultiplicity_iff hP, rootMultiplicity_le_iff hP]
  refine ⟨fun ⟨hdk, hndk⟩ ↦ ?_,
    fun ⟨hall, hne⟩ ↦ ⟨(hstep k hall).1, fun hd ↦ hne ((hstep k hall).2.mp hd)⟩⟩
  have hall : ∀ m ≤ k, ∀ i < m, iteratedDeriv i g a = 0 := by
    intro m; induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      exact fun hm i hi ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim (ih (by omega) i)
        (· ▸ (hstep m (ih (by omega))).2.mp ((pow_dvd_pow (X - C a) hm).trans hdk))
  exact ⟨hall k le_rfl, fun hk0 ↦ hndk ((hstep k (hall k le_rfl)).2.mpr hk0)⟩
private lemma detPoly (V : Type*) [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    ∃ P : ℝ[X], P ≠ 0 ∧ (∀ x : ℝ, P.eval x = (M - x • 1).det) ∧
      ∀ a : ℝ, rootMultiplicity a P = rootMultiplicity a M.charpoly := by
  have hc : (-1 : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨C ((-1 : ℝ) ^ Fintype.card V) * M.charpoly,
    mul_ne_zero (C_ne_zero.mpr hc) M.charpoly_monic.ne_zero,
    fun x ↦ by rw [eval_mul, eval_C, det_sub_smul_one_eq_sign_eval_charpoly], fun a ↦ by
      rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) M.charpoly_monic.ne_zero),
        rootMultiplicity_C, zero_add]⟩
private lemma rootMultiplicity_iff_of_det_mul {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (M : Matrix U U ℝ) (L : Matrix V V ℝ) (f : ℝ → ℝ)
    (hdet : ∀ x, IsUnit (L - x • 1) → (M - x • 1).det = (L - x • 1).det * f x) {lam₀ : ℝ}
    (hL : (lam₀ : ℂ) ∉ spectrumComplex L) (k : ℕ) : rootMultiplicity lam₀ M.charpoly = k ↔
      (∀ j < k, iteratedDeriv j f lam₀ = 0) ∧ iteratedDeriv k f lam₀ ≠ 0 := by
  obtain ⟨P, hP0, hPeval, hPmult⟩ := detPoly U M; obtain ⟨Q, -, hQeval, -⟩ := detPoly V L
  have hQ0 : Q.eval lam₀ ≠ 0 := by
    simpa [hQeval, isUnit_iff_isUnit_det] using ofReal_notMem_spectrumComplex_iff_isUnit.mp hL
  have hfg : f =ᶠ[𝓝 lam₀] fun x ↦ P.eval x / Q.eval x := by
    filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne hQ0] with x hx
    rw [hPeval, hQeval, hdet x (by simpa [isUnit_iff_isUnit_det, ← hQeval] using hx),
      mul_div_cancel_left₀ _ (hQeval x ▸ hx)]
  rw [← hPmult]; exact rootMultiplicity_eq_iff_iteratedDeriv_of_eventuallyEq_div hP0 hQ0 hfg k
theorem rootMultiplicity_modifiedLaplacian_iff_iteratedDeriv_secularP1 {n m : ℕ}
    {wVec : Fin n → ℝ} {deltaVec : Fin m → ℝ} {lam₀ : ℝ}
    (hL1 : (lam₀ : ℂ) ∉ spectrumComplex (cycleBlockL1 n (modSum deltaVec))) (k : ℕ) :
    rootMultiplicity lam₀ (modifiedLaplacian n m wVec deltaVec).charpoly = k ↔
      (∀ j < k, iteratedDeriv j (secularP1 n m wVec deltaVec) lam₀ = 0) ∧
        iteratedDeriv k (secularP1 n m wVec deltaVec) lam₀ ≠ 0 :=
  rootMultiplicity_iff_of_det_mul _ _ _ (fun _ ↦ det_modifiedLaplacian_sub_eq_mul_secularP1) hL1 k
theorem rootMultiplicity_modifiedLaplacian_iff_iteratedDeriv_secularP2Raw {n m : ℕ}
    {wVec : Fin n → ℝ} {deltaVec : Fin m → ℝ} {lam₀ : ℝ}
    (hL2 : (lam₀ : ℂ) ∉ spectrumComplex (starBlockL2 m (cutsetSum wVec))) (k : ℕ) :
    rootMultiplicity lam₀ (modifiedLaplacian n m wVec deltaVec).charpoly = k ↔
      (∀ j < k, iteratedDeriv j (secularP2Raw n m wVec deltaVec) lam₀ = 0) ∧
        iteratedDeriv k (secularP2Raw n m wVec deltaVec) lam₀ ≠ 0 :=
  rootMultiplicity_iff_of_det_mul _ _ _
    (fun _ ↦ det_modifiedLaplacian_sub_eq_mul_secularP2Raw) hL2 k
/-- Persistence of eigenvalue `1` in `modifiedLaplacian` with geometric and algebraic multiplicity
at least `m - 2` (`4 ≤ m`). -/
theorem le_finrank_ker_transpose_modifiedLaplacian_sub_one {n m : ℕ} (hm : 4 ≤ m)
    (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) : m - 2 ≤ Module.finrank ℝ
      (LinearMap.ker (toLin' (modifiedLaplacian n m wVec deltaVec - 1)ᵀ)) := by
  let fX : Fin m → ℝ → ℝ := fun i _ ↦ if i.1 = 0 then cutsetSum wVec - 1 else 0
  have hX : ∃ i : Fin m, i.1 ≠ 0 ∧ fX i 1 ≠ 1 := ⟨⟨1, by omega⟩, by simp, by simp [fX]⟩
  let W : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (toLin' (starBorderMatrix m fX 1)ᵀ)
  let ι : (Fin m → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin m → ℝ) :=
    { toFun := Sum.elim 0, map_add' := fun _ _ ↦ by ext (i | i) <;> simp
      map_smul' := fun _ _ ↦ by ext (i | i) <;> simp }
  let π : (Fin n ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u i ↦ u (.inr i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ : (W.map ι).map π = W := by
    ext v; exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw, fun hv ↦ ⟨ι v, ⟨v, hv, rfl⟩, rfl⟩⟩
  have hsub : W.map ι ≤ LinearMap.ker (toLin' (modifiedLaplacian n m wVec deltaVec - 1)ᵀ) := by
    rintro _ ⟨v, hv, rfl⟩; change v ∈ LinearMap.ker (toLin' (starBorderMatrix m fX 1)ᵀ) at hv
    rw [LinearMap.mem_ker, toLin'_apply, mulVec_transpose] at hv ⊢
    have hv0 : v ⟨0, by omega⟩ = 0 := (hub_eq_zero_of_vecMul_starBorderMatrix_one hm hX hv).1
    have hL2 : v ᵥ* (starBlockL2 m (cutsetSum wVec) - 1) = 0 := by
      have hmat := starBlockL2_sub_smul_one_eq_starBorderMatrix (Nat.one_le_of_lt hm)
        (cutsetSum wVec) 1; rw [one_smul] at hmat; rwa [hmat]
    have hcut : v ᵥ* cutsetMatrix m wVec = 0 := by
      ext j; rw [vecMul, dotProduct, sum_eq_single ⟨0, by omega⟩]
      exacts [by simp [hv0], fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)],
        fun h ↦ (h (mem_univ _)).elim]
    have hblk := modifiedLaplacian_sub_smul_one_eq_fromBlocks n m wVec deltaVec 1
    rw [one_smul] at hblk; rw [hblk]; ext (j | j)
    · have h := congrFun hcut j; simp [ι, vecMul, dotProduct, Fintype.sum_sum_type] at h ⊢; linarith
    · simpa [ι, vecMul, dotProduct, Fintype.sum_sum_type, one_smul] using congrFun hL2 j
  calc m - 2 = Module.finrank ℝ ((W.map ι).map π) := by
        rw [hπ, finrank_ker_transpose_starBorderMatrix_one hm hX]
    _ ≤ Module.finrank ℝ (W.map ι) := Submodule.finrank_map_le π (W.map ι)
    _ ≤ _ := Submodule.finrank_mono hsub
theorem le_finrank_ker_modifiedLaplacian_sub_one {n m : ℕ} (hm : 4 ≤ m) (wVec : Fin n → ℝ)
    (deltaVec : Fin m → ℝ) : m - 2 ≤
      Module.finrank ℝ (LinearMap.ker (toLin' (modifiedLaplacian n m wVec deltaVec - 1))) := by
  rw [finrank_ker_eq_finrank_ker_transpose]
  exact le_finrank_ker_transpose_modifiedLaplacian_sub_one hm wVec deltaVec
private lemma finrank_ker_sub_smul_le_rootMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (toLin' (M - μ • 1))) ≤ rootMultiplicity μ M.charpoly := by
  let g : Module.End ℝ (V → ℝ) := toLin' (M - μ • 1); let W : Submodule ℝ (V → ℝ) := LinearMap.ker g
  have hgW : ∀ x ∈ W, g x ∈ W := fun x hx ↦ by rw [LinearMap.mem_ker.mp hx]; exact W.zero_mem
  have hg_char : (M - μ • 1).charpoly = X ^ Module.finrank ℝ W * (W.mapQ W g hgW).charpoly := by
    rw [← Matrix.charpoly_toLin' (M - μ • 1),
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W g hgW,
      show g.restrict hgW = 0 by ext ⟨x, hx⟩ i; exact congrFun (LinearMap.mem_ker.mp hx) i,
      LinearMap.charpoly_zero]
  have hcomp : M.charpoly.comp (X + C μ) = (M - μ • 1).charpoly := Polynomial.funext fun x ↦ by
    have h1 := det_sub_smul_one_eq_sign_eval_charpoly M (x + μ)
    rw [eval_comp, eval_add, eval_X, eval_C]; rw [show M - (x + μ) • (1 : Matrix V V ℝ) =
      M - μ • 1 - x • 1 by ext i j; simp [add_smul, sub_sub, add_comm],
      det_sub_smul_one_eq_sign_eval_charpoly (M - μ • 1) x] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h1.symm
  rw [rootMultiplicity_eq_rootMultiplicity, hcomp, le_rootMultiplicity_iff
    (M - μ • 1).charpoly_monic.ne_zero, C_0, sub_zero, hg_char]; exact dvd_mul_right _ _
theorem le_rootMultiplicity_one_modifiedLaplacian {n m : ℕ} (hm : 4 ≤ m) (wVec : Fin n → ℝ)
    (deltaVec : Fin m → ℝ) :
    m - 2 ≤ rootMultiplicity 1 (modifiedLaplacian n m wVec deltaVec).charpoly := by
  have h := finrank_ker_sub_smul_le_rootMultiplicity (modifiedLaplacian n m wVec deltaVec) 1
  rw [one_smul] at h; exact (le_finrank_ker_modifiedLaplacian_sub_one hm wVec deltaVec).trans h
theorem one_mem_spectrumComplex_modifiedLaplacian {n m : ℕ} (hm : 4 ≤ m) (wVec : Fin n → ℝ)
    (deltaVec : Fin m → ℝ) : (1 : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec) := by
  have hle := le_rootMultiplicity_one_modifiedLaplacian hm wVec deltaVec
  have hroot : ((modifiedLaplacian n m wVec deltaVec).charpoly).IsRoot 1 := by
    by_contra hnot; have h0 := rootMultiplicity_eq_zero hnot; omega
  simpa using ofReal_mem_spectrumComplex_iff.mpr hroot
/-- Resolvent `(starBlockL2 m w - lam • 1)⁻¹` and smooth extension of `secularP2`. -/
theorem starQuad_ne_zero_iff {m : ℕ} {w lam : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    starQuad m w lam ≠ 0 ↔ lam ∉ ({betaMinus m w, betaPlus m w} : Set ℝ) := by
  rw [not_iff_not, Set.mem_insert_iff, Set.mem_singleton_iff, starQuad_eq_zero_iff hm hw]
theorem isUnit_starBlockL2_sub_smul_one {m : ℕ} {w lam : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w)
    (hlam : lam ∉ ({betaMinus m w, 1, betaPlus m w} : Set ℝ)) :
    IsUnit (starBlockL2 m w - lam • 1) := by
  rw [← ofReal_notMem_spectrumComplex_iff_isUnit, spectrumComplex_starBlockL2 hm hw]
  rintro (h | h | h); exacts [hlam (.inl (Complex.ofReal_injective h)),
    hlam (.inr (.inl (Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)))),
    hlam (.inr (.inr (Complex.ofReal_injective h)))]
theorem inv_starBlockL2_sub_smul_one_apply {m : ℕ} {w lam : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w)
    (hlam : lam ∉ ({betaMinus m w, 1, betaPlus m w} : Set ℝ)) (i j : Fin m) :
    (starBlockL2 m w - lam • 1)⁻¹ i j =
      if i.1 = 0 then (if j.1 = 0 then muFn m w lam else muFn m w lam / (1 - lam))
      else if j.1 = 0 then muFn m w lam / (1 - lam)
      else (if i = j then 1 / (1 - lam) else 0) + muFn m w lam / (1 - lam) ^ 2 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr fun h ↦ hlam (.inr (.inl h.symm))
  have hq : starQuad m w lam ≠ 0 := (starQuad_ne_zero_iff hm hw).mpr fun h ↦
    h.elim (fun b ↦ hlam (.inl b)) (fun b ↦ hlam (.inr (.inr b)))
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  let R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun r c ↦
    if r.1 = 0 then (if c.1 = 0 then muFn (d + 1) w lam else muFn (d + 1) w lam / (1 - lam))
    else if c.1 = 0 then muFn (d + 1) w lam / (1 - lam)
    else (if r = c then 1 / (1 - lam) else 0) + muFn (d + 1) w lam / (1 - lam) ^ 2
  suffices hmul : (starBlockL2 (d + 1) w - lam • 1) * R = 1 by rw [inv_eq_right_inv hmul]; rfl
  rw [starBlockL2_sub_smul_one_eq_starBorderMatrix (by omega) w lam]
  ext r c; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
  · simp only [R, starBorderMatrix_apply, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
      of_apply, sum_const, card_fin, nsmul_eq_mul, muFn_def]
    field_simp [h1, hq]; rw [starQuad_def]; push_cast; ring
  · have h0c : (0 : Fin (d + 1)) ≠ c.succ := (Fin.succ_ne_zero c).symm
    simp only [R, starBorderMatrix_apply, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, h0c,
      Fin.succ_inj, ↓reduceIte, of_apply, add_zero]; simp_rw [mul_add, mul_ite, mul_zero]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (mem_univ c)).elim,
      sum_const, card_fin, nsmul_eq_mul, muFn_def]
    field_simp [h1, hq]; rw [starQuad_def]; push_cast; ring
  · simp only [R, starBorderMatrix_apply, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
      Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, of_apply, ite_mul, zero_mul, sum_ite_eq,
      mem_univ]; field_simp [h1]; ring
  · simp only [R, starBorderMatrix_apply, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
      Fin.succ_inj, ↓reduceIte, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ]
    by_cases hrc : r = c <;> simp [hrc] <;> field_simp [h1] <;> ring
theorem modMatrix_mul_inv_starBlockL2_mul_cutsetMatrix {n m : ℕ} (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) {lam : ℝ}
    (hlam : lam ∉ ({betaMinus m (cutsetSum wVec), 1, betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    modMatrix n deltaVec * (starBlockL2 m (cutsetSum wVec) - lam • 1)⁻¹ * cutsetMatrix m wVec =
      yFn m (cutsetSum wVec) (deltaVec ⟨0, by omega⟩) (modSum deltaVec) lam •
        cutsetMatrix n wVec := by
  set w := cutsetSum wVec; let i0 : Fin m := ⟨0, by omega⟩
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr fun h ↦ hlam (.inr (.inl h.symm))
  have hq : starQuad m w lam ≠ 0 := (starQuad_ne_zero_iff hm hw).mpr fun h ↦
    h.elim (fun b ↦ hlam (.inl b)) (fun b ↦ hlam (.inr (.inr b)))
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]; by_cases hi0 : i.1 = 0
  · have hcol : ∀ k : Fin m, ((starBlockL2 m w - lam • 1)⁻¹ * cutsetMatrix m wVec) k j =
        (starBlockL2 m w - lam • 1)⁻¹ k i0 * wVec j := fun k ↦ by
      rw [Matrix.mul_apply, sum_eq_single i0]; exacts [by simp [i0],
        fun r _ hr ↦ by simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)],
        fun h ↦ (h (mem_univ _)).elim]
    simp only [modMatrix_apply, hi0, ↓reduceIte, hcol, Matrix.smul_apply, cutsetMatrix_apply,
      smul_eq_mul]; simp_rw [← mul_assoc]; rw [← sum_mul]; congr 1
    have hterm : ∀ x : Fin m, deltaVec x * (starBlockL2 m w - lam • 1)⁻¹ x i0 =
        (deltaVec x - if x = i0 then deltaVec i0 * lam else 0) / starQuad m w lam := fun x ↦ by
      rw [inv_starBlockL2_sub_smul_one_apply hm hw hlam x i0]; by_cases hx : x = i0
      · subst hx; simp only [i0, ↓reduceIte, muFn_def]; field_simp [hq]
      · simp only [i0, hx, show x.1 ≠ 0 from fun h ↦ hx (Fin.ext h), ↓reduceIte, sub_zero,
          muFn_def]; field_simp [h1, hq]
    simp_rw [hterm]; rw [← sum_div, sum_sub_distrib, sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h (mem_univ _)).elim, ← modSum_def, ← yFn_def]
  · simp [modMatrix_apply, cutsetMatrix_apply, hi0]
theorem secularMatrixM2Raw_eq_secularMatrixM2 {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) {lam : ℝ}
    (hlam : lam ∉ ({betaMinus m (cutsetSum wVec), 1, betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    secularMatrixM2Raw n m wVec deltaVec lam =
      secularMatrixM2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) lam := by
  rw [secularMatrixM2Raw, secularMatrixM2,
    modMatrix_mul_inv_starBlockL2_mul_cutsetMatrix hm hw deltaVec hlam]
theorem secularP2Raw_eq_secularP2 {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) {lam : ℝ}
    (hlam : lam ∉ ({betaMinus m (cutsetSum wVec), 1, betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    secularP2Raw n m wVec deltaVec lam =
      secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) lam := by
  rw [secularP2Raw, secularP2, secularMatrixM2Raw_eq_secularMatrixM2 hm hw deltaVec hlam]
private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {lam : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) lam) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i ∈ s, f i x) lam := by
  induction s using Finset.cons_induction with
  | empty => simpa using contDiffAt_const (c := (1 : ℝ))
  | cons a s ha ih =>
    simp_rw [prod_cons]; exact (hf a (mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (mem_cons.mpr (.inr hi)))
theorem contDiffAt_secularP2 {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) {lam : ℝ}
    (hlam : lam ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (secularP2 n m wVec delta0 delta) lam := by
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (starQuad m (cutsetSum wVec)) lam := by
    rw [funext (starQuad_def m (cutsetSum wVec))]; fun_prop
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (yFn m (cutsetSum wVec) delta0 delta) lam := by
    rw [funext (yFn_def m (cutsetSum wVec) delta0 delta)]
    exact ContDiffAt.div (by fun_prop) hq ((starQuad_ne_zero_iff hm hw).mpr hlam)
  rw [show secularP2 n m wVec delta0 delta = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, secularMatrixM2 n m wVec delta0 delta x (σ i) i by
    ext x; simp [secularP2, det_apply, Units.smul_def, zsmul_eq_mul]]
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_finset_prod univ _ fun i _ ↦ ?_)
  simp only [secularMatrixM2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).sub (hy.mul contDiffAt_const)
private lemma secularP2_eq_eval_div {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) :
    let w := cutsetSum wVec; let S : Set ℝ := {betaMinus m w, betaPlus m w}
    let f := secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec)
    ∃ R Q : ℝ[X], R ≠ 0 ∧ (∀ x : ℝ, Q.eval x = (-1 : ℝ) ^ (m - 2) * starQuad m w x) ∧
      (∀ x : ℝ, (modifiedLaplacian n m wVec deltaVec - x • 1).det = (x - 1) ^ (m - 2) * R.eval x) ∧
      (rootMultiplicity 1 (modifiedLaplacian n m wVec deltaVec).charpoly =
        (m - 2) + rootMultiplicity 1 R) ∧
      ∀ lam ∉ S, Q.eval lam ≠ 0 ∧ (f =ᶠ[𝓝 lam] fun x ↦ R.eval x / Q.eval x) := by
  intro w S f; obtain ⟨P, hP0, hPeval, hPmult⟩ :=
    detPoly (Fin n ⊕ Fin m) (modifiedLaplacian n m wVec deltaVec)
  obtain ⟨R, hPR⟩ : (X - 1) ^ (m - 2) ∣ P := by
    rw [show (X - (1 : ℝ[X])) = X - C (1 : ℝ) by simp, ← le_rootMultiplicity_iff hP0, hPmult]
    exact le_rootMultiplicity_one_modifiedLaplacian hm wVec deltaVec
  let Q : ℝ[X] := C ((-1 : ℝ) ^ (m - 2)) * (X ^ 2 - C ((m : ℝ) + w) * X + C w)
  have hQeval : ∀ x : ℝ, Q.eval x = (-1 : ℝ) ^ (m - 2) * starQuad m w x :=
    fun x ↦ by simp [Q, starQuad_def]
  have hQne : ∀ x ∉ S, Q.eval x ≠ 0 := fun x hx ↦
    hQeval x ▸ mul_ne_zero (pow_ne_zero _ (by norm_num)) ((starQuad_ne_zero_iff hm hw).mpr hx)
  have hdet_R : ∀ x : ℝ, (modifiedLaplacian n m wVec deltaVec - x • 1).det =
      (x - 1) ^ (m - 2) * R.eval x := fun x ↦ by rw [← hPeval, hPR]; simp
  have haway : ∀ x ∉ S, x ≠ 1 → f x = R.eval x / Q.eval x := fun x hx hx1 ↦ by
    have hxs : x ∉ ({betaMinus m w, 1, betaPlus m w} : Set ℝ) :=
      fun h ↦ h.elim (fun b ↦ hx (.inl b)) (·.elim hx1 (fun b ↦ hx (.inr b)))
    have hdet := det_modifiedLaplacian_sub_eq_mul_secularP2Raw
      (isUnit_starBlockL2_sub_smul_one hm hw hxs) (deltaVec := deltaVec)
    rw [hdet_R, det_starBlockL2_sub_smul_one (by omega), secularP2Raw_eq_secularP2 hm hw _ hxs,
      show (1 - x) ^ (m - 2) * starQuad m w x = (x - 1) ^ (m - 2) * Q.eval x by
        rw [hQeval, ← mul_assoc, ← mul_pow]; congr 2; ring, mul_assoc] at hdet
    rw [show f x = _ from rfl, mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hx1)) hdet,
      mul_div_cancel_left₀ _ (hQne x hx)]
  have hopen : IsOpen Sᶜ := ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
  have hsec : ∀ lam ∉ S, f lam = R.eval lam / Q.eval lam := fun lam hlam ↦ by
    rcases ne_or_eq lam 1 with h1 | rfl; · exact haway lam hlam h1
    have hc1 := (contDiffAt_secularP2 hm hw (deltaVec ⟨0, by omega⟩) (modSum deltaVec)
      hlam).continuousAt
    have hc2 := R.differentiable.continuous.continuousAt.div
      Q.differentiable.continuous.continuousAt (hQne 1 hlam)
    have hev : f =ᶠ[𝓝[≠] (1 : ℝ)] fun y ↦ R.eval y / Q.eval y := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam), self_mem_nhdsWithin]
        with y hy hy1 using haway y hy hy1
    exact tendsto_nhds_unique_of_eventuallyEq hc1.continuousWithinAt hc2.continuousWithinAt hev
  refine ⟨R, Q, right_ne_zero_of_mul (hPR ▸ hP0), hQeval, hdet_R, ?_, fun lam hlam ↦ ⟨hQne lam hlam,
    by filter_upwards [hopen.mem_nhds hlam] with x hx using hsec x hx⟩⟩
  rw [← hPmult, hPR, rootMultiplicity_mul (hPR ▸ hP0),
    show (X - (1 : ℝ[X])) = X - C (1 : ℝ) by simp, rootMultiplicity_X_sub_C_pow]
theorem det_modifiedLaplacian_sub_eq_mul_secularP2 {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) {lam : ℝ}
    (hlam : lam ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    (modifiedLaplacian n m wVec deltaVec - lam • 1).det = (1 - lam) ^ (m - 2) *
      starQuad m (cutsetSum wVec) lam *
        secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) lam := by
  obtain ⟨R, Q, -, hQeval, hdet_R, -, hloc⟩ := secularP2_eq_eval_div hm hw deltaVec
  obtain ⟨hQlam, hfg⟩ := hloc lam hlam
  rw [hdet_R, hfg.self_of_nhds, show (1 - lam) ^ (m - 2) * starQuad m (cutsetSum wVec) lam =
    (lam - 1) ^ (m - 2) * Q.eval lam by rw [hQeval, ← mul_assoc, ← mul_pow]; congr 2; ring,
    mul_assoc, mul_div_cancel₀ _ hQlam]
theorem rootMultiplicity_modifiedLaplacian_iff_iteratedDeriv_secularP2 {n m : ℕ} (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∉ ({betaMinus m (cutsetSum wVec), 1, betaPlus m (cutsetSum wVec)} : Set ℝ))
    (k : ℕ) : rootMultiplicity lam₀ (modifiedLaplacian n m wVec deltaVec).charpoly = k ↔
      (∀ j < k, iteratedDeriv j (secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec))
        lam₀ = 0) ∧ iteratedDeriv k (secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec))
          lam₀ ≠ 0 := by
  have hL2 := ofReal_notMem_spectrumComplex_iff_isUnit.mpr
    (isUnit_starBlockL2_sub_smul_one hm hw hlam₀)
  have hopen : IsOpen ({betaMinus m (cutsetSum wVec), 1, betaPlus m (cutsetSum wVec)}ᶜ : Set ℝ) :=
    (((Set.finite_singleton _).insert _).insert _).isClosed.isOpen_compl
  have heq : secularP2Raw n m wVec deltaVec =ᶠ[𝓝 lam₀]
      secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) := by
    filter_upwards [hopen.mem_nhds hlam₀] with x hx using secularP2Raw_eq_secularP2 hm hw _ hx
  rw [rootMultiplicity_modifiedLaplacian_iff_iteratedDeriv_secularP2Raw hL2 k]
  simp_rw [fun j ↦ heq.iteratedDeriv_eq j]
theorem rootMultiplicity_one_modifiedLaplacian_iff_iteratedDeriv_secularP2 {n m : ℕ} (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 ≤ cutsetSum wVec) (deltaVec : Fin m → ℝ) (k : ℕ) :
    rootMultiplicity 1 (modifiedLaplacian n m wVec deltaVec).charpoly = (m - 2) + k ↔
      (∀ j < k, iteratedDeriv j (secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec))
        1 = 0) ∧ iteratedDeriv k (secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec))
          1 ≠ 0 := by
  obtain ⟨R, Q, hR0, -, -, hmult_add, hloc⟩ := secularP2_eq_eval_div hm hw deltaVec
  obtain ⟨hQ1, hfg⟩ := hloc 1 fun h ↦ h.elim (betaMinus_lt_one hm hw).ne' (one_lt_betaPlus hm hw).ne
  rw [hmult_add, add_right_inj]
  exact rootMultiplicity_eq_iff_iteratedDeriv_of_eventuallyEq_div hR0 hQ1 hfg k
end Papers.arxiv_2409_01244
