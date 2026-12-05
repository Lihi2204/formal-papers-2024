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

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2407_21594.Defs

import Papers.arxiv_2407_21594.PStableRank
import Papers.arxiv_2407_21594.SchattenAux
import TauCeti.Analysis.Matrix.Sqrt

/-!
# `p`-Stable Rank: Product Inequalities and Normwise Conditioning Bounds

This module formalizes Section 5.4 and Section 5.5 of Ipsen and Saibaba (`arXiv:2407.21594v2`)
over an arbitrary `[RCLike 𝕜]` (covering both real and complex matrices):

1. **Product inequalities for the `p`-stable rank** (Section 5.4): two-sided condition-number
   bounds for `pStableRank p (A * B)`, `stableRank (A * B)`, and `intrinsicDimension (A * B)`
   (for positive definite `A` and positive semidefinite `B`), unitary equality, and Gram-product
   contraction `pStableRank p (Aᴴ * A) ≤ pStableRank p A` and
   `pStableRank p (A * Aᴴ) ≤ pStableRank p A`.
2. **Normwise absolute conditioning of the `p`th root of the `p`-stable rank** (Section 5.5):
   perturbation bounds for `(pStableRank p (A + E)) ^ (1 / p)`,
   `Real.sqrt (stableRank (A + E))`, and `intrinsicDimension (A + E)` in the general, Hermitian,
   and positive semidefinite perturbation regimes.

## Main declarations

- **Section 5.4 (Product inequalities)**:
  - `Papers.«arxiv-2407.21594».pStableRank_mul_bounds`,
    `Papers.«arxiv-2407.21594».pStableRank_mul_bounds_eq_of_unitary`,
    `Papers.«arxiv-2407.21594».stableRank_mul_bounds`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_mul_bounds`,
    `Papers.«arxiv-2407.21594».pStableRank_conjTranspose_mul_self_le`,
    `Papers.«arxiv-2407.21594».pStableRank_mul_conjTranspose_self_le`.
- **Section 5.5 (Conditioning bounds)**:
  - `Papers.«arxiv-2407.21594».pStableRank_add_rpow_bounds`,
    `Papers.«arxiv-2407.21594».pStableRank_add_rpow_bounds_of_posSemidef`,
    `Papers.«arxiv-2407.21594».sqrt_stableRank_add_bounds`,
    `Papers.«arxiv-2407.21594».sqrt_stableRank_add_bounds_of_posSemidef`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_hermitian_bounds`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_bounds_of_posSemidef`.

## Source correspondence

Corresponds to `arXiv:2407.21594v2` (Ipsen and Saibaba):
- Section 5.4 (`\label{s_pproduct}`):
  - Theorem `\label{t_srp1}` and equality remark: `pStableRank_mul_bounds`,
    `pStableRank_mul_bounds_eq_of_unitary`.
  - Corollary `\label{c_srp1}`: `stableRank_mul_bounds`, `intrinsicDimension_mul_bounds`.
  - Theorem `\label{t_eq7}`: `pStableRank_conjTranspose_mul_self_le`,
    `pStableRank_mul_conjTranspose_self_le`.
- Section 5.5 (`\label{s_pcond}`):
  - Theorem `\label{t_cond1}`: `pStableRank_add_rpow_bounds`,
    `pStableRank_add_rpow_bounds_of_posSemidef`.
  - Corollary `\label{c_cond1}`: `sqrt_stableRank_add_bounds`,
    `sqrt_stableRank_add_bounds_of_posSemidef`.
  - Corollary `\label{c_cond2}`: `intrinsicDimension_add_hermitian_bounds`,
    `intrinsicDimension_add_bounds_of_posSemidef`.

## Formalization notes

None. (In Corollary `\label{c_srp1}` part 2, `sec5.tex:384–387` of `arXiv:2407.21594v2` remarks
that `A * B` must also be Hermitian positive definite for `intdim(A * B)` to be defined on the
paper's domain, e.g. when `A` and `B` are simultaneously diagonalizable; in Lean,
`intrinsicDimension (A * B) = re Tr(A * B) / ‖A * B‖` satisfies the stated two-sided bound
unconditionally for every positive definite `A` and positive semidefinite `B` via similarity to
`A^{1/2} B A^{1/2}` and trace-norm domination, proved in `intrinsicDimension_mul_bounds`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Section 5.4: Product Inequalities for the `p`-Stable Rank -/

section PStableRankProduct

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Product inequalities for the `p`-stable rank**: for `p > 0`, nonsingular `A : Matrix m m 𝕜`,
and any `B : Matrix m n 𝕜`,
`pStableRank p B / A.l2CondNumber ^ p ≤ pStableRank p (A * B) ≤
A.l2CondNumber ^ p * pStableRank p B`. -/
theorem pStableRank_mul_bounds {p : ℝ} (hp : 0 < p) {A : Matrix m m 𝕜} (hA : IsUnit A)
    (B : Matrix m n 𝕜) :
    pStableRank p B / A.l2CondNumber ^ p ≤ pStableRank p (A * B) ∧
      pStableRank p (A * B) ≤ A.l2CondNumber ^ p * pStableRank p B := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp [pStableRank_zero hp]
  · have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hAinvAB : A⁻¹ * (A * B) = B := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul A hdetA, Matrix.one_mul]
    have hAB_ne : A * B ≠ 0 := fun h0 ↦ hB (by rw [← hAinvAB, h0, Matrix.mul_zero])
    have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
    have hAB_pos : 0 < ‖A * B‖ := norm_pos_iff.mpr hAB_ne
    have hA_pos : 0 < ‖A‖ := by
      by_contra hle
      have h0 : A = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg A))
      exact hAB_ne (by simp [h0])
    have hAinv_pos : 0 < ‖A⁻¹‖ := by
      by_contra hle
      have h0 : A⁻¹ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹))
      exact hB (by rw [← hAinvAB, h0, Matrix.zero_mul])
    have hκ_pow : A.l2CondNumber ^ p = ‖A‖ ^ p * ‖A⁻¹‖ ^ p := by
      rw [l2CondNumber_def, Real.mul_rpow (norm_nonneg A) (norm_nonneg A⁻¹)]
    have hB_le_inv_AB : ‖B‖ ≤ ‖A⁻¹‖ * ‖A * B‖ := by
      simpa only [hAinvAB] using l2_opNorm_mul A⁻¹ (A * B)
    have hAB_le_A_B : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    have hs_AB_le : schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B :=
      schattenNorm_mul_le_l2_opNorm_mul hp A B
    have hs_B_le : schattenNorm p B ≤ ‖A⁻¹‖ * schattenNorm p (A * B) := by
      simpa only [hAinvAB] using schattenNorm_mul_le_l2_opNorm_mul hp A⁻¹ (A * B)
    constructor
    · have h1 : (schattenNorm p B / ‖A⁻¹‖) ^ p ≤ schattenNorm p (A * B) ^ p := by
        refine Real.rpow_le_rpow (div_nonneg (schattenNorm_nonneg p B) hAinv_pos.le) ?_ hp.le
        exact (div_le_iff₀ hAinv_pos).mpr (by linarith)
      have h2 : ‖A * B‖ ^ p ≤ (‖A‖ * ‖B‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hAB_le_A_B hp.le
      rw [Real.div_rpow (schattenNorm_nonneg p B) hAinv_pos.le] at h1
      rw [Real.mul_rpow (norm_nonneg A) (norm_nonneg B)] at h2
      rw [pStableRank_def, pStableRank_def, hκ_pow]
      calc (schattenNorm p B ^ p / ‖B‖ ^ p) / (‖A‖ ^ p * ‖A⁻¹‖ ^ p)
          = (schattenNorm p B ^ p / ‖A⁻¹‖ ^ p) / (‖A‖ ^ p * ‖B‖ ^ p) := by ring
        _ ≤ schattenNorm p (A * B) ^ p / (‖A‖ ^ p * ‖B‖ ^ p) :=
            div_le_div_of_nonneg_right h1
              (mul_nonneg (Real.rpow_nonneg (norm_nonneg A) p)
                (Real.rpow_nonneg (norm_nonneg B) p))
        _ ≤ schattenNorm p (A * B) ^ p / ‖A * B‖ ^ p :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (schattenNorm_nonneg p (A * B)) p)
              (Real.rpow_pos_of_pos hAB_pos p) h2
    · have h1 : schattenNorm p (A * B) ^ p ≤ (‖A‖ * schattenNorm p B) ^ p :=
        Real.rpow_le_rpow (schattenNorm_nonneg p (A * B)) hs_AB_le hp.le
      have h2 : (‖B‖ / ‖A⁻¹‖) ^ p ≤ ‖A * B‖ ^ p := by
        refine Real.rpow_le_rpow (div_nonneg (norm_nonneg B) hAinv_pos.le) ?_ hp.le
        exact (div_le_iff₀ hAinv_pos).mpr (by linarith)
      rw [Real.mul_rpow (norm_nonneg A) (schattenNorm_nonneg p B)] at h1
      rw [Real.div_rpow (norm_nonneg B) hAinv_pos.le] at h2
      rw [pStableRank_def, pStableRank_def, hκ_pow]
      calc schattenNorm p (A * B) ^ p / ‖A * B‖ ^ p
          ≤ (‖A‖ ^ p * schattenNorm p B ^ p) / ‖A * B‖ ^ p :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (A * B)) p)
        _ ≤ (‖A‖ ^ p * schattenNorm p B ^ p) / (‖B‖ ^ p / ‖A⁻¹‖ ^ p) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (Real.rpow_nonneg (norm_nonneg A) p)
                (Real.rpow_nonneg (schattenNorm_nonneg p B) p))
              (div_pos (Real.rpow_pos_of_pos hB_pos p) (Real.rpow_pos_of_pos hAinv_pos p)) h2
        _ = ‖A‖ ^ p * ‖A⁻¹‖ ^ p * (schattenNorm p B ^ p / ‖B‖ ^ p) := by
            field_simp [(Real.rpow_pos_of_pos hB_pos p).ne',
              (Real.rpow_pos_of_pos hAinv_pos p).ne']

/-- When `U : unitaryGroup m 𝕜` is unitary on a nonempty index type `m`, the product bounds in
`pStableRank_mul_bounds` hold with equality:
`pStableRank p B / (U : Matrix m m 𝕜).l2CondNumber ^ p = pStableRank p (U * B)` and
`pStableRank p (U * B) = (U : Matrix m m 𝕜).l2CondNumber ^ p * pStableRank p B`. -/
theorem pStableRank_mul_bounds_eq_of_unitary [Nonempty m] (p : ℝ)
    (U : unitaryGroup m 𝕜) (B : Matrix m n 𝕜) :
    pStableRank p B / (U : Matrix m m 𝕜).l2CondNumber ^ p =
        pStableRank p ((U : Matrix m m 𝕜) * B) ∧
      pStableRank p ((U : Matrix m m 𝕜) * B) =
        (U : Matrix m m 𝕜).l2CondNumber ^ p * pStableRank p B := by
  have hκ : (U : Matrix m m 𝕜).l2CondNumber = 1 :=
    l2CondNumber_eq_one_of_mem_unitaryGroup U.2
  have hsr : pStableRank p ((U : Matrix m m 𝕜) * B) = pStableRank p B := by
    simpa only [Submonoid.coe_one, Matrix.mul_one] using
      pStableRank_unitary_mul_unitary p U B 1
  simp [hκ, hsr]

/-- **Product inequalities for the stable rank**: for nonsingular `A : Matrix m m 𝕜` and any
`B : Matrix m n 𝕜`,
`stableRank B / A.l2CondNumber ^ 2 ≤ stableRank (A * B) ≤ A.l2CondNumber ^ 2 * stableRank B`. -/
theorem stableRank_mul_bounds {A : Matrix m m 𝕜} (hA : IsUnit A) (B : Matrix m n 𝕜) :
    stableRank B / A.l2CondNumber ^ 2 ≤ stableRank (A * B) ∧
      stableRank (A * B) ≤ A.l2CondNumber ^ 2 * stableRank B := by
  have h := pStableRank_mul_bounds (p := 2) (by norm_num) hA B
  simpa only [pStableRank_two, Real.rpow_two] using h

/-- **Product inequalities for the intrinsic dimension**: for positive definite `A : Matrix n n 𝕜`
and positive semidefinite `B : Matrix n n 𝕜`,
`intrinsicDimension B / A.l2CondNumber ≤ intrinsicDimension (A * B) ≤
A.l2CondNumber * intrinsicDimension B`. -/
theorem intrinsicDimension_mul_bounds {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosSemidef) :
    intrinsicDimension B / A.l2CondNumber ≤ intrinsicDimension (A * B) ∧
      intrinsicDimension (A * B) ≤ A.l2CondNumber * intrinsicDimension B := by
  rcases eq_or_ne B 0 with rfl | hB_ne
  · simp
  · have hA_unit : IsUnit A := hA.isUnit
    have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_unit
    have hAinvAB : A⁻¹ * (A * B) = B := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul A hdetA, Matrix.one_mul]
    have hAB_ne : A * B ≠ 0 := fun h0 ↦ hB_ne (by rw [← hAinvAB, h0, Matrix.mul_zero])
    have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
    have hAB_pos : 0 < ‖A * B‖ := norm_pos_iff.mpr hAB_ne
    have hA_pos : 0 < ‖A‖ := by
      by_contra hle
      have h0 : A = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg A))
      exact hAB_ne (by simp [h0])
    have hAinv_pos : 0 < ‖A⁻¹‖ := by
      by_contra hle
      have h0 : A⁻¹ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹))
      exact hB_ne (by rw [← hAinvAB, h0, Matrix.zero_mul])
    have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hS_psd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
      have h := hB.mul_mul_conjTranspose_same (CFC.sqrt A)
      rwa [hsqrt_herm.eq] at h
    have htr_S : (CFC.sqrt A * B * CFC.sqrt A).trace = (A * B).trace := by
      rw [hA.posSemidef.trace_sqrt_mul_mul_sqrt B, trace_mul_comm]
    have htr_AB_nonneg : 0 ≤ RCLike.re (A * B).trace := by
      rw [← htr_S]; exact re_trace_nonneg_of_posSemidef hS_psd
    have htr_AB_le : RCLike.re (A * B).trace ≤ ‖A‖ * RCLike.re B.trace :=
      re_trace_mul_le_l2_opNorm_mul_re_trace_of_posSemidef hB
    have htr_B_le : RCLike.re B.trace ≤ ‖A⁻¹‖ * RCLike.re (A * B).trace := by
      have hcomm : A⁻¹ * CFC.sqrt A = CFC.sqrt A * A⁻¹ := by
        have hA_comm : A * CFC.sqrt A = CFC.sqrt A * A := by
          calc A * CFC.sqrt A = (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hsqrt_sq]
            _ = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) := by rw [Matrix.mul_assoc]
            _ = CFC.sqrt A * A := by rw [hsqrt_sq]
        calc A⁻¹ * CFC.sqrt A
            = A⁻¹ * (CFC.sqrt A * (A * A⁻¹)) := by
              rw [mul_nonsing_inv A hdetA, Matrix.mul_one]
          _ = A⁻¹ * ((CFC.sqrt A * A) * A⁻¹) := by rw [Matrix.mul_assoc]
          _ = A⁻¹ * ((A * CFC.sqrt A) * A⁻¹) := by rw [hA_comm]
          _ = (A⁻¹ * A) * CFC.sqrt A * A⁻¹ := by simp only [Matrix.mul_assoc]
          _ = CFC.sqrt A * A⁻¹ := by rw [nonsing_inv_mul A hdetA, Matrix.one_mul]
      have htr_B_eq : B.trace = (A⁻¹ * (CFC.sqrt A * B * CFC.sqrt A)).trace := by
        calc B.trace
            = (A⁻¹ * A * B).trace := by rw [nonsing_inv_mul A hdetA, Matrix.one_mul]
          _ = (A⁻¹ * (CFC.sqrt A * CFC.sqrt A) * B).trace := by rw [hsqrt_sq]
          _ = ((A⁻¹ * CFC.sqrt A) * (CFC.sqrt A * B)).trace := by simp only [Matrix.mul_assoc]
          _ = ((CFC.sqrt A * A⁻¹) * (CFC.sqrt A * B)).trace := by rw [hcomm]
          _ = ((A⁻¹ * (CFC.sqrt A * B)) * CFC.sqrt A).trace := by
              rw [Matrix.mul_assoc, trace_mul_comm]
          _ = (A⁻¹ * (CFC.sqrt A * B * CFC.sqrt A)).trace := by simp only [Matrix.mul_assoc]
      rw [htr_B_eq, ← htr_S]
      exact re_trace_mul_le_l2_opNorm_mul_re_trace_of_posSemidef hS_psd
    have hB_le_inv_AB : ‖B‖ ≤ ‖A⁻¹‖ * ‖A * B‖ := by
      simpa only [hAinvAB] using l2_opNorm_mul A⁻¹ (A * B)
    have hAB_le_A_B : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    constructor
    · rw [intrinsicDimension_def, intrinsicDimension_def, l2CondNumber_def]
      calc (RCLike.re B.trace / ‖B‖) / (‖A‖ * ‖A⁻¹‖)
          = (RCLike.re B.trace / ‖A⁻¹‖) / (‖A‖ * ‖B‖) := by ring
        _ ≤ RCLike.re (A * B).trace / (‖A‖ * ‖B‖) :=
            div_le_div_of_nonneg_right ((div_le_iff₀ hAinv_pos).mpr (by linarith))
              (mul_nonneg hA_pos.le hB_pos.le)
        _ ≤ RCLike.re (A * B).trace / ‖A * B‖ :=
            div_le_div_of_nonneg_left htr_AB_nonneg hAB_pos hAB_le_A_B
    · rw [intrinsicDimension_def, intrinsicDimension_def, l2CondNumber_def]
      calc RCLike.re (A * B).trace / ‖A * B‖
          ≤ (‖A‖ * RCLike.re B.trace) / ‖A * B‖ :=
            div_le_div_of_nonneg_right htr_AB_le hAB_pos.le
        _ ≤ (‖A‖ * RCLike.re B.trace) / (‖B‖ / ‖A⁻¹‖) :=
            div_le_div_of_nonneg_left
              (mul_nonneg hA_pos.le (re_trace_nonneg_of_posSemidef hB))
              (div_pos hB_pos hAinv_pos) ((div_le_iff₀ hAinv_pos).mpr (by linarith))
        _ = ‖A‖ * ‖A⁻¹‖ * (RCLike.re B.trace / ‖B‖) := by
            field_simp [hB_pos.ne', hAinv_pos.ne']

omit [DecidableEq m] in
/-- The `p`-stable rank of the source Gram matrix `Aᴴ * A` is at most that of `A` (`p > 0`). -/
theorem pStableRank_conjTranspose_mul_self_le {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRank p (Aᴴ * A) ≤ pStableRank p A := by
  rw [pStableRank_conjTranspose_mul_self hp A]
  exact pStableRank_anti_left hp (by linarith) A

/-- The `p`-stable rank of the target Gram matrix `A * Aᴴ` is at most that of `A` (`p > 0`). -/
theorem pStableRank_mul_conjTranspose_self_le {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRank p (A * Aᴴ) ≤ pStableRank p A := by
  rw [pStableRank_mul_conjTranspose_self hp A]
  exact pStableRank_anti_left hp (by linarith) A

end PStableRankProduct

/-! ### Section 5.5: Conditioning of the `p`th Root of the `p`-Stable Rank -/

section PStableRankConditioning

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Normwise absolute perturbation bounds for the `p`th root of the `p`-stable rank**: for
`1 ≤ p`, `A ≠ 0`, and `ε = ‖E‖ / ‖A‖ < 1`,
`(1 / (1 + ε)) * ((pStableRank p A) ^ (1 / p) - (E.rank : ℝ) ^ (1 / p) * ε) ≤
  (pStableRank p (A + E)) ^ (1 / p) ≤
(1 / (1 - ε)) * ((pStableRank p A) ^ (1 / p) + (E.rank : ℝ) ^ (1 / p) * ε)`. -/
theorem pStableRank_add_rpow_bounds {p : ℝ} (hp : 1 ≤ p) {A E : Matrix m n 𝕜} (hA : A ≠ 0)
    (hε : ‖E‖ / ‖A‖ < 1) :
    let ε := ‖E‖ / ‖A‖
    (1 / (1 + ε)) * ((pStableRank p A) ^ (1 / p) - (E.rank : ℝ) ^ (1 / p) * ε) ≤
        (pStableRank p (A + E)) ^ (1 / p) ∧
      (pStableRank p (A + E)) ^ (1 / p) ≤
        (1 / (1 - ε)) * ((pStableRank p A) ^ (1 / p) + (E.rank : ℝ) ^ (1 / p) * ε) := by
  dsimp only
  set ε := ‖E‖ / ‖A‖
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hε_nonneg : 0 ≤ ε := div_nonneg (norm_nonneg E) hA_pos.le
  have h1p_pos : 0 < 1 + ε := by linarith
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hE_lt_A : ‖E‖ < ‖A‖ := (div_lt_one hA_pos).mp hε
  have hAE_lower : ‖A‖ - ‖E‖ ≤ ‖A + E‖ := by
    have htri : ‖A‖ ≤ ‖A + E‖ + ‖E‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (A + E) E
    linarith
  have hAE_pos : 0 < ‖A + E‖ := lt_of_lt_of_le (sub_pos.mpr hE_lt_A) hAE_lower
  have hAE_upper : ‖A + E‖ ≤ ‖A‖ + ‖E‖ := norm_add_le A E
  have hsE_le : schattenNorm p E ≤ (E.rank : ℝ) ^ (1 / p) * ‖E‖ :=
    schattenNorm_le_rank_rpow_mul_l2_opNorm hp0 E
  have hsE_div : schattenNorm p E / ‖A‖ ≤ (E.rank : ℝ) ^ (1 / p) * ε := by
    calc schattenNorm p E / ‖A‖
        ≤ ((E.rank : ℝ) ^ (1 / p) * ‖E‖) / ‖A‖ := div_le_div_of_nonneg_right hsE_le hA_pos.le
      _ = (E.rank : ℝ) ^ (1 / p) * ε := by simp only [ε, mul_div_assoc]
  rw [pStableRank_rpow_one_div hp0, pStableRank_rpow_one_div hp0]
  constructor
  · have htri : schattenNorm p A - schattenNorm p E ≤ schattenNorm p (A + E) := by
      have h := schattenNorm_add_le hp (A + E) (-E)
      rw [add_neg_cancel_right] at h
      have hneg : schattenNorm p (-E) = schattenNorm p E := by
        simpa using schattenNorm_smul hp0 (-1 : 𝕜) E
      rw [hneg] at h
      linarith
    have h1 : (schattenNorm p A - schattenNorm p E) / (‖A‖ + ‖E‖) ≤
        schattenNorm p (A + E) / ‖A + E‖ := by
      rcases le_or_gt (schattenNorm p A - schattenNorm p E) 0 with hle0 | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hle0 (add_nonneg hA_pos.le (norm_nonneg E))).trans
          (div_nonneg (schattenNorm_nonneg p (A + E)) hAE_pos.le)
      · calc (schattenNorm p A - schattenNorm p E) / (‖A‖ + ‖E‖)
            ≤ (schattenNorm p A - schattenNorm p E) / ‖A + E‖ :=
              div_le_div_of_nonneg_left hpos.le hAE_pos hAE_upper
          _ ≤ schattenNorm p (A + E) / ‖A + E‖ :=
              div_le_div_of_nonneg_right htri hAE_pos.le
    have h2 : (schattenNorm p A - schattenNorm p E) / (‖A‖ + ‖E‖) =
        (1 / (1 + ε)) * (schattenNorm p A / ‖A‖ - schattenNorm p E / ‖A‖) := by
      have hden : ‖A‖ + ‖E‖ = ‖A‖ * (1 + ε) := by
        dsimp only [ε]; field_simp [hA_pos.ne']
      rw [hden]
      field_simp [hA_pos.ne', h1p_pos.ne']
    calc (1 / (1 + ε)) * (schattenNorm p A / ‖A‖ - (E.rank : ℝ) ^ (1 / p) * ε)
        ≤ (1 / (1 + ε)) * (schattenNorm p A / ‖A‖ - schattenNorm p E / ‖A‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr h1p_pos).le
      _ = (schattenNorm p A - schattenNorm p E) / (‖A‖ + ‖E‖) := h2.symm
      _ ≤ schattenNorm p (A + E) / ‖A + E‖ := h1
  · have htri : schattenNorm p (A + E) ≤ schattenNorm p A + schattenNorm p E :=
      schattenNorm_add_le hp A E
    have h1 : schattenNorm p (A + E) / ‖A + E‖ ≤
        (schattenNorm p A + schattenNorm p E) / (‖A‖ - ‖E‖) := by
      calc schattenNorm p (A + E) / ‖A + E‖
          ≤ (schattenNorm p A + schattenNorm p E) / ‖A + E‖ :=
            div_le_div_of_nonneg_right htri hAE_pos.le
        _ ≤ (schattenNorm p A + schattenNorm p E) / (‖A‖ - ‖E‖) :=
            div_le_div_of_nonneg_left
              (add_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg p E))
              (sub_pos.mpr hE_lt_A) hAE_lower
    have h2 : (schattenNorm p A + schattenNorm p E) / (‖A‖ - ‖E‖) =
        (1 / (1 - ε)) * (schattenNorm p A / ‖A‖ + schattenNorm p E / ‖A‖) := by
      have hden : ‖A‖ - ‖E‖ = ‖A‖ * (1 - ε) := by
        dsimp only [ε]; field_simp [hA_pos.ne']
      rw [hden]
      field_simp [hA_pos.ne', h1m_pos.ne']
    calc schattenNorm p (A + E) / ‖A + E‖
        ≤ (schattenNorm p A + schattenNorm p E) / (‖A‖ - ‖E‖) := h1
      _ = (1 / (1 - ε)) * (schattenNorm p A / ‖A‖ + schattenNorm p E / ‖A‖) := h2
      _ ≤ (1 / (1 - ε)) * (schattenNorm p A / ‖A‖ + (E.rank : ℝ) ^ (1 / p) * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr h1m_pos).le

/-- **Tighter positive semidefinite perturbation bounds for the `p`th root of the `p`-stable
rank**: for `1 ≤ p` and positive semidefinite matrices `A, E` with `A ≠ 0` (setting
`ε = ‖E‖ / ‖A‖`),
`(pStableRank p A) ^ (1 / p) / (1 + ε) ≤ (pStableRank p (A + E)) ^ (1 / p) ≤
  (pStableRank p A) ^ (1 / p) + (E.rank : ℝ) ^ (1 / p) * ε`. -/
theorem pStableRank_add_rpow_bounds_of_posSemidef {p : ℝ} (hp : 1 ≤ p) {A E : Matrix n n 𝕜}
    (hA_psd : A.PosSemidef) (hE_psd : E.PosSemidef) (hA : A ≠ 0) :
    let ε := ‖E‖ / ‖A‖
    (pStableRank p A) ^ (1 / p) / (1 + ε) ≤ (pStableRank p (A + E)) ^ (1 / p) ∧
      (pStableRank p (A + E)) ^ (1 / p) ≤
        (pStableRank p A) ^ (1 / p) + (E.rank : ℝ) ^ (1 / p) * ε := by
  dsimp only
  set ε := ‖E‖ / ‖A‖
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hAE_ge : ‖A‖ ≤ ‖A + E‖ := l2_opNorm_le_add_right_of_posSemidef hA_psd hE_psd
  have hAE_pos : 0 < ‖A + E‖ := hA_pos.trans_le hAE_ge
  have hAE_le : ‖A + E‖ ≤ ‖A‖ + ‖E‖ := norm_add_le A E
  rw [pStableRank_rpow_one_div hp0, pStableRank_rpow_one_div hp0]
  constructor
  · have hden : ‖A‖ + ‖E‖ = ‖A‖ * (1 + ε) := by
      dsimp only [ε]; field_simp [hA_pos.ne']
    calc (schattenNorm p A / ‖A‖) / (1 + ε)
        = schattenNorm p A / (‖A‖ + ‖E‖) := by rw [hden, div_div]
      _ ≤ schattenNorm p A / ‖A + E‖ :=
          div_le_div_of_nonneg_left (schattenNorm_nonneg p A) hAE_pos hAE_le
      _ ≤ schattenNorm p (A + E) / ‖A + E‖ :=
          div_le_div_of_nonneg_right
            (schattenNorm_le_add_right_of_posSemidef hA_psd hE_psd hp0) hAE_pos.le
  · have hsE_le : schattenNorm p E ≤ (E.rank : ℝ) ^ (1 / p) * ‖E‖ :=
      schattenNorm_le_rank_rpow_mul_l2_opNorm hp0 E
    calc schattenNorm p (A + E) / ‖A + E‖
        ≤ schattenNorm p (A + E) / ‖A‖ :=
          div_le_div_of_nonneg_left (schattenNorm_nonneg p (A + E)) hA_pos hAE_ge
      _ ≤ (schattenNorm p A + schattenNorm p E) / ‖A‖ :=
          div_le_div_of_nonneg_right (schattenNorm_add_le hp A E) hA_pos.le
      _ = schattenNorm p A / ‖A‖ + schattenNorm p E / ‖A‖ := add_div _ _ _
      _ ≤ schattenNorm p A / ‖A‖ + ((E.rank : ℝ) ^ (1 / p) * ‖E‖) / ‖A‖ :=
          add_le_add_right (div_le_div_of_nonneg_right hsE_le hA_pos.le) _
      _ = schattenNorm p A / ‖A‖ + (E.rank : ℝ) ^ (1 / p) * ε := by
          simp only [ε, mul_div_assoc]

/-- **Normwise absolute perturbation bounds for the square root of the stable rank**: for `A ≠ 0`
and `ε = ‖E‖ / ‖A‖ < 1`,
`(1 / (1 + ε)) * (Real.sqrt (stableRank A) - Real.sqrt (E.rank : ℝ) * ε) ≤
  Real.sqrt (stableRank (A + E)) ≤
(1 / (1 - ε)) * (Real.sqrt (stableRank A) + Real.sqrt (E.rank : ℝ) * ε)`. -/
theorem sqrt_stableRank_add_bounds {A E : Matrix m n 𝕜} (hA : A ≠ 0) (hε : ‖E‖ / ‖A‖ < 1) :
    let ε := ‖E‖ / ‖A‖
    (1 / (1 + ε)) * (Real.sqrt (stableRank A) - Real.sqrt (E.rank : ℝ) * ε) ≤
        Real.sqrt (stableRank (A + E)) ∧
      Real.sqrt (stableRank (A + E)) ≤
        (1 / (1 - ε)) * (Real.sqrt (stableRank A) + Real.sqrt (E.rank : ℝ) * ε) := by
  have h := pStableRank_add_rpow_bounds (p := 2) (by norm_num) hA hε
  simpa only [pStableRank_two, ← Real.sqrt_eq_rpow] using h

/-- **Tighter positive semidefinite perturbation bounds for the square root of the stable rank**:
for positive semidefinite matrices `A, E` with `A ≠ 0` (setting `ε = ‖E‖ / ‖A‖`),
`Real.sqrt (stableRank A) / (1 + ε) ≤ Real.sqrt (stableRank (A + E)) ≤
  Real.sqrt (stableRank A) + Real.sqrt (E.rank : ℝ) * ε`. -/
theorem sqrt_stableRank_add_bounds_of_posSemidef {A E : Matrix n n 𝕜}
    (hA_psd : A.PosSemidef) (hE_psd : E.PosSemidef) (hA : A ≠ 0) :
    let ε := ‖E‖ / ‖A‖
    Real.sqrt (stableRank A) / (1 + ε) ≤ Real.sqrt (stableRank (A + E)) ∧
      Real.sqrt (stableRank (A + E)) ≤
        Real.sqrt (stableRank A) + Real.sqrt (E.rank : ℝ) * ε := by
  have h := pStableRank_add_rpow_bounds_of_posSemidef (p := 2) (by norm_num) hA_psd hE_psd hA
  simpa only [pStableRank_two, ← Real.sqrt_eq_rpow] using h

/-- **Normwise absolute perturbation bounds for the intrinsic dimension**: for positive
semidefinite `A ≠ 0` and any perturbation `E` such that `A + E` is positive semidefinite
(which in particular implies `E` is Hermitian) with `ε = ‖E‖ / ‖A‖ < 1`,
`(1 / (1 + ε)) * (intrinsicDimension A - (Fintype.card n : ℝ) * ε) ≤
  intrinsicDimension (A + E) ≤
(1 / (1 - ε)) * (intrinsicDimension A + (Fintype.card n : ℝ) * ε)`. -/
theorem intrinsicDimension_add_hermitian_bounds {A E : Matrix n n 𝕜}
    (hA_psd : A.PosSemidef) (hA : A ≠ 0) (hAE_psd : (A + E).PosSemidef)
    (hε : ‖E‖ / ‖A‖ < 1) :
    let ε := ‖E‖ / ‖A‖
    (1 / (1 + ε)) * (intrinsicDimension A - (Fintype.card n : ℝ) * ε) ≤
        intrinsicDimension (A + E) ∧
      intrinsicDimension (A + E) ≤
        (1 / (1 - ε)) * (intrinsicDimension A + (Fintype.card n : ℝ) * ε) := by
  dsimp only
  set ε := ‖E‖ / ‖A‖
  have hε_nonneg : 0 ≤ ε := div_nonneg (norm_nonneg E) (norm_nonneg A)
  have h1p_pos : 0 < 1 + ε := by linarith
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hrank_le : (E.rank : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast E.rank_le_card_width
  obtain ⟨hl, hu⟩ := pStableRank_add_rpow_bounds (p := 1) le_rfl hA hε
  simp only [div_one, Real.rpow_one, pStableRank_one_of_posSemidef hA_psd,
    pStableRank_one_of_posSemidef hAE_psd] at hl hu
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hrank_le hε_nonneg) _)
      (one_div_pos.mpr h1p_pos).le).trans hl
  · exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hrank_le hε_nonneg) _)
      (one_div_pos.mpr h1m_pos).le)

/-- **Tighter positive semidefinite perturbation bounds for the intrinsic dimension**: for
positive semidefinite matrices `A, E` with `A ≠ 0` (setting `ε = ‖E‖ / ‖A‖`),
`intrinsicDimension A / (1 + ε) ≤ intrinsicDimension (A + E) ≤
  intrinsicDimension A + (Fintype.card n : ℝ) * ε`. -/
theorem intrinsicDimension_add_bounds_of_posSemidef {A E : Matrix n n 𝕜}
    (hA_psd : A.PosSemidef) (hE_psd : E.PosSemidef) (hA : A ≠ 0) :
    let ε := ‖E‖ / ‖A‖
    intrinsicDimension A / (1 + ε) ≤ intrinsicDimension (A + E) ∧
      intrinsicDimension (A + E) ≤ intrinsicDimension A + (Fintype.card n : ℝ) * ε := by
  dsimp only
  set ε := ‖E‖ / ‖A‖
  have hε_nonneg : 0 ≤ ε := div_nonneg (norm_nonneg E) (norm_nonneg A)
  have hrank_le : (E.rank : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast E.rank_le_card_width
  obtain ⟨hl, hu⟩ := pStableRank_add_rpow_bounds_of_posSemidef (p := 1) le_rfl hA_psd hE_psd hA
  simp only [div_one, Real.rpow_one, pStableRank_one_of_posSemidef hA_psd,
    pStableRank_one_of_posSemidef (hA_psd.add hE_psd)] at hl hu
  exact ⟨hl, hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right hrank_le hε_nonneg) _)⟩

end PStableRankConditioning

end Papers.arxiv_2407_21594
