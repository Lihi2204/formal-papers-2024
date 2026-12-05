module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2410_15358.BeamformingFormulation

/-!
# Global Spectral Subproblems and Perturbed Feasibility for ISAC Beamforming

This module formalizes the closed-form matrix subproblem operators (Section III-C, Lemmas 1 and 2)
and perturbed stopping-criterion feasibility analysis (Appendix C) of Wu et al.
(`arXiv:2410.15358v1`) under standard Lean axioms, with full global optimality over all Hermitian
positive semidefinite and positive definite matrices (not restricted to commuting matrices).

## Main declarations

* **Spectral synthesis**: `spectralDiag`, `frobenius_sub_spectralDiag_sq`,
  `sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag`,
  `sum_sq_diag_re_sub_eq_frobenius_sub_spectralDiag_iff`.
* **Lemma 1 & Erratum 1**: `stdSimplex`, `scaledSimplex`, `scaledSimplexProj`, `stdSimplexProj`,
  `lemma1RepairedW`, `projBeamformingSetW`, `lemma1_repaired_jointSimplex_isMinOn_beamformingSetW`,
  `lemma1_repaired_jointSimplex_unique`, `projBeamformingSetW_isMinOn`,
  `projBeamformingSetW_unique`, `lemma1BlockwiseW`, `totalPower_lemma1BlockwiseW`,
  `lemma1_blockwise_not_mem_beamformingSetW`, `lemma1_blockwise_counterexample_witness`.
* **Lemma 2**: `proxCubic`, `scalarInvProxObj`, `existsUnique_pos_root_proxCubic`, `proxCubicRoot`,
  `one_le_diag_re_mul_inv_diag_re`, `inv_diag_re_le_inv_apply_re`,
  `sum_inv_diag_re_le_traceInvObj`, `lemma2ProxZ`, `proxTraceInv`, `lemma2_global_prox_traceInv`,
  `lemma2_global_prox_traceInv_unique`, `proxTraceInv_isMinOn_posDef`, `proxTraceInv_unique`,
  `lemma2_noncommuting_witness`.
* **Appendix C & Erratum 2**: `SatisfiesAppendixCCriterion`, `paperTolMin`, `repairedTolMax`,
  `sinrLHS_sub_σC2_eq_opA_opB`, `abs_hermInner_channelMat_le`, `appendixC_sinrLHS_sub_σC2_ge`,
  `appendixC_repaired_isBeamformingFeasible`, `appendixC_minTol_counterexample`.

## Formalization Notes

1. **Lemma 1 (Eq. (12), `arXiv:2410.15358v1`)**: Independent blockwise projection onto `P_T Δ_N`
   gives total power `(K + 1) P_T ≠ P_T` for `K ≥ 1` (`lemma1_blockwise_not_mem_beamformingSetW`);
   joint projection onto `P_T Δ_{(K+1)N}` gives the unique global projection onto `𝒲`.
2. **Appendix C (Eq. (20), `arXiv:2410.15358v1`)**: Minimum-norm tolerance `paperTolMin` fails for
   unequal channel norms (`appendixC_minTol_counterexample`); replacing `min` by `max`
   (`repairedTolMax`) repairs feasibility (`appendixC_repaired_isBeamformingFeasible`).
-/

public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2410_15358

variable {N K : ℕ}

private lemma dite_classical_pos {α : Sort*} {P : Prop} (h : P) (t : P → α) (e : ¬P → α) :
    @dite α P (Classical.propDecidable P) t e = t h := by
  cases Classical.propDecidable P with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-! ### Section 1: Frobenius Inner Product and Spectral Synthesis -/

lemma hermInner_comm (A B : Matrix (Fin N) (Fin N) ℂ) : hermInner A B = hermInner B A := by
  rw [hermInner_def, hermInner_def]
  have htr : ((Bᴴ * A).trace).re = (((Bᴴ * A)ᴴ).trace).re := by
    rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [htr, conjTranspose_mul, conjTranspose_conjTranspose]

lemma hermInner_add_left (A B C : Matrix (Fin N) (Fin N) ℂ) :
    hermInner (A + B) C = hermInner A C + hermInner B C := by
  rw [hermInner_comm (A + B) C, hermInner_add_right, hermInner_comm C A, hermInner_comm C B]

lemma hermInner_sub_left (A B C : Matrix (Fin N) (Fin N) ℂ) :
    hermInner (A - B) C = hermInner A C - hermInner B C := by
  rw [hermInner_comm (A - B) C, hermInner_sub_right, hermInner_comm C A, hermInner_comm C B]

lemma hermInner_smul_left (A B : Matrix (Fin N) (Fin N) ℂ) (c : ℝ) :
    hermInner (c • A) B = c * hermInner A B := by
  rw [hermInner_comm (c • A) B, hermInner_smul_right, hermInner_comm B A]

@[simp, grind =]
lemma hermInner_neg_right (A B : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A (-B) = -hermInner A B := by simpa using hermInner_sub_right A 0 B

@[simp, grind =]
lemma hermInner_neg_left (A B : Matrix (Fin N) (Fin N) ℂ) :
    hermInner (-A) B = -hermInner A B := by simpa using hermInner_sub_left 0 A B

/-- The Frobenius self inner product `hermInner A A` equals `∑_{i, j} |A_{i j}|^2`. -/
lemma hermInner_self_eq_sum_normSq (A : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A A = ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (A i j) := by
  rw [hermInner_def, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [conjTranspose_apply, Complex.normSq_apply, Complex.mul_re]

/-- The Frobenius self inner product `hermInner A A` is nonnegative. -/
lemma hermInner_self_nonneg (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ hermInner A A := by
  rw [hermInner_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)

/-- Positive definiteness of the Frobenius norm: `hermInner A A = 0 ↔ A = 0`. -/
lemma hermInner_self_eq_zero_iff (A : Matrix (Fin N) (Fin N) ℂ) : hermInner A A = 0 ↔ A = 0 := by
  rw [hermInner_self_eq_sum_normSq]
  refine ⟨fun hsum ↦ ?_, by rintro rfl; simp⟩
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg (A r l)).mp hsum i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ Complex.normSq_nonneg (A i l)).mp
    hi j (Finset.mem_univ j)
  simpa using Complex.normSq_eq_zero.mp hij

/-- Quadratic Cauchy–Schwarz inequality: `(hermInner A B)^2 ≤ hermInner A A * hermInner B B`. -/
lemma hermInner_sq_le_mul_self (A B : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A B ^ 2 ≤ hermInner A A * hermInner B B := by
  have hquad : ∀ t : ℝ, 0 ≤ hermInner A A - 2 * t * hermInner A B + t ^ 2 * hermInner B B := by
    intro t
    have h0 := hermInner_self_nonneg (A - t • B)
    rw [hermInner_sub_left, hermInner_sub_right, hermInner_sub_right, hermInner_smul_left,
      hermInner_smul_left, hermInner_smul_right, hermInner_smul_right, hermInner_comm B A] at h0
    linarith
  by_cases hB : hermInner B B = 0
  · have hAB : hermInner A B = 0 := by
      by_contra hne
      have h1 := hquad ((hermInner A A + 1) / (2 * hermInner A B))
      rw [hB, mul_zero, add_zero, show 2 * ((hermInner A A + 1) / (2 * hermInner A B)) *
        hermInner A B = hermInner A A + 1 by field_simp [hne]] at h1; linarith
    rw [hAB, hB]; norm_num
  · have hBpos := lt_of_le_of_ne (hermInner_self_nonneg B) (Ne.symm hB)
    have h2 := mul_nonneg (hquad (hermInner A B / hermInner B B)) (le_of_lt hBpos)
    have h3 : (hermInner A A - 2 * (hermInner A B / hermInner B B) * hermInner A B +
        (hermInner A B / hermInner B B) ^ 2 * hermInner B B) * hermInner B B =
        hermInner A A * hermInner B B - hermInner A B ^ 2 := by field_simp [hB]; ring
    linarith

/-- Cauchy–Schwarz inequality: `|hermInner A B| ≤ √(hermInner A A) * √(hermInner B B)`. -/
lemma abs_hermInner_le_sqrt_mul_sqrt (A B : Matrix (Fin N) (Fin N) ℂ) :
    |hermInner A B| ≤ Real.sqrt (hermInner A A) * Real.sqrt (hermInner B B) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hermInner_self_nonneg A)]
  exact Real.sqrt_le_sqrt (hermInner_sq_le_mul_self A B)

/-- Spectral synthesis `U Diag(d) Uᴴ` of an `N × N` matrix from `U` and `d : Fin N → ℝ`. -/
def spectralDiag (U : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ
lemma spectralDiag_def (U : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) :
    spectralDiag U d = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by rfl

private lemma isHermitian_diagonal_ofReal (d : Fin N → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [conjTranspose_apply]
  · simp [conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- Every matrix `spectralDiag U d = U Diag(d) Uᴴ` with real `d` is Hermitian. -/
lemma isHermitian_spectralDiag (U : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) :
    (spectralDiag U d).IsHermitian := by
  rw [Matrix.IsHermitian, spectralDiag, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (isHermitian_diagonal_ofReal d).eq, Matrix.mul_assoc]

lemma spectralDiag_sub (U : Matrix (Fin N) (Fin N) ℂ) (d₁ d₂ : Fin N → ℝ) :
    spectralDiag U d₁ - spectralDiag U d₂ = spectralDiag U (fun i ↦ d₁ i - d₂ i) := by
  have hdiag : Matrix.diagonal (fun i ↦ ((d₁ i - d₂ i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) - Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [spectralDiag, spectralDiag, spectralDiag, hdiag, Matrix.mul_sub, Matrix.sub_mul]

/-- When `Uᴴ U = I`, conjugating `spectralDiag U d` by `Uᴴ` and `U` recovers `Diag(d)`. -/
lemma conjTranspose_mul_spectralDiag_mul {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (d : Fin N → ℝ) :
    Uᴴ * spectralDiag U d * U = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  calc Uᴴ * (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) * U
      = (Uᴴ * U) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- When `Uᴴ U = I`, the real trace of `spectralDiag U d` equals `∑ i, d i`. -/
@[simp, grind =]
lemma trace_spectralDiag_re {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (d : Fin N → ℝ) :
    ((spectralDiag U d).trace).re = ∑ i : Fin N, d i := by
  have htr : (spectralDiag U d).trace = (Matrix.diagonal (fun i ↦ (d i : ℂ))).trace := by
    rw [spectralDiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]; simp

private lemma posSemidef_diagonal_ofReal_iff (d : Fin N → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef ↔ ∀ i : Fin N, 0 ≤ d i := by
  simp [Matrix.posSemidef_diagonal_iff]
private lemma posDef_diagonal_ofReal_iff (d : Fin N → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosDef ↔ ∀ i : Fin N, 0 < d i := by
  simp [Matrix.posDef_diagonal_iff]

/-- When `Uᴴ U = I`, `spectralDiag U d` is positive semidefinite iff `∀ i, 0 ≤ d i`. -/
lemma posSemidef_spectralDiag_iff {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1)
    (d : Fin N → ℝ) : (spectralDiag U d).PosSemidef ↔ ∀ i : Fin N, 0 ≤ d i := by
  rw [← posSemidef_diagonal_ofReal_iff]
  refine ⟨fun hpsd ↦ ?_, fun hpsd ↦ hpsd.mul_mul_conjTranspose_same U⟩
  rw [← conjTranspose_mul_spectralDiag_mul hU d]; exact hpsd.conjTranspose_mul_mul_same U

/-- When `U Uᴴ = I` and `Uᴴ U = I`, `spectralDiag U d` is positive definite iff `∀ i, 0 < d i`. -/
lemma posDef_spectralDiag_iff {U : Matrix (Fin N) (Fin N) ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (d : Fin N → ℝ) : (spectralDiag U d).PosDef ↔ ∀ i : Fin N, 0 < d i := by
  rw [← posDef_diagonal_ofReal_iff]
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, hU₂] using congrArg Uᴴ.mulVec hxy
  have hU_vec : Function.Injective U.vecMul := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hU₁] using congrArg Uᴴ.vecMul hxy
  refine ⟨fun hpd ↦ ?_, fun hpd ↦ hpd.mul_mul_conjTranspose_same hU_vec⟩
  rw [← conjTranspose_mul_spectralDiag_mul hU₂ d]; exact hpd.conjTranspose_mul_mul_same hU_inj

/-- Multiplication of two spectral matrices sharing the same unitary eigenbasis `U`. -/
lemma spectralDiag_mul {U : Matrix (Fin N) (Fin N) ℂ} (hU₂ : Uᴴ * U = 1) (d₁ d₂ : Fin N → ℝ) :
    spectralDiag U d₁ * spectralDiag U d₂ = spectralDiag U (fun i ↦ d₁ i * d₂ i) := by
  have hdiag : Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((d₁ i * d₂ i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; simp
  calc (U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (d₂ i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = spectralDiag U (fun i ↦ d₁ i * d₂ i) := by rw [hU₂, Matrix.mul_one, hdiag, spectralDiag]

/-- When `U Uᴴ = I`, `Uᴴ U = I`, and `∀ i, d i ≠ 0`, `(spectralDiag U d)⁻¹ = spectralDiag U d⁻¹`. -/
lemma inv_spectralDiag {U : Matrix (Fin N) (Fin N) ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    {d : Fin N → ℝ} (hd : ∀ i : Fin N, d i ≠ 0) :
    (spectralDiag U d)⁻¹ = spectralDiag U (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_; rw [spectralDiag_mul hU₂]
  have h1 : (fun i : Fin N ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hd i)
  rw [h1, spectralDiag]; simp [hU₁]

/-- For positive `d i > 0` and unitary `U`, `traceInvObj (spectralDiag U d) = ∑ i, (d i)⁻¹`. -/
lemma traceInvObj_spectralDiag {U : Matrix (Fin N) (Fin N) ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    {d : Fin N → ℝ} (hd : ∀ i : Fin N, 0 < d i) :
    traceInvObj (spectralDiag U d) = ∑ i : Fin N, (d i)⁻¹ := by
  rw [traceInvObj_def, inv_spectralDiag hU₁ hU₂ (fun i ↦ ne_of_gt (hd i)),
    trace_spectralDiag_re hU₂]

/-- Unitary invariance of `hermInner` under `A ↦ Uᴴ A U` when `U Uᴴ = I`. -/
lemma hermInner_conjTranspose_mul_mul {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (A B : Matrix (Fin N) (Fin N) ℂ) : hermInner (Uᴴ * A * U) (Uᴴ * B * U) = hermInner A B := by
  rw [hermInner_def, hermInner_def]
  have htr : ((Uᴴ * A * U)ᴴ * (Uᴴ * B * U)).trace = (Aᴴ * B).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc ((Uᴴ * (Aᴴ * U)) * (Uᴴ * B * U)).trace
        = ((Uᴴ * Aᴴ * (U * Uᴴ) * B) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (Uᴴ * (Aᴴ * B))).trace := by
          rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Aᴴ * B).trace := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [htr]

private lemma isHermitian_conjTranspose_mul_mul {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.IsHermitian) (U : Matrix (Fin N) (Fin N) ℂ) : (Uᴴ * W * U).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hW.eq, Matrix.mul_assoc]
private lemma diag_im_eq_zero_of_isHermitian {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsHermitian) (i : Fin N) : (Y i i).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hY.eq i) i
private lemma diag_re_nonneg_of_posSemidef {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (i : Fin N) : 0 ≤ (W i i).re := (Complex.nonneg_iff.mp hW.diag_nonneg).1
private lemma diag_re_pos_of_posDef {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.PosDef) (i : Fin N) : 0 < (Y i i).re := by
  have hne : (Pi.single i (1 : ℂ) : Fin N → ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 i
  simpa [Matrix.mulVec_single_one, dotProduct_single] using hY.re_dotProduct_pos hne
private lemma spectral_theorem_eq_spectralDiag {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A = spectralDiag (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) hA.eigenvalues := by
  simpa [spectralDiag, Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.star_eq_conjTranspose] using hA.spectral_theorem
private lemma eigenvectorUnitary_mul_conjTranspose {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma conjTranspose_mul_eigenvectorUnitary {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma offDiagNormSq_nonneg (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    0 ≤ if i = j then (0 : ℝ) else Complex.normSq (A i j) := by
  split_ifs <;> [exact le_rfl; exact Complex.normSq_nonneg _]

/-- Exact Pythagorean diagonal/off-diagonal Frobenius decomposition for unitary `U` and Hermitian
`W`: letting `Y := Uᴴ * W * U`, `‖W - U Diag(d) Uᴴ‖_F^2` splits into the diagonal discrepancy
`∑ i, ((Y i i).re - d i)^2` plus the squared off-diagonal norm `∑_{i ≠ j} |Y i j|^2`. -/
theorem frobenius_sub_spectralDiag_sq {U W : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (hW : W.IsHermitian) (d : Fin N → ℝ) :
    let Y := Uᴴ * W * U
    hermInner (W - spectralDiag U d) (W - spectralDiag U d) =
      (∑ i : Fin N, ((Y i i).re - d i) ^ 2) +
        ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else Complex.normSq (Y i j) := by
  intro Y; have hY : Y.IsHermitian := isHermitian_conjTranspose_mul_mul hW U
  rw [← hermInner_conjTranspose_mul_mul hU₁, Matrix.mul_sub, Matrix.sub_mul,
    conjTranspose_mul_spectralDiag_mul hU₂, hermInner_self_eq_sum_normSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∀ j : Fin N,
      Complex.normSq ((Y - Matrix.diagonal (fun k ↦ (d k : ℂ))) i j) =
        (if i = j then ((Y i i).re - d i) ^ 2 else 0) +
          (if i = j then 0 else Complex.normSq (Y i j)) := fun j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq, Complex.normSq_apply, diag_im_eq_zero_of_isHermitian hY i, sq]
    · simp [hij]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]; simp

/-- Specialization of `frobenius_sub_spectralDiag_sq` to two matrices diagonalized by `U`. -/
lemma frobenius_spectralDiag_sub_spectralDiag_sq {U : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (d₁ d₂ : Fin N → ℝ) :
    hermInner (spectralDiag U d₁ - spectralDiag U d₂) (spectralDiag U d₁ - spectralDiag U d₂) =
      ∑ i : Fin N, (d₁ i - d₂ i) ^ 2 := by
  have h := frobenius_sub_spectralDiag_sq hU₁ hU₂ (isHermitian_spectralDiag U d₁) d₂
  dsimp only at h; rw [conjTranspose_mul_spectralDiag_mul hU₂] at h
  have hoff : (∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else Complex.normSq (Matrix.diagonal (fun k ↦ (d₁ k : ℂ)) i j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by by_cases hij : i = j <;> simp [hij]
  rw [h, hoff, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Diagonal lower bound on the squared Frobenius distance to `spectralDiag U d`. -/
theorem sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag {U W : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (hW : W.IsHermitian) (d : Fin N → ℝ) :
    ∑ i : Fin N, (((Uᴴ * W * U) i i).re - d i) ^ 2 ≤
      hermInner (W - spectralDiag U d) (W - spectralDiag U d) := by
  rw [frobenius_sub_spectralDiag_sq hU₁ hU₂ hW d]
  have hoff : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else Complex.normSq ((Uᴴ * W * U) i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ offDiagNormSq_nonneg _ i j
  linarith

/-- Equality holds in `sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag` iff `W` is diagonalized
by `U` with eigenvalues `((Uᴴ * W * U) i i).re`. -/
theorem sum_sq_diag_re_sub_eq_frobenius_sub_spectralDiag_iff {U W : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (hW : W.IsHermitian) (d : Fin N → ℝ) :
    ∑ i : Fin N, (((Uᴴ * W * U) i i).re - d i) ^ 2 =
        hermInner (W - spectralDiag U d) (W - spectralDiag U d) ↔
      W = spectralDiag U (fun i ↦ ((Uᴴ * W * U) i i).re) := by
  set Y := Uᴴ * W * U; have hY : Y.IsHermitian := isHermitian_conjTranspose_mul_mul hW U
  rw [frobenius_sub_spectralDiag_sq hU₁ hU₂ hW d]
  constructor
  · intro heq
    have hoff : ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (0 : ℝ) else Complex.normSq (Y i j)) = 0 := by linarith
    have hYdiag : Y = Matrix.diagonal (fun i ↦ ((Y i i).re : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]
        exact Complex.ext rfl (by simp [diag_im_eq_zero_of_isHermitian hY i])
      · rw [Matrix.diagonal_apply_ne _ hij]
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun l _ ↦
          offDiagNormSq_nonneg Y r l).mp hoff i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
          offDiagNormSq_nonneg Y i l).mp hi j (Finset.mem_univ j)
        simp only [hij, ↓reduceIte] at hij0; exact Complex.normSq_eq_zero.mp hij0
    calc W = (U * Uᴴ) * W * (U * Uᴴ) := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
      _ = U * Y * Uᴴ := by simp only [Y, Matrix.mul_assoc]
      _ = spectralDiag U (fun i ↦ (Y i i).re) := by rw [spectralDiag]; congr 2
  · intro hWdiag
    have hYdiag : Y = Matrix.diagonal (fun i ↦ ((Y i i).re : ℂ)) := by
      calc Y = Uᴴ * spectralDiag U (fun i ↦ (Y i i).re) * U := by rw [← hWdiag]
        _ = Matrix.diagonal (fun i ↦ ((Y i i).re : ℂ)) := conjTranspose_mul_spectralDiag_mul hU₂ _
    have hoff : ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (0 : ℝ) else Complex.normSq (Y i j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hij : i = j
        · simp [hij]
        · have h0 : Y i j = 0 := by rw [hYdiag, Matrix.diagonal_apply_ne _ hij]
          simp [hij, h0]
    linarith

/-! ### Section 2: Global Projection onto `𝒲` and Blockwise Erratum Counterexample -/

/-- The standard unit simplex `Δ_ι = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def stdSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = 1}
lemma stdSimplex_def (ι : Type*) [Fintype ι] :
    stdSimplex ι = {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = 1} := by rfl
@[simp, grind =]
lemma mem_stdSimplex_iff (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    x ∈ stdSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = 1 := by rfl

/-- The scaled simplex `Δ_ι(P_T) = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = P_T}`. -/
def scaledSimplex (ι : Type*) [Fintype ι] (PT : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = PT}
lemma scaledSimplex_def (ι : Type*) [Fintype ι] (PT : ℝ) :
    scaledSimplex ι PT = {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = PT} := by rfl
@[simp, grind =]
lemma mem_scaledSimplex_iff (ι : Type*) [Fintype ι] (PT : ℝ) (x : ι → ℝ) :
    x ∈ scaledSimplex ι PT ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = PT := by rfl

/-- Euclidean projection onto `scaledSimplex ι PT`, built on `BoxProjection.boxSimplexProj`. -/
noncomputable def scaledSimplexProj (ι : Type*) [Fintype ι] (PT : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ (BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT
    (WithLp.toLp 2 v)).ofLp i
lemma scaledSimplexProj_def (ι : Type*) [Fintype ι] (PT : ℝ) (v : ι → ℝ) :
    scaledSimplexProj ι PT v = fun i ↦ (BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ))
      (fun _ : ι ↦ PT) PT (WithLp.toLp 2 v)).ofLp i := by rfl
lemma scaledSimplexProj_apply (ι : Type*) [Fintype ι] (PT : ℝ) (v : ι → ℝ) (i : ι) :
    scaledSimplexProj ι PT v i = (BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ))
      (fun _ : ι ↦ PT) PT (WithLp.toLp 2 v)).ofLp i := by rfl

/-- Euclidean projection onto the standard unit simplex `stdSimplex ι`. -/
noncomputable def stdSimplexProj (ι : Type*) [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  scaledSimplexProj ι 1 v
lemma stdSimplexProj_def (ι : Type*) [Fintype ι] (v : ι → ℝ) :
    stdSimplexProj ι v = scaledSimplexProj ι 1 v := by rfl
lemma stdSimplexProj_apply (ι : Type*) [Fintype ι] (v : ι → ℝ) (i : ι) :
    stdSimplexProj ι v i = scaledSimplexProj ι 1 v i := by rfl

/-- `x ∈ scaledSimplex ι PT` iff `WithLp.toLp 2 x` lies in
`BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ PT) PT`. -/
lemma mem_scaledSimplex_iff_mem_boxSimplexSet {ι : Type*} [Fintype ι] (PT : ℝ) (x : ι → ℝ) :
    x ∈ scaledSimplex ι PT ↔
      WithLp.toLp 2 x ∈ BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT := by
  rw [mem_scaledSimplex_iff, BoxProjection.mem_boxSimplexSet_iff,
    BoxProjection.isBoxSimplexFeasible_iff]
  refine ⟨fun ⟨hx0, hsum⟩ ↦ ⟨fun i ↦ ⟨hx0 i, ?_⟩, hsum⟩, fun ⟨hx, hsum⟩ ↦ ⟨fun i ↦ (hx i).1, hsum⟩⟩
  calc x i ≤ ∑ j : ι, x j := Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)
    _ = PT := hsum

private lemma boxSimplexSet_zero_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] {PT : ℝ}
    (hPT : 0 ≤ PT) :
    (BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT).Nonempty := by
  rw [BoxProjection.boxSimplexSet_nonempty_iff]
  refine ⟨fun _ ↦ hPT, by simp [hPT], ?_⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith

/-- Exact scaling identity between `scaledSimplexProj` and `stdSimplexProj` for `PT > 0`. -/
lemma scaledSimplexProj_eq_smul_stdSimplexProj {ι : Type*} [Fintype ι] [Nonempty ι]
    {PT : ℝ} (hPT : 0 < PT) (v : ι → ℝ) (i : ι) :
    scaledSimplexProj ι PT v i = PT * stdSimplexProj ι (fun j ↦ v j / PT) i := by
  have hsmul := BoxProjection.boxSimplexProj_smul (boxSimplexSet_zero_nonempty (ι := ι) zero_le_one)
    hPT (WithLp.toLp 2 (fun j : ι ↦ v j / PT))
  have h0 : (fun _ : ι ↦ PT * (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ by ring
  have h1 : (fun _ : ι ↦ PT * (1 : ℝ)) = fun _ ↦ PT := funext fun _ ↦ by ring
  have hv : PT • WithLp.toLp 2 (fun j : ι ↦ v j / PT) = WithLp.toLp 2 v := by
    ext j; exact mul_div_cancel₀ (v j) (ne_of_gt hPT)
  rw [h0, h1, mul_one, hv] at hsmul
  simpa [scaledSimplexProj_apply, stdSimplexProj_apply] using
    congrArg (fun u : EuclideanSpace ℝ ι ↦ u.ofLp i) hsmul

lemma scaledSimplexProj_mem {ι : Type*} [Fintype ι] [Nonempty ι] {PT : ℝ} (hPT : 0 ≤ PT)
    (v : ι → ℝ) : scaledSimplexProj ι PT v ∈ scaledSimplex ι PT := by
  rw [mem_scaledSimplex_iff_mem_boxSimplexSet]
  exact BoxProjection.boxSimplexProj_mem (boxSimplexSet_zero_nonempty hPT) (WithLp.toLp 2 v)

lemma stdSimplexProj_mem {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    stdSimplexProj ι v ∈ stdSimplex ι := scaledSimplexProj_mem zero_le_one v

private lemma norm_toLp_sub_sq {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ∑ i : ι, (a i - b i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change ‖a i - b i‖ ^ 2 = (a i - b i) ^ 2; rw [Real.norm_eq_abs, sq_abs]

/-- Strong projection inequality for `scaledSimplexProj`. -/
lemma sum_sq_sub_scaledSimplexProj_add_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {PT : ℝ} (hPT : 0 ≤ PT) (v : ι → ℝ) {x : ι → ℝ} (hx : x ∈ scaledSimplex ι PT) :
    (∑ i : ι, (scaledSimplexProj ι PT v i - v i) ^ 2) +
        (∑ i : ι, (x i - scaledSimplexProj ι PT v i) ^ 2) ≤ ∑ i : ι, (x i - v i) ^ 2 := by
  have hnorm := BoxProjection.norm_boxSimplexProj_sub_sq_add_le (boxSimplexSet_zero_nonempty hPT)
    (WithLp.toLp 2 v) ((mem_scaledSimplex_iff_mem_boxSimplexSet PT x).mp hx)
  have hp : BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT
      (WithLp.toLp 2 v) = WithLp.toLp 2 (scaledSimplexProj ι PT v) := rfl
  rwa [hp, norm_toLp_sub_sq, norm_toLp_sub_sq, norm_toLp_sub_sq] at hnorm

/-- Uniqueness of the Euclidean minimizer on `scaledSimplex ι PT`. -/
lemma eq_scaledSimplexProj_of_sum_sq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {PT : ℝ} (hPT : 0 ≤ PT) {v x : ι → ℝ} (hx : x ∈ scaledSimplex ι PT)
    (hle : ∑ i : ι, (x i - v i) ^ 2 ≤ ∑ i : ι, (scaledSimplexProj ι PT v i - v i) ^ 2) :
    x = scaledSimplexProj ι PT v := by
  have hp : BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT
      (WithLp.toLp 2 v) = WithLp.toLp 2 (scaledSimplexProj ι PT v) := rfl
  have hsq : ‖WithLp.toLp 2 x - WithLp.toLp 2 v‖ ^ 2 ≤
      ‖BoxProjection.boxSimplexProj (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ PT) PT
        (WithLp.toLp 2 v) - WithLp.toLp 2 v‖ ^ 2 := by
    rwa [hp, norm_toLp_sub_sq, norm_toLp_sub_sq]
  have heq := BoxProjection.eq_boxSimplexProj_of_norm_sub_le (boxSimplexSet_zero_nonempty hPT)
    ((mem_scaledSimplex_iff_mem_boxSimplexSet PT x).mp hx) (le_of_sq_le_sq hsq (norm_nonneg _))
  exact funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ ι ↦ u.ofLp i) heq

/-- Repaired joint simplex projection synthesis onto `beamformingSetW PT`. -/
noncomputable def lemma1RepairedW (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun k ↦ spectralDiag (U k)
    (fun i ↦ scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun p ↦ σ p.1 p.2) (k, i))
lemma lemma1RepairedW_def (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) :
    lemma1RepairedW U σ PT = fun k ↦ spectralDiag (U k)
      (fun i ↦ scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun p ↦ σ p.1 p.2) (k, i)) := by rfl
@[simp, grind =]
lemma lemma1RepairedW_apply (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) (k : Fin (K + 1)) :
    lemma1RepairedW U σ PT k = spectralDiag (U k)
      (fun i ↦ scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun p ↦ σ p.1 p.2) (k, i)) := by rfl

/-- Basis-free Frobenius projection operator onto `beamformingSetW PT` for Hermitian tuples. -/
noncomputable def projBeamformingSetW (PT : ℝ)
    (WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  @dite _ (∀ k, (WTilde k).IsHermitian) (Classical.propDecidable _)
    (fun hH ↦ lemma1RepairedW
      (fun k ↦ ((hH k).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))
      (fun k ↦ (hH k).eigenvalues) PT) (fun _ ↦ WTilde)
lemma projBeamformingSetW_def (PT : ℝ) (WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    projBeamformingSetW PT WTilde =
      @dite _ (∀ k, (WTilde k).IsHermitian) (Classical.propDecidable _)
        (fun hH ↦ lemma1RepairedW
          (fun k ↦ ((hH k).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))
          (fun k ↦ (hH k).eigenvalues) PT) (fun _ ↦ WTilde) := by rfl
private lemma projBeamformingSetW_of_isHermitian (PT : ℝ)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ k, (WTilde k).IsHermitian) :
    projBeamformingSetW PT WTilde = lemma1RepairedW
      (fun k ↦ ((hH k).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))
      (fun k ↦ (hH k).eigenvalues) PT := dite_classical_pos hH _ _

/-- For `0 < PT`, `0 < N`, and unitary `U k`, `lemma1RepairedW U σ PT ∈ beamformingSetW PT`. -/
theorem lemma1RepairedW_mem_beamformingSetW {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (σ : Fin (K + 1) → Fin N → ℝ) : lemma1RepairedW U σ PT ∈ beamformingSetW PT := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hmem := scaledSimplexProj_mem (ι := Fin (K + 1) × Fin N) (le_of_lt hPT) (fun p ↦ σ p.1 p.2)
  rw [mem_beamformingSetW_iff]
  refine ⟨fun k ↦ (posSemidef_spectralDiag_iff (hU k) _).mpr fun i ↦ hmem.1 (k, i), ?_⟩
  rw [totalPower_def]
  have htr : (∑ k : Fin (K + 1), ((lemma1RepairedW U σ PT k).trace).re) =
      ∑ k : Fin (K + 1), ∑ i : Fin N,
        scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun p ↦ σ p.1 p.2) (k, i) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [lemma1RepairedW_apply, trace_spectralDiag_re (hU k)]
  rw [htr, ← Fintype.sum_prod_type' (fun k i ↦
    scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun p ↦ σ p.1 p.2) (k, i)), hmem.2]

private lemma rotatedDiag_mem_scaledSimplex {PT : ℝ}
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU₁ : ∀ k, U k * (U k)ᴴ = 1)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ beamformingSetW PT) :
    (fun p : Fin (K + 1) × Fin N ↦ (((U p.1)ᴴ * W p.1 * U p.1) p.2 p.2).re) ∈
      scaledSimplex (Fin (K + 1) × Fin N) PT := by
  rw [mem_beamformingSetW_iff] at hW; rw [mem_scaledSimplex_iff]
  refine ⟨fun p ↦ diag_re_nonneg_of_posSemidef ((hW.1 p.1).conjTranspose_mul_mul_same (U p.1)) p.2,
    ?_⟩
  rw [Fintype.sum_prod_type, ← hW.2, totalPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : ((U k)ᴴ * W k * U k).trace = (W k).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₁ k, Matrix.one_mul]
  rw [← Complex.re_sum]; change (((U k)ᴴ * W k * U k).trace).re = ((W k).trace).re; rw [htr]

private lemma lemma1_dist_chain {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU₁ : ∀ k, U k * (U k)ᴴ = 1)
    (hU₂ : ∀ k, (U k)ᴴ * U k = 1) (σ : Fin (K + 1) → Fin N → ℝ)
    {WTilde W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hWTilde : ∀ k, WTilde k = spectralDiag (U k) (σ k)) (hW : W ∈ beamformingSetW PT) :
    let dW : Fin (K + 1) × Fin N → ℝ := fun p ↦ (((U p.1)ᴴ * W p.1 * U p.1) p.2 p.2).re
    (∑ k : Fin (K + 1),
        hermInner (lemma1RepairedW U σ PT k - WTilde k) (lemma1RepairedW U σ PT k - WTilde k)) =
      (∑ p : Fin (K + 1) × Fin N,
        (scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun q ↦ σ q.1 q.2) p - σ p.1 p.2) ^ 2) ∧
      (∑ p : Fin (K + 1) × Fin N,
        (scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun q ↦ σ q.1 q.2) p - σ p.1 p.2) ^ 2) ≤
      (∑ p : Fin (K + 1) × Fin N, (dW p - σ p.1 p.2) ^ 2) ∧
      (∑ p : Fin (K + 1) × Fin N, (dW p - σ p.1 p.2) ^ 2) ≤
      ∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro dW
  have hproj := sum_sq_sub_scaledSimplexProj_add_le (le_of_lt hPT) (fun p ↦ σ p.1 p.2)
    (rotatedDiag_mem_scaledSimplex hU₁ hW)
  rw [mem_beamformingSetW_iff] at hW
  have hnonneg : 0 ≤ ∑ p : Fin (K + 1) × Fin N,
      (dW p - scaledSimplexProj (Fin (K + 1) × Fin N) PT (fun q ↦ σ q.1 q.2) p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, by linarith, ?_⟩
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [lemma1RepairedW_apply, hWTilde k,
        frobenius_spectralDiag_sub_spectralDiag_sq (hU₁ k) (hU₂ k)]
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun k _ ↦ by rw [hWTilde k]; exact
      sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag (hU₁ k) (hU₂ k) (hW.1 k).isHermitian _

/-- **Repaired Global Projection Theorem onto `𝒲`**: Given unitary diagonalizations
`WTilde k = spectralDiag (U k) (σ k)` with `0 < PT` and `0 < N`, `lemma1RepairedW U σ PT`
minimizes `∑ k, ‖W k - WTilde k‖_F^2` globally over all `W ∈ beamformingSetW PT`. -/
theorem lemma1_repaired_jointSimplex_isMinOn_beamformingSetW {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU₁ : ∀ k, U k * (U k)ᴴ = 1)
    (hU₂ : ∀ k, (U k)ᴴ * U k = 1) (σ : Fin (K + 1) → Fin N → ℝ)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hWTilde : ∀ k, WTilde k = spectralDiag (U k) (σ k))
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ beamformingSetW PT) :
    ∑ k : Fin (K + 1),
        hermInner (lemma1RepairedW U σ PT k - WTilde k) (lemma1RepairedW U σ PT k - WTilde k) ≤
      ∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) := by
  obtain ⟨h1, h2, h3⟩ := lemma1_dist_chain hPT hN hU₁ hU₂ σ hWTilde hW; linarith

/-- **Global Uniqueness of the Projection onto `𝒲`**: Among all `W ∈ beamformingSetW PT`,
equality in `lemma1_repaired_jointSimplex_isMinOn_beamformingSetW` holds iff
`W = lemma1RepairedW U σ PT`. -/
theorem lemma1_repaired_jointSimplex_unique {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU₁ : ∀ k, U k * (U k)ᴴ = 1)
    (hU₂ : ∀ k, (U k)ᴴ * U k = 1) (σ : Fin (K + 1) → Fin N → ℝ)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hWTilde : ∀ k, WTilde k = spectralDiag (U k) (σ k))
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ beamformingSetW PT) :
    (∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) =
        ∑ k : Fin (K + 1),
          hermInner (lemma1RepairedW U σ PT k - WTilde k) (lemma1RepairedW U σ PT k - WTilde k)) ↔
      W = lemma1RepairedW U σ PT := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  obtain ⟨h1, h2, h3⟩ := lemma1_dist_chain hPT hN hU₁ hU₂ σ hWTilde hW
  have hdW_eq := eq_scaledSimplexProj_of_sum_sq_le (le_of_lt hPT)
    (rotatedDiag_mem_scaledSimplex hU₁ hW) (by linarith)
  rw [mem_beamformingSetW_iff] at hW
  have hBlockLe : ∀ k, ∑ i : Fin N, ((((U k)ᴴ * W k * U k) i i).re - σ k i) ^ 2 ≤
      hermInner (W k - WTilde k) (W k - WTilde k) := fun k ↦ by
    rw [hWTilde k]
    exact sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag (hU₁ k) (hU₂ k) (hW.1 k).isHermitian _
  have hsum_eq : (∑ k : Fin (K + 1), ∑ i : Fin N, ((((U k)ᴴ * W k * U k) i i).re - σ k i) ^ 2) =
      ∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) := by
    rw [← Fintype.sum_prod_type' (fun k i ↦ ((((U k)ᴴ * W k * U k) i i).re - σ k i) ^ 2)]; linarith
  funext k
  have hk := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hBlockLe j)).mp hsum_eq k (Finset.mem_univ k)
  rw [hWTilde k] at hk
  rw [(sum_sq_diag_re_sub_eq_frobenius_sub_spectralDiag_iff (hU₁ k) (hU₂ k)
    (hW.1 k).isHermitian (σ k)).mp hk, lemma1RepairedW_apply]
  congr 1; funext i; exact congr_fun hdW_eq (k, i)

/-- Eigenbasis independence of `projBeamformingSetW`. -/
theorem projBeamformingSetW_eq_lemma1RepairedW {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU₁ : ∀ k, U k * (U k)ᴴ = 1)
    (hU₂ : ∀ k, (U k)ᴴ * U k = 1) (σ : Fin (K + 1) → Fin N → ℝ)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hWTilde : ∀ k, WTilde k = spectralDiag (U k) (σ k)) :
    projBeamformingSetW PT WTilde = lemma1RepairedW U σ PT := by
  have hH : ∀ k, (WTilde k).IsHermitian := fun k ↦ hWTilde k ▸ isHermitian_spectralDiag (U k) (σ k)
  rw [projBeamformingSetW_of_isHermitian PT hH]
  have hMemProj := lemma1RepairedW_mem_beamformingSetW hPT hN
    (fun k ↦ conjTranspose_mul_eigenvectorUnitary (hH k)) (fun k ↦ (hH k).eigenvalues)
  have hle1 := lemma1_repaired_jointSimplex_isMinOn_beamformingSetW hPT hN hU₁ hU₂ σ hWTilde
    hMemProj
  have hle2 := lemma1_repaired_jointSimplex_isMinOn_beamformingSetW hPT hN
    (fun k ↦ eigenvectorUnitary_mul_conjTranspose (hH k))
    (fun k ↦ conjTranspose_mul_eigenvectorUnitary (hH k)) (fun k ↦ (hH k).eigenvalues)
    (fun k ↦ spectral_theorem_eq_spectralDiag (hH k))
    (lemma1RepairedW_mem_beamformingSetW hPT hN hU₂ σ)
  exact (lemma1_repaired_jointSimplex_unique hPT hN hU₁ hU₂ σ hWTilde hMemProj).mp
    (le_antisymm hle2 hle1)

/-- For any tuple of Hermitian matrices `WTilde`,
`projBeamformingSetW PT WTilde ∈ beamformingSetW PT`. -/
theorem projBeamformingSetW_mem_beamformingSetW {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ k, (WTilde k).IsHermitian) :
    projBeamformingSetW PT WTilde ∈ beamformingSetW PT := by
  rw [projBeamformingSetW_of_isHermitian PT hH]
  exact lemma1RepairedW_mem_beamformingSetW hPT hN
    (fun k ↦ conjTranspose_mul_eigenvectorUnitary (hH k)) (fun k ↦ (hH k).eigenvalues)

/-- Basis-free global optimality of `projBeamformingSetW PT WTilde` over `beamformingSetW PT`. -/
theorem projBeamformingSetW_isMinOn {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ k, (WTilde k).IsHermitian)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ beamformingSetW PT) :
    ∑ k : Fin (K + 1),
        hermInner (projBeamformingSetW PT WTilde k - WTilde k)
          (projBeamformingSetW PT WTilde k - WTilde k) ≤
      ∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) := by
  rw [projBeamformingSetW_of_isHermitian PT hH]
  exact lemma1_repaired_jointSimplex_isMinOn_beamformingSetW hPT hN
    (fun k ↦ eigenvectorUnitary_mul_conjTranspose (hH k))
    (fun k ↦ conjTranspose_mul_eigenvectorUnitary (hH k))
    (fun k ↦ (hH k).eigenvalues) (fun k ↦ spectral_theorem_eq_spectralDiag (hH k)) hW

/-- Basis-free uniqueness of `projBeamformingSetW PT WTilde` over `beamformingSetW PT`. -/
theorem projBeamformingSetW_unique {PT : ℝ} (hPT : 0 < PT) (hN : 0 < N)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ k, (WTilde k).IsHermitian)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ beamformingSetW PT) :
    (∑ k : Fin (K + 1), hermInner (W k - WTilde k) (W k - WTilde k) =
        ∑ k : Fin (K + 1),
          hermInner (projBeamformingSetW PT WTilde k - WTilde k)
            (projBeamformingSetW PT WTilde k - WTilde k)) ↔
      W = projBeamformingSetW PT WTilde := by
  rw [projBeamformingSetW_of_isHermitian PT hH]
  exact lemma1_repaired_jointSimplex_unique hPT hN
    (fun k ↦ eigenvectorUnitary_mul_conjTranspose (hH k))
    (fun k ↦ conjTranspose_mul_eigenvectorUnitary (hH k))
    (fun k ↦ (hH k).eigenvalues) (fun k ↦ spectral_theorem_eq_spectralDiag (hH k)) hW

/-! #### Erratum 1 Counterexample: Independent Blockwise Projection -/

/-- Literal blockwise projection projecting each block's eigenvalues `σ k / PT` independently onto
`stdSimplex (Fin N)` and scaling by `PT`. -/
noncomputable def lemma1BlockwiseW (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun k ↦ spectralDiag (U k) (fun i ↦ PT * stdSimplexProj (Fin N) (fun j ↦ σ k j / PT) i)
lemma lemma1BlockwiseW_def (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) :
    lemma1BlockwiseW U σ PT =
      fun k ↦ spectralDiag (U k) (fun i ↦ PT * stdSimplexProj (Fin N) (fun j ↦ σ k j / PT) i) := by
  rfl
@[simp, grind =]
lemma lemma1BlockwiseW_apply (U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin (K + 1) → Fin N → ℝ) (PT : ℝ) (k : Fin (K + 1)) :
    lemma1BlockwiseW U σ PT k =
      spectralDiag (U k) (fun i ↦ PT * stdSimplexProj (Fin N) (fun j ↦ σ k j / PT) i) := by rfl

/-- For `0 < N` and unitary `U k`, `totalPower (lemma1BlockwiseW U σ PT) = (K + 1) PT`. -/
theorem totalPower_lemma1BlockwiseW (hN : 0 < N) (PT : ℝ)
    {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (σ : Fin (K + 1) → Fin N → ℝ) :
    totalPower (lemma1BlockwiseW U σ PT) = ((K + 1 : ℕ) : ℝ) * PT := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [totalPower_def]
  have hsum : (∑ k : Fin (K + 1), ((lemma1BlockwiseW U σ PT k).trace).re) =
      ∑ _k : Fin (K + 1), PT := Finset.sum_congr rfl fun k _ ↦ by
    have hmem := stdSimplexProj_mem (ι := Fin N) (fun j ↦ σ k j / PT)
    rw [lemma1BlockwiseW_apply, trace_spectralDiag_re (hU k), ← Finset.mul_sum, hmem.2, mul_one]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Erratum 1 Discrepancy Theorem**: For `1 ≤ K`, `0 < N`, `0 < PT`, and unitary `U k`,
independent blockwise simplex projection yields total power `(K + 1) PT ≠ PT` and never lies in
`beamformingSetW PT`. -/
theorem lemma1_blockwise_not_mem_beamformingSetW (hK : 1 ≤ K) (hN : 0 < N) {PT : ℝ}
    (hPT : 0 < PT) {U : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (σ : Fin (K + 1) → Fin N → ℝ) : lemma1BlockwiseW U σ PT ∉ beamformingSetW PT := by
  intro hmem; rw [mem_beamformingSetW_iff] at hmem
  have hpow := totalPower_lemma1BlockwiseW hN PT hU σ
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hne : ((K + 1 : ℕ) : ℝ) * PT ≠ PT := by rw [Nat.cast_add, Nat.cast_one]; nlinarith
  exact hne (hpow.symm.trans hmem.2)

/-- Concrete `N = 2, K = 2, P_T = 2` counterexample witness matching `beamformingWitnessW`:
blockwise projection has total power `6 ≠ 2` and fails `beamformingSetW 2`, while the repaired
joint projection lies in `beamformingSetW 2`. -/
theorem lemma1_blockwise_counterexample_witness :
    let U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let σ : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
    totalPower (lemma1BlockwiseW U σ 2) = 6 ∧
      lemma1BlockwiseW U σ 2 ∉ beamformingSetW 2 ∧ lemma1RepairedW U σ 2 ∈ beamformingSetW 2 := by
  intro U σ
  have hU : ∀ k : Fin 3, (U k)ᴴ * U k = 1 := fun _ ↦ by simp [U]
  have hPT : (0 : ℝ) < 2 := by norm_num
  refine ⟨?_, lemma1_blockwise_not_mem_beamformingSetW (by decide) (by decide) hPT hU σ,
    lemma1RepairedW_mem_beamformingSetW hPT (by decide) hU σ⟩
  rw [totalPower_lemma1BlockwiseW (by decide) 2 hU σ]; norm_num

/-! ### Section 3: Global Matrix Proximal Operator of `tr(Z⁻¹)` via Cubic Root -/

/-- The cubic polynomial `x^3 - σ x^2 - τ` governing the eigenvalues in the `Z`-subproblem. -/
def proxCubic (σ τ x : ℝ) : ℝ := x ^ 3 - σ * x ^ 2 - τ

lemma proxCubic_def (σ τ x : ℝ) : proxCubic σ τ x = x ^ 3 - σ * x ^ 2 - τ := by rfl

/-- The scalar trace-inverse proximal objective `x⁻¹ + (x - σ)^2 / (2 τ)` for `x > 0`. -/
noncomputable def scalarInvProxObj (σ τ x : ℝ) : ℝ := x⁻¹ + (x - σ) ^ 2 / (2 * τ)

lemma scalarInvProxObj_def (σ τ x : ℝ) :
    scalarInvProxObj σ τ x = x⁻¹ + (x - σ) ^ 2 / (2 * τ) := by rfl

private lemma proxCubic_le_neg_tau_of_nonneg_of_le_max {σ x : ℝ} (τ : ℝ) (hx0 : 0 ≤ x)
    (hxmax : x ≤ max 0 σ) : proxCubic σ τ x ≤ -τ := by
  rw [proxCubic]
  by_cases hσ : σ ≤ 0
  · have hx : x = 0 := le_antisymm (le_trans hxmax (max_eq_left hσ).le) hx0
    subst hx; ring_nf; rfl
  · push Not at hσ
    have hnonpos : x ^ 3 - σ * x ^ 2 ≤ 0 := by
      rw [show x ^ 3 - σ * x ^ 2 = x ^ 2 * (x - σ) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
        (sub_nonpos.mpr (le_trans hxmax (max_eq_right (le_of_lt hσ)).le))
    linarith

private lemma max_lt_of_nonneg_of_proxCubic_eq_zero {σ τ x : ℝ} (hτ : 0 < τ) (hx0 : 0 ≤ x)
    (hroot : proxCubic σ τ x = 0) : max 0 σ < x := by
  by_contra hle; push Not at hle
  exact ne_of_lt (lt_of_le_of_lt (proxCubic_le_neg_tau_of_nonneg_of_le_max τ hx0 hle)
    (neg_lt_zero.mpr hτ)) hroot

private lemma strictMonoOn_proxCubic (σ τ : ℝ) :
    StrictMonoOn (proxCubic σ τ) (Set.Ici (max 0 σ)) := by
  intro x hx y hy hxy
  have hx0 := le_trans (le_max_left 0 σ) hx
  have hy0 := lt_of_le_of_lt hx0 hxy
  have hyσ := sub_pos.mpr (lt_of_le_of_lt (le_trans (le_max_right 0 σ) hx) hxy)
  have hdiff : proxCubic σ τ y - proxCubic σ τ x =
      (y - x) * (y * (y - σ) + x * (y - σ) + x ^ 2) := by simp only [proxCubic]; ring
  have hpos : 0 < proxCubic σ τ y - proxCubic σ τ x := by
    rw [hdiff]; refine mul_pos (sub_pos.mpr hxy) ?_
    have := mul_pos hy0 hyσ; have := mul_nonneg hx0 (le_of_lt hyσ); have := sq_nonneg x; linarith
  linarith

/-- For every `σ : ℝ` and `τ > 0`, `proxCubic σ τ` has a unique positive root `z > 0`. -/
theorem existsUnique_pos_root_proxCubic (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃! z : ℝ, 0 < z ∧ proxCubic σ τ z = 0 := by
  let a : ℝ := max 0 σ; let b : ℝ := max 1 σ + τ + 1
  have ha0 : 0 ≤ a := le_max_left 0 σ
  have hab : a ≤ b := by have := max_le_max_right σ zero_le_one; linarith
  have hfa : proxCubic σ τ a ≤ 0 := by
    have := proxCubic_le_neg_tau_of_nonneg_of_le_max τ ha0 le_rfl; linarith
  have hfb : 0 ≤ proxCubic σ τ b := by
    have hb1 : 1 ≤ b := by have := le_max_left (1 : ℝ) σ; linarith
    have hbσ : τ + 1 ≤ b - σ := by have := le_max_right (1 : ℝ) σ; linarith
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hfac : proxCubic σ τ b = b ^ 2 * (b - σ) - τ := by simp only [proxCubic]; ring
    rw [hfac]; nlinarith
  have hcont : ContinuousOn (proxCubic σ τ) (Set.Icc a b) := by
    change ContinuousOn (fun x ↦ x ^ 3 - σ * x ^ 2 - τ) (Set.Icc a b); fun_prop
  obtain ⟨zStar, hzMem, hzRoot⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  have hzMax := max_lt_of_nonneg_of_proxCubic_eq_zero hτ (le_trans ha0 hzMem.1) hzRoot
  refine ⟨zStar, ⟨lt_of_le_of_lt (le_max_left 0 σ) hzMax, hzRoot⟩, fun y ⟨hyPos, hyRoot⟩ ↦ ?_⟩
  have hyMax := max_lt_of_nonneg_of_proxCubic_eq_zero hτ (le_of_lt hyPos) hyRoot
  exact (strictMonoOn_proxCubic σ τ).injOn (le_of_lt hyMax) (le_of_lt hzMax)
    (hyRoot.trans hzRoot.symm)

/-- The unique positive root of `x^3 - σ x^2 - τ = 0` for `τ > 0` (and `0` for `τ ≤ 0`). -/
noncomputable def proxCubicRoot (σ τ : ℝ) : ℝ :=
  @dite _ (0 < τ) (Classical.propDecidable _)
    (fun hτ ↦ Classical.choose (existsUnique_pos_root_proxCubic σ hτ).exists) (fun _ ↦ 0)

lemma proxCubicRoot_def (σ τ : ℝ) :
    proxCubicRoot σ τ = @dite _ (0 < τ) (Classical.propDecidable _)
      (fun hτ ↦ Classical.choose (existsUnique_pos_root_proxCubic σ hτ).exists) (fun _ ↦ 0) := by
  rfl

private lemma proxCubicRoot_of_pos (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    proxCubicRoot σ τ = Classical.choose (existsUnique_pos_root_proxCubic σ hτ).exists :=
  dite_classical_pos hτ _ _

lemma proxCubicRoot_pos (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) : 0 < proxCubicRoot σ τ := by
  rw [proxCubicRoot_of_pos σ hτ]
  exact (Classical.choose_spec (existsUnique_pos_root_proxCubic σ hτ).exists).1

lemma proxCubic_proxCubicRoot (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    proxCubic σ τ (proxCubicRoot σ τ) = 0 := by
  rw [proxCubicRoot_of_pos σ hτ]
  exact (Classical.choose_spec (existsUnique_pos_root_proxCubic σ hτ).exists).2

lemma max_lt_proxCubicRoot (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) : max 0 σ < proxCubicRoot σ τ :=
  max_lt_of_nonneg_of_proxCubic_eq_zero hτ (le_of_lt (proxCubicRoot_pos σ hτ))
    (proxCubic_proxCubicRoot σ hτ)

lemma eq_proxCubicRoot_of_pos {σ τ z : ℝ} (hτ : 0 < τ) (hz : 0 < z)
    (hroot : proxCubic σ τ z = 0) : z = proxCubicRoot σ τ :=
  (existsUnique_pos_root_proxCubic σ hτ).unique ⟨hz, hroot⟩
    ⟨proxCubicRoot_pos σ hτ, proxCubic_proxCubicRoot σ hτ⟩

lemma root_le_proxCubicRoot {σ τ y : ℝ} (hτ : 0 < τ) (hyRoot : proxCubic σ τ y = 0) :
    y ≤ proxCubicRoot σ τ := by
  by_cases hy0 : 0 < y
  · exact le_of_eq (eq_proxCubicRoot_of_pos hτ hy0 hyRoot)
  · push Not at hy0; exact le_trans hy0 (le_of_lt (proxCubicRoot_pos σ hτ))

/-- Exact algebraic convex-majorization identity for `scalarInvProxObj`. -/
theorem scalarInvProxObj_sub_eq {σ τ zStar x : ℝ} (hτ : 0 < τ) (hz : 0 < zStar)
    (hroot : proxCubic σ τ zStar = 0) (hx : 0 < x) :
    scalarInvProxObj σ τ x - scalarInvProxObj σ τ zStar =
      (x - zStar) ^ 2 * (2 * τ + x * zStar ^ 2) / (2 * τ * x * zStar ^ 2) := by
  have htau_eq : τ = zStar ^ 3 - σ * zStar ^ 2 := by rw [proxCubic] at hroot; linarith
  rw [scalarInvProxObj, scalarInvProxObj]
  field_simp [ne_of_gt hτ, ne_of_gt hz, ne_of_gt hx]; rw [htau_eq]; ring

/-- Any positive root `zStar > 0` of `proxCubic σ τ zStar = 0` (`τ > 0`) globally minimizes
`scalarInvProxObj σ τ` over `{x : ℝ | 0 < x}`. -/
theorem scalarInvProxObj_le_of_proxCubic_eq_zero {σ τ zStar x : ℝ} (hτ : 0 < τ)
    (hz : 0 < zStar) (hroot : proxCubic σ τ zStar = 0) (hx : 0 < x) :
    scalarInvProxObj σ τ zStar ≤ scalarInvProxObj σ τ x := by
  rw [← sub_nonneg, scalarInvProxObj_sub_eq hτ hz hroot hx]
  refine div_nonneg (mul_nonneg (sq_nonneg (x - zStar)) ?_) ?_ <;> positivity

/-- For `x > 0`, `scalarInvProxObj σ τ x = scalarInvProxObj σ τ zStar ↔ x = zStar`. -/
theorem scalarInvProxObj_eq_iff_of_proxCubic_eq_zero {σ τ zStar x : ℝ} (hτ : 0 < τ)
    (hz : 0 < zStar) (hroot : proxCubic σ τ zStar = 0) (hx : 0 < x) :
    scalarInvProxObj σ τ x = scalarInvProxObj σ τ zStar ↔ x = zStar := by
  rw [← sub_eq_zero, scalarInvProxObj_sub_eq hτ hz hroot hx,
    div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have h1 : 0 < 2 * τ + x * zStar ^ 2 := by positivity
  have h2 : 0 < 2 * τ * x * zStar ^ 2 := by positivity
  simp [ne_of_gt h1, ne_of_gt h2]

/-! #### Positive-Definite Diagonal-Inverse Inequality -/

private lemma spectralDiag_diag_re (U : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) (i : Fin N) :
    (spectralDiag U d i i).re = ∑ k : Fin N, d k * Complex.normSq (U i k) := by
  rw [spectralDiag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def]
  have hmul : U i k * (d k : ℂ) * (starRingEnd ℂ) (U i k) =
      ((d k * Complex.normSq (U i k) : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.mul_conj]; push_cast; ring
  rw [hmul, Complex.ofReal_re]

/-- Diagonal-inverse inequality for any Hermitian positive definite matrix `Y`:
`1 ≤ (Y i i).re * (Y⁻¹ i i).re`, proved via spectral decomposition and Cauchy–Schwarz. -/
theorem one_le_diag_re_mul_inv_diag_re {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.PosDef) (i : Fin N) : 1 ≤ (Y i i).re * (Y⁻¹ i i).re := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let lam : Fin N → ℝ := hY.isHermitian.eigenvalues
  have hU₁ : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hY.isHermitian
  have hU₂ : Uᴴ * U = 1 := conjTranspose_mul_eigenvectorUnitary hY.isHermitian
  have hSpec : Y = spectralDiag U lam := spectral_theorem_eq_spectralDiag hY.isHermitian
  have hlam : ∀ k : Fin N, 0 < lam k := hY.eigenvalues_pos
  have hSpecInv : Y⁻¹ = spectralDiag U (fun k ↦ (lam k)⁻¹) := by
    rw [hSpec, inv_spectralDiag hU₁ hU₂ (fun k ↦ ne_of_gt (hlam k))]
  have hUnitRow : ∑ k : Fin N, Complex.normSq (U i k) = 1 := by
    have h1 : spectralDiag U (fun _ : Fin N ↦ (1 : ℝ)) = 1 := by
      rw [spectralDiag]; simp [hU₁]
    have hre := spectralDiag_diag_re U (fun _ : Fin N ↦ (1 : ℝ)) i
    rw [h1] at hre; simpa using hre.symm
  let a : Fin N → ℝ := fun k ↦ Real.sqrt (lam k) * ‖U i k‖
  let b : Fin N → ℝ := fun k ↦ (Real.sqrt (lam k))⁻¹ * ‖U i k‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hab : ∑ k : Fin N, a k * b k = 1 := by
    rw [← hUnitRow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsne := ne_of_gt (Real.sqrt_pos.mpr (hlam k))
    dsimp only [a, b]
    rw [show Real.sqrt (lam k) * ‖U i k‖ * ((Real.sqrt (lam k))⁻¹ * ‖U i k‖) =
        (Real.sqrt (lam k) * (Real.sqrt (lam k))⁻¹) * ‖U i k‖ ^ 2 by ring,
      mul_inv_cancel₀ hsne, one_mul, Complex.normSq_eq_norm_sq]
  have ha2 : ∑ k : Fin N, a k ^ 2 = (Y i i).re := by
    rw [hSpec, spectralDiag_diag_re]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (le_of_lt (hlam k)), Complex.normSq_eq_norm_sq]
  have hb2 : ∑ k : Fin N, b k ^ 2 = (Y⁻¹ i i).re := by
    rw [hSpecInv, spectralDiag_diag_re]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (hlam k)), Complex.normSq_eq_norm_sq]
  rwa [hab, ha2, hb2, one_pow] at hcs

/-- Reciprocal diagonal bound for Hermitian positive definite matrices. -/
theorem inv_diag_re_le_inv_apply_re {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.PosDef) (i : Fin N) :
    ((Y i i).re)⁻¹ ≤ (Y⁻¹ i i).re :=
  (inv_le_iff_one_le_mul₀ (diag_re_pos_of_posDef hY i)).mpr
    (mul_comm (Y i i).re _ ▸ one_le_diag_re_mul_inv_diag_re hY i)

/-- Trace-inverse lower bound in terms of diagonal entries:
`∑ i, ((Y i i).re)⁻¹ ≤ traceInvObj Y` for all `Y ≻ 0`. -/
theorem sum_inv_diag_re_le_traceInvObj {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.PosDef) :
    ∑ i : Fin N, ((Y i i).re)⁻¹ ≤ traceInvObj Y := by
  rw [traceInvObj_def, Matrix.trace, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ ↦ inv_diag_re_le_inv_apply_re hY i

private lemma traceInvObj_conjTranspose_mul_mul {U Z : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (hZ : Z.PosDef) :
    traceInvObj (Uᴴ * Z * U) = traceInvObj Z := by
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
  have hinv : (Uᴴ * Z * U)⁻¹ = Uᴴ * Z⁻¹ * U := by
    refine Matrix.inv_eq_left_inv ?_
    calc (Uᴴ * Z⁻¹ * U) * (Uᴴ * Z * U)
        = Uᴴ * Z⁻¹ * (U * Uᴴ) * Z * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Z⁻¹ * Z) * U := by rw [hU₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul Z hdet, Matrix.mul_one, hU₂]
  rw [traceInvObj_def, traceInvObj_def, hinv]
  have htr : (Uᴴ * Z⁻¹ * U).trace = (Z⁻¹).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₁, Matrix.one_mul]
  rw [htr]

/-! #### Global Matrix Proximal Operator of `tr(Z⁻¹)` -/

/-- Spectral proximal operator `U Diag(z^*) Uᴴ` for `tr(Z⁻¹)`, with
`z^*_i = proxCubicRoot (σ i) τ`. -/
noncomputable def lemma2ProxZ (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℝ) (τ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  spectralDiag U (fun i ↦ proxCubicRoot (σ i) τ)

lemma lemma2ProxZ_def (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℝ) (τ : ℝ) :
    lemma2ProxZ U σ τ = spectralDiag U (fun i ↦ proxCubicRoot (σ i) τ) := by rfl

/-- Basis-free matrix proximal operator `prox_{τ tr(·⁻¹)}(ZTilde)` for Hermitian `ZTilde`. -/
noncomputable def proxTraceInv (τ : ℝ) (ZTilde : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  @dite _ (ZTilde.IsHermitian) (Classical.propDecidable _)
    (fun hH ↦ lemma2ProxZ (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) hH.eigenvalues τ)
    (fun _ ↦ ZTilde)

lemma proxTraceInv_def (τ : ℝ) (ZTilde : Matrix (Fin N) (Fin N) ℂ) :
    proxTraceInv τ ZTilde =
      @dite _ (ZTilde.IsHermitian) (Classical.propDecidable _)
        (fun hH ↦ lemma2ProxZ (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) hH.eigenvalues τ)
        (fun _ ↦ ZTilde) := by rfl

private lemma proxTraceInv_of_isHermitian (τ : ℝ) {ZTilde : Matrix (Fin N) (Fin N) ℂ}
    (hH : ZTilde.IsHermitian) :
    proxTraceInv τ ZTilde =
      lemma2ProxZ (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) hH.eigenvalues τ :=
  dite_classical_pos hH _ _

/-- For `τ > 0` and unitary `U`, `lemma2ProxZ U σ τ` is positive definite. -/
theorem posDef_lemma2ProxZ {U : Matrix (Fin N) (Fin N) ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) : (lemma2ProxZ U σ τ).PosDef :=
  (posDef_spectralDiag_iff hU₁ hU₂ _).mpr fun i ↦ proxCubicRoot_pos (σ i) hτ

lemma inv_lemma2ProxZ {U : Matrix (Fin N) (Fin N) ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (lemma2ProxZ U σ τ)⁻¹ = spectralDiag U (fun i ↦ (proxCubicRoot (σ i) τ)⁻¹) :=
  inv_spectralDiag hU₁ hU₂ fun i ↦ ne_of_gt (proxCubicRoot_pos (σ i) hτ)

private lemma posDef_conjTranspose_mul_mul_of_unitary {U Z : Matrix (Fin N) (Fin N) ℂ}
    (hU₂ : Uᴴ * U = 1) (hZ : Z.PosDef) : (Uᴴ * Z * U).PosDef :=
  hZ.conjTranspose_mul_mul_same fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, hU₂] using congrArg Uᴴ.mulVec hxy

private lemma lemma2ProxZ_obj_eq_sum {U ZTilde : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hZTilde : ZTilde = spectralDiag U σ) :
    traceInvObj (lemma2ProxZ U σ τ) +
        hermInner (lemma2ProxZ U σ τ - ZTilde) (lemma2ProxZ U σ τ - ZTilde) / (2 * τ) =
      ∑ i : Fin N, scalarInvProxObj (σ i) τ (proxCubicRoot (σ i) τ) := by
  rw [lemma2ProxZ_def, hZTilde,
    traceInvObj_spectralDiag hU₁ hU₂ (fun i ↦ proxCubicRoot_pos (σ i) hτ),
    frobenius_spectralDiag_sub_spectralDiag_sq hU₁ hU₂, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (scalarInvProxObj_def _ _ _).symm

/-- **Global Matrix Proximal Theorem for `tr(Z⁻¹)`**: For `τ > 0`, unitary `U`,
`ZTilde = spectralDiag U σ`, and **every** `Z ≻ 0`, `lemma2ProxZ U σ τ` globally minimizes
`Z ↦ tr(Z⁻¹) + ‖Z - ZTilde‖_F^2 / (2 τ)`. -/
theorem lemma2_global_prox_traceInv {U ZTilde Z : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hZTilde : ZTilde = spectralDiag U σ) (hZ : Z.PosDef) :
    traceInvObj (lemma2ProxZ U σ τ) +
        hermInner (lemma2ProxZ U σ τ - ZTilde) (lemma2ProxZ U σ τ - ZTilde) / (2 * τ) ≤
      traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) := by
  let Y := Uᴴ * Z * U
  have hY := posDef_conjTranspose_mul_mul_of_unitary hU₂ hZ
  have h2τ : 0 < 2 * τ := by positivity
  have hLHS := lemma2ProxZ_obj_eq_sum hU₁ hU₂ σ hτ hZTilde
  have hMid : ∑ i : Fin N, scalarInvProxObj (σ i) τ ((Y i i).re) =
      (∑ i : Fin N, ((Y i i).re)⁻¹) + (∑ i : Fin N, ((Y i i).re - σ i) ^ 2) / (2 * τ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ scalarInvProxObj_def _ _ _
  have hStep1 : ∑ i : Fin N, scalarInvProxObj (σ i) τ (proxCubicRoot (σ i) τ) ≤
      ∑ i : Fin N, scalarInvProxObj (σ i) τ ((Y i i).re) :=
    Finset.sum_le_sum fun i _ ↦ scalarInvProxObj_le_of_proxCubic_eq_zero hτ
      (proxCubicRoot_pos (σ i) hτ) (proxCubic_proxCubicRoot (σ i) hτ) (diag_re_pos_of_posDef hY i)
  have hStep2a : ∑ i : Fin N, ((Y i i).re)⁻¹ ≤ traceInvObj Z := by
    rw [← traceInvObj_conjTranspose_mul_mul hU₁ hU₂ hZ]; exact sum_inv_diag_re_le_traceInvObj hY
  have hStep2b : (∑ i : Fin N, ((Y i i).re - σ i) ^ 2) / (2 * τ) ≤
      hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) := by
    rw [hZTilde]
    exact div_le_div_of_nonneg_right
      (sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag hU₁ hU₂ hZ.isHermitian σ) (le_of_lt h2τ)
  linarith

/-- **Global Uniqueness of the Matrix Proximal Minimizer**: Among all `Z ≻ 0`, `Z` attains the
minimum of `traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ)` iff
`Z = lemma2ProxZ U σ τ`. -/
theorem lemma2_global_prox_traceInv_unique {U ZTilde Z : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hZTilde : ZTilde = spectralDiag U σ) (hZ : Z.PosDef) :
    (traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) =
        traceInvObj (lemma2ProxZ U σ τ) +
          hermInner (lemma2ProxZ U σ τ - ZTilde) (lemma2ProxZ U σ τ - ZTilde) / (2 * τ)) ↔
      Z = lemma2ProxZ U σ τ := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  let Y := Uᴴ * Z * U
  have hY := posDef_conjTranspose_mul_mul_of_unitary hU₂ hZ
  have h2τ : 0 < 2 * τ := by positivity
  have hLHS := lemma2ProxZ_obj_eq_sum hU₁ hU₂ σ hτ hZTilde
  have hMid : ∑ i : Fin N, scalarInvProxObj (σ i) τ ((Y i i).re) =
      (∑ i : Fin N, ((Y i i).re)⁻¹) + (∑ i : Fin N, ((Y i i).re - σ i) ^ 2) / (2 * τ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ scalarInvProxObj_def _ _ _
  have hTermLe : ∀ i : Fin N, scalarInvProxObj (σ i) τ (proxCubicRoot (σ i) τ) ≤
      scalarInvProxObj (σ i) τ ((Y i i).re) := fun i ↦
    scalarInvProxObj_le_of_proxCubic_eq_zero hτ (proxCubicRoot_pos (σ i) hτ)
      (proxCubic_proxCubicRoot (σ i) hτ) (diag_re_pos_of_posDef hY i)
  have hStep1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hTermLe i
  have hStep2a : ∑ i : Fin N, ((Y i i).re)⁻¹ ≤ traceInvObj Z := by
    rw [← traceInvObj_conjTranspose_mul_mul hU₁ hU₂ hZ]; exact sum_inv_diag_re_le_traceInvObj hY
  have hStep2b : (∑ i : Fin N, ((Y i i).re - σ i) ^ 2) / (2 * τ) ≤
      hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) := by
    rw [hZTilde]
    exact div_le_div_of_nonneg_right
      (sum_sq_diag_re_sub_le_frobenius_sub_spectralDiag hU₁ hU₂ hZ.isHermitian σ) (le_of_lt h2τ)
  have hSumEq : ∑ i : Fin N, scalarInvProxObj (σ i) τ (proxCubicRoot (σ i) τ) =
      ∑ i : Fin N, scalarInvProxObj (σ i) τ ((Y i i).re) := by linarith
  have hDiagEq : ∀ i : Fin N, (Y i i).re = proxCubicRoot (σ i) τ := fun i ↦ by
    have hi := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hTermLe j)).mp hSumEq i (Finset.mem_univ i)
    exact (scalarInvProxObj_eq_iff_of_proxCubic_eq_zero hτ (proxCubicRoot_pos (σ i) hτ)
      (proxCubic_proxCubicRoot (σ i) hτ) (diag_re_pos_of_posDef hY i)).mp hi.symm
  have hFrobDivEq : (∑ i : Fin N, ((Y i i).re - σ i) ^ 2) / (2 * τ) =
      hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) := by linarith
  have hFrobEq : ∑ i : Fin N, ((Y i i).re - σ i) ^ 2 = hermInner (Z - ZTilde) (Z - ZTilde) := by
    have hmul := congrArg (· * (2 * τ)) hFrobDivEq
    rwa [div_mul_cancel₀ _ (ne_of_gt h2τ), div_mul_cancel₀ _ (ne_of_gt h2τ)] at hmul
  rw [hZTilde] at hFrobEq
  have hZdiag := (sum_sq_diag_re_sub_eq_frobenius_sub_spectralDiag_iff hU₁ hU₂
    hZ.isHermitian σ).mp hFrobEq
  rw [hZdiag, lemma2ProxZ_def]; congr 1; exact funext hDiagEq

/-- Eigenbasis independence of `proxTraceInv`. -/
theorem proxTraceInv_eq_lemma2ProxZ {U ZTilde : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (σ : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hZTilde : ZTilde = spectralDiag U σ) : proxTraceInv τ ZTilde = lemma2ProxZ U σ τ := by
  have hH : ZTilde.IsHermitian := hZTilde ▸ isHermitian_spectralDiag U σ
  rw [proxTraceInv_of_isHermitian τ hH]
  have hPD1 := posDef_lemma2ProxZ (eigenvectorUnitary_mul_conjTranspose hH)
    (conjTranspose_mul_eigenvectorUnitary hH) hH.eigenvalues hτ
  have hPD2 := posDef_lemma2ProxZ hU₁ hU₂ σ hτ
  have hle1 := lemma2_global_prox_traceInv hU₁ hU₂ σ hτ hZTilde hPD1
  have hle2 := lemma2_global_prox_traceInv (eigenvectorUnitary_mul_conjTranspose hH)
    (conjTranspose_mul_eigenvectorUnitary hH) hH.eigenvalues hτ
    (spectral_theorem_eq_spectralDiag hH) hPD2
  exact (lemma2_global_prox_traceInv_unique hU₁ hU₂ σ hτ hZTilde hPD1).mp (le_antisymm hle2 hle1)

/-- For any Hermitian `ZTilde` and `τ > 0`, `proxTraceInv τ ZTilde` is positive definite. -/
theorem proxTraceInv_posDef {ZTilde : Matrix (Fin N) (Fin N) ℂ} (hH : ZTilde.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) : (proxTraceInv τ ZTilde).PosDef := by
  rw [proxTraceInv_of_isHermitian τ hH]
  exact posDef_lemma2ProxZ (eigenvectorUnitary_mul_conjTranspose hH)
    (conjTranspose_mul_eigenvectorUnitary hH) hH.eigenvalues hτ

/-- Basis-free global optimality of `proxTraceInv τ ZTilde` over all `Z ≻ 0`. -/
theorem proxTraceInv_isMinOn_posDef {ZTilde Z : Matrix (Fin N) (Fin N) ℂ}
    (hH : ZTilde.IsHermitian) {τ : ℝ} (hτ : 0 < τ) (hZ : Z.PosDef) :
    traceInvObj (proxTraceInv τ ZTilde) +
        hermInner (proxTraceInv τ ZTilde - ZTilde) (proxTraceInv τ ZTilde - ZTilde) / (2 * τ) ≤
      traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) := by
  rw [proxTraceInv_of_isHermitian τ hH]
  exact lemma2_global_prox_traceInv (eigenvectorUnitary_mul_conjTranspose hH)
    (conjTranspose_mul_eigenvectorUnitary hH) hH.eigenvalues hτ
    (spectral_theorem_eq_spectralDiag hH) hZ

/-- Basis-free uniqueness of `proxTraceInv τ ZTilde` over all `Z ≻ 0`. -/
theorem proxTraceInv_unique {ZTilde Z : Matrix (Fin N) (Fin N) ℂ}
    (hH : ZTilde.IsHermitian) {τ : ℝ} (hτ : 0 < τ) (hZ : Z.PosDef) :
    (traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * τ) =
        traceInvObj (proxTraceInv τ ZTilde) +
          hermInner (proxTraceInv τ ZTilde - ZTilde) (proxTraceInv τ ZTilde - ZTilde) / (2 * τ)) ↔
      Z = proxTraceInv τ ZTilde := by
  rw [proxTraceInv_of_isHermitian τ hH]
  exact lemma2_global_prox_traceInv_unique (eigenvectorUnitary_mul_conjTranspose hH)
    (conjTranspose_mul_eigenvectorUnitary hH) hH.eigenvalues hτ
    (spectral_theorem_eq_spectralDiag hH) hZ

private lemma proxTraceInv_mul_comm {ZTilde : Matrix (Fin N) (Fin N) ℂ}
    (hH : ZTilde.IsHermitian) (τ : ℝ) :
    proxTraceInv τ ZTilde * ZTilde = ZTilde * proxTraceInv τ ZTilde := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let lam : Fin N → ℝ := hH.eigenvalues
  have hU₂ : Uᴴ * U = 1 := conjTranspose_mul_eigenvectorUnitary hH
  have hSpec : ZTilde = spectralDiag U lam := spectral_theorem_eq_spectralDiag hH
  have hProx : proxTraceInv τ ZTilde = spectralDiag U (fun i ↦ proxCubicRoot (lam i) τ) := by
    rw [proxTraceInv_of_isHermitian τ hH, lemma2ProxZ_def]
  rw [hProx, hSpec, spectralDiag_mul hU₂, spectralDiag_mul hU₂]; congr 1; funext i; ring

/-- Concrete non-degenerate `N = 2` non-commuting witness: for `ZTilde = !![0, 1; 1, 0]` and
`τ = 1`, `proxTraceInv 1 ZTilde` is positive definite and strictly beats the non-commuting
positive definite matrix `Z = !![2, 0; 0, 1]`. -/
theorem lemma2_noncommuting_witness :
    let ZTilde : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    ZTilde.IsHermitian ∧ Z.PosDef ∧ (proxTraceInv 1 ZTilde).PosDef ∧ Z * ZTilde ≠ ZTilde * Z ∧
      traceInvObj (proxTraceInv 1 ZTilde) +
          hermInner (proxTraceInv 1 ZTilde - ZTilde) (proxTraceInv 1 ZTilde - ZTilde) / (2 * 1) <
        traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * 1) := by
  intro ZTilde Z
  have hH : ZTilde.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ZTilde, conjTranspose_apply]
  have hZdiag : Z = Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (2 : ℝ) else 1 : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hZ : Z.PosDef := by
    rw [hZdiag, posDef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
  have hnc : Z * ZTilde ≠ ZTilde * Z := fun hcomm ↦ by
    have h01 := congr_fun (congr_fun hcomm 0) 1
    simp [Z, ZTilde, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hne : Z ≠ proxTraceInv 1 ZTilde := fun heq ↦
    hnc (by rw [heq]; exact proxTraceInv_mul_comm hH 1)
  have hle := proxTraceInv_isMinOn_posDef hH zero_lt_one hZ
  have hneq : traceInvObj Z + hermInner (Z - ZTilde) (Z - ZTilde) / (2 * 1) ≠
      traceInvObj (proxTraceInv 1 ZTilde) +
        hermInner (proxTraceInv 1 ZTilde - ZTilde) (proxTraceInv 1 ZTilde - ZTilde) / (2 * 1) :=
    fun heq ↦ hne ((proxTraceInv_unique hH zero_lt_one hZ).mp heq)
  exact ⟨hH, hZ, proxTraceInv_posDef hH zero_lt_one, hnc, lt_of_le_of_ne hle (Ne.symm hneq)⟩

/-! ### Section 4: Perturbed Stopping Criterion, Repaired Feasibility, and Erratum 2 -/

/-- The perturbed stopping criterion `max(‖𝒜(W, Z) - (1 + ε) σ_C^2 1‖_2, ‖ℬ(W, Z)‖_F) ≤ tol`. -/
def SatisfiesAppendixCCriterion (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 ε tol : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  max (Real.sqrt (∑ k : Fin K, (opA h Γ W Z k - (1 + ε) * σC2) ^ 2))
    (Real.sqrt (hermInner (opB W Z) (opB W Z))) ≤ tol

lemma satisfiesAppendixCCriterion_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 ε tol : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    SatisfiesAppendixCCriterion h Γ σC2 ε tol W Z ↔
      max (Real.sqrt (∑ k : Fin K, (opA h Γ W Z k - (1 + ε) * σC2) ^ 2))
        (Real.sqrt (hermInner (opB W Z) (opB W Z))) ≤ tol := by rfl

@[simp, grind =]
lemma satisfiesAppendixCCriterion_iff (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 ε tol : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    SatisfiesAppendixCCriterion h Γ σC2 ε tol W Z ↔
      Real.sqrt (∑ k : Fin K, (opA h Γ W Z k - (1 + ε) * σC2) ^ 2) ≤ tol ∧
        Real.sqrt (hermInner (opB W Z) (opB W Z)) ≤ tol := by exact max_le_iff

/-- The literal minimum-channel-norm tolerance `ε σ_C^2 / (1 + min_k ‖h_k‖^2)`. -/
noncomputable def paperTolMin (h : Fin K → EuclideanSpace ℂ (Fin N)) (σC2 ε : ℝ) [NeZero K] : ℝ :=
  ε * σC2 / (1 + Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦ ‖h k‖ ^ 2)

lemma paperTolMin_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (σC2 ε : ℝ) [NeZero K] :
    paperTolMin h σC2 ε =
      ε * σC2 / (1 + Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦ ‖h k‖ ^ 2) := by rfl

/-- The repaired maximum-channel-norm tolerance `ε σ_C^2 / (1 + max_k ‖h_k‖^2)`. -/
noncomputable def repairedTolMax (h : Fin K → EuclideanSpace ℂ (Fin N)) (σC2 ε : ℝ) [NeZero K] :
    ℝ :=
  ε * σC2 / (1 + Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦ ‖h k‖ ^ 2)

lemma repairedTolMax_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (σC2 ε : ℝ) [NeZero K] :
    repairedTolMax h σC2 ε =
      ε * σC2 / (1 + Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦ ‖h k‖ ^ 2) := by rfl

/-- When all users share the same channel norm squared, `paperTolMin` and `repairedTolMax` agree. -/
lemma paperTolMin_eq_repairedTolMax_of_const_norm (h : Fin K → EuclideanSpace ℂ (Fin N))
    (σC2 ε : ℝ) [NeZero K] (c : ℝ) (hc : ∀ k : Fin K, ‖h k‖ ^ 2 = c) :
    paperTolMin h σC2 ε = repairedTolMax h σC2 ε := by simp [paperTolMin, repairedTolMax, hc]

/-- Exact algebraic decomposition of `sinrLHS h Γ W k - σC2` in terms of `opA` and `opB`. -/
theorem sinrLHS_sub_σC2_eq_opA_opB (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 ε : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    sinrLHS h Γ W k - σC2 =
      (opA h Γ W Z k - (1 + ε) * σC2) + ε * σC2 - hermInner (channelMat (h k)) (opB W Z) := by
  rw [sinrLHS_eq_sub_totalCov, opA_def, opB_def, hermInner_sub_right]; ring

/-- Rank-one Cauchy–Schwarz bound: `|⟨Q, B⟩| ≤ ‖h‖^2 * √(hermInner B B)`. -/
theorem abs_hermInner_channelMat_le (h : EuclideanSpace ℂ (Fin N))
    (B : Matrix (Fin N) (Fin N) ℂ) :
    |hermInner (channelMat h) B| ≤ ‖h‖ ^ 2 * Real.sqrt (hermInner B B) := by
  have hcs := abs_hermInner_le_sqrt_mul_sqrt (channelMat h) B
  have hself : Real.sqrt (hermInner (channelMat h) (channelMat h)) = ‖h‖ ^ 2 := by
    rw [hermInner_channelMat_self, show ‖h‖ ^ 4 = (‖h‖ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg ‖h‖)]
  rwa [hself] at hcs

private lemma abs_apply_le_sqrt_sum_sq (v : Fin K → ℝ) (k : Fin K) :
    |v k| ≤ Real.sqrt (∑ j : Fin K, v j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k))

/-- Under `SatisfiesAppendixCCriterion h Γ σC2 ε tol W Z`, every user `k` satisfies
`ε σ_C^2 - (1 + ‖h_k‖^2) tol ≤ sinrLHS h Γ W k - σ_C^2`. -/
theorem appendixC_sinrLHS_sub_σC2_ge (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 ε tol : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (hCrit : SatisfiesAppendixCCriterion h Γ σC2 ε tol W Z) (k : Fin K) :
    ε * σC2 - (1 + ‖h k‖ ^ 2) * tol ≤ sinrLHS h Γ W k - σC2 := by
  obtain ⟨hA, hB⟩ := (satisfiesAppendixCCriterion_iff h Γ σC2 ε tol W Z).mp hCrit
  rw [sinrLHS_sub_σC2_eq_opA_opB h Γ σC2 ε W Z k]
  have hAk : -tol ≤ opA h Γ W Z k - (1 + ε) * σC2 :=
    (abs_le.mp (le_trans (abs_apply_le_sqrt_sum_sq (fun j ↦ opA h Γ W Z j - (1 + ε) * σC2) k)
      hA)).1
  have hBk : hermInner (channelMat (h k)) (opB W Z) ≤ ‖h k‖ ^ 2 * tol :=
    le_trans (le_trans (le_abs_self _) (abs_hermInner_channelMat_le (h k) (opB W Z)))
      (mul_le_mul_of_nonneg_left hB (sq_nonneg ‖h k‖))
  linarith

private lemma one_add_norm_sq_mul_le_of_le_repairedTolMax (h : Fin K → EuclideanSpace ℂ (Fin N))
    (σC2 : ℝ) [NeZero K] {ε tol : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σC2)
    (htol : tol ≤ repairedTolMax h σC2 ε) (k : Fin K) : (1 + ‖h k‖ ^ 2) * tol ≤ ε * σC2 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ‖h j‖ ^ 2)
  have hkM : ‖h k‖ ^ 2 ≤ M := Finset.le_sup' (fun j : Fin K ↦ ‖h j‖ ^ 2) (Finset.mem_univ k)
  have hMpos : 0 < 1 + M := by have := sq_nonneg ‖h k‖; linarith
  have hk1 : 0 < 1 + ‖h k‖ ^ 2 := by have := sq_nonneg ‖h k‖; linarith
  calc (1 + ‖h k‖ ^ 2) * tol ≤ (1 + ‖h k‖ ^ 2) * (ε * σC2 / (1 + M)) :=
      mul_le_mul_of_nonneg_left htol (le_of_lt hk1)
    _ ≤ (1 + M) * (ε * σC2 / (1 + M)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (mul_nonneg hε hσ) (le_of_lt hMpos))
    _ = ε * σC2 := mul_div_cancel₀ _ (ne_of_gt hMpos)

/-- **Repaired Perturbed Feasibility Theorem**: If `0 ≤ ε`, `0 ≤ σ_C^2`, `W ∈ beamformingSetW PT`,
`(totalCov W).PosDef`, and `(W, Z)` satisfies `SatisfiesAppendixCCriterion` at
`repairedTolMax h σC2 ε`, then `IsBeamformingFeasible h Γ σC2 PT W`. -/
theorem appendixC_repaired_isBeamformingFeasible (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) {σC2 PT ε : ℝ} [NeZero K] (hε : 0 ≤ ε) (hσ : 0 ≤ σC2)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (hW : W ∈ beamformingSetW PT) (hCov : (totalCov W).PosDef)
    (hCrit : SatisfiesAppendixCCriterion h Γ σC2 ε (repairedTolMax h σC2 ε) W Z) :
    IsBeamformingFeasible h Γ σC2 PT W := by
  rw [mem_beamformingSetW_iff] at hW; rw [isBeamformingFeasible_def]
  refine ⟨hW.1, hCov, fun k ↦ ?_, le_of_eq hW.2⟩
  have h1 := appendixC_sinrLHS_sub_σC2_ge h Γ σC2 ε (repairedTolMax h σC2 ε) W Z hCrit k
  have h2 := one_add_norm_sq_mul_le_of_le_repairedTolMax h σC2 hε hσ le_rfl k
  linarith

/-! #### Erratum 2 Counterexample: Unequal Channel Norms with Minimum-Norm Tolerance -/

/-- Two-antenna orthogonal channel vectors with `‖h 0‖^2 = 1` and `‖h 1‖^2 = 3`. -/
noncomputable def appendixCWitnessChannel (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if k = 0 then (if i = 0 then (1 : ℂ) else 0)
    else (if i = 1 then ((Real.sqrt 3 : ℝ) : ℂ) else 0))

/-- Concrete `(K + 1)`-tuple of beamforming matrices for the unequal-channel-norm counterexample. -/
noncomputable def appendixCWitnessW : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (19 / 8 : ℝ) else 0 : ℝ) : ℂ))
  | 1 => Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (0 : ℝ) else 1 / 2 : ℝ) : ℂ))
  | 2 => Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (7 / 8 : ℝ) else 1 / 4 : ℝ) : ℂ))

/-- Concrete auxiliary positive definite matrix for the unequal-channel-norm counterexample. -/
noncomputable def appendixCWitnessZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (13 / 4 : ℝ) else 1 / 2 : ℝ) : ℂ))

private lemma appendixCWitnessZ_eq :
    appendixCWitnessZ =
      Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (13 / 4 : ℝ) else 1 / 2 : ℝ) : ℂ)) := rfl

private lemma norm_sq_appendixCWitnessChannel_zero : ‖appendixCWitnessChannel 0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [appendixCWitnessChannel]

private lemma norm_sq_appendixCWitnessChannel_one : ‖appendixCWitnessChannel 1‖ ^ 2 = 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [appendixCWitnessChannel]

private lemma totalCov_appendixCWitnessW :
    totalCov appendixCWitnessW =
      Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (13 / 4 : ℝ) else 3 / 4 : ℝ) : ℂ)) := by
  ext i j; rw [totalCov_def, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [appendixCWitnessW, Matrix.diagonal]

private lemma hermInner_appendixCWitness_zero_diag (d : Fin 2 → ℝ) :
    hermInner (channelMat (appendixCWitnessChannel 0))
      (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ))) = d 0 := by
  rw [hermInner_channelMat_eq_re_dotProduct]; simp [appendixCWitnessChannel, dotProduct, mulVec]

private lemma hermInner_appendixCWitness_one_diag (d : Fin 2 → ℝ) :
    hermInner (channelMat (appendixCWitnessChannel 1))
      (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ))) = 3 * d 1 := by
  rw [hermInner_channelMat_eq_re_dotProduct]
  simp only [appendixCWitnessChannel, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
    Pi.star_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, map_zero, zero_mul,
    zero_add, Complex.star_def, Complex.conj_ofReal]
  have hC : ((Real.sqrt 3 : ℝ) : ℂ) * ((d 1 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) =
      (((Real.sqrt 3 * Real.sqrt 3 * d 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [hC, Complex.ofReal_re, Real.mul_self_sqrt (by norm_num)]

/-- **Erratum 2 Discrepancy Counterexample**: Concrete `N = 2, K = 2` witness with `‖h 0‖^2 = 1`,
`‖h 1‖^2 = 3`, `Γ_k = 1`, `σ_C^2 = 1`, `P_T = 4`, and `ε = 1/2`. The pair `(W, Z)` satisfies
`W ∈ beamformingSetW 4`, `(totalCov W).PosDef`, `Z.PosDef`, and the stopping criterion under
`paperTolMin h 1 (1/2) = 1/4`, yet violates user `1`'s SINR constraint (`sinrLHS = 3/4 < 1`) and
is not beamforming feasible. -/
theorem appendixC_minTol_counterexample :
    let h := appendixCWitnessChannel
    let Γ : Fin 2 → ℝ := fun _ ↦ 1
    let W := appendixCWitnessW
    let Z := appendixCWitnessZ
    ‖h 0‖ ^ 2 = 1 ∧ ‖h 1‖ ^ 2 = 3 ∧ paperTolMin h 1 (1 / 2) = 1 / 4 ∧
      W ∈ beamformingSetW 4 ∧ (totalCov W).PosDef ∧ Z.PosDef ∧
      SatisfiesAppendixCCriterion h Γ 1 (1 / 2) (paperTolMin h 1 (1 / 2)) W Z ∧
      ¬ IsBeamformingFeasible h Γ 1 4 W := by
  intro h Γ W Z
  have hh0 : ‖h 0‖ ^ 2 = 1 := norm_sq_appendixCWitnessChannel_zero
  have hh1 : ‖h 1‖ ^ 2 = 3 := norm_sq_appendixCWitnessChannel_one
  have htol : paperTolMin h 1 (1 / 2) = 1 / 4 := by
    rw [paperTolMin_def]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ ‖h k‖ ^ 2) = 1 := by
      refine le_antisymm ?_ ?_
      · have h0 := Finset.inf'_le (fun k : Fin 2 ↦ ‖h k‖ ^ 2) (Finset.mem_univ (0 : Fin 2))
        rwa [hh0] at h0
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k
        · simpa using hh0.ge
        · simp [hh1]
    rw [hinf]; norm_num
  have hWmem : W ∈ beamformingSetW 4 := by
    rw [mem_beamformingSetW_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · change (appendixCWitnessW 0).PosSemidef
        rw [appendixCWitnessW, posSemidef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
      · change (appendixCWitnessW 1).PosSemidef
        rw [appendixCWitnessW, posSemidef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
      · change (appendixCWitnessW 2).PosSemidef
        rw [appendixCWitnessW, posSemidef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
    · rw [totalPower_eq_trace_totalCov, totalCov_appendixCWitnessW, Matrix.trace, Fin.sum_univ_two]
      norm_num
  have hCovPD : (totalCov W).PosDef := by
    rw [totalCov_appendixCWitnessW, posDef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
  have hZPD : Z.PosDef := by
    change appendixCWitnessZ.PosDef
    rw [appendixCWitnessZ_eq, posDef_diagonal_ofReal_iff]; intro i; fin_cases i <;> norm_num
  have hopA0 : opA h Γ W Z 0 = 3 / 2 := by
    rw [opA_def, sinrFactor_def]
    change (1 + (1 : ℝ)⁻¹) *
        hermInner (channelMat (appendixCWitnessChannel 0)) (appendixCWitnessW 0) -
        hermInner (channelMat (appendixCWitnessChannel 0)) appendixCWitnessZ = 3 / 2
    rw [appendixCWitnessW, appendixCWitnessZ_eq, hermInner_appendixCWitness_zero_diag,
      hermInner_appendixCWitness_zero_diag]; norm_num
  have hopA1 : opA h Γ W Z 1 = 3 / 2 := by
    rw [opA_def, sinrFactor_def]
    change (1 + (1 : ℝ)⁻¹) *
        hermInner (channelMat (appendixCWitnessChannel 1)) (appendixCWitnessW 1) -
        hermInner (channelMat (appendixCWitnessChannel 1)) appendixCWitnessZ = 3 / 2
    rw [appendixCWitnessW, appendixCWitnessZ_eq, hermInner_appendixCWitness_one_diag,
      hermInner_appendixCWitness_one_diag]; norm_num
  have hCrit : SatisfiesAppendixCCriterion h Γ 1 (1 / 2) (paperTolMin h 1 (1 / 2)) W Z := by
    rw [satisfiesAppendixCCriterion_iff, htol]
    refine ⟨by rw [Fin.sum_univ_two, hopA0, hopA1]; norm_num, ?_⟩
    have hBsq : hermInner (opB W Z) (opB W Z) = 1 / 16 := by
      rw [opB_def]
      change hermInner (totalCov appendixCWitnessW - appendixCWitnessZ)
          (totalCov appendixCWitnessW - appendixCWitnessZ) = 1 / 16
      rw [hermInner_self_eq_sum_normSq, totalCov_appendixCWitnessW, appendixCWitnessZ_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [Matrix.diagonal]
    rw [hBsq, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsinr1 : sinrLHS h Γ W 1 < 1 := by
    rw [sinrLHS_eq_sub_totalCov, sinrFactor_def]
    change (1 + (1 : ℝ)⁻¹) *
        hermInner (channelMat (appendixCWitnessChannel 1)) (appendixCWitnessW 1) -
        hermInner (channelMat (appendixCWitnessChannel 1)) (totalCov appendixCWitnessW) < 1
    rw [appendixCWitnessW, totalCov_appendixCWitnessW, hermInner_appendixCWitness_one_diag,
      hermInner_appendixCWitness_one_diag]; norm_num
  refine ⟨hh0, hh1, htol, hWmem, hCovPD, hZPD, hCrit, fun hFeas ↦ ?_⟩
  rw [isBeamformingFeasible_def] at hFeas
  exact not_le_of_gt hsinr1 (hFeas.2.2.1 1)

end Papers.arxiv_2410_15358
