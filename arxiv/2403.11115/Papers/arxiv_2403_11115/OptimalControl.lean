module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongxia Wang, Yeming Xu, Ziyuan Guo,
   Huanshui Zhang, "Superlinear Optimization Algorithms", arXiv:2403.11115,
   https://arxiv.org/abs/2403.11115. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.Optimization.FirstOrder.SplittingNewton
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import PaperLib.Statistics.Whitening.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Optimal Control Motivation, Weighted Norms, and Backward Frozen-Point Trajectory

This module formalizes Section I notation and Section II of `arXiv:2403.11115` in Lean with
standard axioms:
1. **Spectral radius, weighted norms, and $C^2$ calculus**: spectral-radius and
   `Matrix.weightedNorm` ($\|x\|_P = \sqrt{x^T P x}$) similarity contraction bridges
   (`opNorm_toEuclideanLin_eq_realSpectralRadius`, `weightedNorm_mulVec_le_of_conj_isSymm`,
   `weightedNorm_inv_mulVec_le_of_conj_isSymm`), `hasFDerivAt_gradient_of_contDiffAt`,
   `continuous_hessianMatrix_of_contDiff`, and `quadraticObj`.
2. **Finite-horizon optimal control**: `ocpTrajectory`, `ocpCost`,
   `ocpCostate`, `ocp_optimal_control_and_trajectory`, `strictConvexOn_ocpCost`,
   `isMinOn_ocpCost_iff_stationarity`, and `existsUnique_isMinOn_ocpCost`.
3. **Second-order approximate trajectory and backward algorithm**:
   `IsApproxOCPTrajectory`, `approxOCPTrajectory_defect_eq`, `approxOCPTrajectory_defect_bound`,
   `frozenBackwardDir`, `twoTermDir`, `backwardAlgStep`, `newtonStep`,
   `frozenBackwardStep_eq_backwardAlgStep`, and `backwardAlgStep_zero_eq_newtonStep`.

## Main declarations

- `Papers.arxiv_2403_11115.opNorm_toEuclideanLin_eq_realSpectralRadius`,
  `Papers.arxiv_2403_11115.weightedNorm_mulVec_le_of_conj_isSymm`,
  `Papers.arxiv_2403_11115.weightedNorm_inv_mulVec_le_of_conj_isSymm`,
  `Papers.arxiv_2403_11115.hasFDerivAt_gradient_of_contDiffAt`,
  `Papers.arxiv_2403_11115.quadraticObj`.
- `Papers.arxiv_2403_11115.ocpTrajectory`, `Papers.arxiv_2403_11115.ocpCost`,
  `Papers.arxiv_2403_11115.ocpCostate`, `Papers.arxiv_2403_11115.existsUnique_isMinOn_ocpCost`,
  `Papers.arxiv_2403_11115.IsApproxOCPTrajectory`,
  `Papers.arxiv_2403_11115.approxOCPTrajectory_defect_bound`,
  `Papers.arxiv_2403_11115.frozenBackwardDir`, `Papers.arxiv_2403_11115.twoTermDir`,
  `Papers.arxiv_2403_11115.backwardAlgStep`, `Papers.arxiv_2403_11115.newtonStep`.

## Source correspondence

Anchored to `20240125_-_second_-_____.tex` (`arXiv:2403.11115`,
Section I notation and Section II `\eqref{obj}`–`\eqref{rzk}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal ENNReal ContDiff

namespace Papers.arxiv_2403_11115

/-! ### 1. Real Spectral Radius Bridges -/

section SpectralRadius

private lemma spectralRadius_map_ofReal_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤
      ENNReal.ofReal ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  obtain ⟨w, hw, hAw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (w i).re
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (w i).im
  have hre : ∀ i, (((A.map Complex.ofReal) *ᵥ w) i).re = (L u).ofLp i := fun i ↦ by
    simp [L, u, mulVec, dotProduct]
  have him : ∀ i, (((A.map Complex.ofReal) *ᵥ w) i).im = (L z).ofLp i := fun i ↦ by
    simp [L, z, mulVec, dotProduct]
  have hnorm_Aw : Matrix.complexNormSq ((A.map Complex.ofReal) *ᵥ w) = ‖L u‖ ^ 2 + ‖L z‖ ^ 2 := by
    rw [Matrix.complexNormSq_eq_re_im_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [hre, him, dotProduct, Real.norm_eq_abs, sq_abs]; simp only [sq]
  have hnorm_w : Matrix.complexNormSq w = ‖u‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [Matrix.complexNormSq_eq_re_im_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [u, z, dotProduct, Real.norm_eq_abs, sq_abs]; simp only [sq]
  have hnorm_μw : Matrix.complexNormSq (μ • w) = ‖μ‖ ^ 2 * Matrix.complexNormSq w := by
    rw [Matrix.complexNormSq_def, Matrix.complexNormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, Complex.normSq_eq_norm_sq, mul_pow]
  have hle_sq : ‖μ‖ ^ 2 * Matrix.complexNormSq w ≤ ‖L‖ ^ 2 * Matrix.complexNormSq w := by
    calc ‖μ‖ ^ 2 * Matrix.complexNormSq w
        = Matrix.complexNormSq ((A.map Complex.ofReal) *ᵥ w) := by rw [hAw, hnorm_μw]
      _ = ‖L u‖ ^ 2 + ‖L z‖ ^ 2 := hnorm_Aw
      _ ≤ (‖L‖ * ‖u‖) ^ 2 + (‖L‖ * ‖z‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm u) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm z) 2)
      _ = ‖L‖ ^ 2 * Matrix.complexNormSq w := by rw [hnorm_w]; ring
  have hμ_le : ‖μ‖ ≤ ‖L‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_mul_le_mul_right hle_sq (Matrix.complexNormSq_pos_iff.mpr hw))
  calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal ‖L‖ := ENNReal.ofReal_le_ofReal hμ_le

private lemma spectralRadius_map_ofReal_ne_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) ≠ ⊤ :=
  ((spectralRadius_map_ofReal_le_opNorm A).trans_lt ENNReal.ofReal_lt_top).ne

/-- The spectral radius of any real square matrix is at most its Euclidean operator norm. -/
theorem realSpectralRadius_le_opNorm_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.realSpectralRadius A ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (spectralRadius_map_ofReal_le_opNorm A)
  rw [Matrix.realSpectralRadius_def]
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h

/-- `Matrix.realSpectralRadius A < 1` iff `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem realSpectralRadius_lt_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.realSpectralRadius A < 1 ↔ spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  have hof : ENNReal.ofReal (Matrix.realSpectralRadius A) =
      spectralRadius ℂ (A.map Complex.ofReal) := Matrix.ofReal_realSpectralRadius_eq A
  rw [← hof, ← ENNReal.ofReal_one]
  exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h,
    fun h ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Matrix.realSpectralRadius_nonneg A)).mp h⟩

/-- The spectral radius of the zero matrix is `0`. -/
@[simp, grind =]
theorem realSpectralRadius_zero {n : ℕ} :
    Matrix.realSpectralRadius (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom = 0 := by ext i j; simp
  simp [Matrix.realSpectralRadius_def, h0]

/-- Power identity `Matrix.realSpectralRadius (A ^ k) = Matrix.realSpectralRadius A ^ k`
for `1 ≤ k`. -/
theorem realSpectralRadius_pow_of_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : 1 ≤ k) : Matrix.realSpectralRadius (A ^ k) = Matrix.realSpectralRadius A ^ k := by
  have hk0 : k ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim A 0, zero_pow hk0, realSpectralRadius_zero, zero_pow hk0]
  · have : NeZero n := ⟨hn.ne'⟩
    have hpow_map : (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k :=
      Complex.ofRealHom.mapMatrix.map_pow A k
    open scoped Matrix.Norms.L2Operator in
    have hspec : spectralRadius ℂ ((A.map Complex.ofReal) ^ k) =
        (spectralRadius ℂ (A.map Complex.ofReal)) ^ k := by
      refine le_antisymm ?_ (spectrum.spectralRadius_pow_le (A.map Complex.ofReal) k hk0)
      rw [spectralRadius_eq_of_unital, spectrum.map_pow]
      refine iSup₂_le fun z hz ↦ ?_
      obtain ⟨w, hw, rfl⟩ := hz
      have hw_le : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖μ‖₊ : ℝ≥0∞)) w hw
      simpa only [nnNorm_pow, ENNReal.coe_pow] using pow_le_pow_left' hw_le k
    change (spectralRadius ℂ ((A ^ k).map Complex.ofReal)).toReal =
      ((spectralRadius ℂ (A.map Complex.ofReal)).toReal) ^ k
    rw [hpow_map, hspec, ENNReal.toReal_pow]

/-- Power identity `Matrix.realSpectralRadius (A ^ k) = Matrix.realSpectralRadius A ^ k`
when `[NeZero n]`. -/
theorem realSpectralRadius_pow {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.realSpectralRadius (A ^ k) = Matrix.realSpectralRadius A ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Matrix.realSpectralRadius_def,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  · exact realSpectralRadius_pow_of_pos A hk

/-- Similarity invariance
`Matrix.realSpectralRadius (S * A * S⁻¹) = Matrix.realSpectralRadius A`. -/
theorem realSpectralRadius_conj_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) :
    Matrix.realSpectralRadius (S * A * S⁻¹) = Matrix.realSpectralRadius A := by
  set SC : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  have hdet : IsUnit SC.det := SC.isUnit_iff_isUnit_det.mp (Matrix.isUnit_map_ofReal_iff.mpr hS)
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X ↦ SC * X * SC⁻¹
      invFun := fun X ↦ SC⁻¹ * X * SC
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, nonsing_inv_mul SC hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul SC hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, mul_nonsing_inv SC hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, mul_nonsing_inv SC hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show SC * (X * Y) * SC⁻¹ = SC * X * (SC⁻¹ * SC) * Y * SC⁻¹ by
          rw [nonsing_inv_mul SC hdet, Matrix.mul_one, Matrix.mul_assoc SC X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, mul_nonsing_inv SC hdet] }
  have hmap : (S * A * S⁻¹).map Complex.ofReal = e (A.map Complex.ofReal) := by
    change Complex.ofRealHom.mapMatrix (S * A * S⁻¹) =
      SC * (A.map Complex.ofReal) * (S.map Complex.ofReal)⁻¹
    rw [map_mul, map_mul, Matrix.inv_map_ofReal hS]; rfl
  change (spectralRadius ℂ ((S * A * S⁻¹).map Complex.ofReal)).toReal =
    (spectralRadius ℂ (A.map Complex.ofReal)).toReal
  simp only [spectralRadius_eq_of_unital, hmap, AlgEquiv.spectrum_eq]

/-- For symmetric `S`, the Euclidean operator norm equals `Matrix.realSpectralRadius S`. -/
theorem opNorm_toEuclideanLin_eq_realSpectralRadius {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) : ‖S.toEuclideanLin.toContinuousLinearMap‖ = Matrix.realSpectralRadius S := by
  refine le_antisymm ?_ (realSpectralRadius_le_opNorm_toEuclideanLin S)
  have hSH : S.IsHermitian := hS
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖S.toEuclideanLin.toContinuousLinearMap‖ = ‖hSH.eigenvalues‖ := by
    simpa [Matrix.l2_opNorm_def] using hSH.l2_opNorm_eq_norm_eigenvalues
  rw [hop]
  refine (pi_norm_le_iff_of_nonneg (Matrix.realSpectralRadius_nonneg S)).mpr fun i ↦ ?_
  let v := hSH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hSH.eigenvectorBasis.norm_eq_one i
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hv_norm
  let vc : Fin n → ℂ := Complex.ofReal ∘ v.ofLp
  have hvc_ne : vc ≠ 0 := fun h0 ↦
    hv_ne (funext fun j ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 j))
  have heig : (S.map Complex.ofReal) *ᵥ vc = (hSH.eigenvalues i : ℂ) • vc := by
    ext j
    simpa [vc, mulVec, dotProduct] using
      congr_arg Complex.ofReal (congr_fun (hSH.mulVec_eigenvectorBasis i) j)
  have hmem : (hSH.eigenvalues i : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vc, hvc_ne, heig⟩
  have hle : (‖(hSH.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (S.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂
      (f := fun μ (_ : μ ∈ spectrum ℂ (S.map Complex.ofReal)) ↦ (‖μ‖₊ : ℝ≥0∞)) _ hmem
  change |hSH.eigenvalues i| ≤ (spectralRadius ℂ (S.map Complex.ofReal)).toReal
  simpa [Complex.nnNorm_real] using
    ENNReal.toReal_mono (spectralRadius_map_ofReal_ne_top S) hle

end SpectralRadius

/-! ### 2. Weighted Euclidean Norm Contraction Bridges -/

section WeightedNorm

private lemma weightedNorm_eq_norm_covSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm P x = ‖(Matrix.covSqrt P).toEuclideanLin.toContinuousLinearMap x‖ := by
  have hgram : (Matrix.covSqrt P)ᵀ * Matrix.covSqrt P = P := by
    rw [(Matrix.isSymm_covSqrt P).eq]; exact hP.covSqrt_mul_self
  exact Matrix.weightedNorm_eq_norm_toEuclideanLin hgram x

/-- Two-sided norm equivalence between `Matrix.weightedNorm P` and the Euclidean norm when
`P.PosDef`. -/
theorem exists_pos_weightedNorm_bounds_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) : ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      c₁ * ‖x‖ ≤ Matrix.weightedNorm P x ∧ Matrix.weightedNorm P x ≤ c₂ * ‖x‖ := by
  let B := (Matrix.covSqrt P).toEuclideanLin.toContinuousLinearMap
  let Bi := (Matrix.posDefInvSqrt P).toEuclideanLin.toContinuousLinearMap
  refine ⟨(‖Bi‖ + 1)⁻¹, by positivity, ‖B‖ + 1, by positivity, fun x ↦ ?_⟩
  rw [weightedNorm_eq_norm_covSqrt hP.posSemidef]
  have hx_eq : x = Bi (B x) := WithLp.ofLp_injective 2 <| by
    change x.ofLp = Matrix.posDefInvSqrt P *ᵥ (Matrix.covSqrt P *ᵥ x.ofLp)
    rw [mulVec_mulVec, hP.posDefInvSqrt_mul_covSqrt, one_mulVec]
  refine ⟨(inv_mul_le_iff₀ (by positivity)).mpr ?_,
    (B.le_opNorm x).trans (by nlinarith [norm_nonneg x])⟩
  calc ‖x‖ = ‖Bi (B x)‖ := congr_arg norm hx_eq
    _ ≤ ‖Bi‖ * ‖B x‖ := Bi.le_opNorm _
    _ ≤ (‖Bi‖ + 1) * ‖B x‖ := by nlinarith [norm_nonneg (B x)]

/-- Similarity factorization of `Matrix.weightedNorm P` on `A *ᵥ x.ofLp`. -/
theorem weightedNorm_mulVec_eq_norm_conj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm P (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      ‖(Matrix.covSqrt P * A * Matrix.posDefInvSqrt P).toEuclideanLin.toContinuousLinearMap
        ((Matrix.covSqrt P).toEuclideanLin.toContinuousLinearMap x)‖ := by
  rw [weightedNorm_eq_norm_covSqrt hP.posSemidef]
  congr 1; apply WithLp.ofLp_injective 2
  change Matrix.covSqrt P *ᵥ (A *ᵥ x.ofLp) =
    (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P) *ᵥ (Matrix.covSqrt P *ᵥ x.ofLp)
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (Matrix.covSqrt P * A),
    hP.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]

/-- Symmetric similarity contraction in `Matrix.weightedNorm P` by `Matrix.realSpectralRadius A`. -/
theorem weightedNorm_mulVec_le_of_conj_isSymm {n : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hS : (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P).IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm P (WithLp.toLp 2 (A *ᵥ x.ofLp)) ≤
      Matrix.realSpectralRadius A * Matrix.weightedNorm P x := by
  set S := Matrix.covSqrt P * A * Matrix.posDefInvSqrt P
  have hrho : Matrix.realSpectralRadius S = Matrix.realSpectralRadius A := by
    rw [show S = Matrix.covSqrt P * A * (Matrix.covSqrt P)⁻¹ by simp [S, Matrix.posDefInvSqrt_def]]
    exact realSpectralRadius_conj_isUnit A hP.posDef_covSqrt.isUnit
  rw [weightedNorm_mulVec_eq_norm_conj hP A x, weightedNorm_eq_norm_covSqrt hP.posSemidef]
  simpa only [opNorm_toEuclideanLin_eq_realSpectralRadius hS, hrho] using
    S.toEuclideanLin.toContinuousLinearMap.le_opNorm
      ((Matrix.covSqrt P).toEuclideanLin.toContinuousLinearMap x)

/-- Iterated power contraction in `Matrix.weightedNorm P` under symmetric similarity. -/
theorem weightedNorm_pow_mulVec_le_of_conj_isSymm {n : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hS : (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P).IsSymm)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm P (WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)) ≤
      Matrix.realSpectralRadius A ^ k * Matrix.weightedNorm P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : WithLp.toLp 2 ((A ^ (k + 1)) *ᵥ x.ofLp) =
        WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)).ofLp) :=
      WithLp.ofLp_injective 2 (by change (A ^ (k + 1)) *ᵥ _ = _; rw [pow_succ', mulVec_mulVec])
    rw [hstep, pow_succ']
    calc Matrix.weightedNorm P (WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)).ofLp))
        ≤ Matrix.realSpectralRadius A *
            Matrix.weightedNorm P (WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)) :=
          weightedNorm_mulVec_le_of_conj_isSymm hP hS _
      _ ≤ Matrix.realSpectralRadius A *
            (Matrix.realSpectralRadius A ^ k * Matrix.weightedNorm P x) :=
          mul_le_mul_of_nonneg_left ih (Matrix.realSpectralRadius_nonneg A)
      _ = (Matrix.realSpectralRadius A * Matrix.realSpectralRadius A ^ k) *
            Matrix.weightedNorm P x := by ring

private lemma posDefInvSqrt_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) :
    Matrix.posDefInvSqrt R⁻¹ = Matrix.covSqrt R := by
  rw [Matrix.posDefInvSqrt_def, ← hR.posSemidef.posDefInvSqrt_eq_covSqrt_inv]
  exact Matrix.inv_eq_right_inv hR.posDefInvSqrt_mul_covSqrt

/-- Precision-weighted norm identity: `Matrix.weightedNorm R⁻¹ x = ‖(posDefInvSqrt R) x‖`. -/
theorem weightedNorm_inv_eq_norm_posDefInvSqrt {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm R⁻¹ x =
      ‖(Matrix.posDefInvSqrt R).toEuclideanLin.toContinuousLinearMap x‖ := by
  rw [weightedNorm_eq_norm_covSqrt hR.inv.posSemidef, ← hR.posSemidef.posDefInvSqrt_eq_covSqrt_inv]

/-- Similarity factorization of `Matrix.weightedNorm R⁻¹` on `A *ᵥ x.ofLp`. -/
theorem weightedNorm_inv_mulVec_eq_norm_conj {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm R⁻¹ (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      ‖(Matrix.posDefInvSqrt R * A * Matrix.covSqrt R).toEuclideanLin.toContinuousLinearMap
        ((Matrix.posDefInvSqrt R).toEuclideanLin.toContinuousLinearMap x)‖ := by
  simpa only [← hR.posSemidef.posDefInvSqrt_eq_covSqrt_inv, posDefInvSqrt_inv hR] using
    weightedNorm_mulVec_eq_norm_conj hR.inv A x

/-- Symmetric similarity contraction in `Matrix.weightedNorm R⁻¹` by
`Matrix.realSpectralRadius A`. -/
theorem weightedNorm_inv_mulVec_le_of_conj_isSymm {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hS : (Matrix.posDefInvSqrt R * A * Matrix.covSqrt R).IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm R⁻¹ (WithLp.toLp 2 (A *ᵥ x.ofLp)) ≤
      Matrix.realSpectralRadius A * Matrix.weightedNorm R⁻¹ x :=
  weightedNorm_mulVec_le_of_conj_isSymm hR.inv
    (by simpa only [← hR.posSemidef.posDefInvSqrt_eq_covSqrt_inv, posDefInvSqrt_inv hR] using hS) x

/-- Iterated power contraction in `Matrix.weightedNorm R⁻¹` under symmetric similarity. -/
theorem weightedNorm_inv_pow_mulVec_le_of_conj_isSymm {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hS : (Matrix.posDefInvSqrt R * A * Matrix.covSqrt R).IsSymm)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm R⁻¹ (WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)) ≤
      Matrix.realSpectralRadius A ^ k * Matrix.weightedNorm R⁻¹ x :=
  weightedNorm_pow_mulVec_le_of_conj_isSymm hR.inv
    (by simpa only [← hR.posSemidef.posDefInvSqrt_eq_covSqrt_inv, posDefInvSqrt_inv hR] using hS)
    k x

/-- Symmetry of `covSqrt R * ((R + H)⁻¹ * R) * posDefInvSqrt R` when `R.PosDef` and `H.IsSymm`. -/
theorem isSymm_covSqrt_conj_inv_add_mul {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.IsSymm) :
    (Matrix.covSqrt R * ((R + H)⁻¹ * R) * Matrix.posDefInvSqrt R).IsSymm := by
  set B := Matrix.covSqrt R
  have hBB : B * B = R := hR.posSemidef.covSqrt_mul_self
  have hEq : B * ((R + H)⁻¹ * R) * Matrix.posDefInvSqrt R = B * (R + H)⁻¹ * B := by
    calc B * ((R + H)⁻¹ * R) * Matrix.posDefInvSqrt R
        = B * ((R + H)⁻¹ * (B * B)) * Matrix.posDefInvSqrt R := by rw [← hBB]
      _ = (B * (R + H)⁻¹ * B) * (B * Matrix.posDefInvSqrt R) := by simp only [Matrix.mul_assoc]
      _ = B * (R + H)⁻¹ * B := by rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hRHsymm : (R + H).IsHermitian := hR.isHermitian.isSymm.add hH
  rw [hEq, Matrix.IsSymm, transpose_mul, transpose_mul, (Matrix.isSymm_covSqrt R).eq,
    hRHsymm.inv.isSymm.eq, Matrix.mul_assoc]

/-- Symmetry of `posDefInvSqrt M * (1 - M * H) * covSqrt M` when `M.PosDef` and `H.IsSymm`. -/
theorem isSymm_posDefInvSqrt_conj_one_sub_mul {n : ℕ} {M H : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hH : H.IsSymm) :
    (Matrix.posDefInvSqrt M * (1 - M * H) * Matrix.covSqrt M).IsSymm := by
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  have hBB : B * B = M := hM.posSemidef.covSqrt_mul_self
  have hEq : Bi * (1 - M * H) * B = 1 - B * H * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hM.posDefInvSqrt_mul_covSqrt]
    congr 1
    calc Bi * (M * H) * B = Bi * ((B * B) * H) * B := by rw [← hBB]
      _ = (Bi * B) * B * H * B := by simp only [Matrix.mul_assoc]
      _ = B * H * B := by rw [hM.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]
  rw [hEq, Matrix.IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul,
    (Matrix.isSymm_covSqrt M).eq, hH.eq, Matrix.mul_assoc]

end WeightedNorm

/-! ### 3. $C^2$ Gradient / Hessian Bridges and Quadratic Objectives -/

section CalculusAndQuadratic

/-- If `f` is $C^2$ at `x`, then `∇ f` has Fréchet derivative `Optimization.hessianMatrix f x`. -/
theorem hasFDerivAt_gradient_of_contDiffAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (∇ f) (Optimization.hessianMatrix f x).toEuclideanLin.toContinuousLinearMap x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad_eq : (∇ f) = toDualInv ∘ fderiv ℝ f := funext fun y ↦ by
    change ∇ f y = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)
    rw [← toDual_gradient]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _).symm
  have hgrad_diff : DifferentiableAt ℝ (∇ f) x := hgrad_eq ▸ toDualInv.differentiableAt.comp x hdiff
  refine hgrad_diff.hasFDerivAt.congr_fderiv ?_
  have hsymm : (Optimization.hessianMatrix f x).IsSymm := Optimization.hessianMatrix_isSymm hf
  ext v k
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
  refine Finset.sum_congr rfl fun j _ ↦ congr_arg _ ?_
  rw [← Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k,
    (congr_fun (congr_fun hsymm j) k).symm]
  change Optimization.hessianMatrix f x k j =
    ((Optimization.hessianMatrix f x) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k
  simp [EuclideanSpace.single, PiLp.ofLp_single]

/-- Pointwise continuity of `Optimization.hessianMatrix f` when `f` is $C^2$ at `x`. -/
theorem continuousAt_hessianMatrix_of_contDiffAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (Optimization.hessianMatrix f) x := by
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  refine continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun k ↦ ?_
  have hj := ((ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt).comp h2
  exact (((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp hj).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- Global continuity of `Optimization.hessianMatrix f` for a $C^2$ objective `f`. -/
theorem continuous_hessianMatrix_of_contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Optimization.hessianMatrix f) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_hessianMatrix_of_contDiffAt hf.contDiffAt

/-- Centered quadratic model $q(x) = \frac{1}{2} (x - x_*)^T H (x - x_*)$. -/
noncomputable def quadraticObj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp))

/-- Definitional expansion of `quadraticObj`. -/
theorem quadraticObj_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    quadraticObj H xStar x = (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp)) := rfl

/-- At `x = xStar`, `quadraticObj H xStar` evaluates to `0`. -/
@[simp, grind =]
theorem quadraticObj_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : quadraticObj H xStar xStar = 0 := by simp [quadraticObj]

/-- Smoothness (`ContDiff ℝ k` for every `k`) of `quadraticObj H xStar`. -/
theorem contDiff_quadraticObj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) {k : WithTop ℕ∞} : ContDiff ℝ k (quadraticObj H xStar) := by
  let L := H.toEuclideanLin.toContinuousLinearMap
  have hsub : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x - xStar) :=
    contDiff_id.sub contDiff_const
  have heq : quadraticObj H xStar = fun x ↦ (1 / 2 : ℝ) * ⟪x - xStar, L (x - xStar)⟫_ℝ :=
    funext fun x ↦ by
      rw [quadraticObj, ← Matrix.inner_toEuclideanCLM H (x - xStar) (x - xStar)]; rfl
  exact heq ▸ contDiff_const.mul (hsub.inner ℝ (L.contDiff.comp hsub))

/-- Pointwise `HasGradientAt` certificate for `quadraticObj H xStar` when `H` is symmetric. -/
theorem hasGradientAt_quadraticObj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (xStar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadraticObj H xStar) (WithLp.toLp 2 (H *ᵥ (x - xStar).ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := H.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xStar)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const xStar
  have hinner := (hsub.inner ℝ (L.hasFDerivAt.comp x hsub)).const_mul (1 / 2 : ℝ)
  have heq : quadraticObj H xStar =
      fun y ↦ (1 / 2 : ℝ) * ⟪y - xStar, (L ∘ fun y ↦ y - xStar) y⟫_ℝ := funext fun y ↦ by
    rw [quadraticObj, ← Matrix.inner_toEuclideanCLM H (y - xStar) (y - xStar)]; rfl
  rw [heq]; refine hinner.congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, InnerProductSpace.toDual_apply_apply]
  have hsymm_inner : ⟪x - xStar, L v⟫_ℝ = ⟪L (x - xStar), v⟫_ℝ := by
    have h1 : ⟪x - xStar, L v⟫_ℝ = (x - xStar).ofLp ⬝ᵥ (H *ᵥ v.ofLp) :=
      Matrix.inner_toEuclideanCLM H (x - xStar) v
    have h2 : ⟪L (x - xStar), v⟫_ℝ = v.ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp) := by
      rw [real_inner_comm]; exact Matrix.inner_toEuclideanCLM H v (x - xStar)
    rw [h1, h2, hH.dotProduct_mulVec_comm, dotProduct_comm]
  have hcomm_v : ⟪v, L (x - xStar)⟫_ℝ = ⟪L (x - xStar), v⟫_ℝ := real_inner_comm (L (x - xStar)) v
  change (1 / 2 : ℝ) * (⟪x - xStar, L v⟫_ℝ + ⟪v, L (x - xStar)⟫_ℝ) =
    ⟪WithLp.toLp 2 (H *ᵥ (x - xStar).ofLp), v⟫_ℝ
  rw [hsymm_inner, hcomm_v]
  change (1 / 2 : ℝ) * (⟪L (x - xStar), v⟫_ℝ + ⟪L (x - xStar), v⟫_ℝ) = ⟪L (x - xStar), v⟫_ℝ
  ring

/-- Gradient formula `∇ (quadraticObj H xStar) x = H (x - xStar)` for symmetric `H`. -/
theorem gradient_quadraticObj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    ∇ (quadraticObj H xStar) x = WithLp.toLp 2 (H *ᵥ (x - xStar).ofLp) :=
  (hasGradientAt_quadraticObj hH xStar x).differentiableAt.hasGradientAt.unique
    (hasGradientAt_quadraticObj hH xStar x)

/-- Hessian formula `Optimization.hessianMatrix (quadraticObj H xStar) x = H` for symmetric `H`. -/
theorem hessianMatrix_quadraticObj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (quadraticObj H xStar) x = H := by
  let L := H.toEuclideanLin.toContinuousLinearMap
  have hd1 := hasFDerivAt_gradient_of_contDiffAt
    ((contDiff_quadraticObj H xStar (k := 2)).contDiffAt (x := x))
  have hgrad_eq : ∇ (quadraticObj H xStar) = L ∘ fun y ↦ y - xStar :=
    funext (gradient_quadraticObj hH xStar)
  have hd2 : HasFDerivAt (∇ (quadraticObj H xStar)) L x := hgrad_eq ▸
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const xStar)).congr_fderiv
      (ContinuousLinearMap.comp_id L)
  exact Matrix.toEuclideanLin.injective (LinearMap.toContinuousLinearMap.injective (hd1.unique hd2))

end CalculusAndQuadratic

/-! ### 4. Finite-Horizon Optimal Control Problem and Pontryagin Stationarity -/

section OptimalControlProblem

/-- Discrete-time state trajectory starting at `x₀` under additive controls `u`, governed by
$x_0 = x_0$ and $x_{k+1} = x_k + u_k$. -/
def ocpTrajectory {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction x₀ (fun k xk ↦ xk + u k)

/-- Definitional expansion of `ocpTrajectory`. -/
theorem ocpTrajectory_def {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpTrajectory x₀ u = Fin.induction x₀ (fun k xk ↦ xk + u k) := rfl

/-- Initial condition `ocpTrajectory x₀ u 0 = x₀`. -/
@[simp, grind =]
theorem ocpTrajectory_zero {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : ocpTrajectory x₀ u 0 = x₀ := rfl

/-- State transition step `ocpTrajectory x₀ u k.succ = ocpTrajectory x₀ u k.castSucc + u k`. -/
@[simp, grind =]
theorem ocpTrajectory_succ {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    ocpTrajectory x₀ u k.succ = ocpTrajectory x₀ u k.castSucc + u k := Fin.induction_succ _ _ k

/-- Prefix-sum representation $x_i = x_0 + \sum_{j < i} u_j$ of `ocpTrajectory`. -/
theorem ocpTrajectory_eq_add_sum {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin (N + 2)) :
    ocpTrajectory x₀ u i =
      x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.castSucc < i), u j := by
  refine Fin.inductionOn i (by simp) fun k ih ↦ ?_
  rw [ocpTrajectory_succ, ih, add_assoc]
  congr 1
  have hfilt : Finset.univ.filter (fun j : Fin (N + 1) ↦ j.castSucc < k.succ) =
      insert k (Finset.univ.filter (fun j : Fin (N + 1) ↦ j.castSucc < k.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    exact le_iff_eq_or_lt
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Finite-horizon optimal control cost functional
$J(u) = \sum_{k=0}^N \bigl(f(x_k) + \frac{1}{2} u_k^T R u_k\bigr) + f(x_{N+1})$. -/
noncomputable def ocpCost {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin (N + 1),
    (f (ocpTrajectory x₀ u k.castSucc) + (1 / 2 : ℝ) * ((u k).ofLp ⬝ᵥ (R *ᵥ (u k).ofLp)))) +
    f (ocpTrajectory x₀ u (Fin.last (N + 1)))

/-- Definitional expansion of `ocpCost`. -/
theorem ocpCost_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpCost f R x₀ u =
      (∑ k : Fin (N + 1),
        (f (ocpTrajectory x₀ u k.castSucc) + (1 / 2 : ℝ) * ((u k).ofLp ⬝ᵥ (R *ᵥ (u k).ofLp)))) +
        f (ocpTrajectory x₀ u (Fin.last (N + 1))) := rfl

private lemma ocpCost_eq_sum_state_add_control {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpCost f R x₀ u =
      (∑ i : Fin (N + 2), f (ocpTrajectory x₀ u i)) +
        ∑ k : Fin (N + 1), quadraticObj R 0 (u k) := by
  rw [ocpCost, Finset.sum_add_distrib, Fin.sum_univ_castSucc (n := N + 1)]
  simp only [quadraticObj_def, sub_zero]; ring

/-- Backward Hamiltonian costate $p_k = \sum_{i = k+1}^{N+1} \nabla f(x_i)$. -/
noncomputable def ocpCostate {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ k.castSucc < i), ∇ f (x i)

/-- Definitional expansion of `ocpCostate`. -/
theorem ocpCostate_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    ocpCostate f x k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ k.castSucc < i), ∇ f (x i) := rfl

/-- Reindexing `ocpCostate` over successor states $x_{i+1}$ for $i \ge k$. -/
theorem ocpCostate_eq_sum_succ {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    ocpCostate f x k = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i), ∇ f (x i.succ) := by
  rw [ocpCostate]; symm
  refine Finset.sum_bij (fun i _ ↦ i.succ) ?_ (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_
    fun _ _ ↦ rfl
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_succ_iff] using hi
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj0 : j ≠ 0 := fun h0 ↦ by simp [h0] at hj
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    exact ⟨i, by simpa [Fin.castSucc_lt_succ_iff] using hj, rfl⟩

/-- Terminal costate condition $p_N = \nabla f(x_{N+1})$. -/
@[simp, grind =]
theorem ocpCostate_last {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) :
    ocpCostate f x (Fin.last N) = ∇ f (x (Fin.last (N + 1))) := by
  rw [ocpCostate_eq_sum_succ]
  have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ Fin.last N ≤ i) = {Fin.last N} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ by simp [h]⟩
  rw [hfilt, Finset.sum_singleton, Fin.succ_last]

/-- Backward Hamiltonian costate recursion $p_j = p_{j+1} + \nabla f(x_{j+1})$ for `j : Fin N`. -/
theorem ocpCostate_castSucc {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (j : Fin N) :
    ocpCostate f x j.castSucc = ocpCostate f x j.succ + ∇ f (x j.succ.castSucc) := by
  rw [ocpCostate_eq_sum_succ, ocpCostate_eq_sum_succ]
  have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ j.castSucc ≤ i) =
      insert j.castSucc (Finset.univ.filter (fun i : Fin (N + 1) ↦ j.succ ≤ i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  rw [hfilt, Finset.sum_insert (by simp [Fin.le_def, Fin.val_castSucc, Fin.val_succ]),
    add_comm, Fin.succ_castSucc]

private lemma fderiv_eq_inner_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (y w : EuclideanSpace ℝ (Fin n)) : fderiv ℝ f y w = ⟪∇ f y, w⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma hasDerivAt_ocpCost_line {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ocpCost f R x₀ (u + t • v))
      (∑ k : Fin (N + 1),
        ⟪ocpCostate f (ocpTrajectory x₀ u) k + WithLp.toLp 2 (R *ᵥ (u k).ofLp), v k⟫_ℝ) 0 := by
  have hfun : (fun t : ℝ ↦ ocpCost f R x₀ (u + t • v)) =
      fun t : ℝ ↦ (∑ i : Fin (N + 2), f (ocpTrajectory x₀ (u + t • v) i)) +
        ∑ k : Fin (N + 1), quadraticObj R 0 (u k + t • v k) :=
    funext fun t ↦ ocpCost_eq_sum_state_add_control f R x₀ (u + t • v)
  rw [hfun]
  have hstate : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (N + 2), f (ocpTrajectory x₀ (u + t • v) i))
      (∑ i : Fin (N + 2), ⟪∇ f (ocpTrajectory x₀ u i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.castSucc < i), v k⟫_ℝ) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    let dir := ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.castSucc < i), v k
    have htraj : ∀ t : ℝ, ocpTrajectory x₀ (u + t • v) i = ocpTrajectory x₀ u i + t • dir :=
      fun t ↦ by
        rw [ocpTrajectory_eq_add_sum (u := u + t • v), ocpTrajectory_eq_add_sum (u := u),
          add_assoc x₀]
        simp [dir, Finset.smul_sum, Finset.sum_add_distrib]
    simp_rw [htraj]
    have hline : HasDerivAt (fun t : ℝ ↦ ocpTrajectory x₀ u i + t • dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add (ocpTrajectory x₀ u i)
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (ocpTrajectory x₀ u i + t • dir))
        ((fderiv ℝ f (ocpTrajectory x₀ u i + (0 : ℝ) • dir)) dir) 0 :=
      (hf (ocpTrajectory x₀ u i + (0 : ℝ) • dir)).hasFDerivAt.comp_hasDerivAt 0 hline
    exact hcomp.congr_deriv (by simp only [zero_smul, add_zero, fderiv_eq_inner_gradient, dir])
  let q : EuclideanSpace ℝ (Fin n) → ℝ := quadraticObj R 0
  have hctrl : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin (N + 1), q (u k + t • v k))
      (∑ k : Fin (N + 1), ⟪WithLp.toLp 2 (R *ᵥ (u k).ofLp), v k⟫_ℝ) 0 := by
    have hq_diff : Differentiable ℝ q :=
      (contDiff_quadraticObj R 0 (k := 1)).differentiable one_ne_zero
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ u k + t • v k) (v k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v k)).const_add (u k)
    have hcomp : HasDerivAt (fun t : ℝ ↦ q (u k + t • v k))
        ((fderiv ℝ q (u k + (0 : ℝ) • v k)) (v k)) 0 :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := q) (0 : ℝ)
        (hq_diff (u k + (0 : ℝ) • v k)).hasFDerivAt hline
    exact hcomp.congr_deriv (by
      simp only [q, zero_smul, add_zero, fderiv_eq_inner_gradient, gradient_quadraticObj hR,
        sub_zero])
  refine (hstate.add hctrl).congr_deriv ?_
  have hswap : (∑ i : Fin (N + 2), ⟪∇ f (ocpTrajectory x₀ u i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.castSucc < i), v k⟫_ℝ) =
      ∑ k : Fin (N + 1), ⟪ocpCostate f (ocpTrajectory x₀ u) k, v k⟫_ℝ := by
    simp_rw [inner_sum, ocpCostate, sum_inner, Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (inner_add_left _ _ _).symm

/-- Necessary optimality conditions for the finite-horizon optimal control problem: at any local
minimizer `u` of `ocpCost f R x₀` with differentiable `f` and `R.PosDef`,
$u_k = -R^{-1} p_k$ and $x_{k+1} = x_k - R^{-1} p_k$. -/
theorem ocp_optimal_control_and_trajectory {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (ocpCost f R x₀) u) (k : Fin (N + 1)) :
    u k = -WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) ∧
      ocpTrajectory x₀ u k.succ = ocpTrajectory x₀ u k.castSucc -
        WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) := by
  classical
  set w := ocpCostate f (ocpTrajectory x₀ u) k + WithLp.toLp 2 (R *ᵥ (u k).ofLp)
  let v : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := Pi.single k w
  let γ : ℝ → Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun t ↦ u + t • v
  have hloc : IsLocalMin (fun t : ℝ ↦ ocpCost f R x₀ (γ t)) 0 := by
    have hmin' : IsLocalMin (ocpCost f R x₀) (γ 0) := by simpa [γ] using hmin
    exact hmin'.comp_continuous
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_ocpCost_line hf hR.isHermitian.isSymm x₀ u v)
  have hsum : (∑ m : Fin (N + 1),
      ⟪ocpCostate f (ocpTrajectory x₀ u) m + WithLp.toLp 2 (R *ᵥ (u m).ofLp), v m⟫_ℝ) =
      ⟪w, w⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp [v, w]
    · intro m _ hmk; simp [v, Pi.single_eq_of_ne hmk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum, inner_self_eq_zero] at hzero
  have hRu : R *ᵥ (u k).ofLp = -(ocpCostate f (ocpTrajectory x₀ u) k).ofLp :=
    congr_arg WithLp.ofLp (eq_neg_of_add_eq_zero_right hzero)
  have hdet : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have huk : u k = -WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) :=
    WithLp.ofLp_injective 2 <| by
      calc (u k).ofLp = (R⁻¹ * R) *ᵥ (u k).ofLp := by rw [nonsing_inv_mul R hdet, one_mulVec]
        _ = R⁻¹ *ᵥ (R *ᵥ (u k).ofLp) := (mulVec_mulVec _ _ _).symm
        _ = -(R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) := by rw [hRu, mulVec_neg]
  exact ⟨huk, by rw [ocpTrajectory_succ, huk, sub_eq_add_neg]⟩

/-- Global-minimizer specialization of `ocp_optimal_control_and_trajectory`. -/
theorem ocp_optimal_control_and_trajectory_of_isMinOn {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (ocpCost f R x₀) Set.univ u) (k : Fin (N + 1)) :
    u k = -WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) ∧
      ocpTrajectory x₀ u k.succ = ocpTrajectory x₀ u k.castSucc -
        WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) :=
  ocp_optimal_control_and_trajectory hf hR (hmin.isLocalMin Filter.univ_mem) k

private lemma convex_le_add_deriv_at_zero {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {d : ℝ} (hd : HasDerivAt φ d 0) : φ 0 + d ≤ φ 1 := by
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (φ t - φ 0) / t ≤ φ 1 - φ 0 := fun t ht ↦ by
    have hcomb := hconv.2 (x := (0 : ℝ)) trivial (y := (1 : ℝ)) trivial
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomb
    rw [div_le_iff₀ ht.1]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 d) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hd_le : d ≤ φ 1 - φ 0 := le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr <|
    Filter.eventually_of_mem (Iio_mem_nhds zero_lt_one) fun t ht1 ht0 ↦ hslope t ⟨ht0, ht1⟩)
  linarith

private lemma strictConvexOn_control_quad {n N : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) : StrictConvexOn ℝ Set.univ
      (fun u : Fin (N + 1) → EuclideanSpace ℝ (Fin n) ↦
        ∑ k : Fin (N + 1), quadraticObj R 0 (u k)) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, u₁ k₀ ≠ u₂ k₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hsymm : R.IsSymm := hR.isHermitian.isSymm
  have hident : ∀ k : Fin (N + 1),
      a * quadraticObj R 0 (u₁ k) + b * quadraticObj R 0 (u₂ k) -
        quadraticObj R 0 ((a • u₁ + b • u₂) k) =
      (a * b / 2) * ((u₁ k - u₂ k).ofLp ⬝ᵥ (R *ᵥ (u₁ k - u₂ k).ofLp)) := fun k ↦ by
    set v₁ := (u₁ k).ofLp; set v₂ := (u₂ k).ofLp
    have hb_eq : b = 1 - a := by linarith
    have hcomm : v₂ ⬝ᵥ (R *ᵥ v₁) = v₁ ⬝ᵥ (R *ᵥ v₂) := by
      rw [hsymm.dotProduct_mulVec_comm, dotProduct_comm]
    have hcomb : ((a • u₁ + b • u₂) k).ofLp ⬝ᵥ (R *ᵥ ((a • u₁ + b • u₂) k).ofLp) =
        a ^ 2 * (v₁ ⬝ᵥ (R *ᵥ v₁)) + 2 * a * b * (v₁ ⬝ᵥ (R *ᵥ v₂)) +
          b ^ 2 * (v₂ ⬝ᵥ (R *ᵥ v₂)) := by
      change (a • v₁ + b • v₂) ⬝ᵥ (R *ᵥ (a • v₁ + b • v₂)) = _
      rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul, hcomm]; ring
    have hsub : (u₁ k - u₂ k).ofLp ⬝ᵥ (R *ᵥ (u₁ k - u₂ k).ofLp) =
        v₁ ⬝ᵥ (R *ᵥ v₁) - 2 * (v₁ ⬝ᵥ (R *ᵥ v₂)) + v₂ ⬝ᵥ (R *ᵥ v₂) := by
      change (v₁ - v₂) ⬝ᵥ (R *ᵥ (v₁ - v₂)) = _
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm]; ring
    simp only [quadraticObj_def, sub_zero]
    change a * ((1 / 2 : ℝ) * (v₁ ⬝ᵥ (R *ᵥ v₁))) + b * ((1 / 2 : ℝ) * (v₂ ⬝ᵥ (R *ᵥ v₂))) -
        (1 / 2 : ℝ) * (((a • u₁ + b • u₂) k).ofLp ⬝ᵥ (R *ᵥ ((a • u₁ + b • u₂) k).ofLp)) =
      (a * b / 2) * ((u₁ k - u₂ k).ofLp ⬝ᵥ (R *ᵥ (u₁ k - u₂ k).ofLp))
    rw [hcomb, hsub, hb_eq]; ring
  have hdiff_pos : 0 < ∑ k : Fin (N + 1),
      (a * quadraticObj R 0 (u₁ k) + b * quadraticObj R 0 (u₂ k) -
        quadraticObj R 0 ((a • u₁ + b • u₂) k)) := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · rw [hident k]
      exact mul_nonneg (by positivity)
        (by simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u₁ k - u₂ k).ofLp)
    · rw [hident k₀]
      have hne_lp : (u₁ k₀ - u₂ k₀).ofLp ≠ 0 := fun h0 ↦
        hk₀ (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
      exact mul_pos (by positivity) (by simpa [star_trivial] using hR.dotProduct_mulVec_pos hne_lp)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hdiff_pos
  simp only [smul_eq_mul]; linarith

/-- Strict convexity of `ocpCost f R x₀` when `f` is convex and `R` is positive definite. -/
theorem strictConvexOn_ocpCost {n : ℕ} (N : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ (Set.univ : Set (Fin (N + 1) → EuclideanSpace ℝ (Fin n)))
      (ocpCost f R x₀) := by
  have hstate_conv : ConvexOn ℝ Set.univ
      (fun u : Fin (N + 1) → EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin (N + 2), f (ocpTrajectory x₀ u i)) := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have haff : ocpTrajectory x₀ (a • u₁ + b • u₂) i =
        a • ocpTrajectory x₀ u₁ i + b • ocpTrajectory x₀ u₂ i := by
      rw [ocpTrajectory_eq_add_sum, ocpTrajectory_eq_add_sum, ocpTrajectory_eq_add_sum]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
      have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hx₀]
      abel
    rw [haff]; exact hf.2 trivial trivial ha hb hab
  have heq : (ocpCost f R x₀ : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) → ℝ) =
      (fun u ↦ ∑ i : Fin (N + 2), f (ocpTrajectory x₀ u i)) +
        (fun u ↦ ∑ k : Fin (N + 1), quadraticObj R 0 (u k)) :=
    funext (ocpCost_eq_sum_state_add_control f R x₀)
  exact heq ▸ hstate_conv.add_strictConvexOn (strictConvexOn_control_quad hR)

/-- Under convex differentiable `f` and `R.PosDef`, global optimality of `u` for `ocpCost f R x₀`
is equivalent to the Pontryagin stationarity law $u_k = -R^{-1} p_k$. -/
theorem isMinOn_ocpCost_iff_stationarity {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    IsMinOn (ocpCost f R x₀) Set.univ u ↔
      ∀ k : Fin (N + 1),
        u k = -WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp) := by
  refine ⟨fun hmin k ↦ (ocp_optimal_control_and_trajectory_of_isMinOn hf_diff hR hmin k).1,
    fun hstat u' _ ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ ocpCost f R x₀ (u + t • (u' - u))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have hcost_conv := (strictConvexOn_ocpCost N hf_conv hR x₀).convexOn
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hcomb : u + (a • t₁ + b • t₂) • (u' - u) =
        a • (u + t₁ • (u' - u)) + b • (u + t₂ • (u' - u)) := by
      ext k j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_sub, smul_eq_mul]
      linear_combination (u k j) * hab.symm
    change ocpCost f R x₀ (u + (a • t₁ + b • t₂) • (u' - u)) ≤
      a • ocpCost f R x₀ (u + t₁ • (u' - u)) + b • ocpCost f R x₀ (u + t₂ • (u' - u))
    rw [hcomb]; exact hcost_conv.2 trivial trivial ha hb hab
  have hd := hasDerivAt_ocpCost_line hf_diff hR.isHermitian.isSymm x₀ u (u' - u)
  have hdet : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hd0 : HasDerivAt φ 0 0 := hd.congr_deriv <| Finset.sum_eq_zero fun k _ ↦ by
    have hRk : WithLp.toLp 2 (R *ᵥ (u k).ofLp) = -ocpCostate f (ocpTrajectory x₀ u) k :=
      WithLp.ofLp_injective 2 <| by
        rw [hstat k]
        change R *ᵥ (-(R⁻¹ *ᵥ (ocpCostate f (ocpTrajectory x₀ u) k).ofLp)) =
          -(ocpCostate f (ocpTrajectory x₀ u) k).ofLp
        rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv R hdet, one_mulVec]
    rw [hRk, add_neg_cancel, inner_zero_left]
  have hle := convex_le_add_deriv_at_zero hφ_conv hd0
  have hφ0 : φ 0 = ocpCost f R x₀ u := by simp [φ]
  have hφ1 : φ 1 = ocpCost f R x₀ u' := by simp [φ]
  change ocpCost f R x₀ u ≤ ocpCost f R x₀ u'; linarith

/-- Global existence and uniqueness of the optimal control input for `ocpCost f R x₀` whenever `f`
is differentiable and convex and `R` is positive definite. -/
theorem existsUnique_isMinOn_ocpCost {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! u : Fin (N + 1) → EuclideanSpace ℝ (Fin n), IsMinOn (ocpCost f R x₀) Set.univ u := by
  have hstrict := strictConvexOn_ocpCost N hf_conv hR x₀
  have huniq : ∀ u₁ u₂, IsMinOn (ocpCost f R x₀) Set.univ u₁ →
      IsMinOn (ocpCost f R x₀) Set.univ u₂ → u₁ = u₂ := fun u₁ u₂ hm₁ hm₂ ↦ by
    by_contra hne
    set m := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
    have hmid := hstrict.2 trivial trivial hne (by positivity : (0 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have h₁ : ocpCost f R x₀ u₁ ≤ ocpCost f R x₀ m := hm₁ trivial
    have h₂ : ocpCost f R x₀ u₂ ≤ ocpCost f R x₀ m := hm₂ trivial
    linarith
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_pos_weightedNorm_bounds_of_posDef hR
  have hf_sub : ∀ y : EuclideanSpace ℝ (Fin n), f x₀ + ⟪∇ f x₀, y - x₀⟫_ℝ ≤ f y := fun y ↦ by
    let ψ : ℝ → ℝ := fun t ↦ f (x₀ + t • (y - x₀))
    have hψ_conv : ConvexOn ℝ Set.univ ψ := ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
      have hc : x₀ + (a • t₁ + b • t₂) • (y - x₀) =
          a • (x₀ + t₁ • (y - x₀)) + b • (x₀ + t₂ • (y - x₀)) := by
        ext j; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (x₀.ofLp j) * hab.symm
      change f (x₀ + (a • t₁ + b • t₂) • (y - x₀)) ≤
        a • f (x₀ + t₁ • (y - x₀)) + b • f (x₀ + t₂ • (y - x₀))
      rw [hc]; exact hf_conv.2 trivial trivial ha hb hab⟩
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
    have hdψ : HasDerivAt ψ ⟪∇ f x₀, y - x₀⟫_ℝ 0 :=
      ((hf_diff (x₀ + (0 : ℝ) • (y - x₀))).hasFDerivAt.comp_hasDerivAt 0 hline).congr_deriv
        (by simp only [zero_smul, add_zero, fderiv_eq_inner_gradient])
    simpa [ψ] using convex_le_add_deriv_at_zero hψ_conv hdψ
  set A : ℝ := c₁ ^ 2 / 2; have hA : 0 < A := by positivity
  set B : ℝ := ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * ‖∇ f x₀‖
  set C₀ : ℝ := ((N + 2 : ℕ) : ℝ) * f x₀
  have hcoer : ∀ u : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
      C₀ - B * ‖u‖ + A * ‖u‖ ^ 2 ≤ ocpCost f R x₀ u := fun u ↦ by
    rw [ocpCost_eq_sum_state_add_control]
    have hstate_lb : C₀ - B * ‖u‖ ≤ ∑ i : Fin (N + 2), f (ocpTrajectory x₀ u i) := by
      have hterm : ∀ i : Fin (N + 2),
          f x₀ - ((N + 1 : ℕ) : ℝ) * ‖∇ f x₀‖ * ‖u‖ ≤ f (ocpTrajectory x₀ u i) := fun i ↦ by
        have h1 := hf_sub (ocpTrajectory x₀ u i)
        have hnorm_sum : ‖ocpTrajectory x₀ u i - x₀‖ ≤ ((N + 1 : ℕ) : ℝ) * ‖u‖ := by
          rw [ocpTrajectory_eq_add_sum, add_sub_cancel_left]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans ?_)
          simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ norm_le_pi_norm u j
        have hcs : -⟪∇ f x₀, ocpTrajectory x₀ u i - x₀⟫_ℝ ≤
            ((N + 1 : ℕ) : ℝ) * ‖∇ f x₀‖ * ‖u‖ := by
          calc -⟪∇ f x₀, ocpTrajectory x₀ u i - x₀⟫_ℝ
              ≤ ‖⟪∇ f x₀, ocpTrajectory x₀ u i - x₀⟫_ℝ‖ := by
                rw [Real.norm_eq_abs]; exact neg_le_abs _
            _ ≤ ‖∇ f x₀‖ * (((N + 1 : ℕ) : ℝ) * ‖u‖) := (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _))
            _ = ((N + 1 : ℕ) : ℝ) * ‖∇ f x₀‖ * ‖u‖ := by ring
        linarith
      calc C₀ - B * ‖u‖ = ∑ _i : Fin (N + 2), (f x₀ - ((N + 1 : ℕ) : ℝ) * ‖∇ f x₀‖ * ‖u‖) := by
            simp [C₀, B]; ring
        _ ≤ ∑ i : Fin (N + 2), f (ocpTrajectory x₀ u i) := Finset.sum_le_sum fun i _ ↦ hterm i
    have hctrl_lb : A * ‖u‖ ^ 2 ≤ ∑ k : Fin (N + 1), quadraticObj R 0 (u k) := by
      obtain ⟨kₘ, _, hkₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ ‖u k‖
      have hnorm_u : ‖u‖ = ‖u kₘ‖ := le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg (u kₘ))).mpr fun k ↦
          hkₘ ▸ Finset.le_sup' (fun j : Fin (N + 1) ↦ ‖u j‖) (Finset.mem_univ k))
        (norm_le_pi_norm u kₘ)
      have hqk_nn : ∀ k : Fin (N + 1), 0 ≤ quadraticObj R 0 (u k) := fun k ↦ by
        rw [quadraticObj_def, sub_zero]
        exact mul_nonneg (by positivity)
          (by simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u k).ofLp)
      have hsq : (c₁ * ‖u kₘ‖) ^ 2 ≤ (Matrix.weightedNorm R (u kₘ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hbd (u kₘ)).1 2
      rw [Matrix.weightedNorm_sq_of_posSemidef hR.posSemidef] at hsq
      have hinner : ⟪u kₘ, R.toEuclideanLin (u kₘ)⟫_ℝ = (u kₘ).ofLp ⬝ᵥ R *ᵥ (u kₘ).ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp [star_trivial]
      have hqkₘ : A * ‖u kₘ‖ ^ 2 ≤ quadraticObj R 0 (u kₘ) := by
        rw [quadraticObj_def, sub_zero, ← hinner]
        dsimp only [A]
        linarith
      exact hnorm_u ▸ hqkₘ.trans (Finset.single_le_sum (fun k _ ↦ hqk_nn k) (Finset.mem_univ kₘ))
    linarith
  set J₀ : ℝ := ocpCost f R x₀ 0; set rad : ℝ := max 1 ((B + |J₀ - C₀| + 1) / A)
  have hrad_pos : 0 ≤ rad := le_trans zero_le_one (le_max_left _ _)
  have hcont_J : Continuous (ocpCost f R x₀ : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) → ℝ) := by
    have heq : (ocpCost f R x₀ : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) → ℝ) = fun u ↦
        (∑ i : Fin (N + 2), f (x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.castSucc < i),
          u j)) + ∑ k : Fin (N + 1), quadraticObj R 0 (u k) := funext fun u ↦ by
      rw [ocpCost_eq_sum_state_add_control]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ocpTrajectory_eq_add_sum]
    have hf_cont : Continuous f := hf_diff.continuous
    have hq_cont : Continuous (quadraticObj R 0) := (contDiff_quadraticObj R 0 (k := 1)).continuous
    rw [heq]; fun_prop
  obtain ⟨uStar, _, huStar_ball⟩ :=
    (isCompact_closedBall (0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) rad).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hrad_pos⟩ hcont_J.continuousOn
  have huStar_min : IsMinOn (ocpCost f R x₀) Set.univ uStar := fun u _ ↦ by
    by_cases hu : ‖u‖ ≤ rad
    · exact huStar_ball (by simpa [Metric.mem_closedBall] using hu)
    · push Not at hu
      have hu0 : ocpCost f R x₀ uStar ≤ J₀ := huStar_ball (Metric.mem_closedBall_self hrad_pos)
      have hu1 : 1 < ‖u‖ := lt_of_le_of_lt (le_max_left _ _) hu
      have hAu : B + |J₀ - C₀| + 1 < A * ‖u‖ := by
        simpa [mul_comm] using (div_lt_iff₀ hA).mp (lt_of_le_of_lt (le_max_right _ _) hu)
      have hmul : (B + |J₀ - C₀| + 1) * ‖u‖ < A * ‖u‖ ^ 2 := by
        simpa [mul_assoc, ← sq] using mul_lt_mul_of_pos_right hAu (zero_lt_one.trans hu1)
      have habs : J₀ - C₀ ≤ |J₀ - C₀| := le_abs_self _
      have hgt1 : |J₀ - C₀| ≤ |J₀ - C₀| * ‖u‖ := le_mul_of_one_le_right (abs_nonneg _) hu1.le
      have hlb := hcoer u; change ocpCost f R x₀ uStar ≤ ocpCost f R x₀ u; linarith
  exact ⟨uStar, huStar_min, fun u hu ↦ huniq u uStar hu huStar_min⟩

end OptimalControlProblem

/-! ### 5. Second-Order Approximate Trajectory and Taylor Defect Analysis -/

section ApproxTrajectory

/-- Backward-recursive second-order approximate trajectory predicate for $(x_k, g_k)$. -/
def IsApproxOCPTrajectory {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n))
    (g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k : Fin (N + 1), x k.succ = x k.castSucc - g k) ∧
    (∀ k : Fin (N + 1), g k = WithLp.toLp 2 ((R + Optimization.hessianMatrix f (x k.castSucc))⁻¹ *ᵥ
      ((∇ f (x k.castSucc) + ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
        (∇ f (x i.castSucc) -
          WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ (g i).ofLp))).ofLp)))

/-- Definitional expansion of `IsApproxOCPTrajectory`. -/
theorem isApproxOCPTrajectory_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n))
    (g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    IsApproxOCPTrajectory f R x g ↔ (∀ k : Fin (N + 1), x k.succ = x k.castSucc - g k) ∧
      (∀ k : Fin (N + 1), g k = WithLp.toLp 2
        ((R + Optimization.hessianMatrix f (x k.castSucc))⁻¹ *ᵥ
          ((∇ f (x k.castSucc) + ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
            (∇ f (x i.castSucc) -
              WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ (g i).ofLp))).ofLp))) :=
  Iff.rfl

/-- At the terminal stage `k = Fin.last N`, $g_N = (R + H(x_N))^{-1} \nabla f(x_N)$. -/
theorem approxOCPTrajectory_last {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)}
    {g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} (h : IsApproxOCPTrajectory f R x g) :
    g (Fin.last N) = WithLp.toLp 2
      ((R + Optimization.hessianMatrix f (x (Fin.last N).castSucc))⁻¹ *ᵥ
        (∇ f (x (Fin.last N).castSucc)).ofLp) := by
  have hemp : Finset.univ.filter (fun i : Fin (N + 1) ↦ Fin.last N < i) = ∅ := by
    ext i; simp [not_lt_of_ge (Fin.le_last i)]
  simpa [hemp] using h.2 (Fin.last N)

/-- Exact trajectory-defect identity under invertible `R` and `R + H(x_k)`. -/
theorem approxOCPTrajectory_defect_eq_of_isUnit {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)}
    {g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} (h : IsApproxOCPTrajectory f R x g)
    (hR : IsUnit R)
    (hRH : ∀ k : Fin (N + 1), IsUnit (R + Optimization.hessianMatrix f (x k.castSucc)))
    (k : Fin (N + 1)) :
    x k.succ - (x k.castSucc - WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp)) =
      WithLp.toLp 2 (R⁻¹ *ᵥ
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i),
          (∇ f (x i.succ) - ∇ f (x i.castSucc) -
            WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ
              (x i.succ - x i.castSucc).ofLp))).ofLp) := by
  set Hk := Optimization.hessianMatrix f (x k.castSucc)
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hdetRH : IsUnit (R + Hk).det := (R + Hk).isUnit_iff_isUnit_det.mp (hRH k)
  have hRgk : R *ᵥ (g k).ofLp =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i),
        (∇ f (x i.castSucc) -
          WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ (g i).ofLp))).ofLp := by
    have hmul : (R + Hk) *ᵥ (g k).ofLp =
        (∇ f (x k.castSucc) + ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
          (∇ f (x i.castSucc) -
            WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ (g i).ofLp))).ofLp := by
      have hgk := congr_arg WithLp.ofLp (h.2 k)
      change (g k).ofLp = (R + Hk)⁻¹ *ᵥ _ at hgk
      rw [hgk, mulVec_mulVec, mul_nonsing_inv (R + Hk) hdetRH, one_mulVec]
    have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i) =
        insert k (Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [le_iff_eq_or_lt, eq_comm]
    rw [hfilt, Finset.sum_insert (by simp)]
    rw [add_mulVec] at hmul; ext j
    have hj := congr_fun hmul j
    simp only [Pi.add_apply, Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Hk] at hj ⊢; linarith
  apply WithLp.ofLp_injective 2
  have hlhs : (x k.succ - (x k.castSucc - WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp))).ofLp =
      R⁻¹ *ᵥ ((ocpCostate f x k).ofLp - R *ᵥ (g k).ofLp) := by
    rw [show x k.succ - (x k.castSucc - WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp)) =
      WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp) - g k by rw [h.1 k]; abel,
      WithLp.ofLp_sub, mulVec_sub, mulVec_mulVec, nonsing_inv_mul R hdetR, one_mulVec]
  rw [hlhs, hRgk, ocpCostate_eq_sum_succ]
  change R⁻¹ *ᵥ _ = R⁻¹ *ᵥ _; congr 1
  simp only [WithLp.ofLp_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show x i.succ - x i.castSucc = -g i by rw [h.1 i, sub_sub_cancel_left]]
  ext j; simp [WithLp.ofLp_sub, WithLp.ofLp_neg, mulVec_neg]; ring

/-- Exact trajectory-defect identity under `R.PosDef`. -/
theorem approxOCPTrajectory_defect_eq {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)}
    {g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} (h : IsApproxOCPTrajectory f R x g)
    (hR : R.PosDef)
    (hRH : ∀ k : Fin (N + 1), IsUnit (R + Optimization.hessianMatrix f (x k.castSucc)))
    (k : Fin (N + 1)) :
    x k.succ - (x k.castSucc - WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp)) =
      WithLp.toLp 2 (R⁻¹ *ᵥ
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i),
          (∇ f (x i.succ) - ∇ f (x i.castSucc) -
            WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ
              (x i.succ - x i.castSucc).ofLp))).ofLp) :=
  approxOCPTrajectory_defect_eq_of_isUnit h hR.isUnit hRH k

/-- Exactness on quadratic objectives: for `quadraticObj H xStar` with symmetric `H`, every
approximate trajectory satisfies the exact optimal trajectory law. -/
theorem approxOCPTrajectory_exact_of_quadratic {n N : ℕ} {H R : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hR : R.PosDef) (hRH : IsUnit (R + H))
    (xStar : EuclideanSpace ℝ (Fin n)) {x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)}
    {g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsApproxOCPTrajectory (quadraticObj H xStar) R x g) (k : Fin (N + 1)) :
    x k.succ = x k.castSucc -
      WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate (quadraticObj H xStar) x k).ofLp) := by
  have hRH_all : ∀ m : Fin (N + 1),
      IsUnit (R + Optimization.hessianMatrix (quadraticObj H xStar) (x m.castSucc)) := fun m ↦ by
    rwa [hessianMatrix_quadraticObj hH xStar (x m.castSucc)]
  have hdef := approxOCPTrajectory_defect_eq h hR hRH_all k
  have hsum_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i),
      (∇ (quadraticObj H xStar) (x i.succ) - ∇ (quadraticObj H xStar) (x i.castSucc) -
        WithLp.toLp 2 (Optimization.hessianMatrix (quadraticObj H xStar) (x i.castSucc) *ᵥ
          (x i.succ - x i.castSucc).ofLp))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [gradient_quadraticObj hH, gradient_quadraticObj hH, hessianMatrix_quadraticObj hH]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, ← mulVec_sub]
    rw [show (x i.succ).ofLp - xStar.ofLp - ((x i.castSucc).ofLp - xStar.ofLp) -
      ((x i.succ).ofLp - (x i.castSucc).ofLp) = 0 by ext; simp, mulVec_zero]
  rw [hsum_zero, WithLp.ofLp_zero, mulVec_zero] at hdef
  exact sub_eq_zero.mp (by simpa using hdef)

/-- Converse on convex quadratics: if `H.PosSemidef`, `R.PosDef`, and `u` minimizes
`ocpCost (quadraticObj H xStar) R x₀`, then `(ocpTrajectory x₀ u, -u)` satisfies
`IsApproxOCPTrajectory`. -/
theorem isApproxOCPTrajectory_of_isMinOn_quadraticObj {n N : ℕ}
    {H R : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) (hR : R.PosDef)
    (xStar x₀ : EuclideanSpace ℝ (Fin n)) {u : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (ocpCost (quadraticObj H xStar) R x₀) Set.univ u) :
    IsApproxOCPTrajectory (quadraticObj H xStar) R (ocpTrajectory x₀ u) (-u) := by
  have hHsymm : H.IsSymm := hH.isHermitian.isSymm
  have hdiff := (contDiff_quadraticObj H xStar (k := 1)).differentiable one_ne_zero
  set x := ocpTrajectory x₀ u; set g := -u
  refine ⟨fun k ↦ by simp [x, g, sub_eq_add_neg], fun k ↦ ?_⟩
  have hopt := (ocp_optimal_control_and_trajectory_of_isMinOn hdiff hR hmin k).1
  have hdetR : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hdetRH : IsUnit (R + H).det :=
    (R + H).isUnit_iff_isUnit_det.mp (add_comm H R ▸ hR.posSemidef_add hH).isUnit
  have hRgk : R *ᵥ (g k).ofLp = (ocpCostate (quadraticObj H xStar) x k).ofLp := by
    rw [show g k = WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate (quadraticObj H xStar) x k).ofLp) by
      simp [g, x, hopt]]
    change R *ᵥ (R⁻¹ *ᵥ _) = _; rw [mulVec_mulVec, mul_nonsing_inv R hdetR, one_mulVec]
  have hgrad_step : ∀ i : Fin (N + 1), ∇ (quadraticObj H xStar) (x i.succ) =
      ∇ (quadraticObj H xStar) (x i.castSucc) - WithLp.toLp 2 (H *ᵥ (g i).ofLp) := fun i ↦ by
    rw [gradient_quadraticObj hHsymm, gradient_quadraticObj hHsymm]
    apply WithLp.ofLp_injective 2
    rw [show x i.succ = x i.castSucc - g i by simp [x, g, sub_eq_add_neg]]
    change H *ᵥ (x i.castSucc - g i - xStar).ofLp =
      H *ᵥ (x i.castSucc - xStar).ofLp - H *ᵥ (g i).ofLp
    rw [← mulVec_sub]; congr 1; ext; simp; ring
  have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i) =
      insert k (Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt, eq_comm]
  have hcost : ocpCostate (quadraticObj H xStar) x k =
      (∇ (quadraticObj H xStar) (x k.castSucc) - WithLp.toLp 2 (H *ᵥ (g k).ofLp)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
          (∇ (quadraticObj H xStar) (x i.castSucc) - WithLp.toLp 2 (H *ᵥ (g i).ofLp)) := by
    rw [ocpCostate_eq_sum_succ, hfilt, Finset.sum_insert (by simp)]; simp_rw [hgrad_step]
  have hsum_hess : (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
      (∇ (quadraticObj H xStar) (x i.castSucc) -
        WithLp.toLp 2
          (Optimization.hessianMatrix (quadraticObj H xStar) (x i.castSucc) *ᵥ (g i).ofLp))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
        (∇ (quadraticObj H xStar) (x i.castSucc) - WithLp.toLp 2 (H *ᵥ (g i).ofLp)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hessianMatrix_quadraticObj hHsymm]
  rw [hessianMatrix_quadraticObj hHsymm, hsum_hess]
  have hRHg : (R + H) *ᵥ (g k).ofLp =
      (∇ (quadraticObj H xStar) (x k.castSucc) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k < i),
          (∇ (quadraticObj H xStar) (x i.castSucc) - WithLp.toLp 2 (H *ᵥ (g i).ofLp))).ofLp := by
    rw [add_mulVec, hRgk, hcost]; ext; simp; ring
  apply WithLp.ofLp_injective 2
  change (g k).ofLp = (R + H)⁻¹ *ᵥ _
  rw [← hRHg, mulVec_mulVec, nonsing_inv_mul (R + H) hdetRH, one_mulVec]

/-- Quantitative first-order Taylor bound for $\nabla f$ under a uniform bound `M` on the Hessian
variation along the segment from `z` to `y`. -/
theorem norm_gradient_sub_hessianMatrix_le_of_forall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (y z : EuclideanSpace ℝ (Fin n)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Optimization.hessianMatrix f (z + t • (y - z)) -
        Optimization.hessianMatrix f z).toEuclideanLin.toContinuousLinearMap‖ ≤ M) :
    ‖∇ f y - ∇ f z - WithLp.toLp 2 (Optimization.hessianMatrix f z *ᵥ (y - z).ofLp)‖ ≤
      M * ‖y - z‖ := by
  let H₀ := (Optimization.hessianMatrix f z).toEuclideanLin.toContinuousLinearMap
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ∇ f (z + t • (y - z)) - t • H₀ (y - z)
  let φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    ((Optimization.hessianMatrix f (z + t • (y - z)) -
      Optimization.hessianMatrix f z).toEuclideanLin.toContinuousLinearMap) (y - z)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc 0 1) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • (y - z)) (y - z) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z
    have hg1 := (hasFDerivAt_gradient_of_contDiffAt hf.contDiffAt).comp_hasDerivAt t hline
    have hg2 : HasDerivAt (fun s : ℝ ↦ s • H₀ (y - z)) (H₀ (y - z)) t := by
      simpa using (hasDerivAt_id t).smul_const (H₀ (y - z))
    exact ((hg1.sub hg2).congr_deriv (by ext; simp [φ', H₀])).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ M * ‖y - z‖ := fun t ht ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (norm_nonneg _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hφ10 : φ 1 - φ 0 =
      ∇ f y - ∇ f z - WithLp.toLp 2 (Optimization.hessianMatrix f z *ᵥ (y - z).ofLp) := by
    have hH₀ : H₀ (y - z) = WithLp.toLp 2 (Optimization.hessianMatrix f z *ᵥ (y - z).ofLp) := rfl
    change (∇ f (z + (1 : ℝ) • (y - z)) - (1 : ℝ) • H₀ (y - z)) -
      (∇ f (z + (0 : ℝ) • (y - z)) - (0 : ℝ) • H₀ (y - z)) = _
    simp only [one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel, hH₀]; abel
  rwa [hφ10] at hmvt

/-- Quantitative first-order Taylor bound for $\nabla f$ in terms of the segment supremum. -/
theorem norm_gradient_sub_hessianMatrix_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (y z : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f y - ∇ f z - WithLp.toLp 2 (Optimization.hessianMatrix f z *ᵥ (y - z).ofLp)‖ ≤
      sSup ((fun t : ℝ ↦ ‖(Optimization.hessianMatrix f (z + t • (y - z)) -
        Optimization.hessianMatrix f z).toEuclideanLin.toContinuousLinearMap‖) ''
        Set.Icc (0 : ℝ) 1) * ‖y - z‖ := by
  let g : ℝ → ℝ := fun t ↦ ‖(Optimization.hessianMatrix f (z + t • (y - z)) -
    Optimization.hessianMatrix f z).toEuclideanLin.toContinuousLinearMap‖
  have hcont_g : Continuous g := continuous_norm.comp <| Matrix.continuous_toEuclideanCLM.comp <|
    ((continuous_hessianMatrix_of_contDiff hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
  exact norm_gradient_sub_hessianMatrix_le_of_forall hf y z fun t ht ↦
    le_csSup (isCompact_Icc.image hcont_g).bddAbove (Set.mem_image_of_mem g ht)

/-- Quantitative upper bound on the approximate-trajectory defect for any $C^2$ objective `f`. -/
theorem approxOCPTrajectory_defect_bound {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {R : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)} {g : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsApproxOCPTrajectory f R x g) (hR : R.PosDef)
    (hRH : ∀ k : Fin (N + 1), IsUnit (R + Optimization.hessianMatrix f (x k.castSucc)))
    (k : Fin (N + 1)) :
    ‖x k.succ - (x k.castSucc - WithLp.toLp 2 (R⁻¹ *ᵥ (ocpCostate f x k).ofLp))‖ ≤
      ‖R⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i),
          sSup ((fun t : ℝ ↦
            ‖(Optimization.hessianMatrix f (x i.castSucc + t • (x i.succ - x i.castSucc)) -
              Optimization.hessianMatrix f (x i.castSucc)).toEuclideanLin.toContinuousLinearMap‖) ''
            Set.Icc (0 : ℝ) 1) * ‖x i.succ - x i.castSucc‖ := by
  rw [approxOCPTrajectory_defect_eq h hR hRH k]
  let L := R⁻¹.toEuclideanLin.toContinuousLinearMap
  let rem : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ ∇ f (x i.succ) - ∇ f (x i.castSucc) -
    WithLp.toLp 2 (Optimization.hessianMatrix f (x i.castSucc) *ᵥ (x i.succ - x i.castSucc).ofLp)
  change ‖L (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k ≤ i), rem i)‖ ≤ _
  exact (L.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg L)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ norm_gradient_sub_hessianMatrix_le hf (x i.succ) (x i.castSucc))
      (norm_nonneg L))

end ApproxTrajectory

/-! ### 6. Frozen-Point Backward Algorithm and Splitting-Newton Equivalence -/

section FrozenBackwardAlgorithm

/-- Frozen-point backward direction obtained by freezing all future states $x_i \mapsto x$. -/
noncomputable def frozenBackwardDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let H := Optimization.hessianMatrix f x
  WithLp.toLp 2 ((R + H)⁻¹ *ᵥ ((∇ f x + ∑ i ∈ (Finset.Ioc k N).attach,
    (∇ f x - WithLp.toLp 2 (H *ᵥ (frozenBackwardDir f R N x i.1).ofLp))).ofLp))
termination_by N - k
decreasing_by have := Finset.mem_Ioc.mp i.2; omega

/-- Unfolding identity for `frozenBackwardDir` over `Finset.Ioc k N`. -/
theorem frozenBackwardDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    frozenBackwardDir f R N x k = WithLp.toLp 2
      ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ ((∇ f x + ∑ i ∈ Finset.Ioc k N,
        (∇ f x - WithLp.toLp 2
          (Optimization.hessianMatrix f x *ᵥ (frozenBackwardDir f R N x i).ofLp))).ofLp)) := by
  rw [frozenBackwardDir]; congr 4
  exact Finset.sum_attach (Finset.Ioc k N) (fun i ↦
    ∇ f x - WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (frozenBackwardDir f R N x i).ofLp))

/-- At the terminal index `k = N`, `frozenBackwardDir` equals `(R + H(x))⁻¹ ∇f(x)`. -/
@[simp, grind =]
theorem frozenBackwardDir_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    frozenBackwardDir f R N x N =
      WithLp.toLp 2 ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := by
  rw [frozenBackwardDir_def]; simp

/-- Two-term backward recurrence $z_k(x)$ with $z_N(x) = (R + H(x))^{-1} \nabla f(x)$ and
$z_k(x) = (R + H(x))^{-1} (\nabla f(x) + R z_{k+1}(x))$ for $k < N$. -/
noncomputable def twoTermDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let H := Optimization.hessianMatrix f x
  if k < N then
    WithLp.toLp 2 ((R + H)⁻¹ *ᵥ ((∇ f x).ofLp + R *ᵥ (twoTermDir f R N x (k + 1)).ofLp))
  else WithLp.toLp 2 ((R + H)⁻¹ *ᵥ (∇ f x).ofLp)
termination_by N - k
decreasing_by omega

/-- Definitional expansion of `twoTermDir`. -/
theorem twoTermDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoTermDir f R N x k = if k < N then
      WithLp.toLp 2 ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ
        ((∇ f x).ofLp + R *ᵥ (twoTermDir f R N x (k + 1)).ofLp))
    else WithLp.toLp 2 ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := by
  rw [twoTermDir]

/-- Terminal condition `twoTermDir f R N x N = (R + H(x))⁻¹ ∇f(x)`. -/
@[simp, grind =]
theorem twoTermDir_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    twoTermDir f R N x N =
      WithLp.toLp 2 ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := by
  rw [twoTermDir_def]; simp

/-- Two-term step equation for `twoTermDir` when `k < N`. -/
theorem twoTermDir_of_lt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < N) :
    twoTermDir f R N x k = WithLp.toLp 2 ((R + Optimization.hessianMatrix f x)⁻¹ *ᵥ
      ((∇ f x).ofLp + R *ᵥ (twoTermDir f R N x (k + 1)).ofLp)) := by
  rw [twoTermDir_def]; simp [hk]

/-- Closed-form backward optimization update
$x - \bigl(I - ((R + H(x))^{-1} R)^{N - k + 1}\bigr) H(x)^{-1} \nabla f(x)$. -/
noncomputable def backwardAlgStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - WithLp.toLp 2 (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (N - k + 1)) *
    (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp)

/-- Definitional expansion of `backwardAlgStep`. -/
theorem backwardAlgStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardAlgStep f R N k x = x - WithLp.toLp 2
      (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (N - k + 1)) *
        (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp) := rfl

/-- Standard Newton step $x - H(x)^{-1} \nabla f(x)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def newtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)

/-- Definitional expansion of `newtonStep`. -/
theorem newtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = x - WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := rfl

/-- When `R + H(x)` is invertible, `frozenBackwardDir` equals `twoTermDir` for all `k ≤ N`. -/
theorem frozenBackwardDir_eq_twoTerm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hRH : IsUnit (R + Optimization.hessianMatrix f x)) {k : ℕ} (hk : k ≤ N) :
    frozenBackwardDir f R N x k = twoTermDir f R N x k := by
  set H := Optimization.hessianMatrix f x
  have hdetRH : IsUnit (R + H).det := (R + H).isUnit_iff_isUnit_det.mp hRH
  have hstep : ∀ m < N, frozenBackwardDir f R N x m = WithLp.toLp 2 ((R + H)⁻¹ *ᵥ
      ((∇ f x).ofLp + R *ᵥ (frozenBackwardDir f R N x (m + 1)).ofLp)) := fun m hm ↦ by
    have hIoc : Finset.Ioc m N = insert (m + 1) (Finset.Ioc (m + 1) N) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hm1 : (R + H) *ᵥ (frozenBackwardDir f R N x (m + 1)).ofLp =
        (∇ f x + ∑ i ∈ Finset.Ioc (m + 1) N,
          (∇ f x - WithLp.toLp 2 (H *ᵥ (frozenBackwardDir f R N x i).ofLp))).ofLp := by
      have hd := congr_arg WithLp.ofLp (frozenBackwardDir_def f R N x (m + 1))
      change (frozenBackwardDir f R N x (m + 1)).ofLp = (R + H)⁻¹ *ᵥ _ at hd
      rw [hd, mulVec_mulVec, mul_nonsing_inv (R + H) hdetRH, one_mulVec]
    rw [frozenBackwardDir_def, hIoc, Finset.sum_insert (by simp)]
    apply WithLp.ofLp_injective 2
    change (R + H)⁻¹ *ᵥ _ = (R + H)⁻¹ *ᵥ _; congr 1; rw [add_mulVec] at hm1; ext j
    have hj := congr_fun hm1 j
    simp only [Pi.add_apply, Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_sub, H] at hj ⊢; linarith
  have hgen : ∀ t ≤ N, frozenBackwardDir f R N x (N - t) = twoTermDir f R N x (N - t) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro htN; rw [hstep (N - (t + 1)) (by omega), twoTermDir_of_lt f R N x (by omega),
        show N - (t + 1) + 1 = N - t by omega, ih (by omega)]
  simpa [show N - (N - k) = k by omega] using hgen (N - k) (Nat.sub_le N k)

/-- For `k ≤ N`, `twoTermDir f R N x k` equals `Optimization.splittingNewtonDir` at `N - k`. -/
theorem twoTerm_eq_splittingNewtonDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ N) :
    twoTermDir f R N x k = WithLp.toLp 2
      (Optimization.splittingNewtonDir R (Optimization.hessianMatrix f x)
        (∇ f x).ofLp (N - k)) := by
  have hgen : ∀ t ≤ N, twoTermDir f R N x (N - t) = WithLp.toLp 2
      (Optimization.splittingNewtonDir R (Optimization.hessianMatrix f x) (∇ f x).ofLp t) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro htN; rw [twoTermDir_of_lt f R N x (by omega), show N - (t + 1) + 1 = N - t by omega,
        ih (by omega), Optimization.splittingNewtonDir_succ]
  simpa [show N - (N - k) = k by omega] using hgen (N - k) (Nat.sub_le N k)

/-- Geometric matrix-series expansion of `twoTermDir` for `k ≤ N`. -/
theorem twoTerm_eq_geomSum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ N) :
    twoTermDir f R N x k = WithLp.toLp 2 (∑ i ∈ Finset.range (N - k + 1),
      ((((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ i *
        (R + Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp)) := by
  set H := Optimization.hessianMatrix f x
  have hgen : ∀ t ≤ N, twoTermDir f R N x (N - t) = WithLp.toLp 2 (∑ i ∈ Finset.range (t + 1),
      ((((R + H)⁻¹ * R) ^ i * (R + H)⁻¹) *ᵥ (∇ f x).ofLp)) := by
    intro t; induction t with
    | zero => intro _; simp [H]
    | succ t ih =>
      intro htN
      rw [twoTermDir_of_lt f R N x (by omega), show N - (t + 1) + 1 = N - t by omega,
        ih (by omega)]
      apply WithLp.ofLp_injective 2
      change (R + H)⁻¹ *ᵥ ((∇ f x).ofLp + R *ᵥ ∑ i ∈ Finset.range (t + 1), _) =
        ∑ i ∈ Finset.range (t + 1 + 1), _
      rw [mulVec_add, mulVec_sum, mulVec_sum, Finset.sum_range_succ' (n := t + 1),
        pow_zero, Matrix.one_mul, add_comm ((R + H)⁻¹ *ᵥ (∇ f x).ofLp)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_mulVec, mulVec_mulVec, pow_succ']; simp only [Matrix.mul_assoc]
  simpa [show N - (N - k) = k by omega, H] using hgen (N - k) (Nat.sub_le N k)

/-- Closed-form matrix identity for `twoTermDir` when `R + H(x)` and `H(x)` are invertible. -/
theorem twoTerm_eq_closedForm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hRH : IsUnit (R + Optimization.hessianMatrix f x))
    (hH : IsUnit (Optimization.hessianMatrix f x)) {k : ℕ} (hk : k ≤ N) :
    twoTermDir f R N x k = WithLp.toLp 2
      (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (N - k + 1)) *
        (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp) := by
  rw [twoTerm_eq_splittingNewtonDir f R N x hk,
    Optimization.splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec hRH hH]

/-- Stepping along `frozenBackwardDir` produces `backwardAlgStep`. -/
theorem frozenBackwardStep_eq_backwardAlgStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hRH : IsUnit (R + Optimization.hessianMatrix f x))
    (hH : IsUnit (Optimization.hessianMatrix f x)) {k : ℕ} (hk : k ≤ N) :
    x - frozenBackwardDir f R N x k = backwardAlgStep f R N k x := by
  rw [frozenBackwardDir_eq_twoTerm hRH hk, twoTerm_eq_closedForm hRH hH hk, backwardAlgStep_def]

/-- Setting `R = 0` in `backwardAlgStep` recovers `newtonStep` for every `N, k : ℕ`. -/
@[simp, grind =]
theorem backwardAlgStep_zero_eq_newtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (N k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardAlgStep f 0 N k x = newtonStep f x := by
  simp [backwardAlgStep_def, newtonStep_def, zero_pow (Nat.succ_ne_zero (N - k))]

end FrozenBackwardAlgorithm

end Papers.arxiv_2403_11115
