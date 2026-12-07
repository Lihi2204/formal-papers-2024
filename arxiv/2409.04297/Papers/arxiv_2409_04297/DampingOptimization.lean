module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.CrissCross
public import Papers.arxiv_2409_04297.CompanionLinearization
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Application to Damping Optimization

Formalizes Section 5 of Mehrmann and Mengi (`arXiv:2409.04297`):
- Modal internal damping matrix
  $C_{\mathrm{int}} = 2 \xi M^{1/2} \sqrt{M^{-1/2} K M^{-1/2}} M^{1/2}$,
  its symmetry, positive semidefiniteness, positive definiteness, quadratic identity
  $C_{\mathrm{int}} M^{-1} C_{\mathrm{int}} = 4 \xi^2 K$, and stiffness scaling law
  $C_{\mathrm{int}}(M, a K) = \sqrt{a} \, C_{\mathrm{int}}(M, K)$;
- Asymptotic stability ($\mathrm{Re}(\lambda) \le 0$ for $C \succeq 0$ and
  $\mathrm{Re}(\lambda) < 0$, $\alpha(P) < 0$ for $C \succ 0$) and robust stability
  ($\alpha_\epsilon(P) < 0$ implies all $\epsilon$-perturbed eigenvalues lie in the open left
  half-plane) for real symmetric damped QMPs;
- Concrete mass-spring-damper matrices (`diagMassMatrix`, `tridiagStiffness`, `rankOneDamper`,
  `larEx2DamperMatrix`) and positive-definiteness of $\mathrm{tridiag}(-a, 2a, -a)$ via its
  sum-of-squares quadratic form;
- Parameter-dependent QMP formulations, positivity, Hermitian symmetry, boundedness of
  $\Lambda_\epsilon$, negative spectral abscissa, and box non-vacuity witnesses for Examples
  `\ref{sm:ex2}`, `\ref{lar:ex1}`, `\ref{lar:ex2}`, and `\ref{ex:mul_par}` (Problems 1 and 2).

## Main declarations

- `Papers.arxiv_2409_04297.internalDampingMatrix`
- `Papers.arxiv_2409_04297.ofRealQMP`
- `Papers.arxiv_2409_04297.re_eigenvalue_lt_zero_of_posDef`
- `Papers.arxiv_2409_04297.re_eigenvalue_perturbed_lt_zero_of_pseudospectralAbscissa_lt_zero`
- `Papers.arxiv_2409_04297.posDef_tridiagStiffness`
- `Papers.arxiv_2409_04297.smallDampingQMP`
- `Papers.arxiv_2409_04297.largeDampingEx1QMP`
- `Papers.arxiv_2409_04297.largeDampingEx2QMP`
- `Papers.arxiv_2409_04297.twoParamDamping1QMP`
- `Papers.arxiv_2409_04297.twoParamDamping2QMP`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 5.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2409_04297

/-! ### 1. Modal internal damping matrix $C_{\mathrm{int}}$ (`eq:damping`) -/

section InternalDamping

/-- Modal internal damping matrix
$C_{\mathrm{int}} = 2 \xi M^{1/2} \sqrt{M^{-1/2} K M^{-1/2}} M^{1/2}$ (`eq:damping`). -/
def internalDampingMatrix {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * ξ) • (CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M)

theorem internalDampingMatrix_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) :
    internalDampingMatrix M K hM ξ =
      (2 * ξ) • (CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M) := by
  rw [internalDampingMatrix]

@[simp]
theorem internalDampingMatrix_apply {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) (i j : Fin n) :
    internalDampingMatrix M K hM ξ i j =
      2 * ξ * (CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M) i j := by
  rw [internalDampingMatrix_def]; simp

/-- `internalDampingMatrix` is symmetric. -/
theorem isSymm_internalDampingMatrix {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) :
    (internalDampingMatrix M K hM ξ).IsSymm := by
  have hΘ : (CFC.sqrt (hM.invSqrt * K * hM.invSqrt)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [internalDampingMatrix_def, Matrix.IsSymm, Matrix.transpose_smul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.isHermitian_sqrt_mul_mul_sqrt M hΘ).eq]

/-- `internalDampingMatrix` is positive semidefinite when `K.PosSemidef` and `0 ≤ ξ`. -/
theorem posSemidef_internalDampingMatrix {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hK : K.PosSemidef) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (internalDampingMatrix M K hM ξ).PosSemidef := by
  have hconj : hM.invSqrt * K * hM.invSqrt = hM.invSqrtᴴ * K * hM.invSqrt := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM.isSymm_invSqrt.eq]
  have hA : (hM.invSqrt * K * hM.invSqrt).PosSemidef := by
    rw [hconj]; exact hK.conjTranspose_mul_mul_same hM.invSqrt
  have hΘ : (CFC.sqrt (hM.invSqrt * K * hM.invSqrt)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS : (CFC.sqrt M).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hsand : (CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M).PosSemidef := by
    have h1 : CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M =
        (CFC.sqrt M)ᴴ * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq]
    rw [h1]; exact hΘ.conjTranspose_mul_mul_same (CFC.sqrt M)
  rw [internalDampingMatrix_def]
  exact hsand.smul (by linarith)

/-- `internalDampingMatrix` is positive definite when `K.PosDef` and `0 < ξ`. -/
theorem posDef_internalDampingMatrix {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hK : K.PosDef) {ξ : ℝ} (hξ : 0 < ξ) :
    (internalDampingMatrix M K hM ξ).PosDef := by
  have hA : (hM.invSqrt * K * hM.invSqrt).PosDef := hM.posDef_invSqrt_mul_mul_invSqrt hK
  have hΘ : (CFC.sqrt (hM.invSqrt * K * hM.invSqrt)).PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).posDef_iff_isUnit.mpr
      (hA.isStrictlyPositive.isUnit_cfcSqrt _)
  have hS : (CFC.sqrt M).PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).posDef_iff_isUnit.mpr
      (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have hsand : (CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M).PosDef := by
    have h1 : CFC.sqrt M * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M =
        (CFC.sqrt M)ᴴ * CFC.sqrt (hM.invSqrt * K * hM.invSqrt) * CFC.sqrt M := by
      rw [hS.isHermitian.eq]
    rw [h1]
    exact hΘ.conjTranspose_mul_mul_same (hS.posSemidef.posDef_iff_mulVec_injective.mp hS)
  rw [internalDampingMatrix_def]
  exact hsand.smul (by linarith)

/-- Quadratic identity $C_{\mathrm{int}} M^{-1} C_{\mathrm{int}} = 4 \xi^2 K$ (`eq:damping`). -/
theorem internalDampingMatrix_mul_inv_mul_self {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hK : K.PosSemidef) (ξ : ℝ) :
    internalDampingMatrix M K hM ξ * M⁻¹ * internalDampingMatrix M K hM ξ =
      (4 * ξ ^ 2) • K := by
  have hconj : hM.invSqrt * K * hM.invSqrt = hM.invSqrtᴴ * K * hM.invSqrt := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM.isSymm_invSqrt.eq]
  have hA : (hM.invSqrt * K * hM.invSqrt).PosSemidef := by
    rw [hconj]; exact hK.conjTranspose_mul_mul_same hM.invSqrt
  set S := CFC.sqrt M
  set Θ := CFC.sqrt (hM.invSqrt * K * hM.invSqrt)
  have hΘsq : Θ * Θ = hM.invSqrt * K * hM.invSqrt := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hcore : (S * Θ * S) * M⁻¹ * (S * Θ * S) = K := by
    calc (S * Θ * S) * M⁻¹ * (S * Θ * S)
        = (S * Θ * S) * (hM.invSqrt * hM.invSqrt) * (S * Θ * S) := by
          rw [hM.invSqrt_mul_invSqrt]
      _ = S * Θ * (S * hM.invSqrt) * (hM.invSqrt * S) * Θ * S := by
          simp only [Matrix.mul_assoc]
      _ = S * (Θ * Θ) * S := by
          rw [hM.sqrt_mul_invSqrt, Matrix.mul_one, hM.invSqrt_mul_sqrt, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (S * hM.invSqrt) * K * (hM.invSqrt * S) := by
          rw [hΘsq]; simp only [Matrix.mul_assoc]
      _ = K := by
          rw [hM.sqrt_mul_invSqrt, Matrix.one_mul, hM.invSqrt_mul_sqrt, Matrix.mul_one]
  rw [internalDampingMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hcore, smul_smul]
  congr 1; ring

/-- Stiffness scaling law $C_{\mathrm{int}}(M, a K) = \sqrt{a} \, C_{\mathrm{int}}(M, K)$ for
$a > 0$ and $K \succeq 0$. -/
theorem internalDampingMatrix_smul {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hK : K.PosSemidef) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    internalDampingMatrix M (a • K) hM ξ = Real.sqrt a • internalDampingMatrix M K hM ξ := by
  have hconj : hM.invSqrt * K * hM.invSqrt = hM.invSqrtᴴ * K * hM.invSqrt := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM.isSymm_invSqrt.eq]
  have hA : (hM.invSqrt * K * hM.invSqrt).PosSemidef := by
    rw [hconj]; exact hK.conjTranspose_mul_mul_same hM.invSqrt
  have haA : (a • (hM.invSqrt * K * hM.invSqrt)).PosSemidef := hA.smul ha.le
  have hsqrtA : (CFC.sqrt (hM.invSqrt * K * hM.invSqrt)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hscale_pos : (Real.sqrt a • CFC.sqrt (hM.invSqrt * K * hM.invSqrt)).PosSemidef :=
    hsqrtA.smul (Real.sqrt_nonneg a)
  have hsqrt_smul : CFC.sqrt (a • (hM.invSqrt * K * hM.invSqrt)) =
      Real.sqrt a • CFC.sqrt (hM.invSqrt * K * hM.invSqrt) := by
    rw [CFC.sqrt_eq_iff _ _ haA.nonneg hscale_pos.nonneg, smul_mul_smul_comm,
      Real.mul_self_sqrt ha.le, CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  rw [internalDampingMatrix_def, internalDampingMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
    hsqrt_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, mul_comm (2 * ξ)]

end InternalDamping

/-! ### 2. Asymptotic stability and robust stability of damped QMPs -/

section DampedStability

/-- Embed a real matrix triple `(M, C, K)` as a complex `QuadraticMatrixPoly`. -/
def ofRealQMP {n : ℕ} (M C K : Matrix (Fin n) (Fin n) ℝ) : QuadraticMatrixPoly n where
  M := M.map Complex.ofReal
  C := C.map Complex.ofReal
  K := K.map Complex.ofReal

theorem ofRealQMP_def {n : ℕ} (M C K : Matrix (Fin n) (Fin n) ℝ) :
    ofRealQMP M C K = ⟨M.map Complex.ofReal, C.map Complex.ofReal, K.map Complex.ofReal⟩ := by
  rw [ofRealQMP]

@[simp]
theorem ofRealQMP_M {n : ℕ} (M C K : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealQMP M C K).M = M.map Complex.ofReal := by
  simp [ofRealQMP]

@[simp]
theorem ofRealQMP_C {n : ℕ} (M C K : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealQMP M C K).C = C.map Complex.ofReal := by
  simp [ofRealQMP]

@[simp]
theorem ofRealQMP_K {n : ℕ} (M C K : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealQMP M C K).K = K.map Complex.ofReal := by
  simp [ofRealQMP]

private lemma isHermitian_map_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hA.apply i j)

/-- `ofRealQMP M C K` is Hermitian whenever `M`, `C`, and `K` are symmetric. -/
theorem ofRealQMP_isHermitian {n : ℕ} {M C K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hC : C.IsSymm) (hK : K.IsSymm) :
    (ofRealQMP M C K).IsHermitian :=
  ⟨isHermitian_map_ofReal hM, isHermitian_map_ofReal hC, isHermitian_map_ofReal hK⟩

/-- If `M.PosDef`, then `(ofRealQMP M C K).M` is invertible (`IsUnit`). -/
theorem isUnit_ofRealQMP_M {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (C K : Matrix (Fin n) (Fin n) ℝ) : IsUnit (ofRealQMP M C K).M := by
  have hdet : (M.map Complex.ofReal).det ≠ 0 := by
    have hmap : (M.map Complex.ofReal).det = (M.det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom M).symm
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hM.det_pos.ne'
  rw [ofRealQMP_M]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

private def realQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) : ℝ :=
  ((fun i ↦ (v i).re) ⬝ᵥ (A *ᵥ fun i ↦ (v i).re)) +
    ((fun i ↦ (v i).im) ⬝ᵥ (A *ᵥ fun i ↦ (v i).im))

private lemma posSemidef_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian.eq

private lemma dotProduct_map_ofReal_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (v : Fin n → ℂ) :
    star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) = (realQuadForm A v : ℂ) := by
  have hstar : star (star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v)) =
      star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, star_sum, star_mul', Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]; ring
  have him : (star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.mp hstar
  have hre : (star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v)).re = realQuadForm A v := by
    simp only [realQuadForm, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact Complex.ext (by simp [hre]) (by simp [him])

private lemma realQuadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : Fin n → ℂ) : 0 ≤ realQuadForm A v :=
  add_nonneg (hA.dotProduct_mulVec_nonneg _) (hA.dotProduct_mulVec_nonneg _)

private lemma realQuadForm_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < realQuadForm A v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hre_or_im : (fun j ↦ (v j).re) ≠ 0 ∨ (fun j ↦ (v j).im) ≠ 0 := by
    by_cases hre : (v i).re = 0
    · right; intro him0; exact hi (Complex.ext hre (congrFun him0 i))
    · left; intro hre0; exact hre (congrFun hre0 i)
  rcases hre_or_im with hre | him
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hre)
      (hA.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hA.dotProduct_mulVec_pos him)

private lemma eigenvalue_quad_eq_zero {n : ℕ} {M C K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hC : C.IsSymm) (hK : K.IsSymm) {z : ℂ}
    (hz : z ∈ (ofRealQMP M C K).eigenvalues) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (realQuadForm M v : ℂ) * z ^ 2 + (realQuadForm C v : ℂ) * z +
        (realQuadForm K v : ℂ) = 0 := by
  rw [QuadraticMatrixPoly.mem_eigenvalues_iff] at hz
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv_ne, ?_⟩
  have hdot : star v ⬝ᵥ (((ofRealQMP M C K).eval z) *ᵥ v) = 0 := by
    rw [hv_ker, dotProduct_zero]
  rw [RectQuadraticMatrixPoly.eval_def, ofRealQMP_M, ofRealQMP_C, ofRealQMP_K,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_map_ofReal_mulVec hM v,
    dotProduct_map_ofReal_mulVec hC v, dotProduct_map_ofReal_mulVec hK v] at hdot
  linear_combination hdot

/-- Every eigenvalue of a damped QMP with `M ≻ 0`, `C succeq 0`, `K ≻ 0` satisfies `Re(z) ≤ 0`. -/
theorem re_eigenvalue_le_zero_of_posDef_posSemidef {n : ℕ}
    {M C K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosDef)
    {z : ℂ} (hz : z ∈ (ofRealQMP M C K).eigenvalues) : z.re ≤ 0 := by
  obtain ⟨v, hv, heq⟩ := eigenvalue_quad_eq_zero (posSemidef_isSymm hM.posSemidef)
    (posSemidef_isSymm hC) (posSemidef_isSymm hK.posSemidef) hz
  have hmr : 0 < realQuadForm M v := realQuadForm_pos hM hv
  have hcr : 0 ≤ realQuadForm C v := realQuadForm_nonneg hC v
  have hkr : 0 < realQuadForm K v := realQuadForm_pos hK hv
  have hre : realQuadForm M v * (z.re ^ 2 - z.im ^ 2) +
      realQuadForm C v * z.re + realQuadForm K v = 0 := by
    have h := congrArg Complex.re heq
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at h
    linear_combination h
  have him : z.im * (2 * realQuadForm M v * z.re + realQuadForm C v) = 0 := by
    have h := congrArg Complex.im heq
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at h
    linear_combination h
  rcases mul_eq_zero.mp him with hy0 | hlin
  · by_contra hgt; push Not at hgt
    have h1 : 0 < realQuadForm M v * z.re ^ 2 := mul_pos hmr (sq_pos_of_pos hgt)
    have h2 : 0 ≤ realQuadForm C v * z.re := mul_nonneg hcr hgt.le
    rw [hy0] at hre
    nlinarith
  · nlinarith

/-- Every eigenvalue of a strictly damped QMP with `M ≻ 0`, `C ≻ 0`, `K ≻ 0` satisfies
`Re(z) < 0`. -/
theorem re_eigenvalue_lt_zero_of_posDef {n : ℕ}
    {M C K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hC : C.PosDef) (hK : K.PosDef)
    {z : ℂ} (hz : z ∈ (ofRealQMP M C K).eigenvalues) : z.re < 0 := by
  obtain ⟨v, hv, heq⟩ := eigenvalue_quad_eq_zero (posSemidef_isSymm hM.posSemidef)
    (posSemidef_isSymm hC.posSemidef) (posSemidef_isSymm hK.posSemidef) hz
  have hmr : 0 < realQuadForm M v := realQuadForm_pos hM hv
  have hcr : 0 < realQuadForm C v := realQuadForm_pos hC hv
  have hkr : 0 < realQuadForm K v := realQuadForm_pos hK hv
  have hre : realQuadForm M v * (z.re ^ 2 - z.im ^ 2) +
      realQuadForm C v * z.re + realQuadForm K v = 0 := by
    have h := congrArg Complex.re heq
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at h
    linear_combination h
  have him : z.im * (2 * realQuadForm M v * z.re + realQuadForm C v) = 0 := by
    have h := congrArg Complex.im heq
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at h
    linear_combination h
  rcases mul_eq_zero.mp him with hy0 | hlin
  · by_contra hge; push Not at hge
    have h1 : 0 ≤ realQuadForm M v * z.re ^ 2 := mul_nonneg hmr.le (sq_nonneg _)
    have h2 : 0 ≤ realQuadForm C v * z.re := mul_nonneg hcr.le hge
    rw [hy0] at hre
    nlinarith
  · nlinarith

/-- For `0 < n` and `M, C, K ≻ 0`, the spectral abscissa of `ofRealQMP M C K` is strictly
negative. -/
theorem spectralAbscissa_lt_zero_of_posDef {n : ℕ} (hn : 0 < n)
    {M C K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hC : C.PosDef) (hK : K.PosDef) :
    (ofRealQMP M C K).spectralAbscissa < 0 := by
  let P := ofRealQMP M C K
  have hunit : IsUnit P.M := isUnit_ofRealQMP_M hM C K
  have hdet_ne : P.M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P.M).mp hunit |>.ne_zero
  have hne : P.eigenvalues.Nonempty := P.eigenvalues_nonempty_of_det_M_ne_zero hn hdet_ne
  have hclosed : IsClosed P.eigenvalues := isClosed_singleton.preimage P.continuous_eval.matrix_det
  have hbdd : Bornology.IsBounded P.eigenvalues :=
    (P.isBounded_svPseudospectrum_of_isUnit_M hn hunit le_rfl).subset
      (P.eigenvalues_subset_svPseudospectrum hn linearConstWeights le_rfl)
  have hcomp : IsCompact P.eigenvalues :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have habsc_le : P.spectralAbscissa ≤ z₀.re :=
    csSup_le (hne.image Complex.re) fun _ ⟨z, hz, hr⟩ ↦ hr ▸ hmax hz
  exact habsc_le.trans_lt (re_eigenvalue_lt_zero_of_posDef hM hC hK hz₀)

/-- Every root `z` of a `‖[ΔM ΔC ΔK]‖ ≤ ε` perturbation satisfies
`z.re ≤ P.pseudospectralAbscissa w ε`. -/
theorem re_eigenvalue_perturbed_le_pseudospectralAbscissa {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ) (hnorm : ‖horizBlock3 ΔM ΔC ΔK‖ ≤ ε) {z : ℂ}
    (hdet : (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
      (w.wk : ℂ) • ΔK).det = 0) :
    z.re ≤ P.pseudospectralAbscissa w ε := by
  have hz_psa : z ∈ P.pseudospectrum w ε :=
    (P.mem_pseudospectrum_iff w ε z).mpr ⟨ΔM, ΔC, ΔK, hnorm, hdet⟩
  have hz_sv : z ∈ P.svPseudospectrum w ε :=
    (P.mem_pseudospectrum_iff_svPseudospectrum hn w hε z).mp hz_psa
  have hcomp : IsCompact (P.svPseudospectrum w ε) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  exact le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz_sv, rfl⟩

/-- **Robust stability**: if `P.pseudospectralAbscissa w ε < 0`
(with bounded $\Lambda_\epsilon(P)$), every eigenvalue `z` of every `ε`-bounded perturbation
satisfies `z.re ≤ P.pseudospectralAbscissa w ε < 0`. -/
theorem re_eigenvalue_perturbed_lt_zero_of_pseudospectralAbscissa_lt_zero {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (habsc : P.pseudospectralAbscissa w ε < 0)
    (ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ) (hnorm : ‖horizBlock3 ΔM ΔC ΔK‖ ≤ ε) {z : ℂ}
    (hdet : (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
      (w.wk : ℂ) • ΔK).det = 0) :
    z.re < 0 :=
  (re_eigenvalue_perturbed_le_pseudospectralAbscissa hn P w hε hbdd ΔM ΔC ΔK hnorm hdet).trans_lt
    habsc

end DampedStability

/-! ### 3. Concrete mass-spring-damper matrices and positivity -/

section ConcreteMatrices

/-- Diagonal mass matrix $M = \mathrm{diag}(1, 2, \dots, n)$. -/
def diagMassMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ)

theorem diagMassMatrix_def (n : ℕ) :
    diagMassMatrix n = Matrix.diagonal fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) := by
  rw [diagMassMatrix]

@[simp]
theorem diagMassMatrix_apply (n : ℕ) (i j : Fin n) :
    diagMassMatrix n i j = if i = j then ((i : ℕ) + 1 : ℝ) else 0 := by
  simp [diagMassMatrix, Matrix.diagonal_apply]

theorem isSymm_diagMassMatrix (n : ℕ) : (diagMassMatrix n).IsSymm := by
  rw [diagMassMatrix_def]
  exact Matrix.isSymm_diagonal _

theorem posDef_diagMassMatrix (n : ℕ) : (diagMassMatrix n).PosDef := by
  rw [diagMassMatrix_def]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by positivity

/-- For `0 < n`, the minimum singular value of `diagMassMatrix n` is at least `1`. -/
theorem one_le_minSingularValue_diagMassMatrix {n : ℕ} (hn : 0 < n) :
    1 ≤ ((diagMassMatrix n).map Complex.ofReal).minSingularValue := by
  let A := (diagMassMatrix n).map Complex.ofReal
  obtain ⟨u, v, hu_norm, hv_norm, hAv, _⟩ :=
    exists_unit_singularVectors_minSingularValue hn le_rfl A
  have hσ_eq : ‖A.toEuclideanLin v‖ = A.minSingularValue := by
    rw [hAv, norm_smul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg A.minSingularValue_nonneg]
  have hsq : 1 ≤ A.minSingularValue ^ 2 := by
    have hv_sq : ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq v, hv_norm, one_pow]
    have hAv_sq : ‖A.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ 2 * ‖v.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (A.toEuclideanLin v).ofLp i = (((i : ℕ) + 1 : ℝ) : ℂ) * v.ofLp i := by
        change (A *ᵥ v.ofLp) i = _
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
        · simp [A, diagMassMatrix_apply]
        · intro j _ hji
          simp [A, diagMassMatrix_apply, hji.symm]
        · intro hi_mem
          exact absurd (Finset.mem_univ i) hi_mem
      rw [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [← hσ_eq, hAv_sq]
    calc 1 = ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 := hv_sq.symm
      _ ≤ ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ 2 * ‖v.ofLp i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_pos i.1
        have h1 : (1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) ^ 2 := by nlinarith
        exact le_mul_of_one_le_left (sq_nonneg _) h1
  nlinarith [A.minSingularValue_nonneg]

/-- Symmetric tridiagonal stiffness matrix
$\mathrm{tridiag}(-a, 2a, -a) \in \mathbb{R}^{n \times n}$. -/
def tridiagStiffness (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 2 * a
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -a
    else 0

theorem tridiagStiffness_def (n : ℕ) (a : ℝ) :
    tridiagStiffness n a = Matrix.of fun i j : Fin n ↦
      if i = j then 2 * a
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -a
      else 0 := by
  rw [tridiagStiffness]

@[simp]
theorem tridiagStiffness_apply (n : ℕ) (a : ℝ) (i j : Fin n) :
    tridiagStiffness n a i j =
      if i = j then 2 * a
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -a
      else 0 := by
  simp [tridiagStiffness]

theorem tridiagStiffness_eq_smul (n : ℕ) (a : ℝ) :
    tridiagStiffness n a = a • tridiagStiffness n 1 := by
  ext i j
  simp only [tridiagStiffness_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem isSymm_tridiagStiffness (n : ℕ) (a : ℝ) : (tridiagStiffness n a).IsSymm := by
  ext i j
  simp only [tridiagStiffness_apply, Matrix.transpose_apply, eq_comm, or_comm]

/-- Sum-of-squares quadratic form identity for $\mathrm{tridiag}(-1, 2, -1)$ on `0 < n`:
$x^T T x = x_0^2 + \sum_{k=0}^{n-2} (x_k - x_{k+1})^2 + x_{n-1}^2$. -/
theorem tridiagStiffness_one_dotProduct_mulVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    x ⬝ᵥ (tridiagStiffness n 1 *ᵥ x) =
      x ⟨0, hn⟩ ^ 2 +
        (∑ k : Fin (n - 1),
          (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2) +
        x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    simp [dotProduct, Matrix.mulVec, tridiagStiffness_apply]
    ring
  | succ m ih =>
    let x' : Fin (m + 1) → ℝ := Fin.init x
    have hsplit : x ⬝ᵥ (tridiagStiffness (m + 2) 1 *ᵥ x) =
        x' ⬝ᵥ (tridiagStiffness (m + 1) 1 *ᵥ x') -
          2 * x (Fin.last m).castSucc * x (Fin.last (m + 1)) +
          2 * x (Fin.last (m + 1)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Fin.sum_univ_castSucc]
      have hfirst : ∑ u : Fin (m + 1), ∑ j : Fin (m + 2),
          x u.castSucc * (tridiagStiffness (m + 2) 1 u.castSucc j * x j) =
          (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
            x' u * (tridiagStiffness (m + 1) 1 u v * x' v)) -
          x (Fin.last m).castSucc * x (Fin.last (m + 1)) := by
        have hinner : ∀ u : Fin (m + 1),
            (∑ j : Fin (m + 2),
              x u.castSucc * (tridiagStiffness (m + 2) 1 u.castSucc j * x j)) =
            (∑ v : Fin (m + 1), x' u * (tridiagStiffness (m + 1) 1 u v * x' v)) +
              (if u = Fin.last m then -(x (Fin.last m).castSucc * x (Fin.last (m + 1)))
               else 0) := by
          intro u
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hent : tridiagStiffness (m + 2) 1 u.castSucc v.castSucc =
                tridiagStiffness (m + 1) 1 u v := by
              simp only [tridiagStiffness_apply, Fin.castSucc_inj, Fin.val_castSucc]
            rw [hent]; rfl
          · by_cases hu : u = Fin.last m
            · subst hu
              have hent : tridiagStiffness (m + 2) 1 (Fin.last m).castSucc (Fin.last (m + 1)) =
                  -1 := by
                simp only [tridiagStiffness_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
                  true_or]
                split_ifs <;> first | omega | norm_num
              simp only [↓reduceIte, hent]; ring
            · have hent : tridiagStiffness (m + 2) 1 u.castSucc (Fin.last (m + 1)) = 0 := by
                have hu_ne : u.1 ≠ m := fun h ↦ hu (Fin.ext h)
                have hu_lt := u.isLt
                simp only [tridiagStiffness_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
                split_ifs <;> first | omega | norm_num
              simp only [hu, ↓reduceIte, hent]; ring
        simp_rw [hinner, Finset.sum_add_distrib]
        simp [sub_eq_add_neg]
      have hlast : ∑ j : Fin (m + 2),
          x (Fin.last (m + 1)) * (tridiagStiffness (m + 2) 1 (Fin.last (m + 1)) j * x j) =
          -(x (Fin.last m).castSucc * x (Fin.last (m + 1))) + 2 * x (Fin.last (m + 1)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hsum_v : ∑ v : Fin (m + 1),
            x (Fin.last (m + 1)) * (tridiagStiffness (m + 2) 1 (Fin.last (m + 1)) v.castSucc *
              x v.castSucc) = -(x (Fin.last m).castSucc * x (Fin.last (m + 1))) := by
          rw [Finset.sum_eq_single (Fin.last m)]
          · have hent : tridiagStiffness (m + 2) 1 (Fin.last (m + 1)) (Fin.last m).castSucc =
                -1 := by
              simp only [tridiagStiffness_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
                or_true]
              split_ifs <;> first | omega | norm_num
            rw [hent]; ring
          · intro v _ hv
            have hent : tridiagStiffness (m + 2) 1 (Fin.last (m + 1)) v.castSucc = 0 := by
              have hv_ne : v.1 ≠ m := fun h ↦ hv (Fin.ext h)
              have hv_lt := v.isLt
              simp only [tridiagStiffness_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
              split_ifs <;> first | omega | norm_num
            rw [hent]; ring
          · intro hm_mem; exact absurd (Finset.mem_univ _) hm_mem
        have hdiag : x (Fin.last (m + 1)) *
            (tridiagStiffness (m + 2) 1 (Fin.last (m + 1)) (Fin.last (m + 1)) *
              x (Fin.last (m + 1))) = 2 * x (Fin.last (m + 1)) ^ 2 := by
          simp only [tridiagStiffness_apply, ↓reduceIte]; ring
        rw [hsum_v, hdiag]
      rw [hfirst, hlast]
      ring
    rw [hsplit, ih (Nat.succ_pos m) x']
    have hsum_split : (∑ k : Fin (m + 2 - 1),
          (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2) =
        (∑ k : Fin (m + 1 - 1),
          (x' ⟨k.1, by omega⟩ - x' ⟨k.1 + 1, by omega⟩) ^ 2) +
          (x (Fin.last m).castSucc - x (Fin.last (m + 1))) ^ 2 := by
      have heq_idx : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
      let e : Fin ((m + 1 - 1) + 1) ≃ Fin (m + 2 - 1) := finCongr heq_idx.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      rfl
    have hx0 : x' ⟨0, Nat.succ_pos m⟩ = x ⟨0, hn⟩ := rfl
    have hxm : x' ⟨m + 1 - 1, by omega⟩ = x (Fin.last m).castSucc := by
      simp only [x', Fin.init_def]
      rfl
    have hxm1 : x ⟨m + 2 - 1, by omega⟩ = x (Fin.last (m + 1)) := by
      rfl
    rw [hsum_split, hx0, hxm, hxm1]
    ring

/-- For `0 < n` and `0 < a`, `tridiagStiffness n a` is positive definite. -/
theorem posDef_tridiagStiffness {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    (tridiagStiffness n a).PosDef := by
  have h1 : (tridiagStiffness n 1).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_tridiagStiffness n 1, fun x hx ↦ ?_⟩
    rw [star_trivial, tridiagStiffness_one_dotProduct_mulVec hn x]
    by_contra hle; push Not at hle
    have hsum_nn : 0 ≤ ∑ k : Fin (n - 1),
        (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hlast_nn : 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 := sq_nonneg _
    have h0_nn : 0 ≤ x ⟨0, hn⟩ ^ 2 := sq_nonneg _
    have h0_zero : x ⟨0, hn⟩ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) h0_nn)
    have hsum_zero : ∑ k : Fin (n - 1),
        (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2 = 0 :=
      le_antisymm (by linarith) hsum_nn
    have hstep : ∀ k : Fin (n - 1), x ⟨k.1 + 1, by omega⟩ = x ⟨k.1, by omega⟩ := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_zero k
        (Finset.mem_univ k)
      linarith [sq_eq_zero_iff.mp hk]
    have hall : ∀ (j : ℕ) (hj : j < n), x ⟨j, hj⟩ = 0 := by
      intro j
      induction j with
      | zero => intro _; exact h0_zero
      | succ j ih =>
        intro hj
        have hlt : j < n - 1 := by omega
        exact (hstep ⟨j, hlt⟩).trans (ih (by omega))
    exact hx (funext fun i ↦ hall i.1 i.2)
  rw [tridiagStiffness_eq_smul n a]
  exact h1.smul ha

/-- Rank-one damper matrix $e_{\mathrm{idx}} e_{\mathrm{idx}}^T \in \mathbb{R}^{n \times n}$. -/
def rankOneDamper (n : ℕ) (idx : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (Pi.single idx 1) (Pi.single idx 1)

theorem rankOneDamper_def (n : ℕ) (idx : Fin n) :
    rankOneDamper n idx = Matrix.vecMulVec (Pi.single idx 1) (Pi.single idx 1) := by
  rw [rankOneDamper]

@[simp]
theorem rankOneDamper_apply (n : ℕ) (idx i j : Fin n) :
    rankOneDamper n idx i j = if i = idx ∧ j = idx then 1 else 0 := by
  simp only [rankOneDamper, Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases hi : i = idx <;> by_cases hj : j = idx <;> simp [hi, hj]

theorem posSemidef_rankOneDamper (n : ℕ) (idx : Fin n) : (rankOneDamper n idx).PosSemidef := by
  rw [rankOneDamper_def]
  simpa using Matrix.posSemidef_vecMulVec_self_star (Pi.single idx (1 : ℝ))

theorem isSymm_rankOneDamper (n : ℕ) (idx : Fin n) : (rankOneDamper n idx).IsSymm :=
  (posSemidef_rankOneDamper n idx).isHermitian

/-- Coupling factor $R \in \mathbb{R}^{2 \times n}$ (`lar:ex2`) with rows $e_1 - e_2$ and
$e_3 - e_4$ in 0-indexed `Fin n` (`5 ≤ n`). -/
def larEx2Factor (n : ℕ) (hn : 5 ≤ n) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    if r = 0 then
      (if j = ⟨1, by omega⟩ then 1 else if j = ⟨2, by omega⟩ then -1 else 0)
    else
      (if j = ⟨3, by omega⟩ then 1 else if j = ⟨4, by omega⟩ then -1 else 0)

theorem larEx2Factor_def (n : ℕ) (hn : 5 ≤ n) :
    larEx2Factor n hn = Matrix.of fun r j ↦
      if r = 0 then
        (if j = ⟨1, by omega⟩ then 1 else if j = ⟨2, by omega⟩ then -1 else 0)
      else
        (if j = ⟨3, by omega⟩ then 1 else if j = ⟨4, by omega⟩ then -1 else 0) := by
  rw [larEx2Factor]

@[simp]
theorem larEx2Factor_apply (n : ℕ) (hn : 5 ≤ n) (r : Fin 2) (j : Fin n) :
    larEx2Factor n hn r j =
      if r = 0 then
        (if j = ⟨1, by omega⟩ then 1 else if j = ⟨2, by omega⟩ then -1 else 0)
      else
        (if j = ⟨3, by omega⟩ then 1 else if j = ⟨4, by omega⟩ then -1 else 0) := by
  simp [larEx2Factor]

/-- External damper matrix $R^T R \in \mathbb{R}^{n \times n}$ for Example `\ref{lar:ex2}`
(`5 ≤ n`). -/
def larEx2DamperMatrix (n : ℕ) (hn : 5 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  (larEx2Factor n hn)ᵀ * larEx2Factor n hn

theorem larEx2DamperMatrix_def (n : ℕ) (hn : 5 ≤ n) :
    larEx2DamperMatrix n hn = (larEx2Factor n hn)ᵀ * larEx2Factor n hn := by
  rw [larEx2DamperMatrix]

theorem larEx2DamperMatrix_apply (n : ℕ) (hn : 5 ≤ n) (i j : Fin n) :
    larEx2DamperMatrix n hn i j =
      larEx2Factor n hn 0 i * larEx2Factor n hn 0 j +
        larEx2Factor n hn 1 i * larEx2Factor n hn 1 j := by
  simp [larEx2DamperMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

theorem posSemidef_larEx2DamperMatrix (n : ℕ) (hn : 5 ≤ n) :
    (larEx2DamperMatrix n hn).PosSemidef := by
  rw [larEx2DamperMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (larEx2Factor n hn)

theorem isSymm_larEx2DamperMatrix (n : ℕ) (hn : 5 ≤ n) : (larEx2DamperMatrix n hn).IsSymm :=
  (posSemidef_larEx2DamperMatrix n hn).isHermitian

end ConcreteMatrices

/-! ### 4. Section 5 damping optimization examples and non-vacuity witnesses -/

section Section5Examples

private def coordCLM {d : ℕ} (k : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun := fun ν ↦ ν k
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := continuous_apply k

private lemma analyticOnNhd_proj {d : ℕ} (k : Fin d) (s : Set (Fin d → ℝ)) :
    AnalyticOnNhd ℝ (fun ν : Fin d → ℝ ↦ ν k) s :=
  fun ν _ ↦ (coordCLM k).analyticAt ν

private lemma real_smul_map_ofReal {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    c • A.map Complex.ofReal = (c • A).map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
  ext i j; simp

/-- Unit perturbation weights `(w_m, w_c, w_k) = (1, 1, 1)` used across Section 5. -/
def dampingUnitWeights : PerturbWeights where
  wm := 1
  wc := 1
  wk := 1
  wm_nonneg := zero_le_one
  wc_nonneg := zero_le_one
  wk_nonneg := zero_le_one

@[simp] theorem dampingUnitWeights_wm : dampingUnitWeights.wm = 1 := by
  simp [dampingUnitWeights]
@[simp] theorem dampingUnitWeights_wc : dampingUnitWeights.wc = 1 := by
  simp [dampingUnitWeights]
@[simp] theorem dampingUnitWeights_wk : dampingUnitWeights.wk = 1 := by
  simp [dampingUnitWeights]

/-- Alternative weights `(w_m, w_c, w_k) = (0.7, 1, 0)` used in Example `\ref{lar:ex2}`. -/
def larEx2AltWeights : PerturbWeights where
  wm := 7 / 10
  wc := 1
  wk := 0
  wm_nonneg := by norm_num
  wc_nonneg := zero_le_one
  wk_nonneg := le_rfl

@[simp] theorem larEx2AltWeights_wm : larEx2AltWeights.wm = 7 / 10 := by
  simp [larEx2AltWeights]
@[simp] theorem larEx2AltWeights_wc : larEx2AltWeights.wc = 1 := by
  simp [larEx2AltWeights]
@[simp] theorem larEx2AltWeights_wk : larEx2AltWeights.wk = 0 := by
  simp [larEx2AltWeights]

/-- Generic 1-parameter damped system $P(\lambda; \nu) = \lambda^2 M + \lambda (C_{\mathrm{int}} +
\nu C_{\mathrm{ext}}) + K$. -/
def singleParamDampingQMP (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) : ParamQuadraticMatrixPoly n 1 1 2 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  MMat := fun _ ↦ M.map Complex.ofReal
  CMat := ![(internalDampingMatrix M K hM ξ).map Complex.ofReal, C_ext.map Complex.ofReal]
  KMat := fun _ ↦ K.map Complex.ofReal
  psi := fun _ _ ↦ 1
  zeta := ![fun _ ↦ 1, fun ν ↦ ν 0]
  kappa := fun _ _ ↦ 1
  analyticOnNhd_psi := fun _ ↦ analyticOnNhd_const
  analyticOnNhd_zeta := fun j ↦ by
    fin_cases j
    · exact analyticOnNhd_const
    · exact analyticOnNhd_proj 0 Set.univ
  analyticOnNhd_kappa := fun _ ↦ analyticOnNhd_const

@[simp]
theorem singleParamDampingQMP_domain (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) :
    (singleParamDampingQMP n M K C_ext hM ξ).domain = Set.univ := by
  simp [singleParamDampingQMP]

@[simp]
theorem singleParamDampingQMP_M (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) (ν : Fin 1 → ℝ) :
    (singleParamDampingQMP n M K C_ext hM ξ).M ν = M.map Complex.ofReal := by
  simp [ParamQuadraticMatrixPoly.M_def, singleParamDampingQMP]

@[simp]
theorem singleParamDampingQMP_C (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) (ν : Fin 1 → ℝ) :
    (singleParamDampingQMP n M K C_ext hM ξ).C ν =
      (internalDampingMatrix M K hM ξ + (ν 0) • C_ext).map Complex.ofReal := by
  rw [ParamQuadraticMatrixPoly.C_def, Fin.sum_univ_two, singleParamDampingQMP]
  ext i j
  simp [real_smul_map_ofReal]

@[simp]
theorem singleParamDampingQMP_K (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) (ν : Fin 1 → ℝ) :
    (singleParamDampingQMP n M K C_ext hM ξ).K ν = K.map Complex.ofReal := by
  simp [ParamQuadraticMatrixPoly.K_def, singleParamDampingQMP]

theorem singleParamDampingQMP_atParam_eq (n : ℕ) (M K C_ext : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (ξ : ℝ) (ν : Fin 1 → ℝ) :
    (singleParamDampingQMP n M K C_ext hM ξ).atParam ν =
      ofRealQMP M (internalDampingMatrix M K hM ξ + (ν 0) • C_ext) K := by
  ext <;> simp

/-! #### Example `sm:ex2` (`n = 4`, `a = 5`, `ξ = 0.005`, damper at 2nd mass) -/

/-- Parameter-dependent QMP for Example `\ref{sm:ex2}` (`n = 4`, `a = 5`, `ξ = 0.005`). -/
def smallDampingQMP : ParamQuadraticMatrixPoly 4 1 1 2 1 :=
  singleParamDampingQMP 4 (diagMassMatrix 4) (tridiagStiffness 4 5)
    (rankOneDamper 4 ⟨1, by decide⟩) (posDef_diagMassMatrix 4) (1 / 200)

theorem smallDampingQMP_def :
    smallDampingQMP = singleParamDampingQMP 4 (diagMassMatrix 4) (tridiagStiffness 4 5)
      (rankOneDamper 4 ⟨1, by decide⟩) (posDef_diagMassMatrix 4) (1 / 200) := by
  rw [smallDampingQMP]

@[simp]
theorem smallDampingQMP_domain : smallDampingQMP.domain = Set.univ := by
  rw [smallDampingQMP_def, singleParamDampingQMP_domain]

@[simp]
theorem smallDampingQMP_M (ν : Fin 1 → ℝ) :
    smallDampingQMP.M ν = (diagMassMatrix 4).map Complex.ofReal := by
  rw [smallDampingQMP_def, singleParamDampingQMP_M]

@[simp]
theorem smallDampingQMP_C (ν : Fin 1 → ℝ) :
    smallDampingQMP.C ν =
      (internalDampingMatrix (diagMassMatrix 4) (tridiagStiffness 4 5)
        (posDef_diagMassMatrix 4) (1 / 200) +
        (ν 0) • rankOneDamper 4 ⟨1, by decide⟩).map Complex.ofReal := by
  rw [smallDampingQMP_def, singleParamDampingQMP_C]

@[simp]
theorem smallDampingQMP_K (ν : Fin 1 → ℝ) :
    smallDampingQMP.K ν = (tridiagStiffness 4 5).map Complex.ofReal := by
  rw [smallDampingQMP_def, singleParamDampingQMP_K]

/-- Parameter box $\underline{\Omega} = [0, 100]$ for Example `\ref{sm:ex2}`. -/
def smallDampingBox : Set (Fin 1 → ℝ) := { ν | ν 0 ∈ Set.Icc 0 100 }

theorem smallDampingBox_def : smallDampingBox = { ν : Fin 1 → ℝ | ν 0 ∈ Set.Icc 0 100 } := by
  rw [smallDampingBox]

@[simp]
theorem mem_smallDampingBox_iff (ν : Fin 1 → ℝ) :
    ν ∈ smallDampingBox ↔ ν 0 ∈ Set.Icc 0 100 := by
  rw [smallDampingBox_def]; rfl

theorem posDef_smallDamping_M : (diagMassMatrix 4).PosDef := posDef_diagMassMatrix 4

theorem posDef_smallDamping_K : (tridiagStiffness 4 5).PosDef :=
  posDef_tridiagStiffness (by decide) (by norm_num)

theorem posDef_smallDamping_C {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (internalDampingMatrix (diagMassMatrix 4) (tridiagStiffness 4 5)
      (posDef_diagMassMatrix 4) (1 / 200) +
      (ν 0) • rankOneDamper 4 ⟨1, by decide⟩).PosDef :=
  (posDef_internalDampingMatrix _ _ posDef_smallDamping_M posDef_smallDamping_K
    (by norm_num)).add_posSemidef ((posSemidef_rankOneDamper 4 ⟨1, by decide⟩).smul hν)

theorem smallDampingQMP_isHermitian {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (smallDampingQMP.atParam ν).IsHermitian := by
  rw [smallDampingQMP_def, singleParamDampingQMP_atParam_eq]
  exact ofRealQMP_isHermitian posDef_smallDamping_M.isHermitian
    (posDef_smallDamping_C hν).isHermitian posDef_smallDamping_K.isHermitian

theorem smallDampingQMP_isBounded_svPseudospectrum (ν : Fin 1 → ℝ) (w : PerturbWeights)
    {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε * w.wm < (smallDampingQMP.atParam ν).M.minSingularValue) :
    Bornology.IsBounded ((smallDampingQMP.atParam ν).svPseudospectrum w ε) :=
  (smallDampingQMP.atParam ν).isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

theorem smallDampingQMP_spectralAbscissa_lt_zero {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (smallDampingQMP.atParam ν).spectralAbscissa < 0 := by
  rw [smallDampingQMP_def, singleParamDampingQMP_atParam_eq]
  exact spectralAbscissa_lt_zero_of_posDef (by decide) posDef_smallDamping_M
    (posDef_smallDamping_C hν) posDef_smallDamping_K

/-- Non-vacuity witness for Example `\ref{sm:ex2}` with `ε = 0.05` and `(1, 1, 1)` on `[0, 100]`. -/
theorem exists_smallDamping_witness :
    smallDampingBox ⊆ smallDampingQMP.domain ∧
    ∃ ν₀ ∈ smallDampingBox,
      (smallDampingQMP.atParam ν₀).IsHermitian ∧
      Bornology.IsBounded ((smallDampingQMP.atParam ν₀).svPseudospectrum
        dampingUnitWeights (1 / 20)) ∧
      (smallDampingQMP.atParam ν₀).spectralAbscissa < 0 := by
  refine ⟨by rw [smallDampingQMP_domain]; exact Set.subset_univ _,
    fun _ ↦ 5, (mem_smallDampingBox_iff _).mpr ⟨by norm_num, by norm_num⟩,
    smallDampingQMP_isHermitian (by norm_num),
    smallDampingQMP_isBounded_svPseudospectrum _ dampingUnitWeights (by norm_num) ?_,
    smallDampingQMP_spectralAbscissa_lt_zero (by norm_num)⟩
  simp only [ParamQuadraticMatrixPoly.atParam_M, smallDampingQMP_M, dampingUnitWeights_wm]
  linarith [one_le_minSingularValue_diagMassMatrix (by decide : 0 < 4)]

/-! #### Example `lar:ex1` (`n = 20`, `a = 25`, `ξ = 0.005`, damper at 2nd mass) -/

/-- Parameter-dependent QMP for Example `\ref{lar:ex1}` (`n = 20`, `a = 25`, `ξ = 0.005`). -/
def largeDampingEx1QMP : ParamQuadraticMatrixPoly 20 1 1 2 1 :=
  singleParamDampingQMP 20 (diagMassMatrix 20) (tridiagStiffness 20 25)
    (rankOneDamper 20 ⟨1, by decide⟩) (posDef_diagMassMatrix 20) (1 / 200)

theorem largeDampingEx1QMP_def :
    largeDampingEx1QMP = singleParamDampingQMP 20 (diagMassMatrix 20) (tridiagStiffness 20 25)
      (rankOneDamper 20 ⟨1, by decide⟩) (posDef_diagMassMatrix 20) (1 / 200) := by
  rw [largeDampingEx1QMP]

@[simp]
theorem largeDampingEx1QMP_domain : largeDampingEx1QMP.domain = Set.univ := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_domain]

@[simp]
theorem largeDampingEx1QMP_M (ν : Fin 1 → ℝ) :
    largeDampingEx1QMP.M ν = (diagMassMatrix 20).map Complex.ofReal := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_M]

@[simp]
theorem largeDampingEx1QMP_C (ν : Fin 1 → ℝ) :
    largeDampingEx1QMP.C ν =
      (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
        (posDef_diagMassMatrix 20) (1 / 200) +
        (ν 0) • rankOneDamper 20 ⟨1, by decide⟩).map Complex.ofReal := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_C]

@[simp]
theorem largeDampingEx1QMP_K (ν : Fin 1 → ℝ) :
    largeDampingEx1QMP.K ν = (tridiagStiffness 20 25).map Complex.ofReal := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_K]

/-- Parameter box $\underline{\Omega} = [0, 100]$ for Example `\ref{lar:ex1}`. -/
def largeDampingEx1Box : Set (Fin 1 → ℝ) := { ν | ν 0 ∈ Set.Icc 0 100 }

theorem largeDampingEx1Box_def :
    largeDampingEx1Box = { ν : Fin 1 → ℝ | ν 0 ∈ Set.Icc 0 100 } := by
  rw [largeDampingEx1Box]

@[simp]
theorem mem_largeDampingEx1Box_iff (ν : Fin 1 → ℝ) :
    ν ∈ largeDampingEx1Box ↔ ν 0 ∈ Set.Icc 0 100 := by
  rw [largeDampingEx1Box_def]; rfl

theorem posDef_largeDampingEx1_M : (diagMassMatrix 20).PosDef := posDef_diagMassMatrix 20

theorem posDef_largeDampingEx1_K : (tridiagStiffness 20 25).PosDef :=
  posDef_tridiagStiffness (by decide) (by norm_num)

theorem posDef_largeDampingEx1_C {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
      (posDef_diagMassMatrix 20) (1 / 200) +
      (ν 0) • rankOneDamper 20 ⟨1, by decide⟩).PosDef :=
  (posDef_internalDampingMatrix _ _ posDef_largeDampingEx1_M posDef_largeDampingEx1_K
    (by norm_num)).add_posSemidef ((posSemidef_rankOneDamper 20 ⟨1, by decide⟩).smul hν)

theorem largeDampingEx1QMP_isHermitian {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (largeDampingEx1QMP.atParam ν).IsHermitian := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_atParam_eq]
  exact ofRealQMP_isHermitian posDef_largeDampingEx1_M.isHermitian
    (posDef_largeDampingEx1_C hν).isHermitian posDef_largeDampingEx1_K.isHermitian

theorem largeDampingEx1QMP_isBounded_svPseudospectrum (ν : Fin 1 → ℝ) (w : PerturbWeights)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < (largeDampingEx1QMP.atParam ν).M.minSingularValue) :
    Bornology.IsBounded ((largeDampingEx1QMP.atParam ν).svPseudospectrum w ε) :=
  (largeDampingEx1QMP.atParam ν).isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

theorem largeDampingEx1QMP_spectralAbscissa_lt_zero {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (largeDampingEx1QMP.atParam ν).spectralAbscissa < 0 := by
  rw [largeDampingEx1QMP_def, singleParamDampingQMP_atParam_eq]
  exact spectralAbscissa_lt_zero_of_posDef (by decide) posDef_largeDampingEx1_M
    (posDef_largeDampingEx1_C hν) posDef_largeDampingEx1_K

/-- Non-vacuity witness for Example `\ref{lar:ex1}` with `ε = 0.05` and `(1, 1, 1)` on
`[0, 100]`. -/
theorem exists_largeDampingEx1_witness :
    largeDampingEx1Box ⊆ largeDampingEx1QMP.domain ∧
    ∃ ν₀ ∈ largeDampingEx1Box,
      (largeDampingEx1QMP.atParam ν₀).IsHermitian ∧
      Bornology.IsBounded ((largeDampingEx1QMP.atParam ν₀).svPseudospectrum
        dampingUnitWeights (1 / 20)) ∧
      (largeDampingEx1QMP.atParam ν₀).spectralAbscissa < 0 := by
  refine ⟨by rw [largeDampingEx1QMP_domain]; exact Set.subset_univ _,
    fun _ ↦ 42, (mem_largeDampingEx1Box_iff _).mpr ⟨by norm_num, by norm_num⟩,
    largeDampingEx1QMP_isHermitian (by norm_num),
    largeDampingEx1QMP_isBounded_svPseudospectrum _ dampingUnitWeights (by norm_num) ?_,
    largeDampingEx1QMP_spectralAbscissa_lt_zero (by norm_num)⟩
  simp only [ParamQuadraticMatrixPoly.atParam_M, largeDampingEx1QMP_M, dampingUnitWeights_wm]
  linarith [one_le_minSingularValue_diagMassMatrix (by decide : 0 < 20)]

/-! #### Example `lar:ex2` (`5 ≤ n`, `a = 400`, `ξ = 0.005`, `larEx2DamperMatrix`) -/

/-- Parameter-dependent QMP for Example `\ref{lar:ex2}` (`5 ≤ n`, `a = 400`, `ξ = 0.005`). -/
def largeDampingEx2QMP (n : ℕ) (hn : 5 ≤ n) : ParamQuadraticMatrixPoly n 1 1 2 1 :=
  singleParamDampingQMP n (diagMassMatrix n) (tridiagStiffness n 400)
    (larEx2DamperMatrix n hn) (posDef_diagMassMatrix n) (1 / 200)

theorem largeDampingEx2QMP_def (n : ℕ) (hn : 5 ≤ n) :
    largeDampingEx2QMP n hn = singleParamDampingQMP n (diagMassMatrix n) (tridiagStiffness n 400)
      (larEx2DamperMatrix n hn) (posDef_diagMassMatrix n) (1 / 200) := by
  rw [largeDampingEx2QMP]

@[simp]
theorem largeDampingEx2QMP_domain (n : ℕ) (hn : 5 ≤ n) :
    (largeDampingEx2QMP n hn).domain = Set.univ := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_domain]

@[simp]
theorem largeDampingEx2QMP_M (n : ℕ) (hn : 5 ≤ n) (ν : Fin 1 → ℝ) :
    (largeDampingEx2QMP n hn).M ν = (diagMassMatrix n).map Complex.ofReal := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_M]

@[simp]
theorem largeDampingEx2QMP_C (n : ℕ) (hn : 5 ≤ n) (ν : Fin 1 → ℝ) :
    (largeDampingEx2QMP n hn).C ν =
      (internalDampingMatrix (diagMassMatrix n) (tridiagStiffness n 400)
        (posDef_diagMassMatrix n) (1 / 200) +
        (ν 0) • larEx2DamperMatrix n hn).map Complex.ofReal := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_C]

@[simp]
theorem largeDampingEx2QMP_K (n : ℕ) (hn : 5 ≤ n) (ν : Fin 1 → ℝ) :
    (largeDampingEx2QMP n hn).K ν = (tridiagStiffness n 400).map Complex.ofReal := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_K]

/-- Parameter box $\underline{\Omega} = [0, 250]$ for Example `\ref{lar:ex2}`. -/
def largeDampingEx2Box : Set (Fin 1 → ℝ) := { ν | ν 0 ∈ Set.Icc 0 250 }

theorem largeDampingEx2Box_def :
    largeDampingEx2Box = { ν : Fin 1 → ℝ | ν 0 ∈ Set.Icc 0 250 } := by
  rw [largeDampingEx2Box]

@[simp]
theorem mem_largeDampingEx2Box_iff (ν : Fin 1 → ℝ) :
    ν ∈ largeDampingEx2Box ↔ ν 0 ∈ Set.Icc 0 250 := by
  rw [largeDampingEx2Box_def]; rfl

theorem posDef_largeDampingEx2_M (n : ℕ) : (diagMassMatrix n).PosDef := posDef_diagMassMatrix n

theorem posDef_largeDampingEx2_K {n : ℕ} (hn : 5 ≤ n) : (tridiagStiffness n 400).PosDef :=
  posDef_tridiagStiffness (by omega) (by norm_num)

theorem posDef_largeDampingEx2_C {n : ℕ} (hn : 5 ≤ n) {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    (internalDampingMatrix (diagMassMatrix n) (tridiagStiffness n 400)
      (posDef_diagMassMatrix n) (1 / 200) +
      (ν 0) • larEx2DamperMatrix n hn).PosDef :=
  (posDef_internalDampingMatrix _ _ (posDef_largeDampingEx2_M n) (posDef_largeDampingEx2_K hn)
    (by norm_num)).add_posSemidef ((posSemidef_larEx2DamperMatrix n hn).smul hν)

theorem largeDampingEx2QMP_isHermitian {n : ℕ} (hn : 5 ≤ n) {ν : Fin 1 → ℝ} (hν : 0 ≤ ν 0) :
    ((largeDampingEx2QMP n hn).atParam ν).IsHermitian := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_atParam_eq]
  exact ofRealQMP_isHermitian (posDef_largeDampingEx2_M n).isHermitian
    (posDef_largeDampingEx2_C hn hν).isHermitian (posDef_largeDampingEx2_K hn).isHermitian

theorem largeDampingEx2QMP_isBounded_svPseudospectrum {n : ℕ} (hn : 5 ≤ n) (ν : Fin 1 → ℝ)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < ((largeDampingEx2QMP n hn).atParam ν).M.minSingularValue) :
    Bornology.IsBounded (((largeDampingEx2QMP n hn).atParam ν).svPseudospectrum w ε) :=
  ((largeDampingEx2QMP n hn).atParam ν).isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

theorem largeDampingEx2QMP_spectralAbscissa_lt_zero {n : ℕ} (hn : 5 ≤ n) {ν : Fin 1 → ℝ}
    (hν : 0 ≤ ν 0) : ((largeDampingEx2QMP n hn).atParam ν).spectralAbscissa < 0 := by
  rw [largeDampingEx2QMP_def, singleParamDampingQMP_atParam_eq]
  exact spectralAbscissa_lt_zero_of_posDef (by omega) (posDef_largeDampingEx2_M n)
    (posDef_largeDampingEx2_C hn hν) (posDef_largeDampingEx2_K hn)

/-- Non-vacuity witness for Example `\ref{lar:ex2}` (`5 ≤ n`, `ε = 0.03`, weights `(1, 1, 1)`
and `(0.7, 1, 0)` on `[0, 250]`). -/
theorem exists_largeDampingEx2_witness {n : ℕ} (hn : 5 ≤ n) :
    largeDampingEx2Box ⊆ (largeDampingEx2QMP n hn).domain ∧
    ∃ ν₀ ∈ largeDampingEx2Box,
      ((largeDampingEx2QMP n hn).atParam ν₀).IsHermitian ∧
      Bornology.IsBounded (((largeDampingEx2QMP n hn).atParam ν₀).svPseudospectrum
        dampingUnitWeights (3 / 100)) ∧
      Bornology.IsBounded (((largeDampingEx2QMP n hn).atParam ν₀).svPseudospectrum
        larEx2AltWeights (3 / 100)) ∧
      ((largeDampingEx2QMP n hn).atParam ν₀).spectralAbscissa < 0 := by
  have hmin : 1 ≤ ((diagMassMatrix n).map Complex.ofReal).minSingularValue :=
    one_le_minSingularValue_diagMassMatrix (by omega)
  refine ⟨by rw [largeDampingEx2QMP_domain]; exact Set.subset_univ _,
    fun _ ↦ 125, (mem_largeDampingEx2Box_iff _).mpr ⟨by norm_num, by norm_num⟩,
    largeDampingEx2QMP_isHermitian hn (by norm_num),
    largeDampingEx2QMP_isBounded_svPseudospectrum hn _ dampingUnitWeights (by norm_num) ?_,
    largeDampingEx2QMP_isBounded_svPseudospectrum hn _ larEx2AltWeights (by norm_num) ?_,
    largeDampingEx2QMP_spectralAbscissa_lt_zero hn (by norm_num)⟩
  · simp only [ParamQuadraticMatrixPoly.atParam_M, largeDampingEx2QMP_M, dampingUnitWeights_wm]
    linarith
  · simp only [ParamQuadraticMatrixPoly.atParam_M, largeDampingEx2QMP_M, larEx2AltWeights_wm]
    linarith

/-! #### Example `ex:mul_par`, Problem 1 (`n = 20`, 2 dampers at 2nd and 19th masses) -/

/-- Parameter-dependent QMP for Example `\ref{ex:mul_par}` Problem 1 (`n = 20`, 2 dampers). -/
def twoParamDamping1QMP : ParamQuadraticMatrixPoly 20 2 1 3 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  MMat := fun _ ↦ (diagMassMatrix 20).map Complex.ofReal
  CMat := ![(internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
    (posDef_diagMassMatrix 20) (1 / 200)).map Complex.ofReal,
    (rankOneDamper 20 ⟨1, by decide⟩).map Complex.ofReal,
    (rankOneDamper 20 ⟨18, by decide⟩).map Complex.ofReal]
  KMat := fun _ ↦ (tridiagStiffness 20 25).map Complex.ofReal
  psi := fun _ _ ↦ 1
  zeta := ![fun _ ↦ 1, fun ν ↦ ν 0, fun ν ↦ ν 1]
  kappa := fun _ _ ↦ 1
  analyticOnNhd_psi := fun _ ↦ analyticOnNhd_const
  analyticOnNhd_zeta := fun j ↦ by
    fin_cases j
    · exact analyticOnNhd_const
    · exact analyticOnNhd_proj 0 Set.univ
    · exact analyticOnNhd_proj 1 Set.univ
  analyticOnNhd_kappa := fun _ ↦ analyticOnNhd_const

@[simp]
theorem twoParamDamping1QMP_domain : twoParamDamping1QMP.domain = Set.univ := by
  simp [twoParamDamping1QMP]

@[simp]
theorem twoParamDamping1QMP_M (ν : Fin 2 → ℝ) :
    twoParamDamping1QMP.M ν = (diagMassMatrix 20).map Complex.ofReal := by
  simp [ParamQuadraticMatrixPoly.M_def, twoParamDamping1QMP]

@[simp]
theorem twoParamDamping1QMP_C (ν : Fin 2 → ℝ) :
    twoParamDamping1QMP.C ν =
      (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
        (posDef_diagMassMatrix 20) (1 / 200) +
        (ν 0) • rankOneDamper 20 ⟨1, by decide⟩ +
        (ν 1) • rankOneDamper 20 ⟨18, by decide⟩).map Complex.ofReal := by
  rw [ParamQuadraticMatrixPoly.C_def, Fin.sum_univ_three, twoParamDamping1QMP]
  ext i j
  simp [real_smul_map_ofReal, map_ofReal_add, add_assoc]

@[simp]
theorem twoParamDamping1QMP_K (ν : Fin 2 → ℝ) :
    twoParamDamping1QMP.K ν = (tridiagStiffness 20 25).map Complex.ofReal := by
  simp [ParamQuadraticMatrixPoly.K_def, twoParamDamping1QMP]

/-- Parameter box $\underline{\Omega} = [0, 50] \times [0, 100]$ for Example `\ref{ex:mul_par}`,
Problem 1. -/
def twoParamDamping1Box : Set (Fin 2 → ℝ) :=
  { ν | ν 0 ∈ Set.Icc 0 50 ∧ ν 1 ∈ Set.Icc 0 100 }

theorem twoParamDamping1Box_def :
    twoParamDamping1Box = { ν : Fin 2 → ℝ | ν 0 ∈ Set.Icc 0 50 ∧ ν 1 ∈ Set.Icc 0 100 } := by
  rw [twoParamDamping1Box]

@[simp]
theorem mem_twoParamDamping1Box_iff (ν : Fin 2 → ℝ) :
    ν ∈ twoParamDamping1Box ↔ ν 0 ∈ Set.Icc 0 50 ∧ ν 1 ∈ Set.Icc 0 100 := by
  rw [twoParamDamping1Box_def]; rfl

theorem posDef_twoParamDamping1_M : (diagMassMatrix 20).PosDef := posDef_diagMassMatrix 20

theorem posDef_twoParamDamping1_K : (tridiagStiffness 20 25).PosDef :=
  posDef_tridiagStiffness (by decide) (by norm_num)

theorem posDef_twoParamDamping1_C {ν : Fin 2 → ℝ} (hν0 : 0 ≤ ν 0) (hν1 : 0 ≤ ν 1) :
    (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
      (posDef_diagMassMatrix 20) (1 / 200) +
      (ν 0) • rankOneDamper 20 ⟨1, by decide⟩ +
      (ν 1) • rankOneDamper 20 ⟨18, by decide⟩).PosDef :=
  ((posDef_internalDampingMatrix _ _ posDef_twoParamDamping1_M posDef_twoParamDamping1_K
    (by norm_num)).add_posSemidef
    ((posSemidef_rankOneDamper 20 ⟨1, by decide⟩).smul hν0)).add_posSemidef
    ((posSemidef_rankOneDamper 20 ⟨18, by decide⟩).smul hν1)

theorem twoParamDamping1QMP_atParam_eq (ν : Fin 2 → ℝ) :
    twoParamDamping1QMP.atParam ν =
      ofRealQMP (diagMassMatrix 20)
        (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 25)
          (posDef_diagMassMatrix 20) (1 / 200) +
          (ν 0) • rankOneDamper 20 ⟨1, by decide⟩ +
          (ν 1) • rankOneDamper 20 ⟨18, by decide⟩)
        (tridiagStiffness 20 25) := by
  ext <;> simp

theorem twoParamDamping1QMP_isHermitian {ν : Fin 2 → ℝ} (hν0 : 0 ≤ ν 0) (hν1 : 0 ≤ ν 1) :
    (twoParamDamping1QMP.atParam ν).IsHermitian := by
  rw [twoParamDamping1QMP_atParam_eq]
  exact ofRealQMP_isHermitian posDef_twoParamDamping1_M.isHermitian
    (posDef_twoParamDamping1_C hν0 hν1).isHermitian posDef_twoParamDamping1_K.isHermitian

theorem twoParamDamping1QMP_isBounded_svPseudospectrum (ν : Fin 2 → ℝ) (w : PerturbWeights)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < (twoParamDamping1QMP.atParam ν).M.minSingularValue) :
    Bornology.IsBounded ((twoParamDamping1QMP.atParam ν).svPseudospectrum w ε) :=
  (twoParamDamping1QMP.atParam ν).isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

theorem twoParamDamping1QMP_spectralAbscissa_lt_zero {ν : Fin 2 → ℝ}
    (hν0 : 0 ≤ ν 0) (hν1 : 0 ≤ ν 1) :
    (twoParamDamping1QMP.atParam ν).spectralAbscissa < 0 := by
  rw [twoParamDamping1QMP_atParam_eq]
  exact spectralAbscissa_lt_zero_of_posDef (by decide) posDef_twoParamDamping1_M
    (posDef_twoParamDamping1_C hν0 hν1) posDef_twoParamDamping1_K

/-- Non-vacuity witness for Example `\ref{ex:mul_par}` Problem 1 (`ε = 0.05`, `(1, 1, 1)` on
`[0, 50] × [0, 100]`). -/
theorem exists_twoParamDamping1_witness :
    twoParamDamping1Box ⊆ twoParamDamping1QMP.domain ∧
    ∃ ν₀ ∈ twoParamDamping1Box,
      (twoParamDamping1QMP.atParam ν₀).IsHermitian ∧
      Bornology.IsBounded ((twoParamDamping1QMP.atParam ν₀).svPseudospectrum
        dampingUnitWeights (1 / 20)) ∧
      (twoParamDamping1QMP.atParam ν₀).spectralAbscissa < 0 := by
  refine ⟨by rw [twoParamDamping1QMP_domain]; exact Set.subset_univ _,
    ![25, 60], (mem_twoParamDamping1Box_iff _).mpr ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩,
    twoParamDamping1QMP_isHermitian (by norm_num) (by norm_num),
    twoParamDamping1QMP_isBounded_svPseudospectrum _ dampingUnitWeights (by norm_num) ?_,
    twoParamDamping1QMP_spectralAbscissa_lt_zero (by norm_num) (by norm_num)⟩
  simp only [ParamQuadraticMatrixPoly.atParam_M, twoParamDamping1QMP_M, dampingUnitWeights_wm]
  linarith [one_le_minSingularValue_diagMassMatrix (by decide : 0 < 20)]

/-! #### Example `ex:mul_par`, Problem 2 (`n = 20`, viscosity `ν₁` and stiffness `ν₂`) -/

/-- Parameter-dependent QMP for Example `\ref{ex:mul_par}` Problem 2 (`n = 20`, domain
`{ν | 0 < ν 1}`, $C(\nu) = \sqrt{\nu_2} C_{\mathrm{int}}(1) + \nu_1 e_2 e_2^T$,
$K(\nu) = \nu_2 \mathrm{tridiag}(-1, 2, -1)$). -/
def twoParamDamping2QMP : ParamQuadraticMatrixPoly 20 2 1 2 1 where
  domain := { ν | 0 < ν 1 }
  isOpen_domain := isOpen_lt continuous_const (continuous_apply 1)
  MMat := fun _ ↦ (diagMassMatrix 20).map Complex.ofReal
  CMat := ![(internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 1)
    (posDef_diagMassMatrix 20) (1 / 200)).map Complex.ofReal,
    (rankOneDamper 20 ⟨1, by decide⟩).map Complex.ofReal]
  KMat := fun _ ↦ (tridiagStiffness 20 1).map Complex.ofReal
  psi := fun _ _ ↦ 1
  zeta := ![fun ν ↦ Real.sqrt (ν 1), fun ν ↦ ν 0]
  kappa := fun _ ν ↦ ν 1
  analyticOnNhd_psi := fun _ ↦ analyticOnNhd_const
  analyticOnNhd_zeta := fun j ↦ by
    fin_cases j
    · intro ν hν
      exact (analyticAt_real_sqrt hν).comp_of_eq ((coordCLM 1).analyticAt ν) rfl
    · exact analyticOnNhd_proj 0 { ν | 0 < ν 1 }
  analyticOnNhd_kappa := fun _ ↦ analyticOnNhd_proj 1 { ν | 0 < ν 1 }

@[simp]
theorem twoParamDamping2QMP_domain :
    twoParamDamping2QMP.domain = { ν : Fin 2 → ℝ | 0 < ν 1 } := by
  simp [twoParamDamping2QMP]

@[simp]
theorem twoParamDamping2QMP_M (ν : Fin 2 → ℝ) :
    twoParamDamping2QMP.M ν = (diagMassMatrix 20).map Complex.ofReal := by
  simp [ParamQuadraticMatrixPoly.M_def, twoParamDamping2QMP]

@[simp]
theorem twoParamDamping2QMP_C (ν : Fin 2 → ℝ) :
    twoParamDamping2QMP.C ν =
      (Real.sqrt (ν 1) • internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 1)
        (posDef_diagMassMatrix 20) (1 / 200) +
        (ν 0) • rankOneDamper 20 ⟨1, by decide⟩).map Complex.ofReal := by
  rw [ParamQuadraticMatrixPoly.C_def, Fin.sum_univ_two, twoParamDamping2QMP]
  ext i j
  simp [real_smul_map_ofReal]

@[simp]
theorem twoParamDamping2QMP_K (ν : Fin 2 → ℝ) :
    twoParamDamping2QMP.K ν = (tridiagStiffness 20 (ν 1)).map Complex.ofReal := by
  rw [ParamQuadraticMatrixPoly.K_def, Fin.sum_univ_one, twoParamDamping2QMP]
  ext i j
  simp only [Fin.isValue, Matrix.smul_apply, map_apply, tridiagStiffness_apply, mul_one,
    smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- For `0 < ν 1`, `twoParamDamping2QMP.C ν` equals the scaled internal damping matrix
$C_{\mathrm{int}}(K(\nu_2)) + \nu_1 e_2 e_2^T$. -/
theorem twoParamDamping2QMP_C_eq_internalDampingMatrix {ν : Fin 2 → ℝ} (hν1 : 0 < ν 1) :
    twoParamDamping2QMP.C ν =
      (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 (ν 1))
        (posDef_diagMassMatrix 20) (1 / 200) +
        (ν 0) • rankOneDamper 20 ⟨1, by decide⟩).map Complex.ofReal := by
  rw [twoParamDamping2QMP_C, tridiagStiffness_eq_smul 20 (ν 1),
    internalDampingMatrix_smul _ _ (posDef_diagMassMatrix 20)
      (posDef_tridiagStiffness (by decide) zero_lt_one).posSemidef hν1]

/-- Parameter box $\underline{\Omega} = [0, 100] \times [20, 80]$ for Example `\ref{ex:mul_par}`,
Problem 2. -/
def twoParamDamping2Box : Set (Fin 2 → ℝ) :=
  { ν | ν 0 ∈ Set.Icc 0 100 ∧ ν 1 ∈ Set.Icc 20 80 }

theorem twoParamDamping2Box_def :
    twoParamDamping2Box = { ν : Fin 2 → ℝ | ν 0 ∈ Set.Icc 0 100 ∧ ν 1 ∈ Set.Icc 20 80 } := by
  rw [twoParamDamping2Box]

@[simp]
theorem mem_twoParamDamping2Box_iff (ν : Fin 2 → ℝ) :
    ν ∈ twoParamDamping2Box ↔ ν 0 ∈ Set.Icc 0 100 ∧ ν 1 ∈ Set.Icc 20 80 := by
  rw [twoParamDamping2Box_def]; rfl

theorem twoParamDamping2Box_subset_domain : twoParamDamping2Box ⊆ twoParamDamping2QMP.domain := by
  intro ν hν
  simp only [mem_twoParamDamping2Box_iff, Set.mem_Icc] at hν
  simp only [twoParamDamping2QMP_domain, Set.mem_ofPred_eq]
  linarith

theorem posDef_twoParamDamping2_M : (diagMassMatrix 20).PosDef := posDef_diagMassMatrix 20

theorem posDef_twoParamDamping2_K {ν : Fin 2 → ℝ} (hν1 : 0 < ν 1) :
    (tridiagStiffness 20 (ν 1)).PosDef :=
  posDef_tridiagStiffness (by decide) hν1

theorem posDef_twoParamDamping2_C {ν : Fin 2 → ℝ} (hν0 : 0 ≤ ν 0) (hν1 : 0 < ν 1) :
    (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 (ν 1))
      (posDef_diagMassMatrix 20) (1 / 200) +
      (ν 0) • rankOneDamper 20 ⟨1, by decide⟩).PosDef :=
  (posDef_internalDampingMatrix _ _ posDef_twoParamDamping2_M (posDef_twoParamDamping2_K hν1)
    (by norm_num)).add_posSemidef ((posSemidef_rankOneDamper 20 ⟨1, by decide⟩).smul hν0)

theorem twoParamDamping2QMP_atParam_eq {ν : Fin 2 → ℝ} (hν1 : 0 < ν 1) :
    twoParamDamping2QMP.atParam ν =
      ofRealQMP (diagMassMatrix 20)
        (internalDampingMatrix (diagMassMatrix 20) (tridiagStiffness 20 (ν 1))
          (posDef_diagMassMatrix 20) (1 / 200) +
          (ν 0) • rankOneDamper 20 ⟨1, by decide⟩)
        (tridiagStiffness 20 (ν 1)) := by
  ext <;> simp [twoParamDamping2QMP_C_eq_internalDampingMatrix hν1]

theorem twoParamDamping2QMP_isHermitian {ν : Fin 2 → ℝ} (hν0 : 0 ≤ ν 0) (hν1 : 0 < ν 1) :
    (twoParamDamping2QMP.atParam ν).IsHermitian := by
  rw [twoParamDamping2QMP_atParam_eq hν1]
  exact ofRealQMP_isHermitian posDef_twoParamDamping2_M.isHermitian
    (posDef_twoParamDamping2_C hν0 hν1).isHermitian (posDef_twoParamDamping2_K hν1).isHermitian

theorem twoParamDamping2QMP_isBounded_svPseudospectrum (ν : Fin 2 → ℝ) (w : PerturbWeights)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < (twoParamDamping2QMP.atParam ν).M.minSingularValue) :
    Bornology.IsBounded ((twoParamDamping2QMP.atParam ν).svPseudospectrum w ε) :=
  (twoParamDamping2QMP.atParam ν).isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

theorem twoParamDamping2QMP_spectralAbscissa_lt_zero {ν : Fin 2 → ℝ}
    (hν0 : 0 ≤ ν 0) (hν1 : 0 < ν 1) :
    (twoParamDamping2QMP.atParam ν).spectralAbscissa < 0 := by
  rw [twoParamDamping2QMP_atParam_eq hν1]
  exact spectralAbscissa_lt_zero_of_posDef (by decide) posDef_twoParamDamping2_M
    (posDef_twoParamDamping2_C hν0 hν1) (posDef_twoParamDamping2_K hν1)

/-- Non-vacuity witness for Example `\ref{ex:mul_par}` Problem 2 (`ε = 0.05`, `(1, 1, 1)` on
`[0, 100] × [20, 80]`). -/
theorem exists_twoParamDamping2_witness :
    twoParamDamping2Box ⊆ twoParamDamping2QMP.domain ∧
    ∃ ν₀ ∈ twoParamDamping2Box,
      (twoParamDamping2QMP.atParam ν₀).IsHermitian ∧
      Bornology.IsBounded ((twoParamDamping2QMP.atParam ν₀).svPseudospectrum
        dampingUnitWeights (1 / 20)) ∧
      (twoParamDamping2QMP.atParam ν₀).spectralAbscissa < 0 := by
  refine ⟨twoParamDamping2Box_subset_domain, ![72, 80],
    (mem_twoParamDamping2Box_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    twoParamDamping2QMP_isHermitian (by norm_num) (by norm_num),
    twoParamDamping2QMP_isBounded_svPseudospectrum _ dampingUnitWeights (by norm_num) ?_,
    twoParamDamping2QMP_spectralAbscissa_lt_zero (by norm_num) (by norm_num)⟩
  simp only [ParamQuadraticMatrixPoly.atParam_M, twoParamDamping2QMP_M, dampingUnitWeights_wm]
  linarith [one_le_minSingularValue_diagMassMatrix (by decide : 0 < 20)]

end Section5Examples

end Papers.arxiv_2409_04297
