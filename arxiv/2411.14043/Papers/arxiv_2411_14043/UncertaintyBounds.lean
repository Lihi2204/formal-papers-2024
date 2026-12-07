module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.QuantizationMaps
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Phase-Space Uncertainty Bounds and Covariance Positivity

This module formalizes:
1. The Robertson-Schrodinger covariance positivity criterion `V + i Ω ≥ 0`
   (`IsValidCovarianceMatrix`) for 2 × 2 symmetric covariance matrices, together with its
   diagonal specializations (noting the missing factor of 2 in the source's `diag(Δ, Δ)` typo).
2. Explicit refutation of the Appendices B.2 and C.4 Fock-diagonality and zero-mean claims via
   `displacedGaussian 1 1 0` (whose symmetric Weyl quantization is the coherent-state projector
   `|(√2)⁻¹⟩⟨(√2)⁻¹|`), alongside the valid radial Fock-diagonality theorem
   `isFockDiagonal_cgQuantize_of_radial`.
3. The diagonal Weyl/Laguerre generating function `tsum_pow_mul_weylMatrixElem_diag` and 2D
   symplectic Gaussian transform `integral_cexp_neg_mul_norm_sq_symplectic`.
4. The general Cahill-Glauber (`s ≤ 1`) and symmetric Weyl (`γ = 0`) phase-space uncertainty
   necessary conditions for any classical density with finite second moments, verified under
   standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal Topology

/-! ### 1. Quantum Gaussian Covariance Positivity -/

/-- Canonical 2 × 2 symplectic form `Ω = [[0, 1], [-1, 0]]`. -/
def omegaSymp : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Definitional equation for `omegaSymp`. -/
theorem omegaSymp_def : omegaSymp = !![0, 1; -1, 0] := by rfl

/-- Quantum covariance positivity condition: `V` is symmetric and `V + i Ω ≥ 0`. -/
def IsValidCovarianceMatrix (V : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  V.IsSymm ∧ (V.map Complex.ofReal + Complex.I • omegaSymp).PosSemidef

/-- Definitional equation for `IsValidCovarianceMatrix`. -/
theorem isValidCovarianceMatrix_def :
    IsValidCovarianceMatrix = fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      V.IsSymm ∧ (V.map Complex.ofReal + Complex.I • omegaSymp).PosSemidef := by rfl

private lemma hermitian_covMat (a b c : ℝ) :
    ((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal +
      Complex.I • omegaSymp).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaSymp_def]

private lemma star_dotProduct_covMat_mulVec (a b c : ℝ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal +
        Complex.I • omegaSymp) *ᵥ x) =
      ((a : ℂ) * (star (x 0) * x 0) + (b : ℂ) * (star (x 1) * x 1) +
        ((c : ℂ) + Complex.I) * (star (x 0) * x 1) +
        ((c : ℂ) - Complex.I) * (star (x 1) * x 0)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, omegaSymp_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.star_apply, add_zero, mul_zero, mul_one, mul_neg]
  ring

private lemma covMat_quad_re (a b c : ℝ) (x : Fin 2 → ℂ) :
    a * (star x ⬝ᵥ (((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal +
        Complex.I • omegaSymp) *ᵥ x)).re =
      ‖(a : ℂ) * x 0 + ((c : ℂ) + Complex.I) * x 1‖ ^ 2 +
        (a * b - c ^ 2 - 1) * ‖x 1‖ ^ 2 := by
  have h1 : ‖(a : ℂ) * x 0 + ((c : ℂ) + Complex.I) * x 1‖ ^ 2 =
      a ^ 2 * ‖x 0‖ ^ 2 + (c ^ 2 + 1) * ‖x 1‖ ^ 2 +
        2 * a * (x 0 * star (x 1) * ((c : ℂ) - Complex.I)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have hn0 : Complex.normSq ((a : ℂ) * x 0) = a ^ 2 * ‖x 0‖ ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]; ring
    have hn1 : Complex.normSq (((c : ℂ) + Complex.I) * x 1) = (c ^ 2 + 1) * ‖x 1‖ ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (x 1), Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hmul : (a : ℂ) * x 0 * (starRingEnd ℂ) (((c : ℂ) + Complex.I) * x 1) =
        (a : ℂ) * (x 0 * star (x 1) * ((c : ℂ) - Complex.I)) := by
      simp only [map_mul, map_add, starRingEnd_apply]
      simp
      ring
    rw [hn0, hn1, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hre : (star x ⬝ᵥ (((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal +
      Complex.I • omegaSymp) *ᵥ x)).re =
      a * ‖x 0‖ ^ 2 + b * ‖x 1‖ ^ 2 +
        2 * (x 0 * star (x 1) * ((c : ℂ) - Complex.I)).re := by
    rw [star_dotProduct_covMat_mulVec, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1, hre]
  ring

/-- Robertson-Schrodinger positivity criterion `V + i Ω ≥ 0` for 2 × 2 real symmetric matrices. -/
theorem isValidCovarianceMatrix_iff (a b c : ℝ) :
    IsValidCovarianceMatrix !![a, c; c, b] ↔ 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ a * b - c ^ 2 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]
  let M : Matrix (Fin 2) (Fin 2) ℂ := V.map Complex.ofReal + Complex.I • omegaSymp
  have hsymm : V.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  have hherm : M.IsHermitian := hermitian_covMat a b c
  rw [isValidCovarianceMatrix_def]
  constructor
  · rintro ⟨_, hpsd⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have hq : ∀ x : Fin 2 → ℂ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := fun x ↦
      (Complex.le_def.mp (hpsd.2 x)).1
    have ha : 0 ≤ a := by
      have h0 := hq ![1, 0]
      rw [star_dotProduct_covMat_mulVec] at h0
      simpa using h0
    have hb : 0 ≤ b := by
      have h0 := hq ![0, 1]
      rw [star_dotProduct_covMat_mulVec] at h0
      simpa using h0
    have ha_pos : 0 < a := by
      refine lt_of_le_of_ne ha (fun h0 ↦ ?_)
      subst h0
      let x : Fin 2 → ℂ := ![((-(b + 1) / 2 : ℝ) : ℂ) * Complex.I, 1]
      have hx := hq x
      rw [star_dotProduct_covMat_mulVec] at hx
      simp only [Complex.ofReal_zero] at hx
      have hcalc : ((0 : ℂ) * (star (x 0) * x 0) + (b : ℂ) * (star (x 1) * x 1) +
          ((c : ℂ) + Complex.I) * (star (x 0) * x 1) +
          ((c : ℂ) - Complex.I) * (star (x 1) * x 0)).re = -1 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
          mul_one, one_mul, zero_mul, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg]
        simp [Complex.add_re, Complex.mul_re]
        ring
      rw [hcalc] at hx
      linarith
    have hdet : 1 ≤ a * b - c ^ 2 := by
      let x : Fin 2 → ℂ := ![-(c : ℂ) - Complex.I, (a : ℂ)]
      have hx := mul_nonneg ha_pos.le (hq x)
      have hqr := covMat_quad_re a b c x
      change a * (star x ⬝ᵥ (M *ᵥ x)).re = _ at hqr
      rw [hqr] at hx
      have h0 : (a : ℂ) * x 0 + ((c : ℂ) + Complex.I) * x 1 = 0 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have h1 : ‖x 1‖ ^ 2 = a ^ 2 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      rw [h0, norm_zero, sq, mul_zero, zero_add, h1] at hx
      nlinarith [sq_pos_of_pos ha_pos]
    exact ⟨ha, hb, hdet⟩
  · rintro ⟨ha, hb, hdet⟩
    refine ⟨hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x ↦ ?_⟩⟩
    change 0 ≤ star x ⬝ᵥ (M *ᵥ x)
    have ha_pos : 0 < a := by nlinarith [sq_nonneg c]
    have him : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
      rw [star_dotProduct_covMat_mulVec]
      simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.add_re, Complex.mul_re]
      ring
    have hre : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
      have hqr := covMat_quad_re a b c x
      change a * (star x ⬝ᵥ (M *ᵥ x)).re = _ at hqr
      have hrhs : 0 ≤ ‖(a : ℂ) * x 0 + ((c : ℂ) + Complex.I) * x 1‖ ^ 2 +
          (a * b - c ^ 2 - 1) * ‖x 1‖ ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      rw [← hqr] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs ha_pos
    exact Complex.le_def.mpr ⟨hre, by simpa using him.symm⟩

/-- For `V = diag(2Δ, 2Δ)`, covariance positivity holds iff `Δ ≥ 1 / 2`. -/
theorem covariance_diag_two_delta_iff (Δ : ℝ) :
    IsValidCovarianceMatrix !![2 * Δ, 0; 0, 2 * Δ] ↔ 1 / 2 ≤ Δ := by
  rw [isValidCovarianceMatrix_iff]
  constructor
  · rintro ⟨h0, _, h1⟩
    nlinarith
  · intro hΔ
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith

/-- For `V = diag(Δ, Δ)`, covariance positivity holds iff `Δ ≥ 1` (noting `submission.tex:499`
omits the factor of 2 in `diag(2Δ, 2Δ)`). -/
theorem covariance_diag_delta_iff (Δ : ℝ) :
    IsValidCovarianceMatrix !![Δ, 0; 0, Δ] ↔ 1 ≤ Δ := by
  rw [isValidCovarianceMatrix_iff]
  constructor
  · rintro ⟨h0, _, h1⟩
    nlinarith
  · intro hΔ
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith

/-- Explicit refutation of `submission.tex:425`: a valid covariance matrix need not be symplectic.
For `V = diag(2, 2)`, `V + i Ω ≥ 0` holds, yet `V Ω Vᵀ = 4 Ω ≠ Ω`. -/
theorem not_symplectic_diag_two :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
    IsValidCovarianceMatrix V ∧
      V.map Complex.ofReal * omegaSymp * (V.map Complex.ofReal)ᵀ ≠ omegaSymp := by
  intro V
  refine ⟨?_, ?_⟩
  · have h := (covariance_diag_two_delta_iff 1).mpr (by norm_num)
    simpa [V] using h
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
    simp [V, omegaSymp_def, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

/-! ### 2. Refutation of Appendices B.2 & C.4 and Radial Fock-Diagonality -/

/-- Non-radial classical Gaussian density centered at `(q₀, p₀) = (1, 0)`. -/
def nonRadialCounterexample : ℝ × ℝ → ℝ :=
  displacedGaussian 1 1 0

/-- Definitional equation for `nonRadialCounterexample`. -/
theorem nonRadialCounterexample_def :
    nonRadialCounterexample = displacedGaussian 1 1 0 := by rfl

/-- Pointwise evaluation of `nonRadialCounterexample`. -/
@[simp] theorem nonRadialCounterexample_apply (qp : ℝ × ℝ) :
    nonRadialCounterexample qp = displacedGaussian 1 1 0 qp := by rfl

/-- `displacedGaussian 1 1 0` is a normalized classical probability density. -/
theorem isClassicalDensity_nonRadialCounterexample :
    IsClassicalDensity (displacedGaussian 1 1 0) :=
  isClassicalDensity_displacedGaussian one_pos 1 0

/-- Every coherent state `|z⟩` lies in the domain of `qHat`. -/
theorem coherentState_mem_qHat_domain (z : ℂ) :
    SymmetricFock.coherentState z ∈ qHat.domain := by
  rw [qHat_domain, SymmetricFock.coherentState_def]
  exact Submodule.smul_mem _ _ (SymmetricFock.expVec_mem_numberOpSqrt_domain z)

/-- Position expectation value `⟨α | q̂ | α⟩ = √2 * Re(α)` in a coherent state `|α⟩`. -/
theorem inner_coherentState_qHat (α : ℂ) :
    ⟪SymmetricFock.coherentState α,
        qHat ⟨SymmetricFock.coherentState α, coherentState_mem_qHat_domain α⟩⟫_ℂ =
      ((Real.sqrt 2 * α.re : ℝ) : ℂ) := by
  let Ψ := SymmetricFock.coherentState α
  let c : ℂ := Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2)
  have hΨ_def : Ψ = c • SymmetricFock.expVec α := SymmetricFock.coherentState_def α
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← qHat_domain]
    exact coherentState_mem_qHat_domain α
  have hΨ_f : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]; exact hΨ_ns
  have hΨ_c : Ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain := by
    rw [SymmetricFock.createOp_domain]; exact hΨ_ns
  have hΨ_a : Ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain := by
    rw [SymmetricFock.annihilOp_domain]; exact hΨ_ns
  have h_a_exp : SymmetricFock.annihilOp (1 : ℂ)
      ⟨SymmetricFock.expVec α, by
        rw [SymmetricFock.annihilOp_domain]
        exact SymmetricFock.expVec_mem_numberOpSqrt_domain α⟩ =
      α • SymmetricFock.expVec α := by
    simpa using SymmetricFock.annihilOp_expVec (1 : ℂ) α
  have h_a_Ψ : SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_a⟩ = α • Ψ := by
    have hsub : (⟨Ψ, hΨ_a⟩ : (SymmetricFock.annihilOp (1 : ℂ)).domain) =
        c • ⟨SymmetricFock.expVec α,
          by rw [SymmetricFock.annihilOp_domain]
             exact SymmetricFock.expVec_mem_numberOpSqrt_domain α⟩ :=
      Subtype.ext hΨ_def
    rw [hsub, (SymmetricFock.annihilOp (1 : ℂ)).map_smul, h_a_exp, smul_smul, mul_comm c α,
      ← smul_smul, ← hΨ_def]
  have h_inner_a : ⟪Ψ, SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_a⟩⟫_ℂ = α := by
    have hnorm : ⟪Ψ, Ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, SymmetricFock.norm_coherentState α]
      simp
    rw [h_a_Ψ, inner_smul_right, hnorm, mul_one]
  have h_inner_c : ⟪Ψ, SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_c⟩⟫_ℂ = star α := by
    rw [← SymmetricFock.annihilOp_isFormalAdjoint_createOp (1 : ℂ) ⟨Ψ, hΨ_a⟩ ⟨Ψ, hΨ_c⟩,
      ← inner_conj_symm, h_inner_a, starRingEnd_apply]
  have hfield : SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_c⟩ +
        SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_a⟩ :=
    SymmetricFock.fieldOp_apply (1 : ℂ) ⟨Ψ, hΨ_ns⟩
  have hq : qHat ⟨Ψ, coherentState_mem_qHat_domain α⟩ =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩ := by
    rw [qHat_apply]
  rw [hq, hfield, inner_smul_right, inner_add_right, h_inner_c, h_inner_a]
  have hsum : star α + α = ((2 * α.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp [hs2_ne]
  rw [hs2_sq]

/-- Symmetric Weyl quantization of `displacedGaussian 1 1 0` is the coherent-state projector
`|(√2)⁻¹⟩⟨(√2)⁻¹|`. -/
theorem weylQuantize_zero_displacedGaussian_one_eq :
    weylQuantize 0 (displacedGaussian 1 1 0) =
      InnerProductSpace.rankOne ℂ
        (SymmetricFock.coherentState ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        (SymmetricFock.coherentState ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
  have h0 : cgQuantize 0 (gaussianDensity 1) = quantizerOp (-1) 0 := by
    rw [cgQuantize_def, quantizerOp_def]
    refine congrArg weylIntOp (funext fun ξ ↦ ?_)
    rw [cgSymbol_apply, cplxFourier_gaussianDensity one_pos ξ, cgQuantizerKernel_apply]
    simp only [zero_div, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one, star_zero,
      mul_zero, add_zero, Complex.exp_zero]
    rw [Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hdisp : displacedGaussian 1 1 0 = shiftDensity (gaussianDensity 1) (-1) 0 := by
    ext qp
    simp [displacedGaussian_apply, shiftDensity_apply, sub_eq_add_neg]
  have hhint0 : Integrable (cgSymbol 0 (gaussianDensity 1)) volume :=
    (integrable_cgSymbol_gaussianDensity_iff one_pos).mpr (by norm_num)
  let α : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hphase : phaseZ (-1, 0) = -α := by
    simp only [phaseZ_apply, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
      add_zero, neg_div, α]
    rw [div_eq_mul_inv, one_mul]
  rw [weylQuantize_zero_eq_cgQuantize_zero, hdisp, ← cgQuantize_shiftDensity hhint0 (-1) 0, h0,
    quantizerOp_neg_one_eq_rankOne, SymmetricFock.coherentState_zero, hphase, neg_neg]
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.rankOne_apply, map_smul,
    SymmetricFock.weylOp_vacuum_eq_coherentState]
  rw [inner_weylOp_symm (-α) SymmetricFock.vacuum Ψ, neg_neg,
    SymmetricFock.weylOp_vacuum_eq_coherentState]

/-- Explicit refutation of Appendix B.2: `weylQuantize 0 (displacedGaussian 1 1 0)` has nonzero
`⟨0 | · | 1⟩` matrix element and hence is not diagonal in the Fock basis. -/
theorem weylQuantize_zero_displacedGaussian_not_fockDiagonal :
    ⟪fockKet 0, weylQuantize 0 (displacedGaussian 1 1 0) (fockKet 1)⟫_ℂ ≠ 0 := by
  let α : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  rw [weylQuantize_zero_displacedGaussian_one_eq, InnerProductSpace.rankOne_apply,
    inner_smul_right]
  have hcoh : ∀ n : ℕ, ⟪fockKet n, SymmetricFock.coherentState α⟫_ℂ =
      Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
        (α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := fun n ↦ by
    rw [SymmetricFock.coherentState_def, inner_smul_right, inner_fockKet_expVec]
  have h0 : ⟪fockKet 0, SymmetricFock.coherentState α⟫_ℂ ≠ 0 := by
    rw [hcoh 0]
    simp [Complex.exp_ne_zero]
  have h1 : ⟪SymmetricFock.coherentState α, fockKet 1⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm, hcoh 1, starRingEnd_apply, star_ne_zero]
    refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ ?_)
    · simp [α, Real.sqrt_ne_zero'.mpr two_pos]
    · norm_num
  exact mul_ne_zero h1 h0

/-- Explicit refutation of Appendix C.4: `q̂` expectation in `|(√2)⁻¹⟩` equals `1 ≠ 0`. -/
theorem weylQuantize_zero_displacedGaussian_qHat_exp_ne_zero :
    ⟪SymmetricFock.coherentState ((Real.sqrt 2 : ℝ)⁻¹ : ℂ),
        qHat ⟨SymmetricFock.coherentState ((Real.sqrt 2 : ℝ)⁻¹ : ℂ),
          coherentState_mem_qHat_domain ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)⟩⟫_ℂ ≠ 0 := by
  rw [inner_coherentState_qHat]
  have hre : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)).re = (Real.sqrt 2)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]
  exact one_ne_zero

/-- Trace `∑' n, ⟨q̂ |n⟩, Ω₀(displacedGaussian 1 1 0) |n⟩⟩ = 1 ≠ 0`, refuting `Tr(q̂ Ω₀(ρ)) = 0`
in Appendix C.4. -/
theorem tsum_inner_qHat_fockKet_weylQuantize_zero_displacedGaussian :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        weylQuantize 0 (displacedGaussian 1 1 0) (fockKet n)⟫_ℂ) = 1 := by
  let α : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let ψ : SymmetricFock.SymFock ℂ := SymmetricFock.coherentState α
  let qψ : SymmetricFock.SymFock ℂ := qHat ⟨ψ, coherentState_mem_qHat_domain α⟩
  have hterm : ∀ n : ℕ,
      ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
          weylQuantize 0 (displacedGaussian 1 1 0) (fockKet n)⟫_ℂ =
        ⟪ψ, fockBasis n⟫_ℂ * ⟪fockBasis n, qψ⟫_ℂ := fun n ↦ by
    rw [weylQuantize_zero_displacedGaussian_one_eq, InnerProductSpace.rankOne_apply,
      inner_smul_right, fockBasis_apply,
      qHat_isSymmetric ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩
        ⟨ψ, coherentState_mem_qHat_domain α⟩]
  simp_rw [hterm]
  rw [fockBasis.tsum_inner_mul_inner ψ qψ, inner_coherentState_qHat]
  have hre : α.re = (Real.sqrt 2)⁻¹ := by
    dsimp [α]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]

/-- Radial classical densities quantize to Fock-diagonal operators under `cgQuantize s`. -/
theorem isFockDiagonal_cgQuantize_of_radial {s : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (cgSymbol s ρ) volume)
    (hrad : ∃ F : ℝ → ℂ, ∀ ξ : ℂ, cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ = F ‖ξ‖)
    {n m : ℕ} (hnm : n ≠ m) :
    ⟪fockKet n, cgQuantize s ρ (fockKet m)⟫_ℂ = 0 := by
  obtain ⟨F, hF⟩ := hrad
  rw [cgQuantize_def]
  refine inner_fockKet_weylIntOp_radial_ne hint ⟨fun r ↦ F r * (Real.exp ((s / 2) * r ^ 2) : ℂ),
    fun ξ ↦ ?_⟩ hnm
  rw [cgSymbol_apply, hF ξ]

/-! ### 3. Laguerre Generating Function and 2D Symplectic Gaussian Integral -/

/-- Laguerre generating function for diagonal Weyl matrix elements:
`∑' n, r^n W(ξ)_{n,n} = (1 - r)⁻¹ exp (-((1 + r) / (2 * (1 - r))) * ‖ξ‖^2)` for `0 ≤ r < 1`. -/
theorem tsum_pow_mul_weylMatrixElem_diag {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ξ : ℂ) :
    (∑' n : ℕ, (r : ℂ) ^ n * weylMatrixElem ξ n n) =
      ((1 - r : ℝ) : ℂ)⁻¹ * (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖ξ‖ ^ 2) : ℂ) := by
  let a : ℕ × ℕ → ℂ := fun p ↦
    if p.2 ≤ p.1 then
      (r : ℂ) ^ p.1 * (((-1 : ℂ) ^ p.2 / (p.2.factorial : ℂ)) *
        (Nat.choose p.1 p.2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ p.2)
    else 0
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + p.1, p.1)
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have ha_out : ∀ p ∉ Set.range g, a p = 0 := by
    rintro ⟨n, i⟩ hp
    have hnot : ¬ i ≤ n := fun hle ↦
      hp ⟨(i, n - i), Prod.ext (Nat.sub_add_cancel hle) rfl⟩
    simp [a, hnot]
  have hr_norm_c : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hr_norm_r : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_ne : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1mr_pos.ne'
  have hag_val : ∀ i k : ℕ, a (g (i, k)) =
      ((r : ℂ) ^ i * ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) *
        (((k + i).choose i : ℂ) * (r : ℂ) ^ k) := fun i k ↦ by
    dsimp only [a, g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left i k) h), pow_add]
    ring
  have hag_norm : ∀ i k : ℕ, ‖a (g (i, k))‖ =
      (r ^ i * (‖ξ‖ ^ 2) ^ i / (i.factorial : ℝ)) *
        (((k + i).choose i : ℝ) * r ^ k) := fun i k ↦ by
    rw [hag_val, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ξ‖), Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    ring
  have hsum_k_norm : ∀ i : ℕ, Summable (fun k : ℕ ↦ ‖a (g (i, k))‖) := fun i ↦ by
    simp_rw [hag_norm]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one i hr_norm_r).summable.mul_left _
  have hsum_i_norm : Summable (fun i : ℕ ↦ ∑' k : ℕ, ‖a (g (i, k))‖) := by
    have htsum_k : ∀ i : ℕ, (∑' k : ℕ, ‖a (g (i, k))‖) =
        (1 - r)⁻¹ * ((r * ‖ξ‖ ^ 2 / (1 - r)) ^ i / (i.factorial : ℝ)) := fun i ↦ by
      simp_rw [hag_norm, tsum_mul_left,
        (hasSum_choose_mul_geometric_of_norm_lt_one i hr_norm_r).tsum_eq]
      rw [pow_succ', mul_pow, div_pow]
      field_simp [h1mr_pos.ne']
      ring
    simp_rw [htsum_k]
    exact (Real.summable_pow_div_factorial (r * ‖ξ‖ ^ 2 / (1 - r))).mul_left (1 - r)⁻¹
  have hag_prod_norm : Summable (fun p : ℕ × ℕ ↦ ‖a (g p)‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hsum_k_norm, hsum_i_norm⟩
  have hag_summ : Summable (fun p : ℕ × ℕ ↦ a (g p)) := Summable.of_norm hag_prod_norm
  have ha_summ : Summable a := (hg_inj.summable_iff ha_out).mp hag_summ
  have ha_supp : Function.support a ⊆ Set.range g := fun p hp ↦
    by_contra fun hnot ↦ hp (ha_out p hnot)
  have hinner_n : ∀ n : ℕ, (r : ℂ) ^ n * weylMatrixElem ξ n n =
      (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * ∑' i : ℕ, a (n, i) := fun n ↦ by
    rw [weylMatrixElem_diag, mul_left_comm]
    congr 1
    rw [Finset.mul_sum, tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
      have hnot : ¬ i ≤ n := by simp only [Finset.mem_range] at hi; omega
      simp [a, hnot]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [a, hin]
  have htsum_swap : (∑' n : ℕ, ∑' i : ℕ, a (n, i)) =
      ∑' i : ℕ, ∑' k : ℕ, a (g (i, k)) := by
    rw [← ha_summ.tsum_prod, ← hg_inj.tsum_eq ha_supp, hag_summ.tsum_prod]
  have htsum_k_c : ∀ i : ℕ, (∑' k : ℕ, a (g (i, k))) =
      ((1 - (r : ℂ))⁻¹) *
        ((-(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ))) ^ i / (i.factorial : ℂ)) := fun i ↦ by
    have heval : (∑' k : ℕ, a (g (i, k))) =
        ((r : ℂ) ^ i * ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) *
          (1 / (1 - (r : ℂ)) ^ (i + 1)) := by
      simp_rw [hag_val, tsum_mul_left,
        (hasSum_choose_mul_geometric_of_norm_lt_one i hr_norm_c).tsum_eq]
    rw [heval, pow_succ' (1 - (r : ℂ)) i, show -(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        (-1 : ℂ) * (r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) by ring, div_pow, mul_pow, mul_pow]
    field_simp [h1mr_ne]
  simp_rw [hinner_n]
  rw [tsum_mul_left, htsum_swap]
  simp_rw [htsum_k_c, tsum_mul_left]
  have hexp_i : (∑' i : ℕ, (-(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ))) ^ i /
      (i.factorial : ℂ)) =
      Complex.exp (-(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp
      (-(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ)))).tsum_eq
  rw [hexp_i]
  have hexp_comb : (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
      Complex.exp (-(r : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ))) =
      (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖ξ‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [h1mr_ne]
    ring
  rw [mul_left_comm (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ), hexp_comb]
  push_cast
  rfl

/-- 2D symplectic complex Gaussian integral:
`∫ ξ : ℂ, exp (-b ‖ξ‖^2) exp (ξ̄ z - ξ z̄) = (π / b) * exp (-‖z‖^2 / b)` for `b > 0`. -/
theorem integral_cexp_neg_mul_norm_sq_symplectic {b : ℝ} (hb : 0 < b) (z : ℂ) :
    (∫ ξ : ℂ, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (star ξ * z - ξ * star z)) =
      (Real.pi / b : ℂ) * (Real.exp (-(‖z‖ ^ 2 / b)) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 + (2 * Complex.I * z.im) * x)
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2 + (-2 * Complex.I * z.re) * y)
  have hcomp : (∫ ξ : ℂ, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (star ξ * z - ξ * star z)) =
      ∫ p : ℝ × ℝ, f p.1 * g p.2 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
      (fun ξ : ℂ ↦ (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (star ξ * z - ξ * star z))]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    let ξ : ℂ := Complex.measurableEquivRealProd.symm p
    have hξre : ξ.re = p.1 := rfl
    have hξim : ξ.im = p.2 := rfl
    have hnorm : ‖ξ‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hξre, hξim]; ring
    have hsymp : star ξ * z - ξ * star z =
        (2 * Complex.I * z.im) * (p.1 : ℂ) + (-2 * Complex.I * z.re) * (p.2 : ℂ) := by
      apply Complex.ext
      · simp [hξre, hξim]
      · simp [hξre, hξim]; ring
    dsimp only [f, g]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hnorm, hsymp]
    congr 1
    push_cast
    ring
  have hprod : (∫ p : ℝ × ℝ, f p.1 * g p.2) = (∫ x : ℝ, f x) * (∫ y : ℝ, g y) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul f g
  have hre : (-(b : ℂ)).re < 0 := by simpa using hb
  have hx : (∫ x : ℝ, f x) =
      ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((z.im ^ 2 / b : ℝ) : ℂ)) := by
    have hq := integral_cexp_quadratic hre (2 * Complex.I * z.im) 0
    convert hq using 2
    · ext x; simp [f]
    · simp
    · congr 1
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_pow, zero_sub]
      rw [mul_pow, mul_pow, Complex.I_sq]
      field_simp [hbc]
      ring
  have hy : (∫ y : ℝ, g y) =
      ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((z.re ^ 2 / b : ℝ) : ℂ)) := by
    have hq := integral_cexp_quadratic hre (-2 * Complex.I * z.re) 0
    convert hq using 2
    · ext y; simp [g]
    · simp
    · congr 1
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_pow, zero_sub]
      rw [mul_pow, mul_pow, Complex.I_sq]
      field_simp [hbc]
      ring
  have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) / (b : ℂ) := by
    have hne : (Real.pi : ℂ) / (b : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr hb.ne')
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  have hnormz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hcomp, hprod, hx, hy]
  calc
    ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-((z.im ^ 2 / b : ℝ) : ℂ)) *
        (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-((z.re ^ 2 / b : ℝ) : ℂ)))
      = (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ)) *
          (Complex.exp (-((z.im ^ 2 / b : ℝ) : ℂ)) * Complex.exp (-((z.re ^ 2 / b : ℝ) : ℂ))) := by
        ring
    _ = (Real.pi / b : ℂ) * (Real.exp (-(‖z‖ ^ 2 / b)) : ℂ) := by
        rw [hcpow, ← Complex.exp_add, Complex.ofReal_exp, hnormz]
        congr 2
        push_cast
        ring

/-! ### 4. General Phase-Space Uncertainty Necessary Conditions -/

private lemma integrable_real_exp_neg_mul_norm_sq_c {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : ℂ ↦ Real.exp (-b * ‖ξ‖ ^ 2)) volume := by
  have : Fact (0 < b) := ⟨hb⟩
  have hgp : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (Complex.gaussianPlanarMeasure b) :=
    integrable_const 1
  have hvol := (Complex.integrable_gaussianPlanarMeasure_iff hb.le).mp hgp
  have heq : (fun ξ : ℂ ↦ Real.exp (-b * ‖ξ‖ ^ 2)) =
      fun ξ ↦ (Real.pi / b) * (((b / Real.pi) * Real.exp (-b * ‖ξ‖ ^ 2)) • (1 : ℝ)) := by
    ext ξ
    rw [smul_eq_mul, mul_one]
    field_simp [hb.ne', Real.pi_ne_zero]
  rw [heq]
  exact hvol.const_mul (Real.pi / b)

private lemma summable_pow_mul_inner_diag
    (T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (r : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖T‖)
    fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_comm ‖T‖]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 n)
  calc
    ‖⟪fockKet n, T (fockKet n)⟫_ℂ‖ ≤ ‖fockKet n‖ * ‖T (fockKet n)‖ := norm_inner_le_norm _ _
    _ = ‖T (fockKet n)‖ := by rw [norm_fockKet, one_mul]
    _ ≤ ‖T‖ * ‖fockKet n‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [norm_fockKet, mul_one]

private lemma summable_pow_mul_re_inner_diag
    (T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ r ^ n * (⟪fockKet n, T (fockKet n)⟫_ℂ).re) := by
  have hsum := Complex.reCLM.summable (summable_pow_mul_inner_diag T hr0 hr1)
  refine hsum.congr fun n ↦ ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma cgQuantize_pow_re_inner_eq {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hint : Integrable (cgSymbol s ρ) volume)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (∑' n : ℕ, (1 - ε) ^ n * (⟪fockKet n, cgQuantize s ρ (fockKet n)⟫_ℂ).re) =
      (2 / (2 - (1 + s) * ε)) *
        ∫ qp : ℝ × ℝ, ρ qp * Real.exp (-(ε / (2 - (1 + s) * ε)) * (qp.1 ^ 2 + qp.2 ^ 2)) := by
  let r : ℝ := 1 - ε
  let A : ℝ := 2 - (1 + s) * ε
  let b : ℝ := (1 + r) / (2 * (1 - r)) - s / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hb_eq : b = A / (2 * (1 - r)) := by dsimp [b, A, r]; field_simp [hε_pos.ne']; ring
  have hb_pos : 0 < b := by rw [hb_eq]; exact div_pos hA_pos (by linarith)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let T := cgQuantize s ρ
  have heval_c : (∑' n : ℕ, (r : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ) =
      ((2 / A : ℝ) : ℂ) *
        ∫ qp : ℝ × ℝ, ((ρ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) : ℝ) : ℂ) := by
    have hT : T = weylIntOp (cgSymbol s ρ) := by dsimp only [T]; rw [cgQuantize_def]
    have hinner_n : ∀ n : ℕ, (r : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ =
        ∫ ξ : ℂ, cgSymbol s ρ ξ * ((r : ℂ) ^ n * weylMatrixElem ξ n n) := fun n ↦ by
      rw [hT, inner_fockKet_weylIntOp hint n n, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      ring
    simp_rw [hinner_n]
    have hf_int : ∀ n : ℕ, Integrable
        (fun ξ : ℂ ↦ cgSymbol s ρ ξ * ((r : ℂ) ^ n * weylMatrixElem ξ n n)) volume :=
      fun n ↦ by
        refine (hint.norm.mul_const (r ^ n)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
        · exact hint.aestronglyMeasurable.mul
            ((continuous_const.mul (continuous_weylMatrixElem n n)).aestronglyMeasurable)
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_nonneg hr0 n) (norm_weylMatrixElem_le_one ξ n n))
            (norm_nonneg _)
    have hfn_norm : Summable
        (fun n : ℕ ↦ ∫ ξ : ℂ, ‖cgSymbol s ρ ξ * ((r : ℂ) ^ n * weylMatrixElem ξ n n)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left (∫ ξ : ℂ, ‖cgSymbol s ρ ξ‖))
      calc
        ∫ ξ : ℂ, ‖cgSymbol s ρ ξ * ((r : ℂ) ^ n * weylMatrixElem ξ n n)‖
          ≤ ∫ ξ : ℂ, ‖cgSymbol s ρ ξ‖ * r ^ n := by
            refine integral_mono (hf_int n).norm (hint.norm.mul_const (r ^ n)) fun ξ ↦ ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (pow_nonneg hr0 n) (norm_weylMatrixElem_le_one ξ n n))
              (norm_nonneg _)
        _ = (∫ ξ : ℂ, ‖cgSymbol s ρ ξ‖) * r ^ n := integral_mul_const _ _
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hfn_norm]
    have h_integrand : (fun ξ : ℂ ↦
        ∑' n : ℕ, cgSymbol s ρ ξ * ((r : ℂ) ^ n * weylMatrixElem ξ n n)) =
        fun ξ : ℂ ↦ ((Real.pi : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ)⁻¹) *
          ∫ qp : ℝ × ℝ, (ρ qp : ℂ) * ((Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) *
            Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) := by
      ext ξ
      rw [tsum_mul_left, tsum_pow_mul_weylMatrixElem_diag hr0 hr1 ξ, cgSymbol_apply,
        cplxFourier_apply]
      have hexp_b : (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
          (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖ξ‖ ^ 2) : ℂ) =
          (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        dsimp [b]
        ring
      have hrearr :
          ((Real.pi : ℂ)⁻¹ *
              ∫ qp : ℝ × ℝ,
                (ρ qp : ℂ) * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) *
            (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
            (((1 - r : ℝ) : ℂ)⁻¹ * (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖ξ‖ ^ 2) : ℂ)) =
          ((Real.pi : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ)⁻¹) *
            ((∫ qp : ℝ × ℝ,
                (ρ qp : ℂ) * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) *
              (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ)) := by
        rw [← hexp_b]
        ring
      rw [hrearr, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
      dsimp only
      ring
    rw [h_integrand, integral_const_mul]
    let K : ℂ × (ℝ × ℝ) → ℂ := fun p ↦ (ρ p.2 : ℂ) * ((Real.exp (-b * ‖p.1‖ ^ 2) : ℂ) *
      Complex.exp (star p.1 * phaseZ p.2 - p.1 * star (phaseZ p.2)))
    have hK_int : Integrable K (volume.prod volume) := by
      have hdom : Integrable (fun p : ℂ × (ℝ × ℝ) ↦ Real.exp (-b * ‖p.1‖ ^ 2) * ρ p.2)
          (volume.prod volume) :=
        (integrable_real_exp_neg_mul_norm_sq_c hb_pos).mul_prod hρ.integrable
      have hmeas : AEStronglyMeasurable K (volume.prod volume) := by
        have hm1 : AEStronglyMeasurable (fun p : ℂ × (ℝ × ℝ) ↦ (ρ p.2 : ℂ))
            (volume.prod volume) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            hρ.integrable.aestronglyMeasurable).comp_snd
        have hm2 : Continuous (fun p : ℂ × (ℝ × ℝ) ↦
            (Real.exp (-b * ‖p.1‖ ^ 2) : ℂ) *
              Complex.exp (star p.1 * phaseZ p.2 - p.1 * star (phaseZ p.2))) := by
          refine (Complex.continuous_ofReal.comp ?_).mul (Complex.continuous_exp.comp ?_)
          · fun_prop
          · exact ((continuous_star.comp continuous_fst).mul
              (continuous_phaseZ.comp continuous_snd)).sub
              (continuous_fst.mul ((continuous_star.comp continuous_phaseZ).comp continuous_snd))
        exact hm1.mul hm2.aestronglyMeasurable
      refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
      have hsymp_norm : ‖Complex.exp (star p.1 * phaseZ p.2 - p.1 * star (phaseZ p.2))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre0 : (star p.1 * phaseZ p.2 - p.1 * star (phaseZ p.2)).re = 0 := by simp
        rw [hre0, Real.exp_zero]
      dsimp only [K]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ.nonneg p.2),
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hsymp_norm, mul_one, mul_comm]
    rw [MeasureTheory.integral_integral_swap hK_int]
    have hinner_qp : ∀ qp : ℝ × ℝ,
        (∫ ξ : ℂ, K (ξ, qp)) =
          ((Real.pi / b : ℝ) : ℂ) *
            ((ρ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) : ℝ) : ℂ) :=
      fun qp ↦ by
        dsimp only [K]
        rw [integral_const_mul, integral_cexp_neg_mul_norm_sq_symplectic hb_pos (phaseZ qp),
          phaseZ_norm_sq]
        have harg : -(((qp.1 ^ 2 + qp.2 ^ 2) / 2) / b) = -(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2) := by
          rw [hb_eq]
          have h1mr' : 1 - r = ε := by dsimp [r]; ring
          rw [h1mr']
          field_simp [hA_pos.ne', hε_pos.ne']
        rw [harg]
        push_cast
        ring
    dsimp only [K] at hinner_qp
    simp_rw [hinner_qp]
    rw [integral_const_mul]
    have hcoef : ((Real.pi : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ)⁻¹) * ((Real.pi / b : ℝ) : ℂ) =
        ((2 / A : ℝ) : ℂ) := by
      have h1mr' : 1 - r = ε := by dsimp [r]; ring
      have hb_c : (b : ℂ) = (A : ℂ) / (2 * (ε : ℂ)) := by
        rw [hb_eq, h1mr']; push_cast; rfl
      have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      rw [h1mr']
      push_cast
      rw [hb_c]
      field_simp [hpi_ne, hAc, hεc]
    rw [← mul_assoc, hcoef]
  have hreal_int : Integrable (fun qp : ℝ × ℝ ↦
      ρ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2))) volume := by
    refine hρ.integrable.mono' ?_ (ae_of_all _ fun qp ↦ ?_)
    · exact hρ.integrable.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
    · have hexp_le : Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg hε_pos.le hA_pos.le))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Real.norm_of_nonneg (mul_nonneg (hρ.nonneg qp) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (hρ.nonneg qp) hexp_le
  have hcomm := Complex.ofRealCLM.integral_comp_comm hreal_int
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm, ← Complex.ofReal_mul] at heval_c
  have hre_map := Complex.reCLM.map_tsum (summable_pow_mul_inner_diag T hr0 hr1)
  simp only [Complex.reCLM_apply] at hre_map
  have hre_term : ∀ n : ℕ, ((r : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ).re =
      r ^ n * (⟪fockKet n, T (fockKet n)⟫_ℂ).re := fun n ↦ by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hre_eq := congrArg Complex.re heval_c
  simp only [Complex.ofReal_re] at hre_eq
  change (∑' n : ℕ, r ^ n * (⟪fockKet n, T (fockKet n)⟫_ℂ).re) = _
  rw [← hre_eq, hre_map]
  exact tsum_congr fun n ↦ (hre_term n).symm

/-- Any positive `s`-ordered Cahill-Glauber quantization of a classical probability density for
`s ≤ 1` with integrable symbol is automatically trace-class with unit trace, hence a valid
quantum state (`submission.tex:325, 397, 504, 595`). -/
theorem isQuantumState_cgQuantize_of_isPositive {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hint : Integrable (cgSymbol s ρ) volume)
    (hpos : (cgQuantize s ρ).IsPositive) :
    IsQuantumState (cgQuantize s ρ) := by
  let T := cgQuantize s ρ
  let a : ℕ → ℝ := fun n ↦ (⟪fockKet n, T (fockKet n)⟫_ℂ).re
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hpos.re_inner_self_nonneg (fockKet n)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let A : ℕ → ℝ := fun k ↦ 2 - (1 + s) * ε k
  let F : ℕ → ℝ × ℝ → ℝ := fun k qp ↦
    ρ qp * Real.exp (-(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2))
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_half : ∀ k : ℕ, ε k ≤ 1 / 2 := fun k ↦ by
    dsimp [ε]
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hA_ge1 : ∀ k : ℕ, 1 ≤ A k := fun k ↦ by
    dsimp [A]; nlinarith [hε_pos k, hε_half k]
  have hA_pos : ∀ k : ℕ, 0 < A k := fun k ↦ lt_of_lt_of_le zero_lt_one (hA_ge1 k)
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦ by
    refine hρ.integrable.mono' ?_ (ae_of_all _ fun qp ↦ ?_)
    · exact hρ.integrable.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
    · have hexp_le : Real.exp (-(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (hε_pos k).le (hA_pos k).le))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Real.norm_of_nonneg (mul_nonneg (hρ.nonneg qp) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (hρ.nonneg qp) hexp_le
  have hF_le_one : ∀ k : ℕ, ∫ qp : ℝ × ℝ, F k qp ≤ 1 := fun k ↦ by
    calc
      ∫ qp : ℝ × ℝ, F k qp ≤ ∫ qp : ℝ × ℝ, ρ qp := by
        refine integral_mono (hF_int k) hρ.integrable fun qp ↦ ?_
        have hexp_le : Real.exp (-(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg (hε_pos k).le (hA_pos k).le))
            (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        exact mul_le_of_le_one_right (hρ.nonneg qp) hexp_le
      _ = 1 := hρ.integral_eq_one
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA_tend : Tendsto A atTop (𝓝 2) := by
    have h : Tendsto (fun k : ℕ ↦ 2 - (1 + s) * ε k) atTop (𝓝 (2 - (1 + s) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_tend)
    simpa only [mul_zero, sub_zero] using h
  have h2A_tend : Tendsto (fun k : ℕ ↦ 2 / A k) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ ↦ 2 / A k) atTop (𝓝 (2 / 2)) :=
      tendsto_const_nhds.div hA_tend (by norm_num)
    simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ 1 := fun N ↦ by
    have hbound_k : ∀ k : ℕ, (1 - ε k) ^ N * ∑ n ∈ Finset.range N, a n ≤ 2 / A k := fun k ↦ by
      have hr0 : 0 ≤ 1 - ε k := by linarith [hε_half k]
      have hr1 : 1 - ε k < 1 := by linarith [hε_pos k]
      have hsumm := summable_pow_mul_re_inner_diag T hr0 hr1
      calc
        (1 - ε k) ^ N * ∑ n ∈ Finset.range N, a n
            = ∑ n ∈ Finset.range N, (1 - ε k) ^ N * a n := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.range N, (1 - ε k) ^ n * a n := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hpow : (1 - ε k) ^ N ≤ (1 - ε k) ^ n :=
              pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_range.mp hn).le
            exact mul_le_mul_of_nonneg_right hpow (ha_nonneg n)
        _ ≤ ∑' n : ℕ, (1 - ε k) ^ n * a n :=
            hsumm.sum_le_tsum (Finset.range N) fun n _ ↦
              mul_nonneg (pow_nonneg hr0 n) (ha_nonneg n)
        _ = (2 / A k) * ∫ qp : ℝ × ℝ, F k qp :=
            cgQuantize_pow_re_inner_eq hs hρ hint (hε_pos k) (hε_half k)
        _ ≤ (2 / A k) * 1 :=
            mul_le_mul_of_nonneg_left (hF_le_one k) (div_nonneg zero_le_two (hA_pos k).le)
        _ = 2 / A k := mul_one _
    have hl_tend :
        Tendsto (fun k : ℕ ↦ (1 - ε k) ^ N * ∑ n ∈ Finset.range N, a n) atTop
          (𝓝 (∑ n ∈ Finset.range N, a n)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 - ε k) ^ N * ∑ n ∈ Finset.range N, a n) atTop
          (𝓝 ((1 - 0) ^ N * ∑ n ∈ Finset.range N, a n)) :=
        ((tendsto_const_nhds.sub hε_tend).pow N).mul_const _
      simpa only [sub_zero, one_pow, one_mul] using h1
    exact le_of_tendsto_of_tendsto hl_tend h2A_tend (Eventually.of_forall hbound_k)
  have ha_sum : Summable a := summable_of_sum_range_le ha_nonneg hrange_le
  have ha_tsum_le : ∑' n : ℕ, a n ≤ 1 := Real.tsum_le_of_sum_range_le ha_nonneg hrange_le
  have hT_tc :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule :=
    (hpos.summable_re_inner_iff_mem_traceClass fockBasis).mp
      (by simpa only [fockBasis_apply, RCLike.re_to_complex] using ha_sum)
  have hF_tend : Tendsto (fun k : ℕ ↦ ∫ qp : ℝ × ℝ, F k qp) atTop (𝓝 1) := by
    rw [← hρ.integral_eq_one]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence ρ
      (fun k ↦ (hF_int k).aestronglyMeasurable) hρ.integrable
      (fun k ↦ ae_of_all _ fun qp ↦ ?_) (ae_of_all _ fun qp ↦ ?_)
    · have hexp_le : Real.exp (-(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (hε_pos k).le (hA_pos k).le))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Real.norm_of_nonneg (mul_nonneg (hρ.nonneg qp) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (hρ.nonneg qp) hexp_le
    · have hdiv : Tendsto (fun k : ℕ ↦ -(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2)) atTop (𝓝 0) := by
        have h := ((hε_tend.div hA_tend (by norm_num)).neg).mul_const (qp.1 ^ 2 + qp.2 ^ 2)
        rw [zero_div, neg_zero, zero_mul] at h
        exact h
      have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(ε k / A k) * (qp.1 ^ 2 + qp.2 ^ 2)))
          atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hdiv
        rw [Real.exp_zero] at h
        exact h
      have hm := hexp.const_mul (ρ qp)
      rw [mul_one] at hm
      exact hm
  have hprod_tend : Tendsto (fun k : ℕ ↦ (2 / A k) * ∫ qp : ℝ × ℝ, F k qp) atTop (𝓝 1) := by
    simpa only [one_mul] using h2A_tend.mul hF_tend
  have h_one_le : 1 ≤ ∑' n : ℕ, a n := by
    refine le_of_tendsto hprod_tend (Eventually.of_forall fun k ↦ ?_)
    have hr0 : 0 ≤ 1 - ε k := by linarith [hε_half k]
    have hr1 : 1 - ε k < 1 := by linarith [hε_pos k]
    have hsumm := summable_pow_mul_re_inner_diag T hr0 hr1
    rw [← cgQuantize_pow_re_inner_eq hs hρ hint (hε_pos k) (hε_half k)]
    exact hsumm.tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_left (ha_nonneg n) (pow_le_one₀ hr0 hr1.le)) ha_sum
  have ha_tsum_eq : ∑' n : ℕ, a n = 1 := le_antisymm ha_tsum_le h_one_le
  have htr_eq : T.operatorTrace = 1 := by
    have hre_tr := hpos.tsum_re_inner_eq_re_operatorTrace fockBasis
    simp only [fockBasis_apply, RCLike.re_to_complex] at hre_tr
    have ha_eq' : (∑' n : ℕ, (⟪fockKet n, T (fockKet n)⟫_ℂ).re) = 1 := ha_tsum_eq
    rw [ha_eq'] at hre_tr
    rw [hpos.operatorTrace_eq_ofReal_re, RCLike.re_to_complex, ← hre_tr]
    simp
  exact ⟨hpos, hT_tc, htr_eq⟩

/-- Any positive symmetric Weyl quantization (`γ = 0`) of a classical probability density with
integrable real Fourier transform is automatically trace-class with unit trace, hence a valid
quantum state (`submission.tex:325, 504`). -/
theorem isQuantumState_weylQuantize_zero_of_isPositive {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume)
    (hpos : (weylQuantize 0 ρ).IsPositive) :
    IsQuantumState (weylQuantize 0 ρ) := by
  have hint_w : Integrable (Function.uncurry (weylSymbol 0 ρ)) volume := by
    refine hint.congr (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, weylSymbol_apply]
    simp
  have hint_cg : Integrable (cgSymbol 0 ρ) volume :=
    (integrable_weylSymbol_zero_iff_cgSymbol_zero ρ).mp hint_w
  rw [weylQuantize_zero_eq_cgQuantize_zero] at hpos ⊢
  exact isQuantumState_cgQuantize_of_isPositive (s := 0) (by norm_num) hρ hint_cg hpos

/-- General Cahill-Glauber uncertainty bound (`s ≤ 1`): if `varQ ρ + varP ρ < 1 + s` for a
classical probability density `ρ` with finite second moments and integrable `cgSymbol s ρ`, then
`cgQuantize s ρ` is not a positive operator (`¬ IsPositive`) and `Δ_q Δ_p < (1 + s) / 2`
(`submission.tex:397, 595`). -/
theorem not_isPositive_cgQuantize_of_var_sum_lt {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (cgSymbol s ρ) volume) (hvar : varQ ρ + varP ρ < 1 + s) :
    ¬ (cgQuantize s ρ).IsPositive ∧
      Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2 := by
  refine ⟨fun hpos ↦ ?_, sqrt_varQ_mul_sqrt_varP_lt_of_sum_lt hρ hvar⟩
  have hqs := isQuantumState_cgQuantize_of_isPositive hs hρ hint hpos
  have hV_nonneg : 0 ≤ varQ ρ + varP ρ := add_nonneg (varQ_nonneg hρ) (varP_nonneg hρ)
  have h1s_pos : 0 < 1 + s := by linarith
  let ρ₀ : ℝ × ℝ → ℝ := centerDensity ρ
  have hρ₀ : IsClassicalDensity ρ₀ := isClassicalDensity_centerDensity hρ
  have hmom₀ : HasFiniteSecondMoments ρ₀ := hasFiniteSecondMoments_centerDensity hρ hmom
  have hmq₀ : meanQ ρ₀ = 0 := meanQ_centerDensity hρ hmom
  have hmp₀ : meanP ρ₀ = 0 := meanP_centerDensity hρ hmom
  have hvar₀ : varQ ρ₀ + varP ρ₀ = varQ ρ + varP ρ := by
    rw [varQ_centerDensity hρ hmom, varP_centerDensity hρ hmom]
  have hint₀ : Integrable (cgSymbol s ρ₀) volume := by
    dsimp only [ρ₀]
    rw [centerDensity_def]
    exact (integrable_cgSymbol_shiftDensity_iff s ρ (meanQ ρ) (meanP ρ)).mpr hint
  have hqs₀ : IsQuantumState (cgQuantize s ρ₀) := by
    rw [← cgQuantize_centerDensity hint]
    have hconj := hqs.conj_linearIsometryEquiv (SymmetricFock.weylOp (-phaseZ (meanQ ρ, meanP ρ)))
    simpa [SymmetricFock.weylOp_symm] using hconj
  let V : ℝ := varQ ρ + varP ρ
  let ε : ℝ := min (1 / 2) (((1 + s) - V) / (1 + s) ^ 2)
  let r : ℝ := 1 - ε
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (sq_pos_of_pos h1s_pos))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_ratio : ε ≤ ((1 + s) - V) / (1 + s) ^ 2 := min_le_right _ _
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
  let A : ℝ := 2 - (1 + s) * ε
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  let T₀ := cgQuantize s ρ₀
  have hupper : (∑' n : ℕ, r ^ n * (⟪fockKet n, T₀ (fockKet n)⟫_ℂ).re) ≤ 1 := by
    have hsumm_re : Summable (fun n : ℕ ↦ (⟪fockKet n, T₀ (fockKet n)⟫_ℂ).re) := by
      simpa only [fockBasis_apply, RCLike.re_to_complex] using
        ContinuousLinearMap.summable_re_inner_of_mem_traceClass hqs₀.traceClass fockBasis
    have hsumm_r_re := summable_pow_mul_re_inner_diag T₀ hr0 (by dsimp [r]; linarith)
    calc
      ∑' n : ℕ, r ^ n * (⟪fockKet n, T₀ (fockKet n)⟫_ℂ).re
        ≤ ∑' n : ℕ, (⟪fockKet n, T₀ (fockKet n)⟫_ℂ).re :=
          hsumm_r_re.tsum_le_tsum
            (fun n ↦ mul_le_of_le_one_left (hqs₀.re_inner_self_nonneg (fockKet n))
              (pow_le_one₀ hr0 hr_le1))
            hsumm_re
      _ = 1 := hqs₀.tsum_fockKet_re_inner_eq_one
  have hre_eq : (∑' n : ℕ, r ^ n * (⟪fockKet n, T₀ (fockKet n)⟫_ℂ).re) =
      (2 / A) * ∫ qp : ℝ × ℝ, ρ₀ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) :=
    cgQuantize_pow_re_inner_eq hs hρ₀ hint₀ hε_pos hε_half
  have hreal_int : Integrable (fun qp : ℝ × ℝ ↦
      ρ₀ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2))) volume := by
    refine hρ₀.integrable.mono' ?_ (ae_of_all _ fun qp ↦ ?_)
    · exact hρ₀.integrable.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
    · have hexp_le : Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg hε_pos.le hA_pos.le))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Real.norm_of_nonneg (mul_nonneg (hρ₀.nonneg qp) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (hρ₀.nonneg qp) hexp_le
  have hlin_int : Integrable
      (fun qp : ℝ × ℝ ↦ ρ₀ qp - (ε / A) * ((qp.1 ^ 2 + qp.2 ^ 2) * ρ₀ qp)) volume :=
    hρ₀.integrable.sub (hmom₀.integrable_radius_sq.const_mul (ε / A))
  have hmono : (∫ qp : ℝ × ℝ, ρ₀ qp - (ε / A) * ((qp.1 ^ 2 + qp.2 ^ 2) * ρ₀ qp)) ≤
      ∫ qp : ℝ × ℝ, ρ₀ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) := by
    refine integral_mono hlin_int hreal_int fun qp ↦ ?_
    have hexp := Real.add_one_le_exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2))
    have hmul := mul_le_mul_of_nonneg_left hexp (hρ₀.nonneg qp)
    linarith
  have hlin_val : (∫ qp : ℝ × ℝ, ρ₀ qp - (ε / A) * ((qp.1 ^ 2 + qp.2 ^ 2) * ρ₀ qp)) =
      1 - (ε / A) * V := by
    rw [integral_sub hρ₀.integrable (hmom₀.integrable_radius_sq.const_mul (ε / A)),
      integral_const_mul, hρ₀.integral_eq_one]
    have hq_sq := integrable_q_sq_mul_of_hasFiniteSecondMoments hρ₀ hmom₀
    have hp_sq := integrable_p_sq_mul_of_hasFiniteSecondMoments hρ₀ hmom₀
    have hrad_val : (∫ qp : ℝ × ℝ, (qp.1 ^ 2 + qp.2 ^ 2) * ρ₀ qp) = varQ ρ₀ + varP ρ₀ := by
      have hexp : (fun qp : ℝ × ℝ ↦ (qp.1 ^ 2 + qp.2 ^ 2) * ρ₀ qp) =
          fun qp ↦ qp.1 ^ 2 * ρ₀ qp + qp.2 ^ 2 * ρ₀ qp := by ext qp; ring
      rw [hexp, integral_add hq_sq hp_sq, varQ_eq_secondMoment_sub_sq hρ₀ hmom₀,
        varP_eq_secondMoment_sub_sq hρ₀ hmom₀, hmq₀, hmp₀]
      ring
    rw [hrad_val, hvar₀]
  have hstrict : 1 < (2 / A) * (1 - (ε / A) * V) := by
    have hdiff : (2 / A) * (1 - (ε / A) * V) - 1 =
        (ε * (2 * ((1 + s) - V) - (1 + s) ^ 2 * ε)) / A ^ 2 := by
      field_simp [hA_pos.ne']
      dsimp [A]
      ring
    have hnum_pos : 0 < 2 * ((1 + s) - V) - (1 + s) ^ 2 * ε := by
      have h1 : (1 + s) ^ 2 * ε ≤ (1 + s) - V := by
        have he := mul_le_mul_of_nonneg_left hε_ratio (sq_nonneg (1 + s))
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos h1s_pos).ne'] at he
      linarith
    have hpos_diff : 0 < (ε * (2 * ((1 + s) - V) - (1 + s) ^ 2 * ε)) / A ^ 2 :=
      div_pos (mul_pos hε_pos hnum_pos) (sq_pos_of_pos hA_pos)
    linarith
  have hlower : 1 < (2 / A) * ∫ qp : ℝ × ℝ, ρ₀ qp * Real.exp (-(ε / A) * (qp.1 ^ 2 + qp.2 ^ 2)) :=
    lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left (hlin_val ▸ hmono) (by positivity))
  linarith [hre_eq, hupper, hlower]

/-- General Cahill-Glauber uncertainty bound (`s ≤ 1`): if `varQ ρ + varP ρ < 1 + s` for a
classical probability density `ρ` with finite second moments and integrable `cgSymbol s ρ`, then
`cgQuantize s ρ` cannot be a quantum state, and `Δ_q Δ_p < (1 + s) / 2`. -/
theorem not_isQuantumState_cgQuantize_of_var_sum_lt {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (cgSymbol s ρ) volume) (hvar : varQ ρ + varP ρ < 1 + s) :
    ¬ IsQuantumState (cgQuantize s ρ) ∧ Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2 :=
  have h := not_isPositive_cgQuantize_of_var_sum_lt hs hρ hmom hint hvar
  ⟨fun hqs ↦ h.1 hqs.isPositive, h.2⟩

/-- Equal-variance non-positivity specialization of the Cahill-Glauber uncertainty bound
(`s ≤ 1`). -/
theorem not_isPositive_cgQuantize_of_eq_var_mul_lt {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (cgSymbol s ρ) volume) (heq : varQ ρ = varP ρ)
    (hmul : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2) :
    ¬ (cgQuantize s ρ).IsPositive := by
  have hvar : varQ ρ + varP ρ < 1 + s := by
    have hsq : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) = varQ ρ := by
      rw [← heq, Real.mul_self_sqrt (varQ_nonneg hρ)]
    linarith
  exact (not_isPositive_cgQuantize_of_var_sum_lt hs hρ hmom hint hvar).1

/-- Equal-variance specialization of the Cahill-Glauber uncertainty bound (`s ≤ 1`). -/
theorem not_isQuantumState_cgQuantize_of_eq_var_mul_lt {s : ℝ} (hs : s ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (cgSymbol s ρ) volume) (heq : varQ ρ = varP ρ)
    (hmul : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2) :
    ¬ IsQuantumState (cgQuantize s ρ) :=
  fun hqs ↦ not_isPositive_cgQuantize_of_eq_var_mul_lt hs hρ hmom hint heq hmul hqs.isPositive

/-- Automatic-integrability non-positivity specialization of the Cahill-Glauber uncertainty bound
for `s < 0`. -/
theorem not_isPositive_cgQuantize_of_neg_var_sum_lt {s : ℝ} (hs : s < 0) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hvar : varQ ρ + varP ρ < 1 + s) :
    ¬ (cgQuantize s ρ).IsPositive ∧
      Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2 :=
  not_isPositive_cgQuantize_of_var_sum_lt (hs.le.trans zero_le_one) hρ hmom
    (integrable_cgSymbol_of_neg hs hρ) hvar

/-- Automatic-integrability specialization of the Cahill-Glauber uncertainty bound for `s < 0`. -/
theorem not_isQuantumState_cgQuantize_of_neg_var_sum_lt {s : ℝ} (hs : s < 0) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hvar : varQ ρ + varP ρ < 1 + s) :
    ¬ IsQuantumState (cgQuantize s ρ) ∧ Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < (1 + s) / 2 :=
  have h := not_isPositive_cgQuantize_of_neg_var_sum_lt hs hρ hmom hvar
  ⟨fun hqs ↦ h.1 hqs.isPositive, h.2⟩

/-- For `s ≤ -1`, `1 + s ≤ 0`, so `varQ ρ + varP ρ < 1 + s` is vacuous for classical densities
(`submission.tex:398`). -/
theorem var_sum_not_lt_of_le_neg_one {s : ℝ} (hs : s ≤ -1) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) : ¬ (varQ ρ + varP ρ < 1 + s) := by
  linarith [varQ_nonneg hρ, varP_nonneg hρ]

/-- General Weyl (`γ = 0`) uncertainty bound (`submission.tex:325, 504`): if
`varQ ρ + varP ρ < 1` for a classical density `ρ` with finite second moments and integrable real
Fourier transform, then `weylQuantize 0 ρ` is not a positive operator and `Δ_q Δ_p < 1 / 2`. -/
theorem not_isPositive_weylQuantize_zero_of_var_sum_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume)
    (hvar : varQ ρ + varP ρ < 1) :
    ¬ (weylQuantize 0 ρ).IsPositive ∧
      Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < 1 / 2 := by
  have hint_w : Integrable (Function.uncurry (weylSymbol 0 ρ)) volume := by
    refine hint.congr (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, weylSymbol_apply]
    simp
  have hint_cg : Integrable (cgSymbol 0 ρ) volume :=
    (integrable_weylSymbol_zero_iff_cgSymbol_zero ρ).mp hint_w
  rw [weylQuantize_zero_eq_cgQuantize_zero]
  simpa using not_isPositive_cgQuantize_of_var_sum_lt (s := 0) (by norm_num) hρ hmom hint_cg
    (by simpa using hvar)

/-- General Weyl (`γ = 0`) uncertainty bound: if `varQ ρ + varP ρ < 1` for a classical density
`ρ` with finite second moments and integrable real Fourier transform, then `weylQuantize 0 ρ` is
not a quantum state and `Δ_q Δ_p < 1 / 2`. -/
theorem not_isQuantumState_weylQuantize_zero_of_var_sum_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume)
    (hvar : varQ ρ + varP ρ < 1) :
    ¬ IsQuantumState (weylQuantize 0 ρ) ∧ Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < 1 / 2 :=
  have h := not_isPositive_weylQuantize_zero_of_var_sum_lt hρ hmom hint hvar
  ⟨fun hqs ↦ h.1 hqs.isPositive, h.2⟩

/-- Equal-variance non-positivity specialization of the symmetric Weyl (`γ = 0`) uncertainty bound
(`submission.tex:325`). -/
theorem not_isPositive_weylQuantize_zero_of_eq_var_mul_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume)
    (heq : varQ ρ = varP ρ) (hmul : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < 1 / 2) :
    ¬ (weylQuantize 0 ρ).IsPositive := by
  have hvar : varQ ρ + varP ρ < 1 := by
    have hsq : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) = varQ ρ := by
      rw [← heq, Real.mul_self_sqrt (varQ_nonneg hρ)]
    linarith
  exact (not_isPositive_weylQuantize_zero_of_var_sum_lt hρ hmom hint hvar).1

/-- Equal-variance specialization of the symmetric Weyl (`γ = 0`) uncertainty bound. -/
theorem not_isQuantumState_weylQuantize_zero_of_eq_var_mul_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (hmom : HasFiniteSecondMoments ρ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume)
    (heq : varQ ρ = varP ρ) (hmul : Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < 1 / 2) :
    ¬ IsQuantumState (weylQuantize 0 ρ) :=
  fun hqs ↦ not_isPositive_weylQuantize_zero_of_eq_var_mul_lt hρ hmom hint heq hmul hqs.isPositive

/-- Joint-satisfiability non-vacuity witness for `not_isPositive_cgQuantize_of_var_sum_lt`
for every `-1 < s ≤ 1`, using the isotropic Gaussian `gaussianDensity (3 / (2 * (1 + s)))`. -/
theorem exists_not_isPositive_cgQuantize_of_var_sum_lt {s : ℝ} (hsm1 : -1 < s) (hs1 : s ≤ 1) :
    ∃ ρ : ℝ × ℝ → ℝ,
      IsClassicalDensity ρ ∧ HasFiniteSecondMoments ρ ∧ Integrable (cgSymbol s ρ) volume ∧
        varQ ρ + varP ρ < 1 + s ∧ ¬ (cgQuantize s ρ).IsPositive := by
  have h1s : 0 < 1 + s := by linarith
  let lam : ℝ := 3 / (2 * (1 + s))
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hsl : s * lam < 1 := by
    dsimp [lam]
    rw [mul_div_assoc', div_lt_one (by positivity)]
    linarith
  have hvar : varQ (gaussianDensity lam) + varP (gaussianDensity lam) < 1 + s := by
    rw [varQ_gaussianDensity hlam, varP_gaussianDensity hlam]
    have hsum : (2 * lam)⁻¹ + (2 * lam)⁻¹ = lam⁻¹ := by ring
    have hinv : lam⁻¹ = 2 * (1 + s) / 3 := by
      dsimp [lam]; field_simp [h1s.ne']
    rw [hsum, hinv]
    linarith
  refine ⟨gaussianDensity lam, isClassicalDensity_gaussianDensity hlam,
    hasFiniteSecondMoments_gaussianDensity hlam,
    (integrable_cgSymbol_gaussianDensity_iff hlam).mpr hsl, hvar, ?_⟩
  exact (not_isPositive_cgQuantize_of_var_sum_lt hs1
    (isClassicalDensity_gaussianDensity hlam) (hasFiniteSecondMoments_gaussianDensity hlam)
    ((integrable_cgSymbol_gaussianDensity_iff hlam).mpr hsl) hvar).1

/-- Joint-satisfiability non-vacuity witness for `not_isQuantumState_cgQuantize_of_var_sum_lt`
for every `-1 < s ≤ 1`, using the isotropic Gaussian `gaussianDensity (3 / (2 * (1 + s)))`. -/
theorem exists_not_isQuantumState_cgQuantize_of_var_sum_lt {s : ℝ} (hsm1 : -1 < s) (hs1 : s ≤ 1) :
    ∃ ρ : ℝ × ℝ → ℝ,
      IsClassicalDensity ρ ∧ HasFiniteSecondMoments ρ ∧ Integrable (cgSymbol s ρ) volume ∧
        varQ ρ + varP ρ < 1 + s ∧ ¬ IsQuantumState (cgQuantize s ρ) := by
  obtain ⟨ρ, hρ, hmom, hint, hvar, hnot⟩ := exists_not_isPositive_cgQuantize_of_var_sum_lt hsm1 hs1
  exact ⟨ρ, hρ, hmom, hint, hvar, fun hqs ↦ hnot hqs.isPositive⟩

/-- Joint-satisfiability non-vacuity witness for
`not_isPositive_weylQuantize_zero_of_var_sum_lt`, using the squeezed centered Gaussian
`gaussianDensity 2`. -/
theorem exists_not_isPositive_weylQuantize_zero_of_var_sum_lt :
    ∃ ρ : ℝ × ℝ → ℝ,
      IsClassicalDensity ρ ∧ HasFiniteSecondMoments ρ ∧
        Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume ∧
        varQ ρ + varP ρ < 1 ∧ ¬ (weylQuantize 0 ρ).IsPositive := by
  have hlam : (0 : ℝ) < 2 := by norm_num
  have hint_cg : Integrable (cgSymbol 0 (gaussianDensity 2)) volume :=
    (integrable_cgSymbol_gaussianDensity_iff hlam).mpr (by norm_num)
  have hint_w : Integrable (Function.uncurry (weylSymbol 0 (gaussianDensity 2))) volume :=
    (integrable_weylSymbol_zero_iff_cgSymbol_zero (gaussianDensity 2)).mpr hint_cg
  have hint_rf : Integrable
      (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (gaussianDensity 2 qp : ℂ)) p.1 p.2) volume := by
    refine hint_w.congr (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, weylSymbol_apply]
    simp
  have hvar : varQ (gaussianDensity 2) + varP (gaussianDensity 2) < 1 := by
    rw [varQ_gaussianDensity hlam, varP_gaussianDensity hlam]
    norm_num
  exact ⟨gaussianDensity 2, isClassicalDensity_gaussianDensity hlam,
    hasFiniteSecondMoments_gaussianDensity hlam, hint_rf, hvar,
    (not_isPositive_weylQuantize_zero_of_var_sum_lt (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam) hint_rf hvar).1⟩

/-- Joint-satisfiability non-vacuity witness for
`not_isQuantumState_weylQuantize_zero_of_var_sum_lt`, using the squeezed centered Gaussian
`gaussianDensity 2`. -/
theorem exists_not_isQuantumState_weylQuantize_zero_of_var_sum_lt :
    ∃ ρ : ℝ × ℝ → ℝ,
      IsClassicalDensity ρ ∧ HasFiniteSecondMoments ρ ∧
        Integrable (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) volume ∧
        varQ ρ + varP ρ < 1 ∧ ¬ IsQuantumState (weylQuantize 0 ρ) := by
  obtain ⟨ρ, hρ, hmom, hint, hvar, hnot⟩ := exists_not_isPositive_weylQuantize_zero_of_var_sum_lt
  exact ⟨ρ, hρ, hmom, hint, hvar, fun hqs ↦ hnot hqs.isPositive⟩

end Papers.arxiv_2411_14043
