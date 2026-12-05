module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.SharpDispersive
public import Papers.arxiv_2406_04441.ModelExamples
public import PaperLib.Analysis.Fourier.Uncertainty.MultidimHardy
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Hardy Uncertainty Principle for Degenerate Schrödinger Semigroups

This module formalizes Section 5 (Theorem 5.1, `\label{T:hardy}`) of Nicola Garofalo and
Alessandra Lunardi, *"Schrödinger semigroups and the Hörmander hypoellipticity condition"*,
`arXiv:2406.04441v1` (2024), together with the conjugation correction in `\eqref{redisguise}` and
the Ornstein–Uhlenbeck critical-threshold sharpness witness, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Distortion conjugation matrix & `\eqref{redisguise}`**: `distortionConjMat`,
  `distortionConjMat_def`, `det_distortionConjMat`, `schrodingerSemigroup_fourier_redisguise`,
  `distortionConjMat_kolmogorov_one_ne_one`, and the literal `\eqref{redisguise}` / `\eqref{beauty}`
  disproof `schrodingerSemigroup_fourier_redisguise_unconjugated_ne`.
* **Theorem 5.1 (`\label{T:hardy}`) — Hardy uncertainty principle**:
  `schrodinger_hardy_uncertainty`, `schrodinger_hardy_uncertainty_L2`, and
  `schrodinger_hardy_uncertainty_schwartz`.
* **Critical-threshold sharpness witness**: `schrodinger_hardy_uncertainty_critical_witness`
  constructs an explicit nonzero Ornstein–Uhlenbeck chirped Gaussian at the critical threshold
  `s = π / √(ab) = 1`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator SchwartzMap

section ExponentialHelpers

private theorem exp_smul_one_raw {m : ℕ} (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Real.exp r • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hdiag : r • (1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal (fun _ ↦ r) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hdiag2 : Real.exp r • (1 : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.diagonal (fun _ ↦ Real.exp r) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, hdiag2, Matrix.exp_diagonal]
  simp [← Real.exp_eq_exp_ℝ]

end ExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

section Helpers

private theorem norm_cexp_imag_div_four (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ) / 4)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.div_ofNat_re]

private theorem exp_neg_smul_mul_exp_smul {m : ℕ} (B : MatR m) (t : ℝ) :
    NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left (-t)).smul_right t),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_smul_one {m : ℕ} (r : ℝ) :
    NormedSpace.exp (r • (1 : MatR m)) = Real.exp r • (1 : MatR m) :=
  exp_smul_one_raw r

end Helpers

section RedisguiseAndConjugation

/-- Conjugation matrix `U(t) = e^{tB} Q(t)⁻¹ e^{-tB} Q(t)` relating the spatial distortion
`K(t) = 4π t⁻¹ Q(t) e^{-tB}` to the Fourier-disguise frequency map `(4π)⁻¹ Q(t)⁻¹ e^{tB}`. -/
noncomputable def distortionConjMat {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ * NormedSpace.exp ((-t) • B) * covMatrix Q B t

/-- Definitional expansion of `distortionConjMat`. -/
theorem distortionConjMat_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    distortionConjMat Q B t =
      NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ * NormedSpace.exp ((-t) • B) *
        covMatrix Q B t := by
  simp only [distortionConjMat]

/-- Under the Hörmander condition and `t > 0`, the conjugation matrix `U(t)` is unimodular:
`det U(t) = 1`. -/
theorem det_distortionConjMat {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    (distortionConjMat Q B t).det = 1 := by
  have hdet_ne : (covMatrix Q B t).det ≠ 0 := (hH t ht).det_pos.ne'
  rw [distortionConjMat_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_exp_smul, det_exp_smul, neg_mul]
  field_simp [hdet_ne, (Real.exp_pos (t * B.trace)).ne']
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem distortionConjMat_mul_disguise {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) (x : ESp m) :
    (distortionConjMat Q B t).mulVec
      ((4 * Real.pi)⁻¹ • ((covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp))) =
    (t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp := by
  let Qt := covMatrix Q B t
  have hQt : IsUnit Qt.det := (Matrix.isUnit_iff_isUnit_det Qt).mp (hH t ht).isUnit
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hKinv : (spatialDistortion Q B t)⁻¹ =
      (4 * Real.pi * t⁻¹)⁻¹ • (NormedSpace.exp (t • B) * Qt⁻¹) := by
    have hmul : spatialDistortion Q B t *
        ((4 * Real.pi * t⁻¹)⁻¹ • (NormedSpace.exp (t • B) * Qt⁻¹)) = 1 := by
      rw [spatialDistortion_apply]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_inv_cancel₀ (mul_ne_zero hpi (inv_ne_zero ht.ne')), one_smul,
        ← mul_assoc, mul_assoc Qt, exp_neg_smul_mul_exp_smul, mul_one,
        Matrix.mul_nonsing_inv Qt hQt]
    exact Matrix.inv_eq_right_inv hmul
  have hscalar : t⁻¹ * (4 * Real.pi * t⁻¹)⁻¹ = (4 * Real.pi)⁻¹ := by
    field_simp [ht.ne', Real.pi_ne_zero]
  rw [hKinv, smul_smul, hscalar, Matrix.mulVec_smul, Matrix.smul_mulVec]
  congr 1
  calc distortionConjMat Q B t *ᵥ
        ((covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp))
      = ((distortionConjMat Q B t * (covMatrix Q B t)⁻¹) *
          NormedSpace.exp (t • B)).mulVec x.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (NormedSpace.exp (t • B) * Qt⁻¹).mulVec x.ofLp := by
        congr 1
        rw [distortionConjMat_def]
        dsimp only [Qt]
        calc (NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ * NormedSpace.exp ((-t) • B) *
              covMatrix Q B t) * (covMatrix Q B t)⁻¹ * NormedSpace.exp (t • B)
            = NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ * NormedSpace.exp ((-t) • B) *
                (covMatrix Q B t * (covMatrix Q B t)⁻¹) * NormedSpace.exp (t • B) := by
              simp only [mul_assoc]
          _ = NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ *
                (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) := by
              rw [Matrix.mul_nonsing_inv _ hQt, mul_one, mul_assoc]
          _ = NormedSpace.exp (t • B) * (covMatrix Q B t)⁻¹ := by
              rw [exp_neg_smul_mul_exp_smul, mul_one]

/-- **Spatial distortion Fourier representation (`\eqref{redisguise}`)**: expresses `𝒯(t) φ(x)` in
terms of `t⁻¹ K(t)⁻¹ x` (with `K(t) = 4π t⁻¹ Q(t) e^{-tB}`) conjugated by
`U(t) = distortionConjMat Q B t = e^{tB} Q(t)⁻¹ e^{-tB} Q(t)`. -/
theorem schrodingerSemigroup_fourier_redisguise {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroup Q B t ⇑φ x =
      (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
        ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I *
          ((star ((NormedSpace.exp (t • B)).mulVec x.ofLp) ⬝ᵥ
            (covMatrix Q B t)⁻¹.mulVec
              ((NormedSpace.exp (t • B)).mulVec x.ofLp) : ℝ) : ℂ) / 4) *
        𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦
          φ y * Complex.exp (Complex.I *
            ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4))
          (WithLp.toLp 2 ((distortionConjMat Q B t)⁻¹.mulVec
            ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp))) := by
  rw [schrodingerSemigroup_fourier_disguise hH ht φ x]
  refine congrArg _ (congrArg _ ?_)
  ext i
  let v : Fin m → ℝ := (4 * Real.pi)⁻¹ •
      ((covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp))
  have hunit : IsUnit (distortionConjMat Q B t).det := by
    rw [det_distortionConjMat hH ht]; exact isUnit_one
  have hmul_id : (distortionConjMat Q B t)⁻¹.mulVec ((distortionConjMat Q B t).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (distortionConjMat Q B t) hunit,
      Matrix.one_mulVec]
  change v i =
    ((distortionConjMat Q B t)⁻¹.mulVec ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp)) i
  rw [← distortionConjMat_mul_disguise hH ht x, hmul_id]

/-- **Kolmogorov `n = 1` non-commutation witness**: for the degenerate Kolmogorov equation in
`ℝ²`, `Q(1)` and `e^B` do not commute, so
`U(1) = distortionConjMat (kolmogorovQ 1) (kolmogorovB 1) 1` has entry `(0, 0)` equal to `7 ≠ 1`
and therefore `U(1) ≠ 1`. -/
theorem distortionConjMat_kolmogorov_one_ne_one :
    distortionConjMat (kolmogorovQ 1) (kolmogorovB 1) 1 ≠ 1 := by
  let Q1 : MatR 2 := !![(1 : ℝ), 1 / 2; 1 / 2, 1 / 3]
  let Q1inv : MatR 2 := !![(4 : ℝ), -6; -6, 12]
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hQ1 : covMatrix (kolmogorovQ 1) (kolmogorovB 1) 1 = Q1 := by
    rw [covMatrix_kolmogorov]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q1, h0, h1]
  have hQ1_mul : Q1 * Q1inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q1, Q1inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ1_inv : (covMatrix (kolmogorovQ 1) (kolmogorovB 1) 1)⁻¹ = Q1inv := by
    rw [hQ1]
    exact Matrix.inv_eq_right_inv hQ1_mul
  have hEp : NormedSpace.exp ((1 : ℝ) • kolmogorovB 1) = !![(1 : ℝ), 0; 1, 1] := by
    rw [exp_smul_kolmogorovB, kolmogorovB_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h0, h1]
  have hEm : NormedSpace.exp ((-1 : ℝ) • kolmogorovB 1) = !![(1 : ℝ), 0; -1, 1] := by
    rw [exp_smul_kolmogorovB, kolmogorovB_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h0, h1]
  have hU00 : distortionConjMat (kolmogorovQ 1) (kolmogorovB 1) 1 0 0 = 7 := by
    rw [distortionConjMat_def, hEp, hQ1_inv, hEm, hQ1]
    norm_num [Q1, Q1inv, Matrix.mul_apply, Fin.sum_univ_two]
  intro heq
  have h00 := congrArg (fun M : MatR 2 ↦ M 0 0) heq
  rw [hU00] at h00
  norm_num at h00

/-- **Section 5 `\eqref{redisguise}` / `\eqref{beauty}` Erratum Counterexample**: the literal
unconjugated identities printed in `\eqref{redisguise}` (`main.tex:1024–1027`) and `\eqref{beauty}`
(`main.tex:1029–1037`) fail when `Q(t)` and `e^{tB}` do not commute. On the `n = 1` degenerate
Kolmogorov model `(kolmogorovQ 1, kolmogorovB 1)` at `t = 1`, with the chirped self-dual Gaussian
`φ(z) = exp(-π‖z‖²) exp(-i ⟨Q(1)⁻¹ z, z⟩ / 4)` and `y = e₀`, `x = K(1) y`, the true value
`|𝒯(1) φ(x)|` carries `U(1)⁻¹ y = (-2, 5)` (`‖U(1)⁻¹ y‖² = 29`) rather than `y` (`‖y‖² = 1`),
refuting both `\eqref{redisguise}` and `\eqref{beauty}` under all standing hypotheses. -/
theorem schrodingerSemigroup_fourier_redisguise_unconjugated_ne :
    let Q := kolmogorovQ 1
    let B := kolmogorovB 1
    let t : ℝ := 1
    let φ : 𝓢(EuclideanSpace ℝ (Fin (1 + 1)), ℂ) :=
      quadChirpSchwartz (-(covMatrix Q B t)⁻¹)
        (SchwartzMap.gaussian (b := (Real.pi : ℂ)) Real.pi_pos)
    let ψ : EuclideanSpace ℝ (Fin (1 + 1)) → ℂ := fun z ↦
      φ z * Complex.exp (Complex.I *
        ((star z.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec z.ofLp : ℝ) : ℂ) / 4)
    let y : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin (1 + 1)) :=
      WithLp.toLp 2 ((spatialDistortion Q B t).mulVec y.ofLp)
    Q.PosSemidef ∧ HormanderCondition Q B ∧
      schrodingerSemigroup Q B t ⇑φ x ≠
        (((4 * Real.pi : ℝ) ^ (-((1 + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((1 + 1 : ℕ) : ℂ) * Real.pi / 4) *
          ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I *
            ((star ((NormedSpace.exp (t • B)).mulVec x.ofLp) ⬝ᵥ
              (covMatrix Q B t)⁻¹.mulVec
                ((NormedSpace.exp (t • B)).mulVec x.ofLp) : ℝ) : ℂ) / 4) *
          𝓕 ψ (WithLp.toLp 2 ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp)) ∧
      ‖𝓕 ψ (t⁻¹ • y)‖ ≠
        (4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) * Real.sqrt (covMatrix Q B t).det *
          ‖schrodingerSemigroup Q B t ⇑φ x‖ := by
  intro Q B t φ ψ y x
  have hH : HormanderCondition Q B := hormanderCondition_kolmogorov 1
  have hQ : Q.PosSemidef := hH.posSemidef
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  let Q1 : MatR 2 := !![(1 : ℝ), 1 / 2; 1 / 2, 1 / 3]
  let Q1inv : MatR 2 := !![(4 : ℝ), -6; -6, 12]
  have hQ1 : covMatrix Q B t = Q1 := by
    dsimp only [Q, B, t]
    rw [covMatrix_kolmogorov]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q1, h0, h1]
  have hQ1_mul : Q1 * Q1inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q1, Q1inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ1_inv : (covMatrix Q B t)⁻¹ = Q1inv := by
    rw [hQ1]; exact Matrix.inv_eq_right_inv hQ1_mul
  have hEp : NormedSpace.exp (t • B) = !![(1 : ℝ), 0; 1, 1] := by
    dsimp only [B, t]; rw [exp_smul_kolmogorovB, kolmogorovB_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
  have hEm : NormedSpace.exp ((-t) • B) = !![(1 : ℝ), 0; -1, 1] := by
    dsimp only [B, t]; rw [exp_smul_kolmogorovB, kolmogorovB_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
  have hU1 : distortionConjMat Q B t = !![(7 : ℝ), 3; -5, -2] := by
    rw [distortionConjMat_def, hEp, hQ1_inv, hEm, hQ1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q1, Q1inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hU1_mul : distortionConjMat Q B t * !![(-2 : ℝ), -3; 5, 7] = 1 := by
    rw [hU1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hU1_inv : (distortionConjMat Q B t)⁻¹ = !![(-2 : ℝ), -3; 5, 7] :=
    Matrix.inv_eq_right_inv hU1_mul
  have hψ_eq : ψ = (gaussianPiInnerProduct : ESp (1 + 1) → ℂ) := by
    ext z
    dsimp only [ψ, φ]
    rw [← quadChirp_apply, quadChirpSchwartz_apply, mul_assoc, quadChirp_neg_mul_self, mul_one,
      SchwartzMap.gaussian_apply, gaussianPiInnerProduct_apply]
    congr 1; push_cast; ring
  have hK_unit : IsUnit (spatialDistortion Q B t) := isUnit_spatialDistortion hH zero_lt_one
  have harg : (t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp = y.ofLp := by
    dsimp only [x, t]
    rw [inv_one, one_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hK_unit), Matrix.one_mulVec]
  have hF_y : ‖𝓕 ψ (t⁻¹ • y)‖ = Real.exp (-Real.pi) := by
    have hty : t⁻¹ • y = y := by dsimp only [t]; simp
    rw [hty, hψ_eq, fourier_gaussianPiInnerProduct, gaussianPiInnerProduct_eq_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hy_norm : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y]
    rw [hy_norm, mul_one]
  have hUinv_y :
      WithLp.toLp 2 ((distortionConjMat Q B t)⁻¹.mulVec
        ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp)) =
        WithLp.toLp 2 ![-2, 5] := by
    rw [harg, hU1_inv]
    ext i
    fin_cases i <;> simp [y, Matrix.mulVec, dotProduct]
  have hF_Uy :
      ‖𝓕 ψ (WithLp.toLp 2 ((distortionConjMat Q B t)⁻¹.mulVec
        ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp)))‖ = Real.exp (-29 * Real.pi) := by
    rw [hUinv_y, hψ_eq, fourier_gaussianPiInnerProduct, gaussianPiInnerProduct_eq_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnorm29 : ‖(WithLp.toLp 2 ![-2, 5] : ESp (1 + 1))‖ ^ 2 = 29 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num
    rw [hnorm29]
    congr 1
    ring
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t zero_lt_one).det_pos
  have hscale_cancel :
      ((4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) * Real.sqrt (covMatrix Q B t).det) *
        ((4 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det) = 1 := by
    have h4pi : (4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) *
        (4 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity),
        show ((1 + 1 : ℕ) : ℝ) / 2 + -((1 + 1 : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc ((4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) * Real.sqrt (covMatrix Q B t).det) *
          ((4 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det)
        = ((4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) *
            (4 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2)) *
            (Real.sqrt (covMatrix Q B t).det / Real.sqrt (covMatrix Q B t).det) := by ring
      _ = 1 * 1 := by rw [h4pi, div_self (Real.sqrt_pos.mpr hdet_pos).ne']
      _ = 1 := mul_one 1
  have hnorm_T :
      ‖schrodingerSemigroup Q B t ⇑φ x‖ =
        ((4 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det) *
          Real.exp (-29 * Real.pi) := by
    rw [schrodingerSemigroup_fourier_redisguise hH zero_lt_one φ x]
    dsimp only [ψ]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_imag_div_four, mul_one,
      Complex.norm_exp, show (-Complex.I * ((1 + 1 : ℕ) : ℂ) * Real.pi / 4).re = 0 by simp,
      Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv]
    change _ * ‖𝓕 ψ (WithLp.toLp 2 ((distortionConjMat Q B t)⁻¹.mulVec
        ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp)))‖ = _
    rw [hF_Uy]
  have hbeauty_ne :
      ‖𝓕 ψ (t⁻¹ • y)‖ ≠
        (4 * Real.pi) ^ (((1 + 1 : ℕ) : ℝ) / 2) * Real.sqrt (covMatrix Q B t).det *
          ‖schrodingerSemigroup Q B t ⇑φ x‖ := by
    rw [hF_y, hnorm_T, ← mul_assoc, hscale_cancel, one_mul]
    exact ne_of_gt (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]))
  refine ⟨hQ, hH, ?_, hbeauty_ne⟩
  intro hred
  apply hbeauty_ne
  have hred_norm := congrArg norm hred
  have harg_vec : WithLp.toLp 2 ((t⁻¹ • (spatialDistortion Q B t)⁻¹).mulVec x.ofLp) = t⁻¹ • y := by
    rw [harg]
    ext i
    simp [t]
  rw [harg_vec, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_imag_div_four, mul_one,
    Complex.norm_exp, show (-Complex.I * ((1 + 1 : ℕ) : ℂ) * Real.pi / 4).re = 0 by simp,
    Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv] at hred_norm
  rw [hred_norm, ← mul_assoc, hscale_cancel, one_mul]

end RedisguiseAndConjugation

section HardyUncertainty

private lemma ae_eq_zero_of_memLp_two_of_fourier_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf_int : Integrable f volume) (hf_mem2 : MemLp f 2 volume)
    (hF : ∀ ξ : E, 𝓕 f ξ = 0) :
    f =ᵐ[volume] 0 := by
  let u : Lp ℂ 2 (volume : Measure E) := hf_mem2.toLp f
  have hFu_zero : (fourierTransformLp E 2 le_rfl u : E → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [fourierTransformLp_eq_fourier_ae le_rfl hf_int hf_mem2] with ξ hξ
    rw [hξ, hF ξ, Pi.zero_apply]
  have hFu_lp : fourierTransformLp E 2 le_rfl u = 0 := by
    refine Lp.ext ?_
    filter_upwards [hFu_zero, Lp.coeFn_zero ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure E)]
      with ξ h1 h2
    rw [h1, h2]
  have hunit_zero : (𝓕 u : Lp ℂ 2 (volume : Measure E)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [(fourierTransformLp_two_eq u).symm,
      EventuallyEq.of_eq (congrArg (fun v : Lp ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure E) ↦
        (v : E → ℂ)) hFu_lp),
      Lp.coeFn_zero ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure E),
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hu_norm : ‖u‖ = 0 := by
    have hnorm : ‖(𝓕 u : Lp ℂ 2 (volume : Measure E))‖ = ‖u‖ :=
      (Lp.fourierTransformₗᵢ E ℂ).norm_map u
    rw [← hnorm, hunit_zero, norm_zero]
  have hu_zero : u = 0 := norm_eq_zero.mp hu_norm
  filter_upwards [hf_mem2.coeFn_toLp,
    EventuallyEq.of_eq (congrArg (fun v : Lp ℂ 2 (volume : Measure E) ↦ (v : E → ℂ)) hu_zero),
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2 h3
  rw [← h1, h2, h3]

private lemma exists_stronglyMeasurable_ae_eq_forall_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf_meas : AEStronglyMeasurable f volume) {a C : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    ∃ f' : E → ℂ, StronglyMeasurable f' ∧ f' =ᵐ[volume] f ∧
      ∀ x : E, ‖f' x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
  have hC : 0 ≤ C := MeasureTheory.nonneg_of_ae_norm_le_gaussian hf
  let g : E → ℂ := hf_meas.mk f
  let S : Set E := {x : E | ‖g x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)}
  have hS_meas : MeasurableSet S :=
    measurableSet_le hf_meas.stronglyMeasurable_mk.norm.measurable
      (by fun_prop : Continuous fun x : E ↦ C * Real.exp (-a * ‖x‖ ^ 2)).measurable
  let f' : E → ℂ := Set.indicator S g
  refine ⟨f', hf_meas.stronglyMeasurable_mk.indicator hS_meas, ?_, fun x ↦ ?_⟩
  · filter_upwards [hf_meas.ae_eq_mk, hf] with x hx_mk hx_bd
    have hxS : x ∈ S := by
      change ‖hf_meas.mk f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)
      rwa [← hx_mk]
    simp [f', Set.indicator_of_mem hxS, g, hx_mk]
  · by_cases hxS : x ∈ S
    · dsimp only [f']
      rw [Set.indicator_of_mem hxS]
      exact hxS
    · simp only [f', Set.indicator_of_notMem hxS, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le

private lemma exists_unitDet_slice_coords {m : ℕ} [NeZero m] {U : MatR m} (hU : U.det = 1) :
    ∃ d' : ℕ, ∃ μ₀ : ℝ, ∃ Ψ : (ℝ × ESp d') ≃L[ℝ] ESp m,
      1 ≤ μ₀ ∧
      (∀ p q : ℝ × ESp d', ⟪Ψ p, Ψ q⟫_ℝ = p.1 * q.1 + ⟪p.2, q.2⟫_ℝ) ∧
      (∀ p : ℝ × ESp d', ‖Ψ p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2) ∧
      (∀ p : ℝ × ESp d',
        μ₀ * p.1 ^ 2 + ‖WithLp.toLp 2 (U.mulVec (Ψ (0, p.2)).ofLp)‖ ^ 2 =
          ‖WithLp.toLp 2 (U.mulVec (Ψ p).ofLp)‖ ^ 2) ∧
      MeasurePreserving Ψ (volume.prod volume) volume := by
  let M : MatR m := Uᵀ * U
  have hM : M.IsHermitian := by
    ext i j
    simp [M, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  let μ : Fin m → ℝ := hM.eigenvalues
  let b_eig : OrthonormalBasis (Fin m) ℝ (ESp m) := hM.eigenvectorBasis
  have hμ_nonneg : ∀ j : Fin m, 0 ≤ μ j := fun j ↦ by
    have heq := hM.eigenvalues_eq j
    simp only [star_trivial, M, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose] at heq
    have hsum : RCLike.re ((Uᵀ *ᵥ (U *ᵥ (hM.eigenvectorBasis j).ofLp)) ⬝ᵥ
        (hM.eigenvectorBasis j).ofLp) =
        ∑ i : Fin m, ((U.mulVec (hM.eigenvectorBasis j).ofLp) i) ^ 2 := by
      simp only [RCLike.re_to_real, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun x _ ↦ by ring
    dsimp only [μ]
    rw [heq, hsum]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hM_det : M.det = 1 := by
    dsimp only [M]; rw [Matrix.det_mul, Matrix.det_transpose, hU, mul_one]
  have hprod : ∏ j : Fin m, μ j = 1 := by
    have hd := hM.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
    rw [← hd, hM_det]
  have hμ_pos : ∀ j : Fin m, 0 < μ j := fun j ↦ by
    refine lt_of_le_of_ne (hμ_nonneg j) (fun h0 ↦ ?_)
    have hp0 : ∏ i : Fin m, μ i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
    linarith
  have hex_j₀ : ∃ j₀ : Fin m, 1 ≤ μ j₀ := by
    by_contra hlt
    push Not at hlt
    have hrest : ∏ j ∈ Finset.univ.erase (0 : Fin m), μ j ≤ 1 :=
      (Finset.prod_induction μ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
        ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨(hμ_pos j).le, (hlt j).le⟩).2
    have hplt : ∏ j : Fin m, μ j < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ (0 : Fin m))]
      nlinarith [hlt 0, hμ_pos 0]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let e₀ : ESp m := b_eig j₀
  have he₀_norm : ‖e₀‖ = 1 := b_eig.orthonormal.1 j₀
  have he₀_ne : e₀ ≠ 0 := b_eig.orthonormal.ne_zero j₀
  let E' : Submodule ℝ (ESp m) := (Submodule.span ℝ {e₀})ᗮ
  let d' : ℕ := Module.finrank ℝ E'
  let e' : E' ≃ₗᵢ[ℝ] ESp d' := (stdOrthonormalBasis ℝ E').repr
  let Ψ_lin : (ℝ × ESp d') →ₗ[ℝ] ESp m :=
    { toFun := fun p ↦ p.1 • e₀ + (e'.symm p.2 : ESp m)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, map_smul,
          Submodule.coe_smul, RingHom.id_apply, smul_add] }
  have horth : ∀ y' : ESp d', ⟪e₀, (e'.symm y').1⟫_ℝ = 0 := fun y' ↦ by
    have hy' : (e'.symm y').1 ∈ (Submodule.span ℝ ({e₀} : Set (ESp m)))ᗮ := (e'.symm y').2
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e₀) hy'
  have hΨ_inner : ∀ p q : ℝ × ESp d', ⟪Ψ_lin p, Ψ_lin q⟫_ℝ = p.1 * q.1 + ⟪p.2, q.2⟫_ℝ := by
    intro p q
    dsimp only [Ψ_lin, LinearMap.coe_mk, AddHom.coe_mk]
    have hq0 : ⟪e₀, (e'.symm q.2).1⟫_ℝ = 0 := horth q.2
    have hp0 : ⟪(e'.symm p.2).1, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth p.2
    have hpq : ⟪(e'.symm p.2).1, (e'.symm q.2).1⟫_ℝ = ⟪p.2, q.2⟫_ℝ := e'.symm.inner_map_map p.2 q.2
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
      hq0, hp0, hpq]
    simp only [conj_trivial, mul_one, mul_zero, add_zero, zero_add]
  have hΨ_norm : ∀ p : ℝ × ESp d', ‖Ψ_lin p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := fun p ↦ by
    rw [← real_inner_self_eq_norm_sq, hΨ_inner p p, real_inner_self_eq_norm_sq]
    ring
  have hΨ_inj : Function.Injective Ψ_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have h0 := hΨ_norm p
    rw [hp, norm_zero, sq, zero_mul] at h0
    have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg ‖p.2‖]
    have hp2 : p.2 = 0 := norm_le_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg ‖p.2‖])
    exact Prod.ext hp1 hp2
  have hfinrank : Module.finrank ℝ (ℝ × ESp d') = Module.finrank ℝ (ESp m) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
    have hsp : Module.finrank ℝ (Submodule.span ℝ ({e₀} : Set (ESp m))) = 1 :=
      finrank_span_singleton he₀_ne
    have horth_dim :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e₀} : Set (ESp m)))
    dsimp only [d', E']
    omega
  let Ψ_equiv : (ℝ × ESp d') ≃ₗ[ℝ] ESp m :=
    LinearEquiv.ofBijective Ψ_lin
      ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hΨ_inj⟩
  let Ψ : (ℝ × ESp d') ≃L[ℝ] ESp m := Ψ_equiv.toContinuousLinearEquiv
  have hΨ_apply : ∀ p : ℝ × ESp d', Ψ p = p.1 • e₀ + (e'.symm p.2 : ESp m) := fun _ ↦ rfl
  have hΨ_quad : ∀ p : ℝ × ESp d',
      μ j₀ * p.1 ^ 2 + ‖WithLp.toLp 2 (U.mulVec (Ψ (0, p.2)).ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (U.mulVec (Ψ p).ofLp)‖ ^ 2 := by
    intro p
    let w : ESp m := (e'.symm p.2 : ESp m)
    have hnorm_U : ∀ v : ESp m, ‖WithLp.toLp 2 (U.mulVec v.ofLp)‖ ^ 2 =
        star v.ofLp ⬝ᵥ M.mulVec v.ofLp := fun v ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, M, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have heig_vec : M.mulVec e₀.ofLp = (μ j₀) • e₀.ofLp := hM.mulVec_eigenvectorBasis j₀
    have hcross : e₀.ofLp ⬝ᵥ M.mulVec w.ofLp = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hMT : Mᵀ = M := hM.eq
      rw [hMT, heig_vec, smul_dotProduct, smul_eq_mul]
      have hin : e₀.ofLp ⬝ᵥ w.ofLp = 0 := by
        have h1 : ⟪e₀, w⟫_ℝ = 0 := horth p.2
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
        exact h1
      rw [hin, mul_zero]
    have hcross2 : w.ofLp ⬝ᵥ M.mulVec e₀.ofLp = 0 := by
      rw [heig_vec, dotProduct_smul, smul_eq_mul]
      have hin : w.ofLp ⬝ᵥ e₀.ofLp = 0 := by
        have h1 : ⟪e₀, w⟫_ℝ = 0 := horth p.2
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
        exact h1
      rw [hin, mul_zero]
    rw [hnorm_U (Ψ p), hnorm_U (Ψ (0, p.2))]
    have hΨp : (Ψ p).ofLp = p.1 • e₀.ofLp + w.ofLp := rfl
    have hΨ0 : (Ψ (0, p.2)).ofLp = w.ofLp := by
      simp [hΨ_apply, w]
    rw [hΨp, hΨ0, Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul]
    simp only [star_trivial]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hcross, hcross2, heig_vec, dotProduct_smul]
    have he₀_dot : e₀.ofLp ⬝ᵥ e₀.ofLp = 1 := by
      have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    rw [he₀_dot]
    simp only [smul_eq_mul]
    ring
  let c_iso : ESp (d' + 1) ≃ₗᵢ[ℝ] ESp m :=
    { toLinearEquiv := (EuclideanSpace.consEquivL ℝ d').symm.toLinearEquiv.trans Ψ_equiv
      norm_map' := fun v ↦ by
        obtain ⟨p, rfl⟩ := (EuclideanSpace.consEquivL ℝ d').surjective v
        simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearEquiv.symm_apply_apply]
        change ‖Ψ_lin p‖ = ‖EuclideanSpace.consEquivL ℝ d' p‖
        have h1 : ‖Ψ_lin p‖ ^ 2 = ‖EuclideanSpace.consEquivL ℝ d' p‖ ^ 2 := by
          rw [hΨ_norm, EuclideanSpace.real_norm_sq_eq (EuclideanSpace.consEquivL ℝ d' p),
            Fin.sum_univ_succ, EuclideanSpace.consEquivL_apply_zero]
          have htail : ∑ i : Fin d', (EuclideanSpace.consEquivL ℝ d' p).ofLp i.succ ^ 2 =
              ‖p.2‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq p.2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [EuclideanSpace.consEquivL_apply_succ]
          rw [htail]
        nlinarith [norm_nonneg (Ψ_lin p), norm_nonneg (EuclideanSpace.consEquivL ℝ d' p)] }
  have hΨ_eq_comp : (Ψ : ℝ × ESp d' → ESp m) = c_iso ∘ EuclideanSpace.consEquivL ℝ d' := by
    ext p
    simp [Ψ, c_iso]
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume := by
    rw [hΨ_eq_comp]
    exact c_iso.measurePreserving.comp (EuclideanSpace.measurePreserving_consEquivL d')
  exact ⟨d', μ j₀, Ψ, hj₀, hΨ_inner, hΨ_norm, hΨ_quad, hΨ_mp⟩

private theorem hardy_uncertainty_unitDet_distortion {m : ℕ} [NeZero m] {U : MatR m}
    (hU : U.det = 1) {ψ : ESp m → ℂ} (hψ_meas : AEStronglyMeasurable ψ volume)
    {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 < a * b)
    (hψ : ∀ᵐ y ∂volume, ‖ψ y‖ ≤ C₁ * Real.exp (-a * ‖y‖ ^ 2))
    (hFψ : ∀ ξ : ESp m, ‖𝓕 ψ ξ‖ ≤ C₂ * Real.exp (-b * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2)) :
    ψ =ᵐ[volume] 0 := by
  have hC₁ : 0 ≤ C₁ := MeasureTheory.nonneg_of_ae_norm_le_gaussian hψ
  have hC₂ : 0 ≤ C₂ := by
    have h0 := hFψ 0
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      mul_one] at h0
    exact (norm_nonneg _).trans h0
  obtain ⟨d', μ₀, Ψ, hμ₀, hΨ_inner, hΨ_norm, hΨ_quad, hΨ_mp⟩ :=
    exists_unitDet_slice_coords hU
  obtain ⟨ψ', hψ'_sm, hψ'_ae, hψ'_pt⟩ := exists_stronglyMeasurable_ae_eq_forall_norm_le hψ_meas hψ
  have hFψ'_pt : ∀ ξ : ESp m,
      ‖𝓕 ψ' ξ‖ ≤ C₂ * Real.exp (-b * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2) := fun ξ ↦ by
    rw [Real.fourier_congr_ae hψ'_ae ξ]
    exact hFψ ξ
  have hψ'_int : Integrable ψ' volume :=
    MeasureTheory.integrable_of_ae_norm_le_gaussian hψ'_sm.aestronglyMeasurable ha
      (.of_forall hψ'_pt)
  let sliceR (ξ' : ESp d') (t : ℝ) : ℂ :=
    ∫ w' : ESp d', Complex.exp (((-2 * Real.pi * ⟪w', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      ψ' (Ψ (t, w'))
  have hslice_meas (ξ' : ESp d') : AEStronglyMeasurable (sliceR ξ') volume := by
    have hchar : Continuous (fun q : ℝ × ESp d' ↦
        Complex.exp (((-2 * Real.pi * ⟪q.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        (continuous_const.mul (Continuous.inner continuous_snd continuous_const)))).mul
        continuous_const)
    have hprod_sm : StronglyMeasurable (fun q : ℝ × ESp d' ↦
        Complex.exp (((-2 * Real.pi * ⟪q.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) * ψ' (Ψ q)) :=
      hchar.stronglyMeasurable.mul (hψ'_sm.comp_measurable Ψ.continuous.measurable)
    exact hprod_sm.integral_prod_right'.aestronglyMeasurable
  have hint_w' : Integrable (fun w' : ESp d' ↦ Real.exp (-a * ‖w'‖ ^ 2)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ESp d') (b := (a : ℂ))
      (by simpa using ha) 0 0).norm.congr (.of_forall fun x ↦ by simp [Complex.norm_exp, sq])
  let K₁ : ℝ := max (C₁ * ∫ w' : ESp d', Real.exp (-a * ‖w'‖ ^ 2)) C₂
  have hK₁ : 0 ≤ K₁ := le_trans (mul_nonneg hC₁ (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    (le_max_left _ _)
  have hslice_bd (ξ' : ESp d') (t : ℝ) : ‖sliceR ξ' t‖ ≤ K₁ * Real.exp (-a * ‖t‖ ^ 2) := by
    have hpt (w' : ESp d') :
        ‖Complex.exp (((-2 * Real.pi * ⟪w', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) * ψ' (Ψ (t, w'))‖ ≤
          (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖w'‖ ^ 2) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (hψ'_pt _).trans_eq ?_
      rw [hΨ_norm, mul_add, Real.exp_add]
      ring
    rw [Real.norm_eq_abs, sq_abs]
    calc ‖sliceR ξ' t‖
        ≤ ∫ w' : ESp d', ‖Complex.exp (((-2 * Real.pi * ⟪w', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            ψ' (Ψ (t, w'))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w' : ESp d', (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖w'‖ ^ 2) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hint_w'.const_mul _)
            (.of_forall hpt)
      _ = (C₁ * ∫ w' : ESp d', Real.exp (-a * ‖w'‖ ^ 2)) * Real.exp (-a * t ^ 2) := by
          rw [integral_const_mul]; ring
      _ ≤ K₁ * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hFslice (ξ' : ESp d') (τ : ℝ) :
      𝓕 (sliceR ξ') τ = 𝓕 ψ' (Ψ (τ, ξ')) := by
    have hcomp_int : Integrable (fun p : ℝ × ESp d' ↦ ψ' (Ψ p)) (volume.prod volume) :=
      (hΨ_mp.integrable_comp_emb Ψ.toHomeomorph.measurableEmbedding).mpr hψ'_int
    have hchar_cont : Continuous (fun p : ℝ × ESp d' ↦
        Complex.exp (((-2 * Real.pi * ⟪Ψ p, Ψ (τ, ξ')⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        (continuous_const.mul (Continuous.inner Ψ.continuous continuous_const)))).mul
        continuous_const)
    have hprod_int : Integrable (fun p : ℝ × ESp d' ↦
        Complex.exp (((-2 * Real.pi * ⟪Ψ p, Ψ (τ, ξ')⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ψ' (Ψ p)) (volume.prod volume) :=
      hcomp_int.bdd_mul (c := 1) hchar_cont.aestronglyMeasurable
        (.of_forall fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_eq']
    simp_rw [smul_eq_mul]
    rw [← hΨ_mp.integral_comp Ψ.toHomeomorph.measurableEmbedding, integral_prod _ hprod_int]
    congr 1 with t
    dsimp only [sliceR]
    rw [← integral_const_mul]
    congr 1 with w'
    rw [hΨ_inner, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have habμ₀ : Real.pi ^ 2 < a * (b * μ₀) := by
    have h1 : a * b ≤ a * (b * μ₀) := by nlinarith [mul_pos ha hb, hμ₀]
    exact hab.trans_le h1
  have hFslice_bd (ξ' : ESp d') (τ : ℝ) :
      ‖𝓕 (sliceR ξ') τ‖ ≤ K₁ * Real.exp (-(b * μ₀) * ‖τ‖ ^ 2) := by
    rw [hFslice, Real.norm_eq_abs, sq_abs]
    refine (hFψ'_pt _).trans ?_
    calc C₂ * Real.exp (-b * ‖WithLp.toLp 2 (U.mulVec (Ψ (τ, ξ')).ofLp)‖ ^ 2)
        ≤ C₂ * Real.exp (-(b * μ₀) * τ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₂
          rw [← hΨ_quad (τ, ξ')]
          nlinarith [sq_nonneg ‖WithLp.toLp 2 (U.mulVec (Ψ (0, ξ')).ofLp)‖]
      _ ≤ K₁ * Real.exp (-(b * μ₀) * τ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hslice_zero : ∀ ξ' : ESp d', sliceR ξ' =ᵐ[volume] 0 := fun ξ' ↦
    MeasureTheory.hardy_uncertainty_gt_innerProductSpace (E := ℝ) (hslice_meas ξ') ha
      (mul_pos hb (by linarith)) habμ₀ (.of_forall (hslice_bd ξ')) (.of_forall (hFslice_bd ξ'))
  have hcomp_int : Integrable (fun p : ℝ × ESp d' ↦ ψ' (Ψ p)) (volume.prod volume) :=
    (hΨ_mp.integrable_comp_emb Ψ.toHomeomorph.measurableEmbedding).mpr hψ'_int
  have hslice_int_ae : ∀ᵐ t : ℝ ∂volume, Integrable (fun w' : ESp d' ↦ ψ' (Ψ (t, w'))) volume :=
    hcomp_int.prod_right_ae
  obtain ⟨S_den, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense (ESp d')
  have : Countable S_den := hS_count.to_subtype
  have h_all_den : ∀ᵐ t : ℝ ∂volume, ∀ ξ' ∈ S_den,
      𝓕 (fun w' : ESp d' ↦ ψ' (Ψ (t, w'))) ξ' = 0 := by
    have h_sub : ∀ᵐ t : ℝ ∂volume, ∀ ξ' : S_den,
        𝓕 (fun w' : ESp d' ↦ ψ' (Ψ (t, w'))) ξ'.1 = 0 := by
      rw [ae_all_iff]
      intro ξ'
      filter_upwards [hslice_zero ξ'.1] with t ht
      simpa [sliceR, Real.fourier_eq', smul_eq_mul] using ht
    filter_upwards [h_sub] with t ht ξ' hξ'
    exact ht ⟨ξ', hξ'⟩
  have ht_zero : ∀ᵐ t : ℝ ∂volume, (fun w' : ESp d' ↦ ψ' (Ψ (t, w'))) =ᵐ[volume] 0 := by
    filter_upwards [h_all_den, hslice_int_ae] with t ht_den ht_int
    have hmem2_bd : ∀ w' : ESp d',
        ‖ψ' (Ψ (t, w'))‖ ≤ (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖w'‖ ^ 2) := fun w' ↦ by
      refine (hψ'_pt _).trans_eq ?_
      rw [hΨ_norm, mul_add, Real.exp_add]
      ring
    have hmem2 : MemLp (fun w' : ESp d' ↦ ψ' (Ψ (t, w'))) 2 volume :=
      MeasureTheory.memLp_two_of_ae_norm_le_gaussian ht_int.aestronglyMeasurable ha
        (.of_forall hmem2_bd)
    have hcont : Continuous (𝓕 (fun w' : ESp d' ↦ ψ' (Ψ (t, w')))) :=
      MeasureTheory.continuous_fourier_of_ae_norm_le_gaussian ht_int.aestronglyMeasurable ha
        (.of_forall hmem2_bd)
    exact ae_eq_zero_of_memLp_two_of_fourier_eq_zero ht_int hmem2 fun ξ' ↦
      congrFun (hcont.ext_on hS_dense continuous_const ht_den) ξ'
  have hprod_norm_int : ∫ p : ℝ × ESp d', ‖ψ' (Ψ p)‖ = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ hcomp_int.norm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht_zero] with t ht
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with w' hw'
    simp [hw']
  have hprod_zero : (fun p : ℝ × ESp d' ↦ ψ' (Ψ p)) =ᵐ[volume.prod volume] 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hcomp_int.norm).mp
      hprod_norm_int
    filter_upwards [h0] with p hp
    exact norm_eq_zero.mp hp
  have hψ'_zero : ψ' =ᵐ[volume] 0 := by
    have hsymm_qmp := (hΨ_mp.symm Ψ.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving
    filter_upwards [hsymm_qmp.ae hprod_zero] with y hy
    simpa using hy
  exact hψ'_ae.symm.trans hψ'_zero

private theorem schrodingerSemigroupLp_two_disguise_ae {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {s : ℝ} (hs : 0 < s)
    (f₀ : Lp ℂ 2 (volume : Measure (ESp m))) {A a : ℝ} (ha : 0 < a)
    (hf₀ : ∀ᵐ x ∂volume, ‖(f₀ : ESp m → ℂ) x‖ ≤ A * Real.exp (-a * ‖x‖ ^ 2)) :
    let ψ : ESp m → ℂ := fun y ↦ (f₀ : ESp m → ℂ) y * quadChirp (covMatrix Q B s)⁻¹ y
    Integrable ψ volume ∧
      ∀ᵐ x : ESp m ∂volume,
        (schrodingerSemigroupLp Q B s 2 one_le_two le_rfl f₀ : ESp m → ℂ) x =
          (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
            ((Real.sqrt (covMatrix Q B s).det : ℝ) : ℂ)⁻¹ *
            Complex.exp (Complex.I *
              ((star ((NormedSpace.exp (s • B)).mulVec x.ofLp) ⬝ᵥ
                (covMatrix Q B s)⁻¹.mulVec
                  ((NormedSpace.exp (s • B)).mulVec x.ofLp) : ℝ) : ℂ) / 4) *
            (𝓕 ψ) (disguiseCLE hH hs x) := by
  intro ψ
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (Lp.aestronglyMeasurable f₀).mul
      (hasTemperateGrowth_quadChirp _).1.continuous.aestronglyMeasurable
  have hψ_bd : ∀ᵐ y ∂volume, ‖ψ y‖ ≤ A * Real.exp (-a * ‖y‖ ^ 2) := by
    filter_upwards [hf₀] with y hy
    dsimp only [ψ]; rw [norm_mul, norm_quadChirp, mul_one]; exact hy
  have hψ_int : Integrable ψ volume :=
    MeasureTheory.integrable_of_ae_norm_le_gaussian hψ_meas ha hψ_bd
  have hψ_mem2 : MemLp ψ 2 volume :=
    MeasureTheory.memLp_two_of_ae_norm_le_gaussian hψ_meas ha hψ_bd
  refine ⟨hψ_int, ?_⟩
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ φ : SchwartzC m, ‖φ.toLp 2 volume - f₀‖ < (1 : ℝ) / (n + 1) := by
    intro n
    obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp (hdense f₀) (1 / (n + 1)) (by positivity)
    rw [dist_comm, dist_eq_norm, SchwartzMap.toLpCLM_apply] at hφ
    exact ⟨φ, hφ⟩
  choose φ_seq hφ_seq using hex
  have hφ_lim : Tendsto (fun n : ℕ ↦ (φ_seq n).toLp 2 volume) atTop (𝓝 f₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hφ_seq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let T := schrodingerSemigroupLp Q B s 2 one_le_two le_rfl
  have hT_lim : Tendsto (fun n : ℕ ↦ T ((φ_seq n).toLp 2 volume)) atTop (𝓝 (T f₀)) :=
    (T.continuous.tendsto f₀).comp hφ_lim
  have h2conj : (2 : ℝ≥0∞).conjExponent = 2 := by
    rw [ENNReal.conjExponent, ← one_add_one_eq_two,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_one]
  have h_toReal_zero : ∀ {g : ℕ → ℝ≥0∞}, (∀ n, g n ≠ ⊤) →
      Tendsto (fun n ↦ (g n).toReal) atTop (𝓝 0) → Tendsto g atTop (𝓝 0) := by
    intro g htop hlim
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (g n).toReal) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun n ↦ ENNReal.ofReal_toReal (htop n)
  have h_lp_eLp : ∀ {u_seq : ℕ → Lp ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure (ESp m))}
      {u : Lp ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure (ESp m))},
      Tendsto u_seq atTop (𝓝 u) →
      Tendsto (fun n ↦ eLpNorm ((u_seq n : ESp m → ℂ) - (u : ESp m → ℂ)) 2 volume) atTop (𝓝 0) := by
    intro u_seq u hlim
    have heq_n : ∀ n : ℕ,
        eLpNorm ((u_seq n : ESp m → ℂ) - (u : ESp m → ℂ)) 2 volume =
          eLpNorm ((u_seq n - u : Lp ℂ (2 : ℝ≥0∞).conjExponent volume) : ESp m → ℂ)
            (2 : ℝ≥0∞).conjExponent volume := fun n ↦
      (eLpNorm_congr_ae (Lp.coeFn_sub (u_seq n) u).symm).trans
        (congrArg (fun q : ℝ≥0∞ ↦
          eLpNorm ((u_seq n - u : Lp ℂ (2 : ℝ≥0∞).conjExponent volume) : ESp m → ℂ) q volume)
          h2conj.symm)
    simp_rw [heq_n]
    refine h_toReal_zero (fun n ↦ (Lp.memLp _).eLpNorm_lt_top.ne) ?_
    simpa only [Lp.norm_def] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hT_inMeas : TendstoInMeasure volume
      (fun n : ℕ ↦ (T ((φ_seq n).toLp 2 volume) : ESp m → ℂ)) atTop (T f₀ : ESp m → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) (h_lp_eLp hT_lim)
  obtain ⟨ns, hns_mono, hns_ae⟩ := hT_inMeas.exists_seq_tendsto_ae
  let ψ_seq : ℕ → SchwartzC m := fun n ↦ quadChirpSchwartz (covMatrix Q B s)⁻¹ (φ_seq (ns n))
  let F_op := fourierTransformLp (ESp m) 2 le_rfl
  have hψ_seq_lim : Tendsto (fun k : ℕ ↦ (ψ_seq k).toLp 2 volume) atTop (𝓝 (hψ_mem2.toLp ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ k : ℕ,
        ‖(ψ_seq k).toLp 2 volume - hψ_mem2.toLp ψ‖ = ‖(φ_seq (ns k)).toLp 2 volume - f₀‖ :=
      fun k ↦ by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae
          (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_sub ((ψ_seq k).toLp 2 volume) (hψ_mem2.toLp ψ),
          SchwartzMap.coeFn_toLp (ψ_seq k) 2 volume, hψ_mem2.coeFn_toLp,
          Lp.coeFn_sub ((φ_seq (ns k)).toLp 2 volume) f₀,
          SchwartzMap.coeFn_toLp (φ_seq (ns k)) 2 volume]
          with y h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5]
        dsimp only [ψ_seq, ψ]
        rw [quadChirpSchwartz_apply, ← sub_mul, norm_mul, norm_quadChirp, mul_one]
    simp_rw [hnorm_eq]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).comp hns_mono.tendsto_atTop
  have hF_lim : Tendsto (fun k : ℕ ↦ F_op ((ψ_seq k).toLp 2 volume)) atTop
      (𝓝 (F_op (hψ_mem2.toLp ψ))) :=
    (F_op.continuous.tendsto _).comp hψ_seq_lim
  have hF_inMeas : TendstoInMeasure volume
      (fun k : ℕ ↦ (F_op ((ψ_seq k).toLp 2 volume) : ESp m → ℂ)) atTop
      (F_op (hψ_mem2.toLp ψ) : ESp m → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) (h_lp_eLp hF_lim)
  obtain ⟨ms, hms_mono, hms_ae⟩ := hF_inMeas.exists_seq_tendsto_ae
  have hF_ae_eq : (F_op (hψ_mem2.toLp ψ) : ESp m → ℂ) =ᵐ[volume] 𝓕 ψ :=
    fourierTransformLp_eq_fourier_ae le_rfl hψ_int hψ_mem2
  have hT_schwartz_ae : ∀ j : ℕ,
      (T ((φ_seq (ns (ms j))).toLp 2 volume) : ESp m → ℂ) =ᵐ[volume]
        schrodingerSemigroup Q B s ⇑(φ_seq (ns (ms j))) := fun j ↦ by
    have heq : T ((φ_seq (ns (ms j))).toLp 2 volume) =
        (schrodingerSemigroupSchwartz Q B s (φ_seq (ns (ms j)))).toLp
          (2 : ℝ≥0∞).conjExponent volume := by
      simpa [T] using
        schrodingerSemigroupLp_toLp_schwartz hH hs one_le_two le_rfl (φ_seq (ns (ms j)))
    rw [heq]
    filter_upwards [SchwartzMap.coeFn_toLp
      (schrodingerSemigroupSchwartz Q B s (φ_seq (ns (ms j))))
      (2 : ℝ≥0∞).conjExponent volume] with x hx
    rw [hx, schrodingerSemigroupSchwartz_apply hH hs.le]
  have hF_schwartz_ae : ∀ j : ℕ,
      (F_op ((ψ_seq (ms j)).toLp 2 volume) : ESp m → ℂ) =ᵐ[volume]
        𝓕 ⇑(ψ_seq (ms j)) := fun j ↦ by
    have heq : F_op ((ψ_seq (ms j)).toLp 2 volume) =
        (𝓕 (ψ_seq (ms j))).toLp (2 : ℝ≥0∞).conjExponent volume :=
      fourierTransformLp_toLp_schwartz le_rfl (ψ_seq (ms j))
    rw [heq]
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (ψ_seq (ms j)))
      (2 : ℝ≥0∞).conjExponent volume] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have hall_T : ∀ᵐ x : ESp m ∂volume, ∀ j : ℕ,
      (T ((φ_seq (ns (ms j))).toLp 2 volume) : ESp m → ℂ) x =
        schrodingerSemigroup Q B s ⇑(φ_seq (ns (ms j))) x :=
    ae_all_iff.mpr hT_schwartz_ae
  have hall_F : ∀ᵐ ξ : ESp m ∂volume, ∀ j : ℕ,
      (F_op ((ψ_seq (ms j)).toLp 2 volume) : ESp m → ℂ) ξ = 𝓕 ⇑(ψ_seq (ms j)) ξ :=
    ae_all_iff.mpr hF_schwartz_ae
  let A_cov := disguiseCLE hH hs
  have hA_qmp : QuasiMeasurePreserving A_cov volume volume := by
    let J : ℝ := (4 * Real.pi) ^ m * Real.exp (-s * B.trace) * (covMatrix Q B s).det
    have hmap : Measure.map A_cov volume = ENNReal.ofReal J • volume := map_disguiseCLE hH hs
    refine ⟨A_cov.continuous.aemeasurable, ?_⟩
    rw [hmap]
    exact Measure.AbsolutelyContinuous.smul_left .rfl _
  filter_upwards [hns_ae, hall_T, QuasiMeasurePreserving.ae hA_qmp
    (hms_ae.and (hall_F.and hF_ae_eq))]
    with x hx_T hx_Ts ⟨hx_F, hx_Fs, hx_Feq⟩
  let pref : ℂ := (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
      ((Real.sqrt (covMatrix Q B s).det : ℝ) : ℂ)⁻¹ *
      Complex.exp (Complex.I *
        ((star ((NormedSpace.exp (s • B)).mulVec x.ofLp) ⬝ᵥ
          (covMatrix Q B s)⁻¹.mulVec
            ((NormedSpace.exp (s • B)).mulVec x.ofLp) : ℝ) : ℂ) / 4)
  have hlim1 : Tendsto (fun j : ℕ ↦ (T ((φ_seq (ns (ms j))).toLp 2 volume) : ESp m → ℂ) x) atTop
      (𝓝 ((T f₀ : ESp m → ℂ) x)) :=
    hx_T.comp hms_mono.tendsto_atTop
  have hlim2 : Tendsto (fun j : ℕ ↦ (T ((φ_seq (ns (ms j))).toLp 2 volume) : ESp m → ℂ) x) atTop
      (𝓝 (pref * (𝓕 ψ) (A_cov x))) := by
    have heq_j : ∀ j : ℕ, (T ((φ_seq (ns (ms j))).toLp 2 volume) : ESp m → ℂ) x =
        pref * (F_op ((ψ_seq (ms j)).toLp 2 volume) : ESp m → ℂ) (A_cov x) := fun j ↦ by
      rw [hx_Ts j, schrodingerSemigroup_fourier_disguise hH hs (φ_seq (ns (ms j))) x,
        hx_Fs j, ← disguiseCLE_apply hH hs x]
      dsimp only [pref, ψ_seq]
      have hfn : (fun y : ESp m ↦ (φ_seq (ns (ms j))) y *
          Complex.exp (Complex.I *
            ((star y.ofLp ⬝ᵥ (covMatrix Q B s)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)) =
          ⇑(quadChirpSchwartz (covMatrix Q B s)⁻¹ (φ_seq (ns (ms j)))) :=
        funext fun y ↦ by rw [quadChirpSchwartz_apply, quadChirp_apply]
      rw [hfn]
    simp_rw [heq_j]
    rw [← hx_Feq]
    exact tendsto_const_nhds.mul hx_F
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Theorem 5.1 (`\label{T:hardy}`) — Hardy Uncertainty Principle for Schrödinger Equations with
Drift (`L²` formulation via `schrodingerSemigroupLp`)**: if `f₀ ∈ L²(ℝ^m)` (`m ≥ 1`) satisfies
`|f₀(x)| ≤ A e^{-a|x|²}` a.e. and `|𝒯(s) f₀(x)| ≤ A e^{-b|K(s)^{-1} x|²}` a.e. with `a, b, s > 0`
and `s > π / √(ab)`, then `f₀ = 0` and `𝒯(t) f₀ = 0` for all `t > 0`. -/
theorem schrodinger_hardy_uncertainty {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) {A a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hab : Real.pi / Real.sqrt (a * b) < s)
    (h₀ : ∀ᵐ x ∂volume, ‖(f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ A * Real.exp (-a * ‖x‖ ^ 2))
    (hs_bound : ∀ᵐ x ∂volume,
      ‖(schrodingerSemigroupLp Q B s 2 one_le_two le_rfl f₀ :
          EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤
        A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2)) :
    f₀ = 0 ∧ ∀ t : ℝ, 0 < t → schrodingerSemigroupLp Q B t 2 one_le_two le_rfl f₀ = 0 := by
  have hA : 0 ≤ A := MeasureTheory.nonneg_of_ae_norm_le_gaussian h₀
  have hdet_pos : 0 < (covMatrix Q B s).det := (hH s hs).det_pos
  obtain ⟨hψ_int, hdisg⟩ := schrodingerSemigroupLp_two_disguise_ae hH hs f₀ ha h₀
  let ψ : ESp m → ℂ := fun y ↦ (f₀ : ESp m → ℂ) y * quadChirp (covMatrix Q B s)⁻¹ y
  have hψ_bd : ∀ᵐ y ∂volume, ‖ψ y‖ ≤ A * Real.exp (-a * ‖y‖ ^ 2) := by
    filter_upwards [h₀] with y hy
    dsimp only [ψ]; rw [norm_mul, norm_quadChirp, mul_one]; exact hy
  have hFψ_cont : Continuous (𝓕 ψ) :=
    MeasureTheory.continuous_fourier_of_ae_norm_le_gaussian hψ_int.aestronglyMeasurable ha hψ_bd
  let U : MatR m := distortionConjMat Q B s
  have hU_det : U.det = 1 := det_distortionConjMat hH hs
  let C₂ : ℝ := A * (4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hFψ_ae : ∀ᵐ ξ : ESp m ∂volume,
      ‖(𝓕 ψ) ξ‖ ≤ C₂ * Real.exp (-(b * s ^ 2) * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2) := by
    let A_cov := disguiseCLE hH hs
    have hA_symm_qmp : QuasiMeasurePreserving A_cov.symm volume volume := by
      let J : ℝ := (4 * Real.pi) ^ m * Real.exp (-s * B.trace) * (covMatrix Q B s).det
      have hJ_pos : 0 < J := by dsimp only [J]; positivity
      have hmap : Measure.map A_cov volume = ENNReal.ofReal J • volume := map_disguiseCLE hH hs
      have hmap_symm : Measure.map A_cov.symm volume = ENNReal.ofReal J⁻¹ • volume := by
        calc Measure.map A_cov.symm volume
            = Measure.map A_cov.symm (ENNReal.ofReal J⁻¹ • (ENNReal.ofReal J • volume)) := by
              rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJ_pos.le),
                inv_mul_cancel₀ hJ_pos.ne', ENNReal.ofReal_one, one_smul]
          _ = ENNReal.ofReal J⁻¹ • Measure.map A_cov.symm (Measure.map A_cov volume) := by
              rw [← hmap, Measure.map_smul (ENNReal.ofReal J⁻¹) A_cov.symm.continuous.aemeasurable]
          _ = ENNReal.ofReal J⁻¹ • volume := by
              rw [Measure.map_map A_cov.symm.continuous.measurable A_cov.continuous.measurable]
              have hcomp : (⇑A_cov.symm ∘ ⇑A_cov) = id := funext A_cov.symm_apply_apply
              rw [hcomp, Measure.map_id]
      refine ⟨A_cov.symm.continuous.aemeasurable, ?_⟩
      rw [hmap_symm]
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    filter_upwards [QuasiMeasurePreserving.ae hA_symm_qmp (hdisg.and hs_bound)]
      with ξ ⟨hx_disg, hx_bd⟩
    let x : ESp m := A_cov.symm ξ
    have hAx : A_cov x = ξ := A_cov.apply_symm_apply ξ
    have hnorm_disg :
        ‖(schrodingerSemigroupLp Q B s 2 one_le_two le_rfl f₀ : ESp m → ℂ) x‖ =
          ((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B s).det) * ‖(𝓕 ψ) ξ‖ := by
      rw [hx_disg, hAx, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_imag_div_four,
        mul_one, Complex.norm_exp, show (-Complex.I * (m : ℂ) * Real.pi / 4).re = 0 by simp,
        Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv]
    have hUξ : WithLp.toLp 2 (U.mulVec ξ.ofLp) =
        s⁻¹ • WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp) := by
      have hξ_eq : ξ.ofLp = (4 * Real.pi)⁻¹ •
          ((covMatrix Q B s)⁻¹.mulVec ((NormedSpace.exp (s • B)).mulVec x.ofLp)) := by
        rw [← hAx, disguiseCLE_apply]
      ext i
      have hmul := congrFun (distortionConjMat_mul_disguise hH hs x) i
      dsimp only [U]
      rw [hξ_eq, hmul, Matrix.smul_mulVec]
      simp
    have hnorm_Uξ : s ^ 2 * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2 := by
      rw [hUξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
    have hscale_pos : 0 < (4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det := by
      positivity
    have hinv_cancel : ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det) *
        ((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B s).det) = 1 := by
      have h1 : (4 * Real.pi) ^ ((m : ℝ) / 2) * (4 * Real.pi) ^ (-(m : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      calc ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det) *
            ((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B s).det)
          = ((4 * Real.pi) ^ ((m : ℝ) / 2) * (4 * Real.pi) ^ (-(m : ℝ) / 2)) *
              (Real.sqrt (covMatrix Q B s).det / Real.sqrt (covMatrix Q B s).det) := by ring
        _ = 1 * 1 := by rw [h1, div_self (Real.sqrt_pos.mpr hdet_pos).ne']
        _ = 1 := mul_one 1
    calc ‖(𝓕 ψ) ξ‖
        = ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det) *
            (((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B s).det) * ‖(𝓕 ψ) ξ‖) := by
          rw [← mul_assoc, hinv_cancel, one_mul]
      _ = ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det) *
            ‖(schrodingerSemigroupLp Q B s 2 one_le_two le_rfl f₀ : ESp m → ℂ) x‖ := by
          rw [hnorm_disg]
      _ ≤ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (covMatrix Q B s).det) *
            (A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hx_bd hscale_pos.le
      _ = C₂ * Real.exp (-(b * s ^ 2) * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2) := by
          rw [← hnorm_Uξ]; dsimp only [C₂]; ring_nf
  have hFψ_pt : ∀ ξ : ESp m,
      ‖(𝓕 ψ) ξ‖ ≤ C₂ * Real.exp (-(b * s ^ 2) * ‖WithLp.toLp 2 (U.mulVec ξ.ofLp)‖ ^ 2) := by
    intro ξ
    by_contra hlt
    push Not at hlt
    let V : Set (ESp m) :=
      {η : ESp m | C₂ * Real.exp (-(b * s ^ 2) * ‖WithLp.toLp 2 (U.mulVec η.ofLp)‖ ^ 2) < ‖(𝓕 ψ) η‖}
    have hV_open : IsOpen V := by
      refine isOpen_lt ?_ hFψ_cont.norm
      have hlin : Continuous (fun η : ESp m ↦ WithLp.toLp 2 (U.mulVec η.ofLp)) :=
        (LinearMap.toContinuousLinearMap
          { toFun := fun η : ESp m ↦ WithLp.toLp 2 (U.mulVec η.ofLp)
            map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
            map_smul' := fun r η ↦ by
              ext i
              change (U.mulVec (r • η.ofLp)) i = r * (U.mulVec η.ofLp) i
              rw [Matrix.mulVec_smul]
              rfl }).continuous
      fun_prop
    have hV_pos : 0 < (volume : Measure (ESp m)) V := hV_open.measure_pos volume ⟨ξ, hlt⟩
    have hV_zero : (volume : Measure (ESp m)) V = 0 :=
      measure_mono_null (fun η hη ↦ not_le.mpr hη) (ae_iff.mp hFψ_ae)
    exact hV_pos.ne' hV_zero
  have hab_sq : Real.pi ^ 2 < a * (b * s ^ 2) := by
    have h1 : Real.pi < s * Real.sqrt (a * b) :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos ha hb))).mp hab
    have h2 : Real.pi ^ 2 < (s * Real.sqrt (a * b)) ^ 2 := by nlinarith [Real.pi_pos]
    rw [mul_pow, Real.sq_sqrt (mul_pos ha hb).le] at h2
    linarith
  have hψ_zero : ψ =ᵐ[volume] 0 :=
    hardy_uncertainty_unitDet_distortion hU_det hψ_int.aestronglyMeasurable ha
      (mul_pos hb (sq_pos_of_pos hs)) hab_sq
      (by
        filter_upwards [h₀] with y hy
        dsimp only [ψ]; rw [norm_mul, norm_quadChirp, mul_one]; exact hy)
      hFψ_pt
  have hf₀_zero : f₀ = 0 := by
    refine Lp.ext ?_
    filter_upwards [hψ_zero, Lp.coeFn_zero ℂ 2 (volume : Measure (ESp m))] with y hy h0
    have hnorm0 : ‖(f₀ : ESp m → ℂ) y‖ = 0 := by
      have h := congrArg norm hy
      dsimp only [ψ] at h
      rwa [Pi.zero_apply, norm_zero, norm_mul, norm_quadChirp, mul_one] at h
    rw [h0, Pi.zero_apply]
    exact norm_eq_zero.mp hnorm0
  exact ⟨hf₀_zero, fun t _ ↦ by rw [hf₀_zero, map_zero]⟩

/-- **Theorem 5.1 (`\label{T:hardy}`) — Hardy Uncertainty Principle on `L²(ℝ^m, ℂ)` (Semigroup
Formulation)**: if `f₀ ∈ L²(ℝ^m)` (`m ≥ 1`) satisfies `|f₀(x)| ≤ A e^{-a|x|²}` a.e. and
`|schrodingerSemigroupL2 Q B s f₀ x| ≤ A e^{-b|K(s)^{-1} x|²}` a.e. with `a, b, s > 0` and
`s > π / √(ab)`, then `f₀ = 0` and `schrodingerSemigroupL2 Q B t f₀ = 0` for all `t > 0`. -/
theorem schrodinger_hardy_uncertainty_L2 {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) {A a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hab : Real.pi / Real.sqrt (a * b) < s)
    (h₀ : ∀ᵐ x ∂volume, ‖(f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ A * Real.exp (-a * ‖x‖ ^ 2))
    (hs_bound : ∀ᵐ x ∂volume,
      ‖(schrodingerSemigroupL2 Q B s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤
        A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2)) :
    f₀ = 0 ∧ ∀ t : ℝ, 0 < t → schrodingerSemigroupL2 Q B t f₀ = 0 := by
  have hs_lp : ∀ᵐ x ∂volume,
      ‖(schrodingerSemigroupLp Q B s 2 one_le_two le_rfl f₀ : ESp m → ℂ) x‖ ≤
        A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2) := by
    filter_upwards [schrodingerSemigroupLp_two_eq_schrodingerSemigroupL2 hH hs f₀,
      hs_bound] with x hx_eq hx_bd
    rwa [hx_eq]
  obtain ⟨hf₀_zero, _⟩ := schrodinger_hardy_uncertainty hH f₀ ha hb hs hab h₀ hs_lp
  exact ⟨hf₀_zero, fun t _ ↦ by rw [hf₀_zero, map_zero]⟩

/-- **Theorem 5.1 (`\label{T:hardy}`) — Hardy Uncertainty Principle on Schwartz Space**: if
`φ ∈ 𝓢(ℝ^m, ℂ)` (`m ≥ 1`) satisfies `|φ(x)| ≤ A e^{-a|x|²}` and
`|𝒯(s) φ(x)| ≤ A e^{-b|K(s)^{-1} x|²}` with `a, b, s > 0` and `s > π / √(ab)`, then `φ = 0` and
`𝒯(t) φ = 0` for all `t > 0`. -/
theorem schrodinger_hardy_uncertainty_schwartz {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) {A a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hab : Real.pi / Real.sqrt (a * b) < s)
    (h₀ : ∀ x : EuclideanSpace ℝ (Fin m), ‖φ x‖ ≤ A * Real.exp (-a * ‖x‖ ^ 2))
    (hs_bound : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖schrodingerSemigroup Q B s ⇑φ x‖ ≤
        A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2)) :
    φ = 0 ∧ ∀ t : ℝ, 0 < t → schrodingerSemigroup Q B t ⇑φ = 0 := by
  have h₀_ae : ∀ᵐ x : ESp m ∂volume,
      ‖(φ.toLp 2 volume : ESp m → ℂ) x‖ ≤ A * Real.exp (-a * ‖x‖ ^ 2) := by
    filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume] with x hx
    rw [hx]; exact h₀ x
  have hs_ae : ∀ᵐ x : ESp m ∂volume,
      ‖(schrodingerSemigroupLp Q B s 2 one_le_two le_rfl (φ.toLp 2 volume) : ESp m → ℂ) x‖ ≤
        A * Real.exp (-b * ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2) := by
    rw [schrodingerSemigroupLp_toLp_schwartz hH hs one_le_two le_rfl φ]
    filter_upwards [SchwartzMap.coeFn_toLp
      (schrodingerSemigroupSchwartz Q B s φ) (2 : ℝ≥0∞).conjExponent volume] with x hx
    rw [hx, schrodingerSemigroupSchwartz_apply hH hs.le]; exact hs_bound x
  obtain ⟨hf₀_zero, _⟩ :=
    schrodinger_hardy_uncertainty hH (φ.toLp 2 volume) ha hb hs hab h₀_ae hs_ae
  have hφ_ae : (φ : ESp m → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume,
      EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (volume : Measure (ESp m)) ↦ (u : ESp m → ℂ))
        hf₀_zero),
      Lp.coeFn_zero ℂ 2 (volume : Measure (ESp m))] with x h1 h2 h3
    rw [← h1, h2, h3]
  have hφ_zero : φ = 0 := by
    ext x
    exact congrFun ((φ.continuous.ae_eq_iff_eq volume continuous_const).mp hφ_ae) x
  refine ⟨hφ_zero, fun t ht ↦ ?_⟩
  ext x
  rw [← schrodingerSemigroupSchwartz_apply hH ht.le, hφ_zero, map_zero]
  rfl

end HardyUncertainty

section CriticalThresholdWitness

/-- **Ornstein–Uhlenbeck critical-threshold sharpness witness**: for `Q = I_m`, `B = -I_m`,
`a = π`, `b = π`, and critical time `s = π / √(π · π) = 1`, the chirped self-dual Gaussian
`φ(y) = exp(-π‖y‖²) exp(-i ⟨Q(1)⁻¹ y, y⟩ / 4)` is a nonzero Schwartz function satisfying both
Gaussian decay bounds `|φ(x)| ≤ A e^{-π|x|²}` and `|𝒯(s) φ(x)| ≤ A e^{-π|K(s)⁻¹ x|²}`,
demonstrating sharpness of `s > π / √(ab)` in `schrodinger_hardy_uncertainty_schwartz`. -/
theorem schrodinger_hardy_uncertainty_critical_witness (m : ℕ) :
    let Q : Matrix (Fin m) (Fin m) ℝ := 1
    let B : Matrix (Fin m) (Fin m) ℝ := -1
    let s : ℝ := Real.pi / Real.sqrt (Real.pi * Real.pi)
    let A : ℝ := max 1 ((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B 1).det)
    let φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
      quadChirpSchwartz (-(covMatrix Q B 1)⁻¹)
        (SchwartzMap.gaussian (b := (Real.pi : ℂ)) Real.pi_pos)
    Q.PosSemidef ∧ HormanderCondition Q B ∧ s = 1 ∧ 0 < A ∧ φ ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin m), ‖φ x‖ ≤ A * Real.exp (-Real.pi * ‖x‖ ^ 2)) ∧
      (∀ x : EuclideanSpace ℝ (Fin m),
        ‖schrodingerSemigroup Q B s ⇑φ x‖ ≤
          A * Real.exp (-Real.pi *
            ‖WithLp.toLp 2 ((spatialDistortion Q B s)⁻¹.mulVec x.ofLp)‖ ^ 2)) := by
  intro Q B s A φ
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hH : HormanderCondition Q B := hormanderCondition_ornsteinUhlenbeck m
  have hs1 : s = 1 := by
    dsimp only [s]
    rw [Real.sqrt_mul_self Real.pi_pos.le, div_self Real.pi_ne_zero]
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : SchwartzC m ↦ f 0) h0
    dsimp only [φ] at hval
    rw [quadChirpSchwartz_apply, SchwartzMap.gaussian_apply, zero_apply] at hval
    simp [quadChirp_apply] at hval
  refine ⟨hQ, hH, hs1, hA_pos, hφ_ne, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [φ]
    rw [quadChirpSchwartz_apply, norm_mul, norm_quadChirp, mul_one,
      SchwartzMap.gaussian_apply, Complex.norm_exp,
      show (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2).re = -Real.pi * ‖x‖ ^ 2 by simp [sq]]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hA_ge1
  · rw [hs1, schrodingerSemigroup_fourier_disguise hH zero_lt_one φ x]
    have hrecover :
        (fun y : ESp m ↦ φ y * Complex.exp (Complex.I *
          ((star y.ofLp ⬝ᵥ (covMatrix Q B 1)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)) =
          (gaussianPiInnerProduct : ESp m → ℂ) := by
      ext y
      rw [← quadChirp_apply]
      dsimp only [φ]
      rw [quadChirpSchwartz_apply, mul_assoc, quadChirp_neg_mul_self, mul_one,
        SchwartzMap.gaussian_apply, gaussianPiInnerProduct_apply]
      congr 1
      push_cast
      ring
    rw [hrecover, fourier_gaussianPiInnerProduct, ← disguiseCLE_apply hH zero_lt_one x]
    have hdisg_eq :
        disguiseCLE hH zero_lt_one x =
          WithLp.toLp 2 ((spatialDistortion Q B 1)⁻¹.mulVec x.ofLp) := by
      let c : ℝ := (1 - Real.exp (-2 * 1)) / 2
      have hc_pos : 0 < c :=
        div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos
      have hQt : covMatrix Q B 1 = c • (1 : MatR m) := covMatrix_ornsteinUhlenbeck m 1
      have hQt_inv : (covMatrix Q B 1)⁻¹ = c⁻¹ • (1 : MatR m) := by
        rw [hQt]
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul, mul_inv_cancel₀ hc_pos.ne', one_mul, one_smul]
      have hEp : NormedSpace.exp ((1 : ℝ) • B) = Real.exp (-1) • (1 : MatR m) := by
        dsimp only [B]
        rw [one_smul, ← neg_one_smul ℝ (1 : MatR m)]
        exact exp_smul_one (-1)
      have hEm : NormedSpace.exp ((-1 : ℝ) • B) = Real.exp 1 • (1 : MatR m) := by
        dsimp only [B]
        rw [smul_neg, neg_smul, neg_neg, one_smul]
        simpa only [one_smul] using exp_smul_one (m := m) 1
      have hK : spatialDistortion Q B 1 = (4 * Real.pi * c * Real.exp 1) • (1 : MatR m) := by
        rw [spatialDistortion_apply, hQt, hEm, smul_mul_smul, mul_one, smul_smul, inv_one, mul_one]
        congr 1
        ring
      have hK_inv :
          (spatialDistortion Q B 1)⁻¹ = (4 * Real.pi * c * Real.exp 1)⁻¹ • (1 : MatR m) := by
        rw [hK]
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul, mul_inv_cancel₀ (by positivity), one_mul, one_smul]
      have hmat_eq : (4 * Real.pi)⁻¹ • ((covMatrix Q B 1)⁻¹ * NormedSpace.exp ((1 : ℝ) • B)) =
          (spatialDistortion Q B 1)⁻¹ := by
        rw [hQt_inv, hEp, hK_inv, smul_mul_smul, mul_one, smul_smul, Real.exp_neg]
        congr 1
        field_simp [Real.pi_ne_zero, hc_pos.ne', (Real.exp_pos 1).ne']
      ext i
      rw [disguiseCLE_apply, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, hmat_eq]
    rw [hdisg_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_imag_div_four, mul_one,
      Complex.norm_exp, show (-Complex.I * (m : ℂ) * Real.pi / 4).re = 0 by simp, Real.exp_zero,
      mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv,
      gaussianPiInnerProduct_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end CriticalThresholdWitness

end Papers.arxiv_2406_04441
